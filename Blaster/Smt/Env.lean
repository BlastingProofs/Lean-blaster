import Lean
import Blaster.Command.Options
import Blaster.Optimize.Env
import Blaster.Smt.EmitCommand

open Lean Meta Blaster.Optimize Blaster.Options

namespace Blaster.Smt

/-- Result of an Smt query. -/
inductive Result where
  | Valid  : Result
  | Falsified (cex : List String) : Result
  | Undetermined : Result
deriving Repr

def toResult (e : Expr) : Result :=
 match e with
 | Expr.const ``True _  => Result.Valid
 | Expr.const ``False _  => Result.Falsified []
 | _ => Result.Undetermined


def isValidResult (r : Result) : Bool :=
  match r with
  | .Valid => true
  | _ => false

def isFalsifiedResult (r : Result) : Bool :=
  match r with
  | .Falsified _ => true
  | _ => false

def isUndeterminedResult (r : Result) : Bool :=
  match r with
  | .Undetermined => true
  | _ => false

def falsifiedError (r : Result) : String :=
  s!"Falsified result expected but got {reprStr r}"


def blankRef : TranslateEnvT Syntax := getRef

def logResult (r : Result) (isCTI := false) (indLabel := "") (cexLabel := "Counterexample") : TranslateEnvT Unit := do
  let sOpts := (← get).optEnv.options.solverOptions
  let ref ← blankRef
  match r with
  | .Valid =>
      if isExpectedValid sOpts.solveResult
      then logInfoAt ref "✅ Valid"
      else logErrorAt ref "❌ Unexpected Valid"
  | .Falsified cex =>
      if isCTI
      then dumpCex (logInfoAt ref) indLabel cex
      else if isExpectedFalsified sOpts.solveResult
           then dumpCex (logInfoAt ref) "✅ Expected Falsified" cex
           else dumpCex (logErrorAt ref) "❌ Falsified" cex
  | .Undetermined =>
      if isExpectedUndetermined sOpts.solveResult
      then logInfoAt ref "✅ Expected Undetermined"
      else logWarningAt ref "⚠️ Undetermined"

  where
    dumpCex (f : MessageData -> MetaM Unit) (failure : String) (cex : List String) : TranslateEnvT Unit := do
      if (← get).optEnv.options.solverOptions.generateCex then
         f failure
         f s!"{cexLabel}:"
         cex.forM (λ s => f s!" - {s.dropRight 1}")
      else f failure

/-- Update translation cache with `a := b`.
-/
def updateTranslateCache (a : Expr) (b : SmtTerm) : TranslateEnvT Unit := do
  modify (fun env => { env with smtEnv.translateCache := env.smtEnv.translateCache.insert a b})


/-- Return `b` if `a := b` is already in the translation cache.
    Otherwise, the following actions are performed:
      - execute `b ← fun ()`
      - update cache with `a := b`
      - return b
-/
def withTranslateEnvCache (a : Expr) (f : Unit → TranslateEnvT SmtTerm) : TranslateEnvT SmtTerm := do
  let env ← get
  match env.smtEnv.translateCache.get? a with
  | some b => return b
  | none => do
     let b ← f ()
     updateTranslateCache a b
     return b

private def abortSession : TranslateEnvT Unit := do
  let some session := (← get).smtEnv.smtSession | return ()
  modify (fun env => { env with smtEnv.smtSession := none })
  session.abort

/-- Cancel the solver session when Lean cancels the enclosing command. -/
def checkCancelTk? : TranslateEnvT Unit := do
  if let some token := (← readThe Core.Context).cancelTk? then
    if ← token.isSet then
      abortSession
      throwInterruptException

private partial def waitForSolver (action : Task (Except IO.Error α)) (description : String)
    (deadline : Option Nat) : TranslateEnvT α := do
  checkCancelTk?
  if let some deadline := deadline then
    if (← IO.monoMsNow) ≥ deadline then
      throwEnvError "Keel timed out while {description}"
  if ← IO.hasFinished action then
    match action.get with
    | .ok result => return result
    | .error error => throwEnvError "SMT solver failed while {description}: {error}"
  IO.sleep 1
  waitForSolver action description deadline

private def runSolverIO (description : String) (action : IO α) (query := false) :
    TranslateEnvT α := do
  let options := (← get).optEnv.options.solverOptions
  checkCancelTk?
  if options.solver == .z3 && !query then
    match ← action.toBaseIO with
    | .ok result => return result
    | .error error => throwEnvError "SMT solver failed while {description}: {error}"
  let deadline ← if options.solver == .z3 then pure none else do
    let now ← IO.monoMsNow
    -- Keel handles the query budget internally. A host deadline also bounds
    -- a stalled process, including commands that do not solve a query.
    if query then
      match options.timeout with
      | some seconds => pure (if seconds == 0 then none else some (now + seconds * 1000 + 100))
      | none => pure none
    else
      pure (some (now + 5000))
  let task ← IO.asTask action (prio := .dedicated)
  waitForSolver task description deadline

private partial def responseAtom (input : List Char) : String :=
  match input with
  | first :: rest =>
    if first.isWhitespace then responseAtom rest
    else if first == ';' then responseAtom (rest.dropWhile (· != '\n'))
    else String.mk <| input.takeWhile fun c =>
      !c.isWhitespace && c != '(' && c != ')' && c != '"' && c != '|' && c != ';'
  | [] => ""

private def receive (session : SolverSession) (description : String) (query := false) :
    TranslateEnvT String := do
  let response ← runSolverIO description (readSmtResponse session.readLine) query
  let head := response.trim
  let rejected := match head.toList with
    | '(' :: body => responseAtom body == "error"
    | atom => responseAtom atom == "unsupported"
  if rejected then
    throwEnvError "SMT solver rejected a command while {description}: {head}"
  return response

/-- Push smt command `c` in the translation environment only when sOpts.dumpSmtLib is set -/
def storeCommand (c : SmtCommand) : TranslateEnvT Unit := do
  if (← get).optEnv.options.solverOptions.dumpSmtLib then
    modify (fun env => { env with smtEnv.smtCommands := env.smtEnv.smtCommands.push c })
  else pure ()

/-- Record a command for dumping and send its SMT-LIB text to the active
    session. A declaration or assertion must receive an acknowledgement. -/
def trySubmitCommand! (c : SmtCommand) (checkSuccess := true) : TranslateEnvT Unit := do
  storeCommand c
  let some session := (← get).smtEnv.smtSession | return ()
  let text ← c.render
  runSolverIO "sending a command" (session.send text)
  if checkSuccess then
    let response ← receive session "reading a command acknowledgement"
    unless response.trim == "success" do
      throwEnvError "Unexpected SMT response for {c}: {response}"

/-- Same as trySubmitCommand! but with flag `checkSuccess` set to `false`.
-/
def submitCommand (c : SmtCommand) : TranslateEnvT Unit := do
  trySubmitCommand! c (checkSuccess := false)


/-- Declare a free variable with name `id` and sort `t`. -/
def declareConst (id : SmtSymbol) (t : SortExpr) : TranslateEnvT Unit :=
  trySubmitCommand! (.declareConst id t)

/-- Declare an inductive datatype in Smt lib with name `nm` and body `decl`. -/
def declareDataType (nm : SmtSymbol) (decl : SmtDatatypeDecl) : TranslateEnvT Unit :=
  trySubmitCommand! (.declareDataType nm decl)

/-- Declare mutual inductive datatypes in Smt lib with names `nms` and bodies `decls`.
    An error is triggered if nms.size ≠ decls.size.
-/
def declareMutualDataTypes (nms : Array SmtSortDecl) (decls : Array SmtDatatypeDecl) : TranslateEnvT Unit := do
  if nms.size != decls.size then
    throwEnvError s!"declareMutualDataTypes: names and declarations mismatched: {nms} ≠ {decls}"
  trySubmitCommand! (.declareMutualDataTypes nms decls)

/-- Declare an uninterpreted function with name `nm`, arguments `args` and return type `rt`. -/
def declareFun (nm : SmtSymbol) (args: Array SortExpr) (rt : SortExpr) : TranslateEnvT Unit :=
   trySubmitCommand! (.declareFun nm args rt)


/-- Define a function with name `nm`, parameters `args`, return type `rt`, body `b` with
    `isRec` flag set to `false` by default.
-/
def defineFun (nm : SmtSymbol) (args : SortedVars) (rt : SortExpr) (b : SmtTerm) (isRec := false) : TranslateEnvT Unit :=
  trySubmitCommand! (.defineFun isRec nm args rt b)

/-- Define mutually recursive functions with declarations `decls` and bodies `bs`.
    An error is triggered if decls.size ≠ bs.size.
-/
def defineMutualFuns (decls : Array SmtFunDecl) (bs : Array SmtTerm) : TranslateEnvT Unit := do
  if decls.size != bs.size then
    throwEnvError s!"defineMutualFuns: declarations and bodies mismatched: {decls} ≠ {bs}"
  trySubmitCommand! (.defineFunsRec decls bs)


/-- Declare a sort with name `nm` and arity `n`. -/
def declareSort (nm : SmtSymbol) (n : Nat) : TranslateEnvT Unit :=
  trySubmitCommand! (.declareSort nm n)

/-- Define a sort with name `nm`, optional parameters `args` and body `b`. -/
def defineSort (nm : SmtSymbol) (args : Option (Array SmtSymbol)) (b : SortExpr) : TranslateEnvT Unit :=
  trySubmitCommand! (.defineSort nm args b)

/-- Assert a proposition `p`. -/
def assertTerm (p : SmtTerm) : TranslateEnvT Unit := trySubmitCommand! (.assertTerm p)

/-- Create an Smt symbol from a free variable `v`.
    If `v` already exists in the free variables cache return the same smt symbol.
    Otherwise:
      - Increment the free variable index
      - Insert `v` in cache
      - return the smt symbol corresponding to the new index
-/
def fvarIdToSmtSymbol (v : FVarId) : TranslateEnvT SmtSymbol := do
  let env ← get
  match env.smtEnv.fvarsCache.get? v with
  | some idx => return (mkNormalSymbol s!"${idx}")
  | none =>
     let idx := env.smtEnv.fvarsCache.size
     modify (fun env => { env with smtEnv.fvarsCache := env.smtEnv.fvarsCache.insert v idx } )
     return (mkNormalSymbol s!"${idx}")

/-! Create an Smt term from a free variable. -/
def fvarIdToSmtTerm (v : FVarId) : TranslateEnvT SmtTerm :=
  return smtSimpleVarId (← fvarIdToSmtSymbol v)

/-- Given `s` an smt symbol, `t₀ ... tₙ` an array of smt sorts and optional `assertFlag` boolean value, perform the following:
     - When `assertFlag = some b`:
        - define smt predicate `(define-fun s ((@x₀ t₀) ..(@xₙ tₙ)) Bool b)`
     - Otherwise:
        - declare smt predicate `(define-fun s ((t₀) ..(tₙ)) Bool)`
   Assume that `s` is defined as `@is{xxx}`
-/
def definePredQualifier (s : SmtSymbol) (t : Array SortExpr) (assertFlag : Option Bool) : TranslateEnvT Unit := do
 match assertFlag with
 | some b =>
     let args := Array.ofFn (λ f : Fin t.size => (mkReservedSymbol s!"@x{f.val}", t[f]))
     let boolSmt := if b then trueSmt else falseSmt
     defineFun s args boolSort boolSmt
 | none =>  declareFun s t boolSort


/-- Perform the following actions:
     - Declare smt universal sort `(declare-sort typeSym 0)`
     - Declare smt instance sort `(declare-sort instSym 0)`
     - let instSort := .SymbolSort instSym
     - Declare smt predicate `(declare-fun decl.instName ((instSort) (decl.instSort)) Bool)`
-/
def defineTypeSort (typeSym : SmtSymbol) (instSym : SmtSymbol) (decl: IndTypeDeclaration) : TranslateEnvT Unit := do
  declareSort typeSym 0
  declareSort instSym 0
  declareFun decl.instName #[.SymbolSort instSym, decl.instSort] boolSort


/-- Perform the following actions:
     - Declare Empty sort in Smt Lib
     - Define smt predicate `(define-fun @isEmpty ((@x Empty)) Bool false)`
    Assume `isEmptySym := @isEmpty`
-/
def defineEmptySort (isEmptySym : SmtSymbol) : TranslateEnvT Unit := do
  declareSort emptySymbol 0
  definePredQualifier isEmptySym #[emptySort] (some false)

/-- Perform the following actions:
     - Declare PEmpty sort in Smt Lib
     - Define smt predicate `(define-fun @isPEmpty ((@x PEmpty)) Bool false)`
    Assume `isPEmptySym := @isPEmpty`
-/
def definePEmptySort (isPEmptySym : SmtSymbol) : TranslateEnvT Unit := do
  declareSort pemptySymbol 0
  definePredQualifier isPEmptySym #[pemptySort] (some false)


/-- Perform the following actions:
     - Define Prop sort in Smt Lib, which is an alias to Bool Smt Sort
     - Define smt predicate `(define-fun @isProp ((@x Prop)) Bool true)`
    Assume `isPropSym := @isProp`
-/
def definePropSort (isPropSym : SmtSymbol) : TranslateEnvT Unit := do
  defineSort propSymbol none boolSort
  definePredQualifier isPropSym #[propSort] (some true)

/-- Perform the following actions:
     - Define Nat sort in Smt Lib, which is an alias to Int Smt Sort
     - Define smt predicate `(define-fun @isNat ((@x Nat)) Bool (<= 0 @x))`
       to qualify quantifiers on Nat
    Assume `isNatSym := @isNat`
-/
def defineNatSort (isNatSym : SmtSymbol) : TranslateEnvT Unit := do
  defineSort natSymbol none intSort
  let psym := mkReservedSymbol "@x"
  let xId := smtSimpleVarId psym
  let zeroSym := natLitSmt 0
  defineFun isNatSym #[(psym, natSort)] boolSort (leqSmt zeroSym xId)


private def defineBinFun
  (fname : SmtSymbol) (top1 : SortExpr) (top2 : SortExpr)
  (ret : SortExpr) (fdef : SmtTerm → SmtTerm → SmtTerm) (isRec := false) :=
  let xsym := mkReservedSymbol "@x"
  let ysym := mkReservedSymbol "@y"
  let xId := smtSimpleVarId xsym
  let yId := smtSimpleVarId ysym
  defineFun fname #[(xsym, top1), (ysym, top2)] ret (fdef xId yId) isRec

/-- Define Nat.sub Smt function, i.e.,
     @Nat.sub x y := (ite (< x y) 0 (- x y))
-/
def defineNatSub : TranslateEnvT Unit := do
  let fdef := λ xId yId => iteSmt (ltSmt xId yId) (natLitSmt 0) (subSmt xId yId)
  defineBinFun natSubSymbol natSort natSort natSort fdef

/-- Define Int.ediv Smt function, i.e.,
      @Int.ediv x y := (ite (= 0 y) 0 (div x y))
 -/
def defineIntEDiv : TranslateEnvT Unit := do
  let natZero := natLitSmt 0
  let fdef := λ xId yId => iteSmt (eqSmt natZero yId) natZero (divSmt xId yId)
  defineBinFun edivSymbol intSort intSort intSort fdef

/-- Define Int.emod Smt function, i.e.,
      @Int.emod x y := (ite (= 0 y) x (mod x y))
 -/
def defineIntEMod : TranslateEnvT Unit := do
  let natZero := natLitSmt 0
  let fdef := λ xId yId => iteSmt (eqSmt natZero yId) xId (modSmt xId yId)
  defineBinFun emodSymbol intSort intSort intSort fdef


/-- Define Int.tdiv Smt function, i.e.,
      @Int.tdiv x y :=
         (ite (= 0 y) 0 (ite (<= 0 x) (div x y) (- (div (- x) y))))
-/
def defineIntTDiv : TranslateEnvT Unit := do
  let natZero := natLitSmt 0
  let fdef := λ xId yId =>
      iteSmt
        (eqSmt natZero yId) natZero
        (iteSmt (leqSmt natZero xId)
          (divSmt xId yId) (negSmt (divSmt (negSmt xId) yId)))
  defineBinFun tdivSymbol intSort intSort intSort fdef

/-- Define Int.tmod Smt function, i.e.,
     @Int.tmod x y :=
       (ite (= 0 y) x (ite (<= 0 x) (mod x y) (- (mod (- x) y))))
-/
def defineIntTMod : TranslateEnvT Unit := do
  let natZero := natLitSmt 0
  let fdef := λ xId yId =>
      iteSmt (eqSmt natZero yId) xId
        (iteSmt (leqSmt natZero xId)
          (modSmt xId yId) (negSmt (modSmt (negSmt xId) yId)))
  defineBinFun tmodSymbol intSort intSort intSort fdef

/-- Define Int.fdiv Smt function, i.e.,
      @Int.fdiv x y :=
        (ite (= 0 y) 0 (ite (< y 0) (div (-x) (- y)) (div x y)))
 -/
def defineIntFDiv : TranslateEnvT Unit := do
  let natZero := natLitSmt 0
  let innerIte := λ xId yId =>
      iteSmt (ltSmt yId natZero) (divSmt (negSmt xId) (negSmt yId)) (divSmt xId yId)
  let fdef := λ xId yId => iteSmt (eqSmt natZero yId) natZero (innerIte xId yId)
  defineBinFun fdivSymbol intSort intSort intSort fdef

/-- Define Int.fmod Smt function, i.e.,
     @Int.fmod x y :=
       (ite (= 0 y) x (ite (< y 0) (- (mod (- x) y)) (mod x y)))
-/
def defineIntFMod : TranslateEnvT Unit := do
  let natZero := natLitSmt 0
  let fdef := λ xId yId =>
      iteSmt (eqSmt natZero yId) xId
      (iteSmt (ltSmt yId natZero) (negSmt (modSmt (negSmt xId) yId)) (modSmt xId yId))
  defineBinFun fmodSymbol intSort intSort intSort fdef


/-- Define Int.pow Smt function as follows:
    (define-fun-rec @Int.pow ((@x Int)(@y Nat)) Int
      (ite (= 0 @y) 1 (* @x (@Int.pow @x (@Nat.sub @y 1)))))
-/
def defineIntPow : TranslateEnvT Unit := do
  let natOne := natLitSmt 1
  let yEqZero := λ yId => eqSmt (natLitSmt 0) yId
  let fdef := λ xId yId => iteSmt (yEqZero yId) natOne (mulSmt xId (intPowSmt xId (natSubSmt yId natOne)))
  defineBinFun intPowSymbol intSort natSort intSort fdef (isRec := true)

/-- Define Nat.pow Smt function as follows:
    (define-fun-rec @Nat.pow ((@x Nat)(@y Nat)) Nat
      (ite (= 0 @y) 1 (* @x (@Nat.pow @x (@Nat.sub @y 1)))))
-/
def defineNatPow : TranslateEnvT Unit := do
  let natOne := natLitSmt 1
  let yEqZero := λ yId => eqSmt (natLitSmt 0) yId
  let fdef := λ xId yId => iteSmt (yEqZero yId) natOne (mulSmt xId (natPowSmt xId (natSubSmt yId natOne)))
  defineBinFun natPowSymbol natSort natSort natSort fdef (isRec := true)

/-- Define Nat.log2 Smt function as follows:
    (define-fun-rec @Nat.log2 ((@n Nat)) Nat
      (ite (n < 2) 0 (+ 1 (@Nat.log2 (Nat.div @n 2)))))
-/
def defineNatLog2 : TranslateEnvT Unit := do
  let nsym := mkReservedSymbol "@n"
  let nId := smtSimpleVarId nsym
  let natTwo := natLitSmt 2
  let natZero := natLitSmt 0
  let natOne := natLitSmt 1
  let nLtTwo := ltSmt nId natTwo
  let recCall := addSmt natOne (natLog2Smt (natDivSmt nId natTwo))
  let fdef := iteSmt nLtTwo natZero recCall
  defineFun natLog2Symbol #[(nsym, natSort)] natSort fdef (isRec := true)


/-- Define Int.toNat Smt function, i.e.,
     Int.toNat x := (ite (<= 0 x) x else 0)
-/
def defineInttoNat : TranslateEnvT Unit := do
  let xsym := mkReservedSymbol "@x"
  let xId := smtSimpleVarId xsym
  let natZero := natLitSmt 0
  let xGeqZero := leqSmt natZero xId
  let fdef := iteSmt xGeqZero xId natZero
  defineFun toNatSymbol #[(xsym, intSort)] natSort fdef

/-- Try to retrieve to evaluate term `t` when a `sat` result is obtained and dump result to stdout.
    TODO: We need to define the Smt-lib syntax and term elaborator to parse produced value
    and generate the corresponding Lean representation.
    This will also be helpful when writing the test cases to validate the Smt-Lib translation.
    Do nothing if the Smt process is not defined.
-/
def evalTerm (t : SmtTerm) : TranslateEnvT String := do
  let env ← get
  let some session := env.smtEnv.smtSession | return ""
  submitCommand (.evalTerm t)
  receive session "reading a model value"

/-- Try to retrieve the model when a `sat` result is obtained and dump result to stdout.
    Do nothing when:
      - No solver instance is defined
      - Option solverOptions.generateCex is set to `false`
    TODO: We need to define the Smt-lib syntax and term elaborator to parse produced model
    and generate the corresponding Lean representation.
    This will also be helpful when writing the test cases to validate the Smt-Lib translation.
-/
def getModel : TranslateEnvT (List String) := do
  let env ← get
  let some session := env.smtEnv.smtSession | return []
  let topVars := env.smtEnv.topLevelVars
  if !env.optEnv.options.solverOptions.generateCex then return []
  checkCancelTk?
  if topVars.isEmpty
  then
    submitCommand (.getModel)
    let response ← receive session "reading a model"
    unless response.trim.startsWith "(" do
      throwEnvError "Expected an SMT model, got {response}"
    -- Preserve the existing multiline counterexample formatting.
    return [if response.endsWith "\n)\n" then response.dropRight 2 else response]
  else
    -- Note: List is append when adding top level variables
    -- We therefore need to traverse the list in reverse order to
    -- properly display cex in the right order
    let cexArray ← Array.foldlM (λ acc vars => genCexAtStep acc vars) #[] topVars
    return cexArray.toList

  where
    genCexAtStep (cex : Array String) (vars : List (SmtSymbol × Name)) : TranslateEnvT (Array String) := do
      List.foldrM (λ v acc => return acc.push (← getVarValue v)) cex vars

    getVarValue (v : SmtSymbol × Name) : TranslateEnvT String := do
      return s!"{v.2}: {← evalTerm (smtSimpleVarId v.1)}"

private def checkSatisfiable (command : SmtCommand) : TranslateEnvT Result := do
  let some session := (← get).smtEnv.smtSession | return .Undetermined
  submitCommand command
  let response ← receive session "reading check-sat" (query := true)
  match response.trim with
  | "sat" => return .Falsified (← getModel)
  | "unsat" => return .Valid
  | "unknown" => return .Undetermined
  | _ => throwEnvError "Unexpected check-sat result: {response}"

def checkSat : TranslateEnvT Result :=
  checkSatisfiable .checkSat

def checkSatAssuming (args : Array SmtTerm) : TranslateEnvT Result :=
  checkSatisfiable (.checkSatAssuming args)

def getProof : TranslateEnvT String := do
  let some session := (← get).smtEnv.smtSession | return ""
  submitCommand .getProof
  receive session "reading a proof"

/-- Terminate an active session and require a successful process exit. -/
def exitSmt : TranslateEnvT UInt32 := do
  let some session := (← get).smtEnv.smtSession | return 0
  submitCommand .exitSmt
  checkCancelTk?
  let code ← match ← session.wait.toBaseIO with
    | .ok code => pure code
    | .error error => throwEnvError "SMT solver failed while closing the session: {error}"
  modify (fun env => { env with smtEnv.smtSession := none })
  unless code == 0 do throwEnvError "SMT solver exited with code {code}"
  return code

/-- Set the Smt logic to `ALL`. -/
def setLogicAll : TranslateEnvT Unit :=
  trySubmitCommand! (.setLogic "ALL")

/-- Set Smt `produce-proofs` option to `b`. -/
def setProduceProofs (b : Bool) : TranslateEnvT Unit :=
  trySubmitCommand! (.setOption ":produce-proofs" (toString b))

/-- Set Smt `produce-models` option to `b`. -/
def setProduceModels (b : Bool) : TranslateEnvT Unit :=
  trySubmitCommand! (.setOption ":produce-models" (toString b))

/-- Set Smt `smt.mbqi` option to `b`. -/
def setMbqi (b : Bool) : TranslateEnvT Unit :=
  trySubmitCommand! (.setOption ":smt.mbqi" (toString b))

/-- Set Smt `smt.pull-nested-quantifiers` option to `b`. -/
def setPullNestedQuantifiers (b : Bool) : TranslateEnvT Unit :=
  trySubmitCommand! (.setOption ":smt.pull-nested-quantifiers" (toString b))

/-- Set Smt `print-success` option to `b`. -/
def setPrintSuccess (b : Bool) : TranslateEnvT Unit :=
  trySubmitCommand! (.setOption ":print-success" (toString b))

/-- Set Smt `smt.random-seed` option to `n` or none. -/
def setRandomSeed (n : Option Nat) : TranslateEnvT Unit := do
  match n with
  | some n => trySubmitCommand! (.setOption ":smt.random-seed" (toString n))
  | none => pure ()

/-- Set Smt `auto_config` option to `b`. -/
def setAutoConfig (b : Bool) : TranslateEnvT Unit :=
  trySubmitCommand! (.setOption ":auto_config" (toString b))

/-- Set Smt `smt.case_split` to `n`, with n ∈ [0..6]. -/
def setCaseSplit (n : Nat) : TranslateEnvT Unit :=
  trySubmitCommand! (.setOption ":smt.case_split" (toString n))

/-- Set Smt `smt.qi.eager_threshold` to `n`. -/
def setQiEagerThreshold (n : Nat) : TranslateEnvT Unit :=
  trySubmitCommand! (.setOption ":smt.qi.eager_threshold" (toString n))


/-- Set Smt `smt.delay_units` to `b`. -/
def setDelayUnits (b : Bool) : TranslateEnvT Unit :=
  trySubmitCommand! (.setOption ":smt.delay_units" (toString b))

/-- Set Smt `smt.macro_finder` option to `b`. -/
def setMacroFinder (b : Bool) : TranslateEnvT Unit :=
  trySubmitCommand! (.setOption ":smt.macro_finder" (toString b))

/-- Set Smt `smt.relevancy` option to `i`. -/
def setRelevancy (n : Nat) : TranslateEnvT Unit :=
  trySubmitCommand! (.setOption ":smt.relevancy" (toString n))

/-- Set Smt `timeout` when option is specified. -/
def setTimeout : TranslateEnvT Unit := do
  let sOpts := (← get).optEnv.options.solverOptions
  let some n := sOpts.timeout | return ()
  -- need to convert timeout to milliseconds
  trySubmitCommand! (.setOption ":timeout" (toString (n * 1000)))

/-- Set simplifier option to `s`. -/
def setSimplifier (s : String) : TranslateEnvT Unit := do
  submitCommand (.setSimplifier s)

/-- Set the default Smt options, i.e.:
     - (set-option :print-success true)
     - (set-option :produce-models true)
     - (set-option :produce-proofs true)
     - (set-option :smt-pull-nested-quantifiers true)
     - (set-option :smt-mbqi true)
     - (set-option :auto_config false)
     - (set-option :smt.random-seed n) when `n` is provided in solver options
     - (set-simplifier recfun-finder)
     - (set-option :smt.macro_finder true)
     - (set-option :smt.case_split_relevant_first true)
     - (set-option :smt.qi.persist_instances true)
     - (set-option :smt.arith.nl.grobner_expand_terms false)
     - (set-option :smt.arith.nl.reduce_pseudo_linear false)
     - (set-option :smt.arith.nl.grobner_exp_delay false)
-/
def setDefaultSmtOptions (sOpts : BlasterOptions) : TranslateEnvT Unit := do
 setPrintSuccess true
 setProduceModels true
 if sOpts.solver == .keel then
   if sOpts.randomSeed.isSome then
     throwEnvError "(random-seed: ...) is supported by the Z3 backend"
   setTimeout
   return
 -- setProduceProofs true
 -- NOTE: produce proof is incompatible for now with recfun-finder
 -- we are therefore deactivating it until we provide a z3 patch to handle
 -- proof reconstruction for our recfun-finder patch.
 setPullNestedQuantifiers true
 setMbqi true
 setAutoConfig false
 setRandomSeed sOpts.randomSeed
 setSimplifier "recfun-finder"
 setMacroFinder true
 -- option to favor axomic terms first for recursive datatypes in cex generation
 trySubmitCommand! (.setOption ":smt.case_split_relevant_first" "true")
 -- option required for quantifier patch
 trySubmitCommand! (.setOption ":smt.qi.persist_instances" "true")
 -- NOTE: Set these parameters for now
 trySubmitCommand! (.setOption ":smt.arith.nl.grobner_expand_terms" "false")
 trySubmitCommand! (.setOption ":smt.arith.nl.reduce_pseudo_linear" "false")
 trySubmitCommand! (.setOption ":smt.arith.nl.grobner_exp_delay" "false")
 setTimeout


/-- Perform the following actions:
     - when option `only-smt-lib` is set to `false`:
       - Spawn the backend solver process and update TranslateEnv
       - set the default smt solver options by emitting the corresponding commands
     - when option `only-smt-lib` is set to `true`:
       - only add the solver options to the list of smt commands.
-/
def setBlasterProcess : TranslateEnvT Unit := do
  let env ← get
  let sOpts := env.optEnv.options.solverOptions
  unless sOpts.onlySmtLib do
    let session ← spawnSolverSession sOpts.solver
    set { env with smtEnv.smtSession := some session }
  setDefaultSmtOptions sOpts

/-- Own the session for the entire query or state-machine analysis, including
    failed translation and interrupted elaboration. -/
def withBlasterSolver (action : TranslateEnvT α) : TranslateEnvT α := do
  try
    setBlasterProcess
    let result ← action
    discard exitSmt
    return result
  finally
    abortSession


end Blaster.Smt
