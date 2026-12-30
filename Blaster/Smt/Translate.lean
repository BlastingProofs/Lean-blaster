import Lean
import Blaster.Command.Options
import Blaster.Optimize.Basic
import Blaster.Smt.Env
import Blaster.Smt.Source
import Blaster.Smt.Term
import Blaster.Smt.Translate.Application

open Lean Elab Command Term Meta Blaster.Optimize Blaster.Options

namespace Blaster.Smt

/-- The translation cache shares terms, but the SMT printer must emit every
    reference. Give very large literals a closed definition so that the
    decimal payload crosses the solver boundary only once. The $num prefix
    is disjoint from the numeric names for bound variables. -/
private def translateNumeral (n : Int) : TranslateEnvT SmtTerm := do
  let value := intLitSmt n
  if n.natAbs.log2 < 1024 then return value
  -- Called on a cache miss. The cache grows immediately after this call,
  -- and lives exactly as long as the session's declarations.
  let symbol := mkReservedSymbol s!"$num{(← get).smtEnv.translateCache.size}"
  defineFun symbol #[] intSort value
  return smtSimpleVarId symbol

/-- Translate an optimized Lean4 `Expr` to an SMT term, and invoke the solver. --/
partial def translateExpr (e : Expr) (topLevel := true) : TranslateEnvT SmtTerm := do
  let rec visit (e : Expr) (topLevel := false) : TranslateEnvT SmtTerm := do
    withTranslateEnvCache e fun _ => do
    trace[Translate.expr] "translating {reprStr e}"
    logReprExpr "Translate:" e
    if let some n := isIntValue? e then return ← translateNumeral n
    if let some n := isNatValue? e then return ← translateNumeral (.ofNat n)
    if let some s := isStrValue? e then
      match strLitSmt s with
      | .ok t => return t
      | .error c =>
          throwEnvError "translateExpr: string literal holds the character with code point \
                         {c.toNat}, above the Smt string alphabet bound {maxSmtCodePoint}"
    -- TODO: consider other sort once supported (e.g., BitVec, Char, etc)
    match e with
     | Expr.fvar .. => translateFreeVar e visit
     | Expr.const .. => translateConst e visit
     | Expr.forallE .. =>
         let qtyEnv := initialQuantifierEnv topLevel
         let t ← translateForAll e visit |>.run' qtyEnv
         trace[Translate.forAll] "translate forall {reprStr e} ==> {t}"
         return t
     | Expr.app .. => translateApp e visit
     | Expr.lam .. => translateLambda e visit
     | Expr.mdata _d me =>
        match toTaggedCtorSelector? e with
        | none => visit me
        | some (Expr.app (Expr.const s _) _) =>
            return mkSimpleSmtAppN (nameToSmtSymbol s) #[smtSimpleVarId (mkReservedSymbol "@x")]
        | some s => throwEnvError "translateExpr: unexpected ctor selector expression {reprStr s}"
     | Expr.proj n idx p => translateProj n idx p visit
     | Expr.lit .. => throwEnvError "translateExpr: unexpected literal expression {reprStr e}"
     | Expr.mvar .. => throwEnvError "translateExpr: unexpected meta variable {reprStr e}"
     | Expr.bvar .. => throwEnvError "translateExpr: unexpected bound variable {reprStr e}"
     | Expr.letE .. => throwEnvError "translateExpr: unexpected let expression {reprStr e}"
     | Expr.sort _ => throwEnvError "translateExpr: unexpected sort type {reprStr e}" -- sort type are handled elsewhere
  visit e topLevel

def Translate.withEvidence (e : Expr) (logUndetermined := true) : TranslateEnvT (Result × Expr × Option Expr) := do
  -- set start local context
  updateLocalContext (← mkLocalContext)
  let source ← toPropExpr e
  let assumptions ← findLocalAxioms
  let options := (← get).optEnv.options.solverOptions
  let tryProof := !options.onlyOptimize && !options.onlySmtLib && !options.dumpSmtLib
  if tryProof && assumptions.isEmpty then
    let started ← IO.monoNanosNow
    let answer ← Source.checkSource source
    recordValidation (← getMainModule) options "source_attempt" (if answer.isSome then "checked" else "open")
      (← validationMilliseconds started)
    if let some evidence := answer then
      if ← Source.conflictsWithTheorem e evidence then
        recordValidation (← getMainModule) options "kernel_contradiction" s!"{← ppExpr source}"
        logErrorAt (← blankRef) "❌ Contradictory context: both the theorem and its negation have Lean proofs"
        return (.Undetermined, source, none)
      let mut values := #[]
      for (name, value) in evidence.values do
        let rendered ← withOptions (fun o => o.setBool `pp.proofs true) (ppExpr value)
        values := values.push s!"{name}: {rendered}\n"
      let result := if evidence.positive then Result.Valid else Result.Falsified values.toList
      recordValidation (← getMainModule) options "kernel_source"
        ((if evidence.positive then "valid" else "falsified") ++ "\n" ++ String.join values.toList)
      logResult result
      return (result, source, some evidence.proof)
  let e ← addAxioms source assumptions
  let optimize := profileTask "Optimization" $ Optimize.mainAux e (applyHashCons := false)
  let emitQuery := fun optExpr => do
    let st ← profileTask "Translation" $ translateExpr optExpr
    profileTask "Submitting Smt Query" $ assertTerm (notSmt st)
    logSmtQuery
  if let some name ← Source.opaqueDomain? e then
    recordValidation (← getMainModule) options "abstract_model" s!"unverified opaque domain {name}"
    -- Preserve diagnostic exports without starting a solver or turning an
    -- optimizer simplification of the abstract sort into a source verdict.
    if options.dumpSmtLib && !options.onlyOptimize then
      let optExpr ← optimize
      if isUndeterminedResult (toResult optExpr) then
        setDefaultSmtOptions
        emitQuery optExpr
    if logUndetermined then logResult .Undetermined
    return (.Undetermined, source, none)
  let optExpr ← optimize
  trace[Translate.optExpr] "optimized expression: {← ppExpr optExpr}"
  match (toResult optExpr) with
  | res@(.Undetermined) =>
      if (← get).optEnv.options.solverOptions.onlyOptimize then
        if logUndetermined then logResult res
        return (res, optExpr, none)
      else
        let res ← withBlasterSolver do
          emitQuery optExpr
          profileTask "Solve" (checkSourceSat (← Source.hasAbstractPremise source))
        if !isUndeterminedResult res || logUndetermined then logResult res
        return (res, optExpr, none)
  | res =>
     logResult res
     return (res, optExpr, none)

  where
    isTheoremExpr (e : Expr) : TranslateEnvT (Option Expr) := do
      let Expr.const n _ := e.getAppFn' | return none
      let ConstantInfo.thmInfo info ← getConstEnvInfo n | return none
      -- Elaborating a bare theorem name can insert metavariables for
      -- its implicit parameters. Those parameters stay universally bound.
      if e.getAppArgs.all (·.isMVar) then hashcons info.type
      else hashcons (← instantiateMVars (← inferType e))

    toPropExpr (e : Expr) : TranslateEnvT Expr := do
      if let some r ← isTheoremExpr e then return r
      if !(← isTypeCorrect e) || (Expr.hasSorry e) then
         throwEnvError "translate: {← ppExpr e} is not well-formed"
      let e' ← hashcons e
      if (← isPropEnv e') then return e'
         throwEnvError "translate: {← ppExpr e} is not a proposition !!!"

    addAxioms (e : Expr) (axioms : List Expr) : TranslateEnvT Expr := do
      match axioms with
      | [] => return e
      | a :: tl =>
         addAxioms (← mkForallExpr (← Term.mkFreshBinderName) BinderInfo.default (← hashcons a) e) tl

def Translate.main (e : Expr) (logUndetermined := true) : TranslateEnvT (Result × Expr) := do
  let (result, target, _) ← Translate.withEvidence e logUndetermined
  return (result, target)

def command (sOpts: BlasterOptions) (stx : Syntax) : TermElabM Unit := do
   withRef stx do
     instantiateMVars (← withSynthesize (postpone := .partial) <| elabTerm stx none) >>= fun e => do
       let env := {(default : TranslateEnv) with optEnv.options.solverOptions := sOpts}
       discard $ Translate.main e|>.run env

initialize
   registerTraceClass `Translate.expr
   registerTraceClass `Translate.forAll
   registerTraceClass `Translate.optExpr

end Blaster.Smt
