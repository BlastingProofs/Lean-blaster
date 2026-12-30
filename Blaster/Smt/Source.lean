import Lean

/-!
A bounded search on the original Lean proposition, shared by solver backends.
A positive result always carries a proof of the proposition. A negative result
carries a proof of its negation and the arguments used to derive False.
Running out of candidates proves neither polarity. Export and optimization-only
commands do not invoke this search.
-/

open Lean Meta
namespace Blaster.Source

/-- A proof of the proposition, or a proof of its negation with the actual
    instantiations used to refute the universal statement. -/
structure Evidence where
  proof : Expr
  positive : Bool
  values : Array (Name × Expr) := #[]

private def checked (p term : Expr) : MetaM Bool := do
  if term.hasMVar || term.hasLooseBVars || term.hasSorry || p.hasMVar then return false
  let env ← getEnv
  let ctx ← getLCtx
  let .ok ty := Kernel.check env ctx term | return false
  return (Kernel.isDefEq env ctx ty p).toOption == some true

private def attempt {α : Type} (action : MetaM (Option α)) : MetaM (Option α) := do
  let s ← saveState
  try
    let x ← action
    if x.isNone then s.restore
    return x
  catch ex =>
    s.restore
    if ex.isInterrupt then throw ex
    return none

-- Never use a solver or a noncomputable classical instance to justify
-- a candidate. The kernel checks the reduction of each proposition.
private def decide? (p : Expr) : MetaM (Option Expr) := attempt do
  if p.hasLooseBVars || p.hasMVar || p.hasFVar then return none
  let h ← instantiateMVars (← mkDecideProof p)
  if ← checked p h then return some h
  return none

private theorem emptyListLength (l : List PEmpty.{u+1}) : l.length = 0 := by
  cases l with
  | nil => rfl
  | cons x _ => exact nomatch x

/-- Use only the defining equations of the recursive functions in the
    closed test and the four ordinary conditional reduction lemmas. Every
    rewrite must result in a proof of the original closed test. -/
private def reduceClosed? (p : Expr) : MetaM (Option Expr) := attempt do
  if p.hasLooseBVars || p.hasMVar || p.hasFVar then return none
  let mut rules : SimpTheorems := {}
  let mut found := false
  let constants := p.getUsedConstants
  for n in constants do
    if ← isRecursiveDefinition n then
      if let some eqns ← getEqnsFor? n then
        for eqn in eqns do
          rules ← rules.addConst eqn
          found := true
  if constants.contains ``PEmpty && constants.contains ``List.length then
    rules ← rules.addConst ``emptyListLength
    found := true
  unless found do return none
  for rule in [``if_pos, ``if_neg, ``dif_pos, ``dif_neg] do
    rules ← rules.addConst rule
  let ctx ← Simp.mkContext { maxSteps := 260, decide := true } #[rules] (← getSimpCongrTheorems)
  let procs ← ({} : Simp.Simprocs).add ``reduceIte false
  let procs ← procs.add ``reduceDIte false
  let (r, _) ← simp p ctx #[procs] (discharge? := some fun q => decide? q)
  let some eq := r.proof? | return none
  let some reduced ← decide? r.expr | return none
  let proof ← mkEqMPR eq reduced
  if ← checked p proof then return some proof
  return none

private def closedProof? (p : Expr) : MetaM (Option Expr) := do
  if let some proof ← decide? p then return some proof
  if p.isAppOf ``Not then
    let elim := mkLambda `h .default p.appArg! (mkBVar 0)
    if ← checked p elim then return some elim
  return ← reduceClosed? p

private def bounds (p : Expr) : Array Nat := Id.run do
  let mut ns := #[0, 1, 2]
  let mut todo := [p]
  for _ in [:240] do
    let t :: rest := todo | break
    todo := rest
    match t with
    | .app f x => todo := x :: f :: rest
    | .lam _ d b _ | .forallE _ d b _ => todo := d :: b :: rest
    | .letE _ d v b _ => todo := d :: v :: b :: rest
    | .mdata _ b => todo := b :: rest
    | .lit (.natVal n) =>
      if n < 4096 then
        for k in [n, n-1, n+1] do
          if !ns.contains k && ns.size < 12 then ns := ns.push k
    | _ => pure ()
  return ns

private def instance? (ty : Expr) : MetaM (Option Expr) := attempt do
  let h ← instantiateMVars (← synthInstance ty)
  if ← checked ty h then return some h
  return none

/-- Bounded constructor search. Only complete, type-correct applications
    survive, including proofs of dependent fields. Recursive fields consume
    fuel even when the recursion goes through a different datatype. -/
private def candidates (work : IO.Ref Nat) (ty : Expr) (ns : Array Nat) (fuel : Nat) : MetaM (Array Expr) := do
  let n ← work.get
  if n == 0 then return #[]
  work.set (n-1)
  let ty := ty.consumeMData
  if ty.hasLooseBVars || ty.hasMVar then return #[]
  if ty.isConstOf ``Nat then return ns.map mkNatLit
  if ty.isConstOf ``Int then return ns.map fun n => mkApp (mkConst ``Int.ofNat) (mkNatLit n)
  if ty.isConstOf ``String then return #[mkStrLit ""]
  if let .sort u := ty then
    let mut res := #[mkConst ``PUnit [u], mkConst ``PEmpty [u]]
    if u == .succ .zero then res := res.push (mkConst ``Nat)
    return res
  if ty.isConstOf ``PUnit then return #[mkConst ``PUnit.unit ty.constLevels!]
  if ← isProp ty then
    return (← decide? ty).toArray
  let fuel+1 := fuel | return #[]
  if let .forallE name d b bi := ty then
    if b.hasLooseBVars then return #[]
    let vals ← candidates work b ns fuel
    return vals.map (mkLambda name bi d ·)
  let .const n ls := ty.getAppFn | return #[]
  let some (.inductInfo info) := (← getEnv).find? n | return #[]
  if info.numIndices != 0 || info.ctors.length > 12 || ty.getAppNumArgs != info.numParams then return #[]
  let mut result : Array Expr := #[]
  for c in info.ctors do
    let .ctorInfo ci ← getConstInfo c | continue
    if ci.numFields > 4 then continue
    let ctor := mkAppN (mkConst c ls) ty.getAppArgs
    -- Grow a recursive spine to small bounds mentioned in the proposition.
    -- This avoids enumerating every possible payload of a list or tree.
    if !result.isEmpty && ci.numFields > 0 && fuel >= 1 then
      let mut prefixFn := ctor
      for _ in [:ci.numFields-1] do
        let .forallE _ dom _ _ ← inferType prefixFn | break
        let some arg := (← candidates work dom ns fuel)[0]? | break
        prefixFn := mkApp prefixFn arg
      if let .forallE _ last range _ ← inferType prefixFn then
        if last == ty && range == ty then
          let mut v := result[0]!
          for i in [:16] do
            v := mkApp prefixFn v
            if ns.contains (i+1) && (← checked ty v) then result := result.push v
    let mut partials := #[ctor]
    for _ in [:ci.numFields] do
      let mut next := #[]
      for f in partials do
        let .forallE _ t _ _ ← inferType f | continue
        let xs ← candidates work t ns fuel
        for x in xs do
          next := next.push (mkApp f x)
          if next.size >= 24 then break
        if next.size >= 24 then break
      partials := next
      if partials.isEmpty then break
    for v in partials do
      if ← checked ty v then result := result.push v
      if result.size >= 36 then return result
  return result

/-- Empty inductives have a kernel eliminator. An opaque declaration, a
    missing type class instance or an empty candidate set is never evidence
    of emptiness. Do not descend into function domains or container fields. -/
private def constructorless (d : Expr) : MetaM Bool := do
  let some name := d.consumeMData.getAppFn.constName? | return false
  let some (.inductInfo info) := (← getEnv).find? name | return false
  return info.ctors.isEmpty

private def emptyProof? (type : Expr) : MetaM (Option Expr) := attempt do
  let .forallE _ dom _ _ := type.consumeMData | return none
  unless ← constructorless dom do return none
  let goal ← mkFreshExprSyntheticOpaqueMVar type
  let (x, rest) ← goal.mvarId!.intro1P
  unless (← rest.cases x).isEmpty do return none
  let proof ← instantiateMVars goal
  if ← checked type proof then return some proof
  return none

private def noWitness? (p : Expr) : MetaM (Option Expr) := attempt do
  unless p.isAppOfArity ``Exists 2 do return none
  unless ← constructorless p.appFn!.appArg! do return none
  let goal ← mkFreshExprSyntheticOpaqueMVar (mkNot p)
  let (ex, rest) ← goal.mvarId!.intro1P
  let branches ← rest.cases ex
  unless branches.size == 1 do return none
  let some branch := branches[0]? | return none
  let some (Expr.fvar x) := branch.fields[0]? | return none
  unless (← branch.mvarId.cases x).isEmpty do return none
  let proof ← instantiateMVars goal
  if ← checked (mkNot p) proof then return some proof
  return none

/-- Universally quantified instances are arguments of the proposition.
    Constant relations need not coincide with any global instance. -/
private def instances (ty : Expr) : MetaM (Array Expr) := do
  let mut result := (← instance? ty).toArray
  if ty.isAppOfArity ``LE 1 then
    for truth in [``False, ``True] do
      let f := mkLambda `x .default ty.appArg! (mkLambda `y .default ty.appArg! (mkConst truth))
      let rel := mkApp2 (mkConst ``LE.mk ty.getAppFn.constLevels!) ty.appArg! f
      if ← checked ty rel then result := result.push rel
  if ty.isAppOfArity ``DecidableLE 2 then
    let d := ty.appFn!.appArg!
    let witnesses := #[mkApp2 (mkConst ``Decidable.isTrue) (mkConst ``True) (mkConst ``True.intro),
      mkApp2 (mkConst ``Decidable.isFalse) (mkConst ``False)
        (mkLambda `h .default (mkConst ``False) (mkBVar 0))]
    for witness in witnesses do
      let dec := mkLambda `x .default d (mkLambda `y .default d witness)
      if ← checked ty dec then result := result.push dec
  return result

/-- Consecutive arguments of a monotone map need not have consecutive
    images. A strict gap supplies a constructive refutation of membership. -/
private theorem missedValue (f : Nat → Nat) (k y : Nat)
    (mono : ∀ a b, a ≤ b → f a ≤ f b) (lo : f k < y) (hi : y < f (k+1)) :
    ¬ ∃ x, f x = y := by
  rintro ⟨x, rfl⟩
  cases Nat.lt_or_ge x (k+1) with
  | inl h => exact Nat.not_lt_of_ge (mono x k (Nat.le_of_lt_succ h)) lo
  | inr h => exact Nat.not_lt_of_ge (mono (k+1) x h) hi

/-- Synthesize monotonicity for sums and products of nonnegative terms. -/
private def monotone? (t a le : Expr) (fuel : Nat) : MetaM (Option Expr) := do
  let fuel+1 := fuel | return none
  if t == a then return some le
  unless t.containsFVar a.fvarId! do return some (mkApp (mkConst ``Nat.le_refl) t)
  let t := t.consumeMData.headBeta
  let n := t.getAppFn.constName?.getD .anonymous
  if [``Nat.mul, ``HMul.hMul, ``Nat.add, ``HAdd.hAdd].contains n && t.getAppNumArgs >= 2 then
    let some l ← monotone? t.appFn!.appArg! a le fuel | return none
    let some r ← monotone? t.appArg! a le fuel | return none
    let rule := if n == ``Nat.mul || n == ``HMul.hMul then ``Nat.mul_le_mul else ``Nat.add_le_add
    return some (← mkAppM rule #[l,r])
  let some expanded ← unfoldDefinition? t | return none
  monotone? expanded a le fuel

private def outsideImage? (p : Expr) (ns : Array Nat) : MetaM (Option Expr) := attempt do
  unless p.isAppOfArity ``Exists 2 && p.appFn!.appArg!.isConstOf ``Nat do return none
  let pred := p.appArg!
  withLocalDeclD `a (mkConst ``Nat) fun a => do
    let some (_, lhs, y) := (mkApp pred a).headBeta.eq? | return none
    if y.hasFVar then return none
    let f ← mkLambdaFVars #[a] lhs
    let some mono ← withLocalDeclD `b (mkConst ``Nat) (fun b => do
      withLocalDeclD `le (mkApp2 (mkConst ``Nat.le) a b) fun le => do
        let some proof ← monotone? lhs a le 8 | return none
        return some (← mkLambdaFVars #[a,b,le] proof)) | return none
    for v in ns do
      let k := mkNatLit v
      let some lo ← decide? (← mkAppM ``LT.lt #[mkApp f k,y]) | continue
      let some hi ← decide? (← mkAppM ``LT.lt #[y,mkApp f (mkNatLit (v+1))]) | continue
      let proof := mkApp6 (mkConst ``missedValue) f k y mono lo hi
      if ← checked (mkNot p) proof then return some proof
    return none

private structure Trial where
  args : Array Expr := #[]
  values : Array (Name × Expr) := #[]

private def refute? (type : Expr) (ns : Array Nat) (steps : Nat) (trial : Trial)
    (budget work : IO.Ref Nat) : MetaM (Option (Trial × Expr)) := do
  let steps+1 := steps | return none
  let remaining ← budget.get
  if remaining == 0 then return none
  budget.set (remaining - 1)
  let type := (← zetaReduce type).consumeMData
  if let .forallE name dom body bi := type then
    let prop ← isProp dom
    let choices ← if prop then do
          if let some pr ← emptyProof? dom then pure #[pr]
          else pure (← closedProof? dom).toArray
        else if bi.isInstImplicit then instances dom
        else candidates work dom ns 4
    for x in choices do
      let values := if prop then trial.values else trial.values.push (name,x)
      if let some result ← refute? (body.instantiate1 x) ns steps ⟨trial.args.push x,values⟩ budget work then
        return some result
    return none
  if type.isAppOfArity ``And 2 then
    for (proj, conjunct) in [(``And.left, type.appFn!.appArg!), (``And.right, type.appArg!)] do
      -- Expose quantified definitions, keeping the head of decidable
      -- relations intact for type class synthesis.
      let q ← if conjunct.getAppFn.isConst then do
          let t := (← unfoldDefinition? conjunct).getD conjunct
          pure (if t.isForall || t.isAppOf ``And || t.isAppOf ``Exists then t else conjunct)
        else pure conjunct
      if let some (sub, impossible) ← refute? q ns steps {} budget work then
        let neg ← withLocalDeclD `both type fun h => do
          let inst := mkAppN (← mkAppM proj #[h]) sub.args
          mkLambdaFVars #[h] (mkApp impossible inst)
        return some ({trial with values := trial.values ++ sub.values}, neg)
    return none
  if let some neg ← outsideImage? type ns then return some (trial, neg)
  let some neg ← closedProof? (mkNot type) | return none
  return some (trial, neg)

private def counterexample? (p : Expr) : MetaM (Option Evidence) := do
  let some (trial, neg) ← refute? p (bounds p) 10 {} (← IO.mkRef 128) (← IO.mkRef 512) | return none
  let proof ← withLocalDeclD `claim p fun h => mkLambdaFVars #[h] (mkApp neg (mkAppN h trial.args))
  if ← checked (mkNot p) proof then return some ⟨proof, false, trial.values⟩
  return none

private def existsProof? (p : Expr) : MetaM (Option Evidence) := do
  unless p.isAppOfArity ``Exists 2 do return none
  let ty := p.appFn!.appArg!
  if ty.isConstOf ``Nat || ty.isConstOf ``Int || ty.isForall || ty.isSort then return none
  let predicate := p.appArg!
  for v in ← candidates (← IO.mkRef 384) ty (bounds p) 3 do
    let cond := (mkApp predicate v).headBeta
    if let some hp ← closedProof? cond then
      let proof := mkApp4 (mkConst ``Exists.intro p.getAppFn.constLevels!) ty predicate v hp
      if ← checked p proof then return some ⟨proof, true, #[(`witness,v)]⟩
  return none

private def quotient? (p : Expr) : MetaM (Option Evidence) := do
  if (p.find? (fun e => e.isConstOf ``HDiv.hDiv || e.isConstOf ``Nat.div)).isNone then return none
  forallTelescope p fun vars body => do
    let some (_, lhs, rhs) := body.eq? | return none
    let isDiv (t : Expr) := t.isAppOf ``HDiv.hDiv || t.isAppOf ``Nat.div
    for t in [lhs,rhs] do
      if !isDiv t || t.getAppNumArgs < 2 then continue
      let left := t.appFn!.appArg!
      if !isDiv left || left.getAppNumArgs < 2 then continue
      let args := #[left.appFn!.appArg!, left.appArg!, t.appArg!]
      let h := mkAppN (mkConst ``Nat.div_div_eq_div_mul) args
      if let .ok _ := Kernel.check (← getEnv) (← getLCtx) h then
        let pr ← if t == lhs then pure h else mkEqSymm h
        let proof ← mkLambdaFVars vars pr
        if ← checked p proof then return some ⟨proof,true,#[]⟩
    return none

/-- A universally quantified hypothesis over functions may be vacuous
    in the SMT abstraction. E.g. an arrow sort need not contain the
    constant-zero function, while a Lean function space always does. -/
def functionPremise (p : Expr) : Bool := Id.run do
  let mut t := p
  while t.isForall do
    let mut a := t.bindingDomain!.consumeMData
    while a.isForall do
      if a.bindingDomain!.isForall || a.bindingDomain!.isSort then return true
      a := a.bindingBody!.consumeMData
    t := t.bindingBody!.consumeMData
  return false

private def expose (p : Expr) : MetaM Expr := do
  let p := p.consumeMData
  if p.getAppFn.isConst && !p.isAppOf ``Exists && !p.isAppOf ``Not then
    return ((← unfoldDefinition? p).getD p).consumeMData
  return p

def hasAbstractPremise (p : Expr) : MetaM Bool := do
  return functionPremise (← expose p)

/-- An abstract sort's SMT membership predicate cannot decide whether the
    corresponding type has elements in Lean. Include nested logical expressions
    and follow proposition definitions and type aliases, even under negation.
    Inspecting constants avoids opening binders or evaluating recursive terms. -/
def opaqueDomain? (p : Expr) : MetaM (Option Name) := do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut pending := p.getUsedConstants
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some info := env.find? name | continue
    let .sort level := info.type.getForallBody.consumeMData | continue
    match info with
    | .axiomInfo _ | .opaqueInfo _ =>
      unless level.isZero do return some name
    | .defnInfo d =>
      pending := pending ++ d.value.getUsedConstants
    | _ => pure ()
  return none

private def usesPlaceholder (n : Name) : MetaM Bool := do
  return (← collectAxioms n).any fun ax => ax == ``sorryAx || ax.toString.endsWith ".blasterProven"

/-- A real, previously proved theorem and a checked refutation of its
    statement imply False in the current environment. Placeholder proofs
    used for test statements must never produce this diagnostic. -/
def conflictsWithTheorem (e : Expr) (ev : Evidence) : MetaM Bool := do
  if ev.positive || !e.isConst then return false
  let some (.thmInfo info) := (← getEnv).find? e.constName! | return false
  if ← usesPlaceholder info.name then return false
  let proof := mkConst info.name (info.levelParams.map Level.param)
  checked (mkConst ``False) (mkApp ev.proof proof)

private def relevant (p : Expr) : MetaM Bool := do
  let mut t := p
  while t.isForall do
    let d := t.bindingDomain!.consumeMData
    if d.isForall || d.isSort then return true
    if let .const n _ := d.getAppFn then
      if let some (.inductInfo i) := (← getEnv).find? n then
        if n != ``Nat && (i.isRec || i.ctors.length == 1) then return true
    t := t.bindingBody!.consumeMData
  if t.isAppOf ``And then return true
  if t.isAppOf ``Exists then return true
  for n in p.getUsedConstants.take 48 do
    if ← isRecursiveDefinition n then return true
  return false

private def discharge? (p : Expr) : MetaM (Option Evidence) := do
  if let some pr ← emptyProof? p then return some ⟨pr,true,#[]⟩
  if let some pr ← noWitness? p then return some ⟨pr,false,#[]⟩
  if let some ev ← quotient? p then return some ev
  if p.isAppOf ``Exists then return ← existsProof? p
  if p.isAppOf ``And then return ← counterexample? p
  if !p.isForall then return none
  if functionPremise p then
    let .forallE n dom body bi := p | return none
    if dom.isForall && (← isProp dom) then
      if let some noHyp ← counterexample? dom then
        let proof ← withLocalDecl n bi dom fun h => do
          let absurd := mkApp noHyp.proof h
          mkLambdaFVars #[h] (mkApp2 (mkConst ``False.elim [.zero]) (body.instantiate1 h) absurd)
        if ← checked p proof then return some ⟨proof,true,noHyp.values⟩
  if ← relevant p then
    return ← counterexample? p
  return none

def checkSource (p : Expr) : MetaM (Option Evidence) := do
  if p.hasMVar || p.hasLooseBVars || p.hasSorry then return none
  let start ← IO.getNumHeartbeats
  -- Preserve any tighter caller limit. The regular Blaster driver itself
  -- uses unlimited heartbeats, so cap speculative search separately.
  let cap := 25000000
  let ctx ← readThe Core.Context
  let limit := if ctx.maxHeartbeats == 0 then cap else
    min cap (ctx.maxHeartbeats - (start - ctx.initHeartbeats))
  if limit == 0 then return none
  withTheReader Core.Context (fun c => {c with initHeartbeats := start, maxHeartbeats := limit}) <| attempt do
    let some ev ← discharge? (← expose p) | return none
    for n in ev.proof.getUsedConstants do
      if ← usesPlaceholder n then return none
    if ← checked (if ev.positive then p else mkNot p) ev.proof then return some ev
    return none

end Blaster.Source
