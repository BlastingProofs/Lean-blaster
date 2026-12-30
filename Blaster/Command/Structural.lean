import Lean

open Lean Meta Elab Tactic
namespace Blaster.Structural

/-- Identify applications on a constructor and the still symbolic
    discriminants in the surrounding expression. Do not split off the
    fields of the constructor already exposed by Lean's induction tactic. -/
private structure Plan where
  equations : Array Name := #[]
  variables : Array FVarId := #[]
  remaining : Nat := 512

private def collect (env : Environment) (e : Expr) (fuel : Nat)
    (plan : Plan) : Plan := Id.run do
  let fuel + 1 := fuel | return plan
  if plan.remaining == 0 then return plan
  let plan := {plan with remaining := plan.remaining - 1}
  if e.isFVar then
    if plan.variables.contains e.fvarId! then return plan
    return { plan with variables := plan.variables.push e.fvarId! }
  if let .mdata _ b := e then return collect env b fuel plan
  if let .forallE _ d b _ := e then return collect env b fuel (collect env d fuel plan)
  unless e.isApp do return plan
  let args := e.getAppArgs
  let mut result := plan
  if let some name := e.getAppFn.constName? then
    if env.isConstructor name then return plan
    if let some (.defnInfo _) := env.find? name then
      if !env.isProjectionFn name && !plan.equations.contains name && args.any (fun arg =>
          arg.getAppFn.constName?.any env.isConstructor) then
        result := {result with equations := result.equations.push name}
  for arg in args do
    if result.remaining == 0 then break
    result := collect env arg fuel result
  return result

private def splitOn (g : MVarId) (vars : Array FVarId) : MetaM (Array MVarId) := do
  let some major := vars[0]? | return #[g]
  let mut result := #[]
  for branch in ← g.cases major do
    if let some id := vars[1]? then
      if let some next := (branch.subst.get id).fvarId? then
        for sub in ← branch.mvarId.cases next do
          result := result.push sub.mvarId
        continue
    result := result.push branch.mvarId
  return result

/-- Prove a constructor case before erasing type information into SMT.
    A failed attempt leaves the original goal and local context intact. -/
def proveCase (goal : MVarId) : TacticM Bool := do
  let tag ← goal.getTag
  if tag.isAnonymous then return false
  let env ← getEnv
  let target ← instantiateMVars (← goal.getType)
  if target.hasExprMVar then return false
  -- Only consider a constructor case, not an arbitrary tagged goal.
  let matchingCtor := target.find? fun e =>
    match e, tag with
    | .const (.str pre last) _, .str _ label =>
      last == label && env.isConstructor (.str pre last)
    | _, _ => false
  if matchingCtor.isNone then return false
  let plan := collect env target 16 {}
  if plan.remaining == 0 || plan.equations.isEmpty || plan.equations.size > 6 then return false
  -- Limit branching to at most four subgoals.
  let mut vars := #[]
  for x in plan.variables do
    let some n := (← x.getType).getAppFn.constName? | continue
    let some (.inductInfo info) := env.find? n | continue
    if info.ctors.length == 2 && info.numIndices == 0 then vars := vars.push x
  if vars.isEmpty || vars.size > 2 then return false
  let backup ← saveState
  try
    withoutRecover <| focus do
      let lemmas := plan.equations.map mkIdent
      let tac ← `(tactic| (simp_all (config := { maxSteps := 4096 }) [$[$lemmas:ident],*] <;>
                             intro h <;> split <;> first | rfl | solve_by_elim (maxDepth := 3) only [*]))
      let subgoals ← splitOn goal vars
      for g in subgoals do
        setGoals [g]
        evalTactic tac
        unless (← getUnsolvedGoals).isEmpty do throwError "open constructor case"
      let proof ← instantiateMVars (mkMVar goal)
      if proof.hasExprMVar || proof.hasSorry then throwError "incomplete constructor proof"
      check proof
    return true
  catch ex =>
    backup.restore (restoreInfo := true)
    if ex.isInterrupt then throw ex
    return false

end Blaster.Structural
