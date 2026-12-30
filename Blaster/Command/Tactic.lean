import Lean
import Blaster.Command.Syntax
import Blaster.Command.Structural
import Blaster.Smt.Translate
import Blaster.Optimize
import Blaster.Logging.Basic

open Lean Elab Tactic Meta
open Blaster.Optimize Blaster.Smt Blaster.Options Blaster.Syntax

namespace Blaster.Tactic

/--
`blaster` optimizes goals and discharges remaining obligations with an SMT solver.

Options:
  - `timeout`: query timeout in seconds (default: 24, zero disables the limit)
  - `verbose:` activating debug info (default: 0)
  - `only-smt-lib`: only translating unsolved goals to smt-lib without invoking the backend solver (default: 0)
  - `only-optimize`: only perform optimization on lean specification and do not translate to smt-lib (default: 0)
  - `dump-smt-lib`: display the smt lib query to stdout (default: 0)
  - `gen-cex`: generate counterexample for falsified theorems (default: 1)
  - `unfold-depth`: specifying the number of unfolding to be performed on recursive functions (default: 100)
  - `random-seed`: accepted for compatibility and ignored
  - `solve-result`: specify the expected result from the blaster tactic, i.e.,
                    0 for 'Valid', 1 for 'Falsified' and 2 for 'Undetermined'. (default: 0)
Example: `blaster (timeout: 10) (verbose: 1)`
-/
syntax (name := blasterTactic) "blaster" (solveOption)* : tactic


/-- Custom sorry for Blaster to differentiate
    between SMT-verified goals and regular `sorry`.-/
private axiom blasterProven : ∀ {α : Sort u}, α

private def blasterAdmit (mvarId : MVarId) : MetaM Unit :=
  mvarId.withContext do
    mvarId.checkNotAssigned `blasterAdmit
    let mvarType ← mvarId.getType >>= instantiateMVars
    let u ← getLevel mvarType
    mvarId.assign (mkApp (mkConst ``blasterProven [u]) mvarType)

@[tactic blasterTactic]
def blasterTacticImp : Tactic := fun stx =>
  withMainContext $ do
   let started ← IO.monoNanosNow
   let moduleName ← getMainModule
   let sOpts ← parseValidationOptions moduleName stx "tactic" started
   timeValidation moduleName sOpts started do
     -- Keep the local induction hypotheses and constructor information
     -- while they can still produce a checked proof in Lean.
     if let .ExpectedValid := sOpts.solveResult then
       if !sOpts.onlySmtLib && !sOpts.dumpSmtLib && !sOpts.onlyOptimize then
         let caseStart ← IO.monoNanosNow
         let proved ← Blaster.Structural.proveCase (← getMainGoal)
         recordValidation moduleName sOpts "case_attempt" (if proved then "checked" else "open")
           (← validationMilliseconds caseStart)
         if proved then
           recordValidation moduleName sOpts "kernel_case" "proved"
           recordValidation moduleName sOpts "tactic_result" "valid"
           return
     let goal ← revertHypotheses (← getMainGoal)
     let env := {(default : TranslateEnv) with optEnv.options.solverOptions := sOpts}
     let ((result, optExpr, proof?), _) ←
       withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 0 }) $ do
         IO.setNumHeartbeats 0
         Translate.withEvidence (← goal.getType) (logUndetermined := false) |>.run env
     let outcome := match result with
       | .Valid => "valid"
       | .Falsified _ => "falsified"
       | .Undetermined => "undetermined"
     recordValidation moduleName sOpts "tactic_result" outcome
     match result with
     | .Valid =>
        if let some proof := proof? then
          goal.assign proof
          return
        blasterAdmit goal
        if (← getOptions).getBool `warn.sorry true then
          logWarningAt stx "declaration uses 'blasterProven' (SMT-verified, no proof term)" -- TODO: replace with proof reconstruction

     | .Falsified _ => throwTacticEx `blaster goal "Goal was falsified (see counterexample above)"
     | .Undetermined =>
          -- Replace the goal with the optimized expression
          let newGoal ← goal.replaceTargetDefEq optExpr
          replaceMainGoal [newGoal]

  where

    @[always_inline, inline]
    revertHypotheses (goal : MVarId) : TacticM MVarId :=
      goal.withContext $ do
        -- Get all hypotheses from the local context
        let lctx ← getLCtx
        let mut hyps := #[]
        for decl in lctx do
          if decl.isImplementationDetail then continue
          if ← isProp decl.type then
            hyps := hyps.push decl.fvarId
        -- revert hyp from context
        hyps.foldrM
          (fun h g => do
             let (_, g) ← g.revert #[h]
             return g) goal

end Blaster.Tactic
