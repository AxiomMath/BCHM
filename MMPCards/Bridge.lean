module

public meta import Lean

public meta section

/-!
`card_exact e` closes the
current goal with `e` after reverting the goal's local context, so `e` is checked
against the fully quantified statement.
-/

open Lean Elab Tactic Meta in
elab "card_exact " e:term : tactic => do
  let g ← getMainGoal
  let lctx := (← g.getDecl).lctx
  let fvars := lctx.foldl (init := #[]) fun acc d =>
    if d.isImplementationDetail then acc else acc.push d.fvarId
  let (_, g') ← g.revert fvars (preserveOrder := true) (clearAuxDeclsInsteadOfRevert := true)
  g'.withContext do
    let tgt ← g'.getType
    let v ← Term.withSynthesize <| elabTermEnsuringType e tgt
    let v ← instantiateMVars v
    if v.hasExprMVar then throwError "card_exact: unassigned metavariables remain"
    g'.assign v
  replaceMainGoal []

end
