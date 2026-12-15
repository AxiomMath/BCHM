module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.Birational.Transform
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.MMP.Fourfold.GoodModelFixedParts

/-!
Separatedness of schemes over a field, used to show that push-forward preserves relative
`ℝ`-linear equivalence (`Birational/PushforwardRelativeLinearEquivalence.lean`).
-/

@[expose] public section

namespace MMP.PushforwardRelativeLinearEquivalence

universe u

open CategoryTheory AlgebraicGeometry
open MMP.Mori MMP.Flips





/-- A scheme with a separated structure morphism to `Spec k` is separated. -/
theorem scheme_isSeparated_aux {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} (_ : IsSeparated sX) : X.IsSeparated :=
  ⟨by rw [← Limits.terminal.comp_from sX]; infer_instance⟩


end MMP.PushforwardRelativeLinearEquivalence
