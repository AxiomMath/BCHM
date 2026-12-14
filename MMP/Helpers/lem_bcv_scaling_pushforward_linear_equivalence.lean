module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.Birational.Transform
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.MMP.Fourfold.GoodModelFixedParts

/-!
Helpers of card `lem_bcv_scaling_pushforward_linear_equivalence`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bcv_scaling_pushforward_linear_equivalence` is a card.
-/

@[expose] public section

namespace Helpers_lem_bcv_scaling_pushforward_linear_equivalence

universe u

open CategoryTheory AlgebraicGeometry
open MMP.Mori MMP.Flips





/-- A scheme with a separated structure morphism to `Spec k` is separated. -/
theorem scheme_isSeparated_aux {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} (_ : IsSeparated sX) : X.IsSeparated :=
  ⟨by rw [← Limits.terminal.comp_from sX]; infer_instance⟩


end Helpers_lem_bcv_scaling_pushforward_linear_equivalence
