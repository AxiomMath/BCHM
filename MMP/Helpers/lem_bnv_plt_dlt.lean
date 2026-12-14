module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform

/-!
Helpers of card `lem_bnv_plt_dlt`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bnv_plt_dlt` is a card.
-/

@[expose] public section

namespace Helpers_lem_bnv_plt_dlt

universe u

open CategoryTheory AlgebraicGeometry
open MMP.Mori MMP.Flips
variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- A morphism to `Spec k` locally of finite type is locally of finite presentation. -/
theorem locallyOfFinitePresentation_of_spec {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] : LocallyOfFinitePresentation f :=
  (LocallyOfFinitePresentation.iff_locallyOfFiniteType (f := f)).mpr inferInstance

/-- If the range of an open immersion `j` lies in the smooth locus of `g`, then `j ≫ g` is
smooth. -/
theorem isSmoothScheme_comp_of_range_subset {X Y Z : Scheme.{u}} (j : X ⟶ Y)
    [IsOpenImmersion j] (g : Y ⟶ Z) [LocallyOfFinitePresentation g]
    (hj : Set.range j ⊆ (g.smoothLocus : Set Y)) : IsSmoothScheme (j ≫ g) := by
  rw [IsSmoothScheme, smoothLocus_eq_smoothLocus,
    ← Scheme.Hom.preimage_smoothLocus_eq, eq_top_iff]
  intro x _
  exact hj ⟨x, rfl⟩




end Helpers_lem_bnv_plt_dlt
