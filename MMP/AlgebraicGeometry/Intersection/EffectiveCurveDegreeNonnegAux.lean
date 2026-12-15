module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Intersection.OneCycles
public import MMP.AlgebraicGeometry.Intersection.CartierRestriction
public import MMP.AlgebraicGeometry.Cohomology.ProperCoherentSections
public import MMP.AlgebraicGeometry.Divisor.CartierMovingLemma
public import MMP.AlgebraicGeometry.Divisor.DivisorialSheafIso

/-!
Helpers of card `lem_nud_curve_degree_effective`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_nud_curve_degree_effective` is a card.
-/

@[expose] public section

namespace Helpers_lem_nud_curve_degree_effective

universe u

open CategoryTheory AlgebraicGeometry




section Helpers

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]





end Helpers

/-- The Euler characteristic of a coherent module on a proper scheme of dimension at most `0`
over a field is non-negative: it is `h⁰`, the higher cohomology vanishing. -/
theorem eulerCharacteristic_nonneg_of_dim_le_zero {k : Type u} [Field k] {D : Scheme.{u}}
    (g : D ⟶ Spec (.of k)) [IsProper g] (hD : topologicalKrullDim D ≤ ((0 : ℕ) : WithBot ℕ∞))
    (F : D.Modules) (hF : F.IsCoherent) : 0 ≤ @eulerCharacteristic k _ D g _ F hF := by
  haveI := hF
  rw [eulerCharacteristic_eq_finsum]
  have hsupp : topologicalKrullDim (SheafOfModules.supp F) ≤ ((0 : ℕ) : WithBot ℕ∞) :=
    (topologicalKrullDim_subspace_le D _).trans hD
  have hz : ∀ n : ℕ, n ≠ 0 → Module.finrank k (cohomologyOverField k g F n) = 0 := by
    intro n hn
    obtain ⟨-, hv⟩ := MMP.finiteDimensional_and_isZero_cohomologyOverField_of_isProper k g F
    have h := hv n (lt_of_le_of_lt hsupp (by exact_mod_cast Nat.pos_of_ne_zero hn))
    haveI := ModuleCat.isZero_iff_subsingleton.mp h
    exact Module.finrank_zero_of_subsingleton
  rw [finsum_eq_single _ 0 (fun n hn => by simp [hz n hn])]
  simp

end Helpers_lem_nud_curve_degree_effective
