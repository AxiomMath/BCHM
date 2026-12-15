module

public import Mathlib
public import MMP.Attr

/-!
Lemmas on monomials and the order valuation of a monoid algebra, used to show that a facet
coordinate has valuation zero along the other facets (`FacetCoordinateValuation.lean`).
-/

@[expose] public section

namespace MMP.FacetCoordinateValuation

universe u

open AlgebraicGeometry TopologicalSpace




lemma of'_add_fv {k : Type u} [Field k] {Q : Type u} [AddCommMonoid Q] (p q : Q) :
    AddMonoidAlgebra.of' k Q (p + q) = AddMonoidAlgebra.of' k Q p * AddMonoidAlgebra.of' k Q q := by
  simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single]

lemma of'_ne_zero_fv {k : Type u} [Field k] {Q : Type u} [AddCommMonoid Q] (q : Q) :
    AddMonoidAlgebra.of' k Q q ≠ 0 := by
  rw [AddMonoidAlgebra.of'_apply]
  exact AddMonoidAlgebra.single_ne_zero.2 one_ne_zero

/-- The order of vanishing of the monomial `χ^q` at the prime `I`. -/
noncomputable abbrev ordM (k : Type u) [Field k] (Q : Type u) [AddCommMonoid Q]
    (I : Ideal (AddMonoidAlgebra k Q)) [I.IsPrime] (q : Q) : ℕ∞ :=
  Ring.ord (Localization.AtPrime I)
    (algebraMap (AddMonoidAlgebra k Q) (Localization.AtPrime I) (AddMonoidAlgebra.of' k Q q))






end MMP.FacetCoordinateValuation
