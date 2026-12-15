module

public import Mathlib
public import MMP.Attr

/-!
The order of vanishing along a facet, used to show that facets of a toric monoid have corank one
(`MMP/AlgebraicGeometry/Toric/FacetCorankOne.lean`).
-/

@[expose] public section

namespace MMP.FacetCorankOne

universe u

open AlgebraicGeometry TopologicalSpace




lemma of'_add_aux {k : Type u} [Field k] {Q : Type u} [AddCommMonoid Q] (p q : Q) :
    AddMonoidAlgebra.of' k Q (p + q) = AddMonoidAlgebra.of' k Q p * AddMonoidAlgebra.of' k Q q := by
  simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single]

lemma of'_zero_aux {k : Type u} [Field k] {Q : Type u} [AddCommMonoid Q] :
    AddMonoidAlgebra.of' k Q (0 : Q) = 1 := by
  simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.one_def]

lemma of'_ne_zero_aux {k : Type u} [Field k] {Q : Type u} [AddCommMonoid Q] (q : Q) :
    AddMonoidAlgebra.of' k Q q ≠ 0 := by
  rw [AddMonoidAlgebra.of'_apply]
  exact AddMonoidAlgebra.single_ne_zero.2 one_ne_zero



/-- The order of vanishing of the monomial `χ^q` at the prime `P`. -/
noncomputable abbrev ordAt (k : Type u) [Field k] (Q : Type u) [AddCommMonoid Q]
    (P : Ideal (AddMonoidAlgebra k Q)) [P.IsPrime] (q : Q) : ℕ∞ :=
  Ring.ord (Localization.AtPrime P)
    (algebraMap (AddMonoidAlgebra k Q) (Localization.AtPrime P) (AddMonoidAlgebra.of' k Q q))





end MMP.FacetCorankOne
