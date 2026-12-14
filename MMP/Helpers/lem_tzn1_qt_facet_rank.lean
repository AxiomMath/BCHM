module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_qt_facet_rank`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_facet_rank` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_facet_rank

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





end Helpers_lem_tzn1_qt_facet_rank
