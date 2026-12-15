module

public import Mathlib
public import MMP.Attr

/-!
The order of vanishing of a monomial at a prime, used for the valuations of the free coordinates of
the localized model (`CoordinateValuations.lean`).
-/

@[expose] public section

namespace MMP.TorifiedCoordinateValuations

universe u v

open AlgebraicGeometry TopologicalSpace




lemma of'_add_cv {k : Type u} [Field k] {Q : Type u} [AddCommMonoid Q] (p q : Q) :
    AddMonoidAlgebra.of' k Q (p + q) = AddMonoidAlgebra.of' k Q p * AddMonoidAlgebra.of' k Q q := by
  simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single]

lemma of'_ne_zero_cv {k : Type u} [Field k] {Q : Type u} [AddCommMonoid Q] (q : Q) :
    AddMonoidAlgebra.of' k Q q ≠ 0 := by
  rw [AddMonoidAlgebra.of'_apply]
  exact AddMonoidAlgebra.single_ne_zero.2 one_ne_zero

/-- The order of vanishing of the monomial `χ^q` at the prime `I`. -/
noncomputable abbrev ordMcv (k : Type u) [Field k] (Q : Type u) [AddCommMonoid Q]
    (I : Ideal (AddMonoidAlgebra k Q)) [I.IsPrime] (q : Q) : ℕ∞ :=
  Ring.ord (Localization.AtPrime I)
    (algebraMap (AddMonoidAlgebra k Q) (Localization.AtPrime I) (AddMonoidAlgebra.of' k Q q))






local notation "𝔬" => Algebra.GrothendieckAddGroup.of

end MMP.TorifiedCoordinateValuations
