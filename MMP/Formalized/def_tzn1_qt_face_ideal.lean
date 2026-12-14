module
public import MMP.Formalized.def_tzn1_qt_face_of_point

/-!
# The ideal of the face of a point of an affine toric variety

Let `Q` be a toric monoid, `𝔸_Q = Spec k[Q]` its affine toric variety and `a ∈ 𝔸_Q` a closed
point with face `F_a = {q ∈ Q | χ^q(a) ≠ 0}` (`faceOfPoint`). The ideal `I_{F_a} ⊆ k[Q]` is the
`k`-span of the monomials `χ^q` with `q ∈ Q ∖ F_a`. It is an ideal of `k[Q]`: if
`χ^q(a) = 0` then `χ^{p + q}(a) = χ^p(a) χ^q(a) = 0`, so `Q ∖ F_a` is stable under adding
elements of `Q`, and multiplying a monomial `χ^q`, `q ∉ F_a`, by `χ^p` gives `χ^{p+q}`,
again with `p + q ∉ F_a`.

## Main definitions

* `faceIdeal k Q x`: for a point `x` of `Spec k[Q]`, the ideal of `k[Q]` whose underlying
  `k`-module is the `k`-span of the monomials `χ^q` with `q ∉ faceOfPoint k Q x`.

## Implementation notes

* The monomial `χ^q` is `AddMonoidAlgebra.of' k Q q`.
* [ATW_relative] works over `ℂ` with `Q` toric and `a` closed. The definition is made for every
  commutative ring `k`, every commutative monoid `Q` and every point `x` of `Spec k[Q]`; closed
  points are those with `x.asIdeal` maximal.
* The underlying set is literally the `k`-span of the monomials, so the ideal structure is
  proved rather than generated.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW_relative]
-/

open AlgebraicGeometry

@[expose] public section

namespace MMP

/-- The ideal `I_{F_x} ⊆ k[Q]` of the face `F_x` of a point `x` of `Spec k[Q]`: the `k`-span of
the monomials `χ^q` with `q ∉ F_x`, i.e. with `χ^q` vanishing at `x`. -/
@[mmp "def_tzn1_qt_face_ideal"]
public noncomputable def faceIdeal (k : Type*) [CommRing k] (Q : Type*) [AddCommMonoid Q]
    (x : Spec (.of (AddMonoidAlgebra k Q))) : Ideal (AddMonoidAlgebra k Q) where
  __ := Submodule.span k (AddMonoidAlgebra.of' k Q '' (faceOfPoint k Q x : Set Q)ᶜ)
  smul_mem' c y hy := by
    change c * y ∈ Submodule.span k _
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨q, hq, rfl⟩ := hy
      have hq' : AddMonoidAlgebra.of' k Q q ∈ x.asIdeal := not_not.mp hq
      induction c using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add f g hf hg => rw [add_mul]; exact add_mem hf hg
      | single p a =>
        have h : AddMonoidAlgebra.single p a * AddMonoidAlgebra.of' k Q q =
            a • AddMonoidAlgebra.of' k Q (p + q) := by
          simp [AddMonoidAlgebra.of', AddMonoidAlgebra.single_mul_single]
        rw [h]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨p + q, ?_, rfl⟩)
        intro hpq
        apply hpq
        have : AddMonoidAlgebra.of' k Q (p + q) =
            AddMonoidAlgebra.of' k Q p * AddMonoidAlgebra.of' k Q q := by
          simp [AddMonoidAlgebra.of', AddMonoidAlgebra.single_mul_single]
        rw [this]
        exact x.asIdeal.mul_mem_left _ hq'
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | smul a y _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h

end MMP

end
