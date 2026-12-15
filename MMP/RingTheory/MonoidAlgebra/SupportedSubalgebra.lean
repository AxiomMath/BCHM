module
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Order.CompletePartialOrder
public import MMP.Attr
public import MMP.LinearAlgebra.LatticePairing

/-!
# Semigroup subalgebras of monoid algebras

For a commutative semiring `R` and an additive monoid `M`, the monoid algebra `R[M]` is the free
`R`-module with basis `χ^m`, `m ∈ M`, and multiplication `χ^m χ^{m'} = χ^{m + m'}`, `χ^0 = 1`. The
support of `f = ∑ c_m χ^m` is `{m | c_m ≠ 0}`. For an additive submonoid `S` of `M`, the span
`R[S] = ⨁_{m ∈ S} R χ^m` of the `χ^m` with `m ∈ S` is a subalgebra of `R[M]`, the semigroup algebra
of `S` over `R`.

## Main definitions

* `supportedSubalgebra R S`: for an additive submonoid `S` of an additive monoid `M`, the
  subalgebra `R[S]` of `R[M]` of elements supported in `S`.

## Implementation notes

The monoid algebra `R[M]` is Mathlib's `AddMonoidAlgebra R M`, and `χ^m` is
`AddMonoidAlgebra.of' R M m = AddMonoidAlgebra.single m 1`; the identity `χ^m χ^{m'} = χ^{m + m'}`
is `AddMonoidAlgebra.single_mul_single`, the coefficient of `χ^m` in `f` is `f.coeff m`, and the
support of `f` is `f.coeff.support`. The underlying submodule of `R[S]` is
`AddMonoidAlgebra.supported R R S`; membership is `mem_supportedSubalgebra_iff`.

## References

* D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*, Graduate Studies in Mathematics 124,
  American Mathematical Society, 2011, §1.1
-/

@[expose] public section

namespace MMP

variable {M : Type*} [AddMonoid M]

/-- For an additive submonoid `S` of `M`, the subalgebra `R[S] = ⨁_{m ∈ S} R χ^m` of the monoid
algebra `R[M]`, consisting of the elements whose support lies in `S`. -/
@[mmp "def_tsr_monoid_algebra"]
public noncomputable abbrev supportedSubalgebra (R : Type*) [CommSemiring R] (S : AddSubmonoid M) :
    Subalgebra R (AddMonoidAlgebra R M) :=
  (AddMonoidAlgebra.supported R R (S : Set M)).toSubalgebra
    (by
      classical
      rw [AddMonoidAlgebra.mem_supported]
      refine (Finset.coe_subset.2 AddMonoidAlgebra.support_coeff_one_subset).trans ?_
      simp)
    (fun x y hx hy => by
      classical
      rw [AddMonoidAlgebra.mem_supported] at hx hy ⊢
      refine (Finset.coe_subset.2 (AddMonoidAlgebra.support_coeff_mul_subset x y)).trans ?_
      intro _ hz
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 hz
      exact S.add_mem (hx ha) (hy hb))

/-- An element of `R[M]` lies in `R[S]` iff its support is contained in `S`. -/
@[simp]
public theorem mem_supportedSubalgebra_iff {R : Type*} [CommSemiring R] {S : AddSubmonoid M}
    {f : AddMonoidAlgebra R M} :
    f ∈ supportedSubalgebra R S ↔ (f.coeff.support : Set M) ⊆ S := by
  classical
  exact AddMonoidAlgebra.mem_supported

end MMP

end
