module
public import Mathlib
public import MMP.Attr
public import MMP.RingTheory.MonoidAlgebra.MonomialValuation

/-!
# The monomial valuation of a monomial

Let `N` be a lattice with dual lattice `M` and let `u ∈ N`. The monomial valuation `v_u` on the
field of rational functions `ℂ(M)` takes the value `⟨m, u⟩` on every monomial `c χ^m` with
`c ∈ ℂ^×` and `m ∈ M`: such a monomial is its own lowest-order term.

## Main results

* `monomialValuation_single`: for a pairing `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ`, a point `u : N`, a
  non-zero-divisor `c` of `R` and `m : M`, the monomial valuation of the image of `c χ^m` in a
  fraction field `K` of `R[M]` is `p m u`.

## Implementation notes

The monomial `c χ^m` is `AddMonoidAlgebra.single m c`, viewed in `K` through `algebraMap`. The
coefficient ring is any nontrivial commutative ring `R` and `c` any non-zero-divisor of `R`; for
`R = ℂ` this is the condition `c ∈ ℂ^×`. No condition on `M` is needed: if `φ = f / g` then
`f = c χ^m g`, whose support is `m + supp g`, so `v_u(f) = ⟨m, u⟩ + v_u(g)` with `v_u(g)` finite.
Nontriviality of `R` is necessary, since in the zero ring `0` is a non-zero-divisor and every
element of `K` has value `⊤`.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §4.1
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §3.3
-/

@[expose] public section

namespace MMP

open AddMonoidAlgebra in
private lemma infDegree_single_mul_aux {R M : Type*} [CommRing R] [AddCommGroup M] {T : Type*}
    [LinearOrder T] [OrderTop T] [AddCommMonoid T] [AddLeftMono T] [AddRightMono T]
    (D : AddHom M T) {c : R} (hc : c ∈ nonZeroDivisors R) (hc0 : c ≠ 0) (m : M) (g : R[M])
    (hg : g ≠ 0) :
    (single m c * g).infDegree D = D m + g.infDegree D := by
  apply le_antisymm
  · obtain ⟨a, ha, h2⟩ := Finset.exists_mem_eq_inf g.coeff.support (by
      rw [Finsupp.support_nonempty_iff]; simpa using hg) D
    have : m + a ∈ (single m c * g).coeff.support := by
      rw [Finsupp.mem_support_iff, coeff_single_mul_add]
      intro h
      exact (Finsupp.mem_support_iff.mp ha) ((mem_nonZeroDivisors_iff.mp hc).1 _ h)
    calc (single m c * g).infDegree D ≤ D (m + a) := Finset.inf_le this
      _ = D m + g.infDegree D := by
        rw [AddHom.map_add]; congr 1; exact h2.symm
  · have := le_infDegree_mul D (single m c) g
    have h1 : (single m c).infDegree D = D m := by
      simp [infDegree, coeff_single, hc0]
    rwa [h1] at this

/-- The monomial valuation `v_u` takes the value `⟨m, u⟩` on a monomial `c χ^m` with `c` a
non-zero-divisor. -/
@[mmp "lem_tsr_monomial_valuation_monomial"]
public theorem monomialValuation_single (R : Type*) [CommRing R] [Nontrivial R] {M N : Type*}
    [AddCommGroup M] [AddCommGroup N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (u : N) {K : Type*} [CommRing K]
    [Algebra (AddMonoidAlgebra R M) K] [IsFractionRing (AddMonoidAlgebra R M) K] {c : R}
    (hc : c ∈ nonZeroDivisors R) (m : M) :
    monomialValuation R p u (algebraMap (AddMonoidAlgebra R M) K (AddMonoidAlgebra.single m c)) =
      ((p m u : ℤ) : WithTop ℤ) := by
  classical
  let D : AddHom M (WithTop ℤ) :=
    ⟨fun m => ((p m u : ℤ) : WithTop ℤ), fun a b => by simp⟩
  have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
  have hspec := IsLocalization.sec_spec (nonZeroDivisors (AddMonoidAlgebra R M))
    (algebraMap (AddMonoidAlgebra R M) K (AddMonoidAlgebra.single m c))
  set s := IsLocalization.sec (nonZeroDivisors (AddMonoidAlgebra R M))
    (algebraMap (AddMonoidAlgebra R M) K (AddMonoidAlgebra.single m c)) with hs
  have hf : s.1 = AddMonoidAlgebra.single m c * (s.2 : AddMonoidAlgebra R M) := by
    apply IsFractionRing.injective (AddMonoidAlgebra R M) K
    rw [map_mul, ← hspec]
  have hg : (s.2 : AddMonoidAlgebra R M) ≠ 0 := nonZeroDivisors.coe_ne_zero s.2
  have key := infDegree_single_mul_aux D hc hc0 m _ hg
  have hfin : (s.2 : AddMonoidAlgebra R M).infDegree D ≠ ⊤ := by
    obtain ⟨a, ha, h2⟩ := Finset.exists_mem_eq_inf (s.2 : AddMonoidAlgebra R M).coeff.support (by
      rw [Finsupp.support_nonempty_iff]; simpa using hg) D
    have : (s.2 : AddMonoidAlgebra R M).infDegree D = D a := h2
    rw [this]
    exact WithTop.coe_ne_top
  unfold monomialValuation
  rw [← hs, hf]
  show (AddMonoidAlgebra.single m c * (s.2 : AddMonoidAlgebra R M)).infDegree D -
    (s.2 : AddMonoidAlgebra R M).infDegree D = D m
  rw [key]
  generalize (s.2 : AddMonoidAlgebra R M).infDegree D = t at hfin
  induction t using WithTop.recTopCoe with
  | top => exact absurd rfl hfin
  | coe t =>
    show ((p m u : ℤ) : WithTop ℤ) + (t : WithTop ℤ) - (t : WithTop ℤ) = _
    simp
    rfl

end MMP

end
