module
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Algebra.Order.Star.Basic
public import MMP.Attr
public import MMP.Analysis.Convex.RationalCone.DualCone

/-!
# The saturation of a submonoid of a lattice

For an additive submonoid `S` of a commutative additive monoid `M` (in toric geometry, a lattice
`M`), the *saturation* of `S` is `sat(S) = {m ∈ M : k • m ∈ S for some integer k ≥ 1}`, an
additive submonoid of `M` containing `S`: `0 = 1 • 0` and each `s = 1 • s` with `s ∈ S` lie in
`sat(S)`, and if `k • a ∈ S` and `l • b ∈ S` then `(l * k) • (a + b) = l • (k • a) + k • (l • b)`
lies in `S`.

For dual lattices `M` and `N` with real vector spaces `M_ℝ = ℝ ⊗ M` and `N_ℝ = ℝ ⊗ N`, let
`σ_S ⊆ N_ℝ` be the dual cone of the image of `S` under `m ↦ 1 ⊗ₜ m` in `M_ℝ`. When `S` is finitely
generated and generates `M` as a group, `sat(S)` equals the monoid `σ_S^∨ ∩ M` of lattice points
of the dual cone of `σ_S`; this identification is not formalized here.

## Main definitions

* `AddSubmonoid.nsmulSaturation S`: the saturation `sat(S)` of an additive submonoid `S`.

## Implementation notes

The condition "for some integer `k ≥ 1`" is written `∃ k : ℕ, k ≠ 0 ∧ k • m ∈ S`, matching the
source. Mathlib's `AddSubmonoid.saturation`, the closure under
`x + y ∈ s → x ∈ s` used for localization, is a different notion.

The cone `σ_S` has no separate definition: for a pairing `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ`, `σ_S` is
`dualConeBaseChange ℝ p (TensorProduct.mk ℤ ℝ M 1 '' S)`.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §1.3
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §2.1
-/

@[expose] public section

namespace MMP

namespace AddSubmonoid

/-- The saturation `sat(S) = {m ∈ M : k • m ∈ S for some k ≥ 1}` of an additive submonoid `S` of
a commutative additive monoid `M`, as an additive submonoid of `M`. -/
@[mmp "def_tsr_saturation"]
public def nsmulSaturation {M : Type*} [AddCommMonoid M] (S : _root_.AddSubmonoid M) :
    _root_.AddSubmonoid M where
  carrier := {m | ∃ k : ℕ, k ≠ 0 ∧ k • m ∈ S}
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  add_mem' := by
    rintro a b ⟨k, hk, ha⟩ ⟨l, hl, hb⟩
    refine ⟨l * k, mul_ne_zero hl hk, ?_⟩
    rw [smul_add, mul_nsmul', mul_comm, mul_nsmul']
    exact S.add_mem (S.nsmul_mem ha l) (S.nsmul_mem hb k)

/-- An element `m` lies in the saturation of `S` if and only if `k • m ∈ S` for some `k ≠ 0`. -/
@[simp]
theorem mem_nsmulSaturation_iff {M : Type*} [AddCommMonoid M] {S : _root_.AddSubmonoid M}
    {m : M} : m ∈ nsmulSaturation S ↔ ∃ k : ℕ, k ≠ 0 ∧ k • m ∈ S :=
  Iff.rfl

/-- An additive submonoid is contained in its saturation. -/
theorem le_nsmulSaturation {M : Type*} [AddCommMonoid M] (S : _root_.AddSubmonoid M) :
    S ≤ nsmulSaturation S :=
  fun _ hs => ⟨1, one_ne_zero, by simpa using hs⟩

end AddSubmonoid

end MMP

end
