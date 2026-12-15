module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.Defs

/-!
# The perturbations of a plt datum are ample

Let `D : NonvanishingPltDatum sX n K S B A₀` be a plt datum for `(X, S, B, A₀)`, with divisor
`D.H` and constant `D.α`. For an `ℝ`-divisor `B'` supported on the components of `B` and `t > 0`
with `‖B' - B‖ < D.α * t`, the `ℝ`-divisor `B' - B + t • D.H` is ample: it is
`t • (D.H + t⁻¹ • (B' - B))`, and `D.H + t⁻¹ • (B' - B)` is ample by
`NonvanishingPltDatum.isRelativelyAmple_H_add`.

## Main results

* `NonvanishingPltDatum.isRelativelyAmple_sub_add_smul`: `B' - B + t • D.H` is ample.

## Implementation notes

[BCHM] states this only for `t ≤ 1`; that bound is not needed and is not assumed.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

private theorem isRelativelyAmple_smul_aux {X Y : Scheme.{u}} [IsLocallyNoetherian Y]
    [IsNormal Y] [CompactSpace Y] {f : Y ⟶ X} {A : RDivisor Y}
    (hA : IsRelativelyAmple f A) {c : ℝ} (hc : 0 < c) : IsRelativelyAmple f (c • A) := by
  obtain ⟨m, r, L, hm, hr, hL, rfl⟩ := hA
  exact ⟨m, fun j => c * r j, L, hm, fun j => mul_pos hc (hr j), hL, by
    rw [Finset.smul_sum]; simp [smul_smul]⟩

private theorem supNorm_smul_aux {X : Scheme.{u}} (c : ℝ) (hc : 0 < c) (v : RDivisor X) :
    DivisorWithCoeffs.supNorm (c • v) = c * DivisorWithCoeffs.supNorm v := by
  unfold DivisorWithCoeffs.supNorm
  have hs : (c • v).support = v.support := Finsupp.support_smul_eq hc.ne'
  rw [hs]
  have : ∀ P, ‖(c • v).coeff P‖₊ = c.toNNReal * ‖v.coeff P‖₊ := by
    intro P
    apply NNReal.eq
    simp [DivisorWithCoeffs.coeff, abs_of_pos hc, Real.coe_toNNReal _ hc.le]
  simp only [this]
  rw [← NNReal.mul_finset_sup]
  simp [Real.coe_toNNReal _ hc.le]

/-- For a plt datum of `(X, S, B, A₀)`, `B'` supported on `Supp B` and `t > 0` with
`‖B' - B‖ < α t`, the `ℝ`-divisor `B' - B + t H` is ample. -/
@[mmp "lem_bnv_plt_family_ample"]
public theorem NonvanishingPltDatum.isRelativelyAmple_sub_add_smul {k : Type u} [Field k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsSmoothVariety k sX] [IsLocallyNoetherian X]
    [CompactSpace X] [IsNormal X] {n : ℕ} {K : Divisor X} {S : Mori.PrimeDivisor X}
    {B : RDivisor X} {A₀ : QDivisor X} (D : NonvanishingPltDatum sX n K S B A₀)
    {B' : RDivisor X} {t : ℝ} (hB' : B'.support ⊆ B.support) (ht : 0 < t)
    (hB'B : DivisorWithCoeffs.supNorm (B' - B) < D.α * t) :
    IsRelativelyAmple sX (B' - B + t • D.H.toRDivisor) := by
  classical
  have hv : (t⁻¹ • (B' - B)).support ⊆ B.support := by
    rw [Finsupp.support_smul_eq (inv_pos.2 ht).ne']
    intro P hP
    have := Finsupp.support_sub hP
    rcases Finset.mem_union.1 this with h | h
    · exact hB' h
    · exact h
  have hn : DivisorWithCoeffs.supNorm (t⁻¹ • (B' - B)) < D.α := by
    rw [supNorm_smul_aux _ (inv_pos.2 ht)]
    rw [inv_mul_lt_iff₀ ht]
    rw [mul_comm]; exact hB'B
  have h := isRelativelyAmple_smul_aux (D.isRelativelyAmple_H_add _ hv hn) ht
  have e : B' - B + t • D.H.toRDivisor = t • (D.H.toRDivisor + t⁻¹ • (B' - B)) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]; abel
  rw [e]; exact h

end MMP.BCHM

end
