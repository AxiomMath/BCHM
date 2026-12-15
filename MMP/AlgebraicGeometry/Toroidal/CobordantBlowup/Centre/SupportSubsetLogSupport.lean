module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.AdmissibleCentre
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.Defs
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Support
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealDerivation
public import MMP.AlgebraicGeometry.Toroidal.LogOrder.RelativeLogOrderUpperSemicontinuous

/-!
# Centres of admissible blow-ups lie in the support

Let `(W, D_W, f)` be a log smooth `B`-scheme over a field of characteristic zero
(`IsLogSmoothOver`), `(ℐ, a)` a marked ideal on `W` (`MarkedIdeal`) and `J = K^{1/d}` a centre
on `W` (`IsToroidalCentre`) which is `a`-admissible for `ℐ`, i.e. `ℐ ⊆ J_a` (`IsAdmissibleFor`).
Then the centre lies in the support of the marked ideal: `V(K) ⊆ supp(ℐ, a)`
(`MarkedIdeal.logSupport`).

Indeed, logarithmic derivatives of order `≤ a - 1` send `J_a` into `J_1`, every section of `J_1`
vanishes on `V(K)`, and `supp(ℐ, a)` is the zero locus of `𝒟^{(≤ a-1)}_{W/B}(ℐ)`.

## Main results

* `IsToroidalCentre.support_subset_logSupport`: if `ℐ ⊆ J_a(K, d)`, then `V(K) ⊆ supp(ℐ, a)`.

## Implementation notes

* Lemma 3(1) of [ATW] assumes `a ≥ 1`. For `a = 0` the support is all of `W`, so the inclusion
  holds trivially and that hypothesis is not needed.
* `V(K)` is `AlgebraicGeometry.Scheme.IdealSheafData.support`, a closed subset of `W`, viewed as a
  set.

## References

* [ATW] D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal
  orbifolds*, arXiv:1709.03185, Lemma 3(1)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

private theorem centreInSupport_logDerivativeIdeal_mono {W B : Scheme.{u}} (f : W ⟶ B)
    (DW : W.IdealSheafData) (a : ℕ) {I I' : W.IdealSheafData} (h : I ≤ I') :
    logDerivativeIdeal f DW a I ≤ logDerivativeIdeal f DW a I' := by
  unfold logDerivativeIdeal
  refine sInf_le_sInf fun J hJ W₀ l hl hδ V g hg => hJ W₀ l hl hδ V g ?_
  exact (Scheme.IdealSheafData.le_def.1 (Scheme.IdealSheafData.comap_mono W₀.ι h) V) hg

private lemma centreInSupport_weightedSectionIdeal_one_le_radical {X : Scheme.{u}}
    (L : X.IdealSheafData) {d : ℕ} (hd : 0 < d) : weightedSectionIdeal L d 1 ≤ L.radical := by
  unfold weightedSectionIdeal
  intro U
  refine (Scheme.IdealSheafData.ideal_ofIdeals_le _ U).trans ?_
  rw [Ideal.span_le]
  rintro g ⟨p, hp, hev, hco⟩
  show g ∈ (L.ideal U).radical
  simp only [Int.toNat_one, pow_one, Scheme.IdealSheafData.ideal_pow] at hco
  have hmem : (g ^ d) ^ p.natDegree ∈ L.ideal U := by
    have h2 := hev
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ] at h2
    have hl : p.coeff p.natDegree = 1 := hp
    rw [hl, one_mul] at h2
    have : (g ^ d) ^ p.natDegree = -∑ i ∈ Finset.range p.natDegree, p.coeff i * (g ^ d) ^ i := by
      rw [eq_neg_iff_add_eq_zero, add_comm]; exact h2
    rw [this]
    refine (Ideal.neg_mem_iff _).2 (Ideal.sum_mem _ fun i hi => ?_)
    refine Ideal.mul_mem_right _ _ ?_
    have hi' := Finset.mem_range.1 hi
    exact Ideal.pow_le_self (by omega) (hco i)
  exact ⟨d * p.natDegree, by rw [pow_mul]; exact hmem⟩

/-- **Centres of admissible blow-ups lie in the support.** Let `(K, d)` be a centre on a log
smooth `B`-scheme `(W, D_W, f)` over a field of characteristic zero, and `(ℐ, a)` a marked ideal
with `ℐ ⊆ J_a(K, d)`. Then `V(K) ⊆ supp(ℐ, a)`. -/
@[mmp "lem_tzn1_mk_center_in_support"]
public theorem IsToroidalCentre.support_subset_logSupport {k : Type u} [Field k] [CharZero k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW) {K : W.IdealSheafData} {d : ℕ}
    (hK : IsToroidalCentre sB DB f DW K d) {a : MarkedIdeal W}
    (ha : IsAdmissibleFor K d a.I a.m) :
    (K.support : Set W) ⊆ a.logSupport f DW := by
  intro w hw
  by_cases h0 : a.m = 0
  · show ((a.m : ℕ) : ℕ∞) ≤ logOrder f DW a.I w
    rw [h0]; exact zero_le
  have hm : 1 ≤ a.m := Nat.one_le_iff_ne_zero.2 h0
  have hle : logDerivativeIdeal f DW (a.m - 1) a.I ≤ K.radical := by
    calc logDerivativeIdeal f DW (a.m - 1) a.I
        ≤ logDerivativeIdeal f DW (a.m - 1) (weightedSectionIdeal K d a.m) :=
          centreInSupport_logDerivativeIdeal_mono f DW _ ha
      _ ≤ weightedSectionIdeal K d ((a.m : ℤ) - ((a.m - 1 : ℕ) : ℤ)) :=
          hK.logDerivativeIdeal_weightedSectionIdeal_le hW (a.m - 1) a.m
      _ = weightedSectionIdeal K d 1 := by
          congr 1; push_cast [Nat.cast_sub hm]; ring
      _ ≤ K.radical :=
          centreInSupport_weightedSectionIdeal_one_le_radical K hK.pos
  have hw' : w ∈ (K.radical.support : Set W) := by
    rw [Scheme.IdealSheafData.support_radical]; exact hw
  have hw'' := Scheme.IdealSheafData.support_antitone hle hw'
  have : w ∈ {w : W | ((a.m : ℕ) : ℕ∞) ≤ logOrder f DW a.I w} := by
    rw [setOf_le_logOrder_eq_support f DW a.I hm]; exact hw''
  exact this

end MMP

end
