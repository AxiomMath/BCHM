module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalenceOver
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RealOver
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.KltOpen
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleMemberAvoiding
public import MMP.AlgebraicGeometry.Positivity.Big.AmplePlusEffectiveBigOver
public import MMP.AlgebraicGeometry.Positivity.Big.BigAmplePlusEffective

/-!
# A big adjoint divisor gives a big klt boundary

Let `π : X ⟶ U` be a morphism of complex varieties and `(X, Δ)` a Kawamata log terminal pair with
`K_X + Δ` big over `U`. There exist `ε > 0` and an effective `ℝ`-Cartier divisor `B` with
`K_X + Δ ∼_{ℝ,U} B` such that `(X, Δ + ε B)` is klt and the boundary `Δ + ε B` is big over `U`.

To construct `B`, write `K_X + Δ ∼_{ℝ,U} A + B₀` with `A` a `π`-ample `ℚ`-divisor and `B₀ ≥ 0`,
choose an effective member `C_A` of `|A/U|_ℝ` and put `B = C_A + B₀`. The divisor `B` is
`ℝ`-Cartier since `K_X + Δ` is `ℝ`-Cartier, the pair `(X, Δ + ε B)` is klt for small `ε > 0`, and
`Δ + ε B ∼_{ℝ,U} ε A + (Δ + ε B₀)` is ample plus effective, hence big over `U`.

## Main results

* `Flips.IsKawamataLogTerminal.exists_isKawamataLogTerminal_add_smul_isBigOver`: if `(X, Δ)` is klt
  and `K_X + Δ` is big over `U`, then some effective `ℝ`-Cartier `B ∼_{ℝ,U} K_X + Δ` and `ε > 0`
  make `(X, Δ + ε B)` klt with `Δ + ε B` big over `U`.

## Implementation notes

The varieties are over `ℂ`, in `Scheme.{0}`. The base `U` is a quasi-projective variety, and
normality of `X` is part of `Flips.IsKawamataLogTerminal`; neither `X` nor `U` is required to be
projective. The projectivity of `π` is part of `Mori.RDivisor.IsBigOver`. The klt conditions for
`(X, Δ)` and for `(X, Δ + ε B)` both use one canonical divisor `K` of dimension `n`. A klt pair is
in particular a log pair, so no `BCHM.IsLogPair` hypothesis is imposed.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], proof of Theorem 1.2
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

section Helpers

variable {X U : Scheme.{0}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

/-- `ℝ`-linear equivalence over `U` is transitive. -/
private theorem rLinearlyEquivalentOver_trans' {π : X ⟶ U} {D D' D'' : RDivisor X}
    (h : RDivisor.RLinearlyEquivalentOver π D D') (h' : RDivisor.RLinearlyEquivalentOver π D' D'') :
    RDivisor.RLinearlyEquivalentOver π D D'' := by
  obtain ⟨k, l, r, φ, s, L, hL, e⟩ := h
  obtain ⟨k', l', r', φ', s', L', hL', e'⟩ := h'
  refine ⟨k + k', l + l', Fin.append r r', Fin.append φ φ', Fin.append s s', Fin.append L L',
    fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL j
    · simpa using hL' j
  · have : D - D'' = (D - D') + (D' - D'') := by abel
    rw [this, e, e']
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    abel

/-- `ℝ`-linear equivalence over `U` is symmetric. -/
private theorem rLinearlyEquivalentOver_symm' {π : X ⟶ U} {D D' : RDivisor X}
    (h : RDivisor.RLinearlyEquivalentOver π D D') : RDivisor.RLinearlyEquivalentOver π D' D := by
  obtain ⟨k, l, r, φ, s, L, hL, e⟩ := h
  refine ⟨k, l, -r, φ, -s, L, hL, ?_⟩
  rw [← neg_sub, e]
  simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
  abel

/-- Adding the same divisor to both sides preserves `ℝ`-linear equivalence. -/
private theorem rLinearlyEquivalentOver_add_right' {π : X ⟶ U} {D D' : RDivisor X}
    (h : RDivisor.RLinearlyEquivalentOver π D D') (E : RDivisor X) :
    RDivisor.RLinearlyEquivalentOver π (D + E) (D' + E) := by
  obtain ⟨k, l, r, φ, s, L, hL, e⟩ := h
  exact ⟨k, l, r, φ, s, L, hL, by rw [add_sub_add_right_eq_sub]; exact e⟩

/-- `ℝ`-linear equivalence over `U` is stable under scalar multiplication. -/
private theorem rLinearlyEquivalentOver_smul' {π : X ⟶ U} {D D' : RDivisor X}
    (h : RDivisor.RLinearlyEquivalentOver π D D') (t : ℝ) :
    RDivisor.RLinearlyEquivalentOver π (t • D) (t • D') := by
  obtain ⟨k, l, r, φ, s, L, hL, e⟩ := h
  refine ⟨k, l, t • r, φ, t • s, L, hL, ?_⟩
  rw [← smul_sub, e]
  simp [Finset.smul_sum, smul_smul, smul_add]

/-- A divisor `ℝ`-linearly equivalent to an `ℝ`-Cartier divisor is `ℝ`-Cartier. -/
private theorem isCartierCombination_of_rLinearlyEquivalentOver {π : X ⟶ U} {D D' : RDivisor X}
    (h : RDivisor.RLinearlyEquivalentOver π D D') (hD' : IsCartierCombination D') :
    IsCartierCombination D := by
  obtain ⟨m, r, L', hL', rfl⟩ := hD'
  obtain ⟨k, l, r₂, φ, s, L, hL, e⟩ := h
  refine ⟨m + (k + l), Fin.append r (Fin.append r₂ s),
    Fin.append L' (Fin.append (fun i => principalDivisor (φ i)) L), fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL' j
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simpa using Divisor.isCartier_principalDivisor (φ j)
      · simpa using (hL j).1
  · rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    have := eq_add_of_sub_eq e
    rw [this]
    simp only [toRDivisor_eq_mapCoeffs]
    abel

/-- A positive multiple of a relatively ample `ℝ`-divisor is relatively ample. -/
private theorem isRelativelyAmple_smul' {f : X ⟶ U} {A : RDivisor X}
    (hA : IsRelativelyAmple f A) {t : ℝ} (ht : 0 < t) : IsRelativelyAmple f (t • A) := by
  obtain ⟨m, r, L, hm, hr, hL, rfl⟩ := hA
  refine ⟨m, t • r, L, hm, fun j => mul_pos ht (hr j), hL, ?_⟩
  simp [Finset.smul_sum, smul_smul]

end Helpers

/-- **A big adjoint divisor gives a big klt boundary.** Let `π : X ⟶ U` be a morphism over `ℂ`
to a quasi-projective complex variety `U`, and let `(X, Δ)` be a klt pair, computed with a
canonical divisor `K` of dimension `n`, such that `K_X + Δ` is big over `U`. Then there are `ε > 0`
and an effective `ℝ`-Cartier divisor `B` with `K_X + Δ ∼_{ℝ,U} B` such that `(X, Δ + ε B)` is klt
and `Δ + ε B` is big over `U`. -/
@[mmp "lem_bmn_big_adjoint_boundary"]
public theorem IsKawamataLogTerminal.exists_isKawamataLogTerminal_add_smul_isBigOver
    {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] (hU : Mori.IsQuasiProjectiveVariety ℂ sU) {π : X ⟶ U}
    (hπ : π ≫ sU = sX) {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
    (hklt : IsKawamataLogTerminal sX n K Δ) (hbig : (Divisor.toRDivisor K + Δ).IsBigOver π) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ B : RDivisor X, 0 ≤ B ∧ IsCartierCombination B ∧
      (Divisor.toRDivisor K + Δ).RLinearlyEquivalentOver π B ∧
      IsKawamataLogTerminal sX n K (Δ + ε • B) ∧ (Δ + ε • B).IsBigOver π := by
  classical
  obtain ⟨hlv, hK, hcart, -⟩ := id hklt
  have hX : IsNormalVariety ℂ sX := hlv.isNormalVariety
  have hXv : AlgebraicGeometry.IsVariety ℂ sX := hX.1
  have hUv : AlgebraicGeometry.IsVariety ℂ sU := ((isQuasiProjectiveVariety_iff ℂ sU).1 hU).1
  haveI : IsDominant π := hbig.2.1
  obtain ⟨A, -, hAamp, B₀, hB₀, hlin⟩ :=
    RDivisor.IsBigOver.exists_isRelativelyAmple_add_nonneg hXv hU hπ hbig
  obtain ⟨C, hC, -⟩ := IsRelativelyAmple.exists_mem_realLinearSystemOver_forall_not_subset_supp
    (ι := Empty) hX hU hπ hAamp (fun e => e.elim) (fun e => e.elim)
  obtain ⟨hC0, hCA⟩ := hC
  have hB0 : 0 ≤ C + B₀ := add_nonneg hC0 hB₀
  have hrle : RDivisor.RLinearlyEquivalentOver π (Divisor.toRDivisor K + Δ) (C + B₀) :=
    rLinearlyEquivalentOver_trans' hlin
      (rLinearlyEquivalentOver_symm' (rLinearlyEquivalentOver_add_right' hCA B₀))
  have hBc : IsCartierCombination (C + B₀) :=
    isCartierCombination_of_rLinearlyEquivalentOver (rLinearlyEquivalentOver_symm' hrle) hcart
  obtain ⟨t₀, ht₀, hkltt⟩ :=
    IsKawamataLogTerminal.exists_pos_forall_isKawamataLogTerminal_add_smul hklt
      (DivisorWithCoeffs.isEffective_iff_nonneg.2 hB0) hBc
  refine ⟨t₀, ht₀, C + B₀, hB0, hBc, hrle, hkltt t₀ ⟨ht₀.le, le_rfl⟩, ?_⟩
  have hΔ0 : 0 ≤ Δ := fun P => (hlv.2 P).1
  have hamp : IsRelativelyAmple π (t₀ • QDivisor.toRDivisor A) :=
    isRelativelyAmple_smul' hAamp ht₀
  have hnn : 0 ≤ Δ + t₀ • B₀ := add_nonneg hΔ0 (smul_nonneg ht₀.le hB₀)
  have hlin2 : RDivisor.RLinearlyEquivalentOver π (Δ + t₀ • (C + B₀))
      (t₀ • QDivisor.toRDivisor A + (Δ + t₀ • B₀)) := by
    have h1 := rLinearlyEquivalentOver_add_right' (rLinearlyEquivalentOver_smul' hCA t₀)
      (Δ + t₀ • B₀)
    have e : Δ + t₀ • (C + B₀) = t₀ • C + (Δ + t₀ • B₀) := by module
    rw [e]
    exact h1
  exact RDivisor.isBigOver_of_rLinearlyEquivalentOver_add hUv π hbig.1 hamp hnn hlin2

end MMP.Flips
