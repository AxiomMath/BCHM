module
public import MMP.AlgebraicGeometry.Singularities.KltSmallerBoundary
public import MMP.AlgebraicGeometry.Singularities.LcKltInterpolation
public import MMP.AlgebraicGeometry.Singularities.RationalKltPerturbationAmple

/-!
# Absorbing an ample part into a rational klt boundary

Let `π : X ⟶ U` be a proper morphism of normal complex varieties, `K` a canonical divisor of `X`,
`(X, A + B)` a log canonical pair with `A ≥ 0` a `π`-ample `ℝ`-Cartier divisor and `B ≥ 0`, and
`(X, Δ₀)` a Kawamata log terminal (klt) pair. Then there is an effective `ℚ`-divisor `B'`,
supported on the support of `B + Δ₀`, such that `K + B'` is `ℚ`-Cartier, `(X, B')` is klt and
`A + B - B'` is `π`-ample.

## Main results

* `IsLogCanonical.exists_isKawamataLogTerminal_isRelativelyAmple_sub`: for `(X, A + B)` log
  canonical with `A ≥ 0` `π`-ample, `B ≥ 0` and `(X, Δ₀)` klt, there is an effective klt
  `ℚ`-divisor `B'` supported on the support of `B + Δ₀` with `A + B - B'` `π`-ample.

## Implementation notes

In `IsLogCanonical.exists_isKawamataLogTerminal_isRelativelyAmple_sub`, `X` and `U` are schemes
over `ℂ` in universe `0`, normality of `X` is part of the log canonical hypothesis on
`(X, A + B)`, and the pairs `(X, A + B)`, `(X, Δ₀)` and `(X, B')` have a common dimension `n` and
a common canonical divisor `K` with integer coefficients.

Effectivity of `A` is necessary: for a non-effective ample `A`, there need be no klt `ℚ`-divisor
`B'` supported on the support of `B + Δ₀` with `A + B - B'` `π`-ample. On a Hirzebruch surface
`𝔽ₘ` (`m ≥ 1`) with fibre `F`, negative section `σ₀` and a section `σ∞ ~ σ₀ + m F` disjoint from
`σ₀`, take `Δ₀ = 0`, `B = (3/2) σ₀` and ample `A = σ∞ - (1/2) σ₀`. Then
`(𝔽ₘ, A + B) = (𝔽ₘ, σ₀ + σ∞)` is log canonical, every klt `B'` supported on `σ₀` is `c σ₀` with
`c < 1`, and `A + B - B' ≡ (2 - c) σ₀ + m F` is ample only for `c > 1`.
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-- Let `π : X ⟶ U` be a proper morphism of normal complex varieties, `K` a canonical divisor of
`X`, and `(X, A + B)` a log canonical pair with `A ≥ 0` `π`-ample and `B ≥ 0`. If `(X, Δ₀)` is
Kawamata log terminal, there is an effective `ℚ`-divisor `B'` whose support is contained in that of
`B + Δ₀`, such that `K + B'` is `ℚ`-Cartier, `(X, B')` is Kawamata log terminal and `A + B - B'` is
`π`-ample. -/
@[mmp "lem_bfd_ample_absorption"]
public theorem IsLogCanonical.exists_isKawamataLogTerminal_isRelativelyAmple_sub
    {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] (hU : IsNormalVariety ℂ sU)
    (π : X ⟶ U) [IsProper π] (hπ : π ≫ sU = sX) {n : ℕ} {K : Divisor X}
    {A B Δ₀ : RDivisor X} (hΔ : IsLogCanonical sX n K (A + B))
    (hA : IsRelativelyAmple π A) (hA₀ : 0 ≤ A) (hB : 0 ≤ B)
    (hΔ₀ : IsKawamataLogTerminal sX n K Δ₀) :
    ∃ B' : QDivisor X, B'.IsEffective ∧ B'.supp ≤ (B + Δ₀).supp ∧
      (Divisor.toQDivisor K + B').IsQCartier ∧
      IsKawamataLogTerminal sX n K (QDivisor.toRDivisor B') ∧
      IsRelativelyAmple π (A + B - QDivisor.toRDivisor B') := by
  classical
  obtain ⟨hlv, hK, hC, -⟩ := id hΔ
  obtain ⟨hlv₀, -, hC₀, -⟩ := id hΔ₀
  have hX : IsNormalVariety ℂ sX := hlv.isNormalVariety
  have cc : ∀ {D₁ D₂ : RDivisor X}, IsCartierCombination D₁ → IsCartierCombination D₂ →
      ∀ a b : ℝ, IsCartierCombination (a • D₁ + b • D₂) := by
    intro D₁ D₂ h₁ h₂ a b
    obtain ⟨m, r, L, hL, rfl⟩ := h₁
    obtain ⟨m', r', L', hL', rfl⟩ := h₂
    refine ⟨m + m', Fin.append (fun j => a * r j) (fun j => b * r' j), Fin.append L L',
      Fin.addCases (fun j => by simpa using hL j) (fun j => by simpa using hL' j), ?_⟩
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Finset.smul_sum, smul_smul]
  have hAc : IsCartierCombination A := by
    obtain ⟨m, r, L, hm, hr, hL, hAeq⟩ := hA
    exact ⟨m, r, L, fun j => (hL j).1, hAeq⟩
  have ample_smul : ∀ {D : RDivisor X} {a : ℝ}, IsRelativelyAmple π D → 0 < a →
      IsRelativelyAmple π (a • D) := by
    intro D a hD ha
    obtain ⟨m, r, L, hm, hr, hL, rfl⟩ := hD
    refine ⟨m, fun j => a * r j, L, hm, fun j => mul_pos ha (hr j), hL, ?_⟩
    rw [Finset.smul_sum]
    simp only [smul_smul]
  have hM : IsCartierCombination (A + B - Δ₀) := by
    have := cc hC hC₀ 1 (-1)
    convert this using 1
    module
  obtain ⟨δ, hδ, hpert⟩ := exists_pos_isRelativelyAmple_add_sum_smul ℂ sX sU hX hU π hπ hA
    (ι := Unit) (fun _ => A + B - Δ₀) (fun _ => hM)
  set t : ℝ := min (1 / 2) (δ / 4)
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t ≤ 1 / 2 := min_le_left _ _
  have ht2 : t ≤ δ / 4 := min_le_right _ _
  have h1t : 0 < 1 - t := by linarith
  set s : ℝ := t / (1 - t) with hs
  have hs0 : 0 < s := div_pos ht0 h1t
  have hsδ : s < δ := by
    rw [hs, div_lt_iff₀ h1t]
    nlinarith
  have hH0 : IsRelativelyAmple π (A + s • (A + B - Δ₀)) := by
    have := hpert (fun _ => s) (fun _ => by rw [abs_of_pos hs0]; exact hsδ)
    simpa using this
  have hH : IsRelativelyAmple π ((1 - t) • (A + s • (A + B - Δ₀))) :=
    ample_smul hH0 h1t
  have hΔ₀nn : 0 ≤ Δ₀ := fun E => (hlv₀.isBoundary E).1
  have hBt0 : 0 ≤ (1 - t) • B + t • Δ₀ :=
    add_nonneg (smul_nonneg h1t.le hB) (smul_nonneg ht0.le hΔ₀nn)
  have hΔt := IsLogCanonical.isKawamataLogTerminal_one_sub_smul_add_smul hΔ hΔ₀ ht0
    (by linarith : t ≤ 1)
  have hKt : Divisor.toRDivisor K + ((1 - t) • B + t • Δ₀) =
      (Divisor.toRDivisor K + ((1 - t) • (A + B) + t • Δ₀)) + (-(1 - t)) • A := by
    module
  have hBtle : (1 - t) • B + t • Δ₀ ≤ (1 - t) • (A + B) + t • Δ₀ := by
    have : (1 - t) • (A + B) + t • Δ₀ - ((1 - t) • B + t • Δ₀) = (1 - t) • A := by module
    have h2 : 0 ≤ (1 - t) • (A + B) + t • Δ₀ - ((1 - t) • B + t • Δ₀) := by
      rw [this]; exact smul_nonneg h1t.le hA₀
    exact sub_nonneg.1 h2
  have hBtc : IsCartierCombination (Divisor.toRDivisor K + ((1 - t) • B + t • Δ₀)) := by
    rw [hKt]
    have := cc hΔt.2.2.1 hAc 1 (-(1 - t))
    simpa using this
  have hBt : IsKawamataLogTerminal sX n K ((1 - t) • B + t • Δ₀) :=
    hΔt.of_le hBt0 hBtle hBtc
  obtain ⟨B', hB'e, hB'supp, hB'Q, hB'klt, hB'ample⟩ :=
    exists_isKawamataLogTerminal_toRDivisor_isRelativelyAmple_add_sub sX sU hU π hπ n K hBt hH
  refine ⟨B', hB'e, ?_, hB'Q, hB'klt, ?_⟩
  · refine hB'supp.trans ?_
    intro x hx
    obtain ⟨E, hE, hxE⟩ := DivisorWithCoeffs.mem_supp_iff.mp hx
    refine DivisorWithCoeffs.mem_supp_iff.mpr ⟨E, ?_, hxE⟩
    have hB0 : 0 ≤ B.coeff E := hB E
    have hD0 : 0 ≤ Δ₀.coeff E := hΔ₀nn E
    intro h0
    apply hE
    simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul, smul_eq_mul] at h0 ⊢
    have h3 : B.coeff E = 0 := by nlinarith
    have h4 : Δ₀.coeff E = 0 := by nlinarith
    rw [h3, h4]; ring
  · have heq : (1 - t) • (A + s • (A + B - Δ₀)) + ((1 - t) • B + t • Δ₀) = A + B := by
      have : (1 - t) * s = t := by rw [hs]; field_simp
      calc _ = (1 - t) • A + ((1 - t) * s) • (A + B - Δ₀) + ((1 - t) • B + t • Δ₀) := by
            rw [smul_add, smul_smul]
        _ = A + B := by rw [this]; module
    rwa [heq] at hB'ample

end MMP.Flips
