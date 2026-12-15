module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.AbsoluteDefs
public import MMP.AlgebraicGeometry.MMP.Induction.SpecialFiniteness
public import MMP.AlgebraicGeometry.MMP.Induction.ExistenceOfLogTerminalModels
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.BoundedSections
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltReduction
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.LogSmoothReduction
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltCase
public import MMP.AlgebraicGeometry.Variety.SmoothTopForms

/-!
# Absolute non-vanishing from special finiteness and log terminal models

Let `n` be a natural number. Assume special finiteness in dimension `n` (`SpecialFiniteness n`)
and the existence of log terminal models in dimension `n` (`ExistenceOfLogTerminalModels n`).
Then for every normal projective variety `Y` over `ℂ` of dimension `n` and every `ℝ`-divisor `Δ`
on `Y` such that `(Y, Δ)` is klt, `Δ` is big and `K_Y + Δ` is pseudo-effective, `K_Y + Δ` is
`ℝ`-linearly equivalent to an effective `ℝ`-divisor.

## Main results

* `BCHM.SpecialFiniteness.absoluteNonvanishing`: `SpecialFiniteness n` and
  `ExistenceOfLogTerminalModels n` imply `AbsoluteNonvanishing n`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.SpecialFiniteness

open MMP.Mori MMP.Flips

/-- A scheme of topological Krull dimension `0` has no prime divisors. -/
private theorem isEmpty_primeDivisor_of_topologicalKrullDim_eq_zero {X : Scheme.{0}}
    (h : topologicalKrullDim X = 0) : IsEmpty (MMP.Mori.PrimeDivisor X) := by
  refine ⟨fun D => ?_⟩
  have h1 : codimension (TopologicalSpace.IrreducibleCloseds.closureSingleton D.genericPoint)
      = 1 := D.codimension_closureSingleton_genericPoint
  have h2 := Order.coheight_le_krullDim
    (TopologicalSpace.IrreducibleCloseds.closureSingleton D.genericPoint)
  have h3 : ((Order.coheight
      (TopologicalSpace.IrreducibleCloseds.closureSingleton D.genericPoint) : ℕ∞) :
        WithBot ℕ∞) = 1 := by
    have : Order.coheight
      (TopologicalSpace.IrreducibleCloseds.closureSingleton D.genericPoint) = 1 := h1
    rw [this]; rfl
  rw [h3] at h2
  change (1 : WithBot ℕ∞) ≤ topologicalKrullDim X at h2
  rw [h] at h2
  exact absurd h2 (by decide)

/-- Assume special finiteness and the existence of log terminal models in dimension `n`. Then
for every normal projective variety `Y` over `ℂ` of dimension `n` and every `ℝ`-divisor `Δ` on `Y`
such that `(Y, Δ)` is klt, `Δ` is big and `K_Y + Δ` is pseudo-effective, there is an `ℝ`-divisor
`G ≥ 0` with `K_Y + Δ ∼_ℝ G`. -/
@[mmp "prop_bnv_absolute"]
public theorem absoluteNonvanishing {n : ℕ} (hB : SpecialFiniteness n)
    (hC : ExistenceOfLogTerminalModels n) : AbsoluteNonvanishing n := by
  intro Y sY _ _ _ _ _ hY K Δ hklt hbig hpsef
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hdim : topologicalKrullDim Y = 0 := hklt.2.1.topologicalKrullDim_eq
    haveI := isEmpty_primeDivisor_of_topologicalKrullDim_eq_zero hdim
    refine ⟨0, le_rfl, ?_⟩
    have h : Divisor.toRDivisor K + Δ = 0 := Subsingleton.elim _ _
    rw [h]
    exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨Y', hI, hLN, hN, hCp, sY', K', A, B, hP, hK', hA0, hAamp, hB0, -, hls, hlt, hps,
      hlast⟩ := IsKawamataLogTerminal.exists_isLogSmooth_reduction hY hklt hbig hpsef
    haveI := hI
    haveI := hLN
    haveI := hN
    haveI := hCp
    haveI : LocallyOfFiniteType sY' := hP.toIsVariety.toLocallyOfFiniteType
    by_cases hbdd : ∀ k : ℕ, 1 ≤ k → ∀ L : Divisor Y', Divisor.toQDivisor L = (k : ℚ) • A →
        BddAbove (Set.range fun j : ℕ =>
          Divisor.h0 ℂ sY' (DivisorWithCoeffs.roundDown
            (((j : ℝ) * k) • (Divisor.toRDivisor K' + (QDivisor.toRDivisor A + B))) + L))
    · obtain ⟨G, hG0, hG⟩ := exists_nonneg_rLinearlyEquivalent_of_bddAbove_h0 hC hP hK' hls hlt
        hps hA0 hAamp (le_add_of_nonneg_right hB0) hbdd
      exact hlast G hG0 hG
    · push Not at hbdd
      obtain ⟨k, hk, L, hL, hunb⟩ := hbdd
      obtain ⟨Z, hZI, hZLN, hZN, hZC, sZ, K_Z, T, C₀, B₀, hZP, hZK, hC₀, hB₀0, hB₀T, hB₀1,
        hlog, hZps, hσ, hZlast⟩ := exists_plt_reduction_of_not_bddAbove_h0 (Nat.succ_pos m) hP hK'
          hA0 hAamp hB0 hls hlt hps hk hL hunb
      haveI := hZI
      haveI := hZLN
      haveI := hZN
      haveI := hZC
      haveI : AlgebraicGeometry.IsProjectiveVariety ℂ sZ := hZP
      haveI : AlgebraicGeometry.IsVariety ℂ sZ := inferInstance
      haveI : IsSmoothVariety ℂ sZ := hlog.isSmoothScheme.isSmoothVariety
      have e : Divisor.toRDivisor K_Z + (Finsupp.single T (1 : ℝ) + C₀.toRDivisor + B₀) =
          Divisor.toRDivisor K_Z + Finsupp.single T (1 : ℝ) + C₀.toRDivisor + B₀ := by
        rw [add_assoc, add_assoc, add_assoc]
      rw [e] at hZps hσ hZlast
      obtain ⟨G', hG'0, hG'⟩ := exists_nonneg_rLinearlyEquivalent_of_sigma_eq_zero hB hC hZP hZK
        hB₀0 hlog hB₀T hB₀1 hC₀ hZps hσ
      obtain ⟨G, hG0, hG⟩ := hZlast G' hG'0 hG'
      exact hlast G hG0 hG

end MMP.BCHM.SpecialFiniteness
