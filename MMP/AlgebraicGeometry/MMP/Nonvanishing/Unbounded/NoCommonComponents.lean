module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.Unbounded.Defs
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrder
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.Unbounded.GammaNegativePart
public import MMP.AlgebraicGeometry.Singularities.Pair.LogSmooth
public import MMP.AlgebraicGeometry.Positivity.Ample.CartierThroughClosedAvoidingPoints
public import MMP.AlgebraicGeometry.GenericFibre.Cartier
public import MMP.AlgebraicGeometry.Morphisms.Birational.StrictTransformPrime

/-!
# Boundary components of unbounded data avoid σ-negative parts

Let `sX : X ⟶ Spec ℂ` be a complex variety of dimension `n` with canonical divisor `K`, `π : Y ⟶ X`
a dominant morphism, `k` a natural number, `A` a `ℚ`-divisor and `B` an `ℝ`-divisor on `X` with
`A ≥ 0`, `B ≥ 0`, `(X, A + B)` log smooth and `K + A + B` pseudo-effective, and `L` the integral
divisor `kA`. Let `D : BCHM.UnboundedDatum sX n K A B k L π` be an unbounded datum for
`(X, A + B, k)`, with integer `m = D.m`, rational number `ε = D.ε` and canonical divisor
`K_Y = D.KY` of `Y`. For `t ∈ [0, m - ε]` write `Φ_t = D.Φ t`, `N_t = D.N t` and
`Γ_t = D.Γ t = Φ_t - Φ_t ⊓ N_t`, which are `ℝ`-divisors on `Y`.

For an `ℝ`-divisor `E` on `Y` and a prime divisor `P` of `Y`, write `coeff_P E` for the coefficient
of `P` in `E`, `σ_P(E)` for the numerical order of `E` along `P` [nakayama2004, §III.1], and
`N_σ(E)` for the negative part of the σ-decomposition of `E`, whose coefficient along `P` is
`σ_P(E)`.

The divisor `Γ_t` and `N_σ(K_Y + Γ_t)` have no common component: `σ_P(K_Y + Γ_t) = 0` for every
prime divisor `P` of `Y` with `coeff_P Γ_t > 0`. Indeed `N_σ(K_Y + Γ_t) = N_t - Φ_t ⊓ N_t` by
`BCHM.UnboundedDatum.isSigmaNegativePart_add_Γ`, and `coeff_P Γ_t > 0` forces
`min(coeff_P Φ_t, coeff_P N_t) = coeff_P N_t`.

## Main results

* `BCHM.UnboundedDatum.sigma_add_Γ_eq_zero_of_coeff_pos`: `σ_P(K_Y + Γ_t) = 0` whenever
  `coeff_P Γ_t > 0`.

## Implementation notes

Varieties over `ℂ` live in `Scheme.{0}`. The numerical order `σ_P` along a prime divisor `P` of
`Y` is `Mori.DivisorOver.sigma` along `Mori.DivisorOver.ofPrimeDivisor`, with the normal-variety
structure of `π ≫ sX` built from the `IsVariety ℂ (π ≫ sX)` and `IsNormal Y` instances.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
* [N. Nakayama, *Zariski-decomposition and abundance*][nakayama2004], MSJ Memoirs 14, §III.1
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- For an unbounded datum with `A ≥ 0`, `B ≥ 0`, `(X, A + B)` log smooth and `K + (A + B)`
pseudo-effective, and for `t ∈ [0, m - ε]`, the divisor `Γ_t` and the negative part
`N_σ(K_Y + Γ_t)` have no common component: `σ_P(K_Y + Γ_t) = 0` for every prime divisor `P` of
`Y` with `coeff_P Γ_t > 0`. -/
@[mmp "lem_bnv_unbounded_no_common"]
public theorem UnboundedDatum.sigma_add_Γ_eq_zero_of_coeff_pos {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [AlgebraicGeometry.IsVariety ℂ sX] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    {n : ℕ} {K : Divisor X} {A : QDivisor X} {B : RDivisor X} {k : ℕ} {L : Divisor X}
    {π : Y ⟶ X} [AlgebraicGeometry.IsVariety ℂ (π ≫ sX)] [IsDominant π]
    (D : UnboundedDatum sX n K A B k L π) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hΔ : IsLogSmooth sX (QDivisor.toRDivisor A + B))
    (hpsef : (Divisor.toRDivisor K + (QDivisor.toRDivisor A + B)).IsPseudoEffectiveOver sX)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) ((D.m : ℝ) - D.ε))
    (P : Mori.PrimeDivisor Y) (hP : 0 < (D.Γ t).coeff P) :
    (DivisorOver.ofPrimeDivisor ℂ
      (⟨inferInstance, inferInstance⟩ : IsNormalVariety ℂ (π ≫ sX)) P).sigma
        (Divisor.toRDivisor D.KY + D.Γ t) = 0 := by
  have h := (D.isSigmaNegativePart_add_Γ hA hB hΔ hpsef ht).ofReal_coeff P
  have hc : (D.N t - D.Φ t ⊓ D.N t).coeff P = 0 := by
    have hP' : 0 < (D.Φ t - D.Φ t ⊓ D.N t).coeff P := by rwa [← D.Γ_eq t]
    have e1 : (D.Φ t - D.Φ t ⊓ D.N t).coeff P =
        (D.Φ t).coeff P - min ((D.Φ t).coeff P) ((D.N t).coeff P) := by
      show (D.Φ t - D.Φ t ⊓ D.N t) P = D.Φ t P - min (D.Φ t P) (D.N t P)
      simp [Finsupp.inf_apply]
    have e2 : (D.N t - D.Φ t ⊓ D.N t).coeff P =
        (D.N t).coeff P - min ((D.Φ t).coeff P) ((D.N t).coeff P) := by
      show (D.N t - D.Φ t ⊓ D.N t) P = D.N t P - min (D.Φ t P) (D.N t P)
      simp [Finsupp.inf_apply]
    rw [e2]
    rw [e1] at hP'
    rcases le_total ((D.Φ t).coeff P) ((D.N t).coeff P) with hle | hle
    · rw [min_eq_left hle] at hP'; simp at hP'
    · rw [min_eq_right hle]; simp
  rw [hc, ENNReal.ofReal_zero] at h
  exact h.symm

end MMP.BCHM

end
