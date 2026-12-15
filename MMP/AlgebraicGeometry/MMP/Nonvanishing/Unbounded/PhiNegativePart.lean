module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.Unbounded.Defs
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NegativePart
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.Unbounded.PhiAdjoint
public import MMP.AlgebraicGeometry.Singularities.CrepantBoundary.LogPullbackExceptional
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NegativePartExceptional
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NegativePartHomogeneous
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NegativePartNumerical
public import MMP.AlgebraicGeometry.Intersection.RLinearEquivalenceNumerical
public import MMP.AlgebraicGeometry.Positivity.PseudoEffective.Smul
public import MMP.AlgebraicGeometry.Divisor.ExceptionalPushforward
public import MMP.AlgebraicGeometry.Singularities.ExceptionalPullback
public import MMP.AlgebraicGeometry.MMP.Fourfold.FixedParts
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Divisor.Basic

/-!
# The negative part of `K_Y + Φ_t` for an unbounded datum

Let `X` be a smooth projective complex variety with canonical divisor `K_X`, let `Δ = A + B` with
`A, B ≥ 0` and `K_X + Δ` pseudo-effective, let `k ≥ 1` be an integer, and let
`D : BCHM.UnboundedDatum` be an unbounded datum for `(X, Δ, k)` along a log resolution `π : Y ⟶ X`,
with integer `m = D.m ≥ 1`, rational `0 < ε = D.ε < m` and effective divisor `H = D.H`. Write `N_σ`
for the negative part of Nakayama's σ-decomposition. For `t ∈ [0, m]` let
`Δ_t = ((m - t)/m)A + B + (t/m)H`, let `Θ_t = D.Θ t` be the divisor with
`K_Y + Θ_t = π^*(K_X + Δ_t)`, and put `E_t = Θ_t⁻` and `A' = (ε/m)A`. Write `(π^*A')_exc` for the
part of `π^*A'` supported on `π`-exceptional primes, `Φ_t = D.Φ t` for the divisor attached to `D`
with `K_Y + Φ_t ∼_ℝ (t + 1)π^*(K_X + Δ) + E_t + (π^*A')_exc`, and
`N_t = D.N t = (t + 1)N_σ(π^*(K_X + Δ)) + E_t + (π^*A')_exc`. Then `N_t = N_σ(K_Y + Φ_t)`.

Indeed `L = (t + 1)(K_X + Δ)` is pseudo-effective and `(t + 1)N_σ(π^*(K_X + Δ)) = N_σ(π^*L)`; the
divisor `G_t = E_t + (π^*A')_exc` is effective and `π`-exceptional, so `N_t = N_σ(π^*L + G_t)`, and
`K_Y + Φ_t` is numerically equivalent to `π^*L + G_t`.

## Main results

* `BCHM.UnboundedDatum.isSigmaNegativePart_KY_add_Φ`: for `t ∈ [0, m]`, `N_t = N_σ(K_Y + Φ_t)`.

## Implementation notes

Varieties over `ℂ` live in `Scheme.{0}`; smoothness of `X` is `IsSmoothVariety ℂ sX`, and that of
`Y` is part of the log resolution `π`. Projectivity of `X` is contained in the pseudo-effectivity
of `K_X + Δ`. The equality is stated for every `t ∈ [0, m]`, where `Δ_t` is effective. The negative
part is the relation `Mori.RDivisor.IsSigmaNegativePart` along the structure morphism `π ≫ sX` of
`Y`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- **The negative part of `K_Y + Φ_t`.** Let `X` be a smooth complex variety, `A ≥ 0`, `B ≥ 0`
with `K + A + B` pseudo-effective, and `D` an unbounded datum for `(X, A + B, k)` along
`π : Y ⟶ X`. For `t ∈ [0, m]`, the divisor `N_t = (t + 1)N_σ(π^*(K + A + B)) + E_t + (π^*A')_exc`
is the negative part `N_σ(K_Y + Φ_t)`, where `E_t = Θ_t⁻` is the negative part of the crepant
boundary `Θ_t` and `A' = (ε/m)A`. -/
@[mmp "lem_bnv_unbounded_negative_part"]
public theorem UnboundedDatum.isSigmaNegativePart_KY_add_Φ {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    {n : ℕ} {K : Divisor X} {A : QDivisor X} {B : RDivisor X} {k : ℕ} {L : Divisor X}
    {π : Y ⟶ X} [AlgebraicGeometry.IsVariety ℂ (π ≫ sX)] [IsDominant π]
    (hA0 : 0 ≤ A) (hB : 0 ≤ B)
    (hpsef : (Divisor.toRDivisor K + (QDivisor.toRDivisor A + B)).IsPseudoEffectiveOver sX)
    (D : UnboundedDatum sX n K A B k L π) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.m) :
    (Divisor.toRDivisor D.KY + D.Φ t).IsSigmaNegativePart (π ≫ sX) (D.N t) := by
  classical
  haveI : IsSmoothVariety ℂ (π ≫ sX) := D.isLogResolution.2.2.1.isSmoothVariety
  have hX : IsNormalVariety ℂ sX := ⟨inferInstance, inferInstance⟩
  have hY : IsNormalVariety ℂ (π ≫ sX) := ⟨inferInstance, inferInstance⟩
  haveI : IsIntegral X := hX.1.toIsIntegral
  haveI : IsIntegral Y := hY.1.toIsIntegral
  haveI : LocallyOfFiniteType sX := hX.1.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (π ≫ sX) := hY.1.toLocallyOfFiniteType
  haveI : IsProper π := D.isGrothendieckProjective.isProper
  have hmpos : (0 : ℝ) < D.m := by exact_mod_cast D.one_le_m
  have hεpos : (0 : ℝ) < (D.ε : ℝ) := by exact_mod_cast D.ε_pos
  have hpos : (0 : ℝ) < t + 1 := by linarith [ht.1]
  have hA' : 0 ≤ QDivisor.toRDivisor A := fun P => by
    show (0 : ℝ) ≤ (A P : ℝ)
    exact_mod_cast hA0 P
  have hΔ0 : 0 ≤ ((((D.m : ℝ) - t) / D.m) • QDivisor.toRDivisor A + B + (t / D.m) • D.H) :=
    add_nonneg (add_nonneg (smul_nonneg (div_nonneg (by linarith [ht.2]) hmpos.le) hA') hB)
      (smul_nonneg (div_nonneg ht.1 hmpos.le) D.H_nonneg)
  have hΘ := D.isCrepantBoundaryWith_Θ t ht
  have hAp0 : 0 ≤ D.pullbackA' := by
    have hL0 : 0 ≤ ((D.ε : ℝ) / D.m) • QDivisor.toRDivisor A :=
      smul_nonneg (div_nonneg hεpos.le hmpos.le) hA'
    exact (MMP.Fourfold.isEffective_of_isRCartierPullback π
      D.isRCartierPullback_pullbackA'.isRCartier hL0).2 _ D.isRCartierPullback_pullbackA'
  have hAexc0 : 0 ≤ D.pullbackA'Exc := by
    rw [D.pullbackA'Exc_eq, Finsupp.le_def]
    intro P
    by_cases hP : IsExceptionalPrimeDivisor sX π P
    · rw [Finsupp.filter_apply_pos _ _ hP]
      exact Finsupp.le_def.1 hAp0 P
    · rw [Finsupp.filter_apply_neg _ _ hP]
      exact le_rfl
  have hG0 : 0 ≤ (D.Θ t)⁻ + D.pullbackA'Exc := add_nonneg (negPart_nonneg _) hAexc0
  have hπG : RationalMap.transformDivisor (X := Y) π.toRationalMap
      ((D.Θ t)⁻ + D.pullbackA'Exc) = 0 := by
    refine transformDivisor_eq_zero_of_forall_isExceptionalPrimeDivisor hX fun Q hQ => ?_
    have h1 : D.pullbackA'Exc Q = 0 := by
      rw [D.pullbackA'Exc_eq, Finsupp.filter_apply_neg _ _ hQ]
    have h2 : (D.Θ t)⁻ Q = 0 := by
      by_contra h
      exact hQ (IsCrepantBoundaryWith.isExceptionalPrimeDivisor_of_coeff_negPart_ne_zero hX hY
        D.isBirationalMorphism hΘ hΔ0 h)
    rw [Finsupp.add_apply, h1, h2, add_zero]
  have hL := hpsef.smul hpos
  have hP : IsRCartierPullback π ((t + 1) • (Divisor.toRDivisor K + (QDivisor.toRDivisor A + B)))
      ((t + 1) • D.pullbackKΔ) :=
    MMP.Fourfold.isRCartierPullback_smul _ D.isRCartierPullback_pullbackKΔ
  have hNσ := D.isSigmaNegativePart_Nσ.smul hpos
  have key := RDivisor.IsSigmaNegativePart.add_of_isRCartierPullback (sY := π ≫ sX) rfl
    D.isBirationalMorphism hL hP hG0 hπG hNσ
  have hN : D.N t = (t + 1) • D.Nσ + ((D.Θ t)⁻ + D.pullbackA'Exc) := by
    rw [D.N_eq, add_assoc]
  rw [hN]
  have hlin := D.rLinearlyEquivalent_KY_add_Φ ht
  rw [add_assoc] at hlin
  exact key.of_isWeilNumericallyEquivalentOver
    (RDivisor.RLinearlyEquivalent.isWeilNumericallyEquivalentOver (π ≫ sX) (π ≫ sX) hlin)

end MMP.BCHM
