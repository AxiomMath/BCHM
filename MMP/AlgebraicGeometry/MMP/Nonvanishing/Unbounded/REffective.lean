module
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.Unbounded.Defs
public import MMP.AlgebraicGeometry.Singularities.CrepantBoundary.StrictTransform

/-!
# Effectivity of a divisor attached to an unbounded datum

Let `X` be a normal variety over a field `𝕜`, let `Δ = A + B` with `A ≥ 0` a `ℚ`-divisor and
`B ≥ 0` an `ℝ`-divisor on `X`, and let `D` be an unbounded datum (`BCHM.UnboundedDatum`) for
`(X, Δ)` along a projective birational morphism `π : Y ⟶ X`. The datum includes an integer `m ≥ 1`,
an `ℝ`-divisor `H ≥ 0` on `X`, an effective Cartier divisor `F'` on `Y` whose components are
`π`-exceptional, and rationals `ε > 0` and `η > 0`. For `t ∈ [0, m]` put
`Δ_t = ((m - t)/m)A + B + (t/m)H`, and let `Θ_t` be the crepant boundary on `Y` with
`K_Y + Θ_t = π^*(K_X + Δ_t)`, and `Θ_t⁺` its positive part. Put `A' = (ε/m)A`, and let
`(π^*A')_exc` be the part of `π^*A'` supported on `π`-exceptional primes. For `t ∈ [0, m - ε]` the
divisor `R_t = Θ_t⁺ + (π^*A')_exc + ηF' - π^*A'` on `Y` is effective.

## Main results

* `BCHM.UnboundedDatum.R_nonneg`: `R_t ≥ 0` for `t ∈ [0, m - ε]`.

## References

* C. Birkar, P. Cascini, C. D. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, J. Amer. Math. Soc. 23 (2010), no. 2, 405–468.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

variable {𝕜 : Type u} [Field 𝕜] {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of 𝕜)}
  [AlgebraicGeometry.IsVariety 𝕜 sX] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
  [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]

/-- For an unbounded datum `D` with `A ≥ 0` and `B ≥ 0`, the divisor
`D.R t = (D.Θ t)⁺ + D.pullbackA'Exc + D.η • D.F' - D.pullbackA'` is effective for
`t ∈ [0, D.m - D.ε]`. -/
@[mmp "lem_bnv_unbounded_r"]
public theorem UnboundedDatum.R_nonneg {n : ℕ} {K : Divisor X} {A : QDivisor X} {B : RDivisor X}
    {k : ℕ} {L : Divisor X} {π : Y ⟶ X} [AlgebraicGeometry.IsVariety 𝕜 (π ≫ sX)] [IsDominant π]
    (D : UnboundedDatum sX n K A B k L π) (hA : 0 ≤ A) (hB : 0 ≤ B) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) ((D.m : ℝ) - D.ε)) : 0 ≤ D.R t := by
  classical
  have hmpos : (0 : ℝ) < D.m := by exact_mod_cast D.one_le_m
  have hεpos : (0 : ℝ) < (D.ε : ℝ) := by exact_mod_cast D.ε_pos
  have htm : t ∈ Set.Icc (0 : ℝ) (D.m : ℝ) := ⟨ht.1, by linarith [ht.2]⟩
  have hΘ := D.isCrepantBoundaryWith_Θ t htm
  have hn : topologicalKrullDim X = n := hΘ.1
  have hX : IsNormalVariety 𝕜 sX := ⟨inferInstance, inferInstance⟩
  have hY : IsNormalVariety 𝕜 (π ≫ sX) := ⟨inferInstance, inferInstance⟩
  haveI : IsIntegral X := hX.1.toIsIntegral
  haveI : IsIntegral Y := hY.1.toIsIntegral
  haveI : LocallyOfFiniteType sX := hX.1.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (π ≫ sX) := hY.1.toLocallyOfFiniteType
  haveI : IsProper π := D.isGrothendieckProjective.isProper
  rw [Finsupp.le_def]
  intro G
  rw [D.R_eq t]
  have hF'G : (Divisor.toRDivisor D.F') G = ((D.F' G : ℤ) : ℝ) := rfl
  have hF'nn : (0 : ℝ) ≤ (D.F' G : ℝ) := by exact_mod_cast D.F'_nonneg G
  have hη : (0 : ℝ) < D.η := by exact_mod_cast D.η_pos
  have h3 : 0 ≤ (D.Θ t)⁺ G := posPart_nonneg (D.Θ t) G
  have h4 : (D.Θ t) G ≤ (D.Θ t)⁺ G := le_posPart (D.Θ t) G
  simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply, hF'G]
  by_cases hG : IsExceptionalPrimeDivisor sX π G
  · have h1 : D.pullbackA'Exc G = D.pullbackA' G := by
      rw [D.pullbackA'Exc_eq, Finsupp.filter_apply_pos _ _ hG]
    have h2 : 0 ≤ (D.η : ℝ) * (D.F' G : ℝ) := by positivity
    linarith
  · have h1 : D.pullbackA'Exc G = 0 := by
      rw [D.pullbackA'Exc_eq, Finsupp.filter_apply_neg _ _ hG]
    have h2 : D.F' G = 0 :=
      not_not.1 fun h => hG (D.isExceptionalPrimeDivisor_of_coeff_F' G h)
    obtain ⟨P, hPeq, -⟩ := exists_primeDivisor_of_not_isExceptionalPrimeDivisor hX hn π hY
      D.isBirationalMorphism hG
    have hinv := transformPrimeDivisor_inverse_of_map_genericPoint_eq hX π hY.1
      D.isBirationalMorphism hPeq
    have e1 := IsCrepantBoundaryWith.coeff_of_transformPrimeDivisor_inverse_eq_some hX hY
      D.isBirationalMorphism hΘ hinv
    have e2 := IsRCartierPullback.coeff_of_transformPrimeDivisor_inverse_eq_some hX hY
      D.isBirationalMorphism D.isRCartierPullback_pullbackA' hinv
    have hA0 : (0 : ℝ) ≤ (A P : ℝ) := by exact_mod_cast hA P
    have hB0 : 0 ≤ B P := hB P
    have hH0 : 0 ≤ D.H P := D.H_nonneg P
    have hcoef : ((((D.m : ℝ) - t) / D.m) • QDivisor.toRDivisor A + B + (t / D.m) • D.H) P =
        ((D.m : ℝ) - t) / D.m * (A P : ℝ) + B P + t / D.m * D.H P := rfl
    have hcoef' : (((D.ε : ℝ) / D.m) • QDivisor.toRDivisor A) P =
        (D.ε : ℝ) / D.m * (A P : ℝ) := rfl
    have e1' : (D.Θ t) G = ((D.m : ℝ) - t) / D.m * (A P : ℝ) + B P + t / D.m * D.H P :=
      e1.trans hcoef
    have e2' : D.pullbackA' G = (D.ε : ℝ) / D.m * (A P : ℝ) := e2.trans hcoef'
    have h5 : (D.ε : ℝ) / D.m * (A P : ℝ) ≤ ((D.m : ℝ) - t) / D.m * (A P : ℝ) :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith [ht.2]) hmpos.le) hA0
    have h6 : 0 ≤ t / D.m * D.H P := mul_nonneg (div_nonneg ht.1 hmpos.le) hH0
    rw [h1, h2]
    simp only [Int.cast_zero, mul_zero]
    linarith

end MMP.BCHM

end
