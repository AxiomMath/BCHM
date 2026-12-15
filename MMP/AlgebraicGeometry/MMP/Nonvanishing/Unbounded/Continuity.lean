module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.Unbounded.Defs
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackLinear
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties

/-!
# Continuity of the coefficients of the divisors of an unbounded datum

Let `X` be a normal variety over a field `𝕜`, with structure morphism `sX`, dimension `n` and
canonical divisor `K`; let `A` be a `ℚ`-divisor and `B` an `ℝ`-divisor on `X`, `L` an integral
divisor on `X` and `k` a natural number. Let `D : BCHM.UnboundedDatum sX n K A B k L π` be an
unbounded datum for `(X, A + B, k)` along a dominant morphism `π : Y ⟶ X` of normal varieties, with
integer `D.m ≥ 1` and `ℝ`-divisor `D.H` on `X`. For `t ∈ [0, D.m]` the divisor `D.Θ t` on `Y` is
the crepant boundary with `D.KY + D.Θ t = π^*(K + Δ_t)`, where `D.KY` is the canonical divisor of
`Y` and `Δ_t = ((D.m - t) / D.m) • A + B + (t / D.m) • D.H`. The divisors `D.Φ t`, `D.N t` and
`D.Γ t = D.Φ t - D.Φ t ⊓ D.N t` are formed from the positive part `(D.Θ t)⁺` and the negative part
`(D.Θ t)⁻` together with divisors on `Y` determined by `D` and independent of `t`.

For every prime divisor `P` of `Y` the coefficient `(D.Γ t).coeff P` depends continuously on
`t ∈ [0, D.m]`. By linearity and uniqueness of the pull-back of `ℝ`-Cartier divisors, the crepant
boundaries form the affine combination `D.Θ t = (1 - t / D.m) • D.Θ 0 + (t / D.m) • D.Θ D.m`, so
`(D.Θ t).coeff P` is affine in `t`. Since positive and negative parts and the minimum are
continuous, the coefficients of `D.Φ t`, `D.N t` and `D.Γ t` are continuous in `t`.

## Main results

* `BCHM.UnboundedDatum.continuousOn_coeff_Γ`: `t ↦ (D.Γ t).coeff P` is continuous on `[0, D.m]`.

## Implementation notes

[BCHM] considers `D.Γ t` only for `t ∈ [0, D.m - D.ε]`, where `D.ε` is a rational number with
`0 < D.ε < D.m`. The theorem `BCHM.UnboundedDatum.continuousOn_coeff_Γ` asserts continuity on the
larger interval `[0, D.m]`, on which `D.Θ t` is characterized as a crepant boundary; continuity on
`[0, D.m - D.ε]` follows by `ContinuousOn.mono`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- The crepant boundaries of an unbounded datum are affine in `t ∈ [0, D.m]`:
`D.Θ t = (1 - t / D.m) • D.Θ 0 + (t / D.m) • D.Θ D.m`. -/
private theorem UnboundedDatum.Θ_eq_aux {𝕜 : Type u} [Field 𝕜] {X Y : Scheme.{u}}
    {sX : X ⟶ Spec (.of 𝕜)} [AlgebraicGeometry.IsVariety 𝕜 sX] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    {n : ℕ} {K : Divisor X} {A : QDivisor X} {B : RDivisor X} {k : ℕ} {L : Divisor X}
    {π : Y ⟶ X} [AlgebraicGeometry.IsVariety 𝕜 (π ≫ sX)] [IsDominant π]
    (D : UnboundedDatum sX n K A B k L π) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.m) :
    D.Θ t = (1 - t / D.m) • D.Θ 0 + (t / D.m) • D.Θ D.m := by
  have hm : (D.m : ℝ) ≠ 0 := by
    have := D.one_le_m
    positivity
  have h0 := (D.isCrepantBoundaryWith_Θ 0 ⟨le_rfl, by positivity⟩).2.2
  have h1 := (D.isCrepantBoundaryWith_Θ D.m ⟨by positivity, le_rfl⟩).2.2
  have h2 := (D.isCrepantBoundaryWith_Θ t ht).2.2
  rw [D.formDivisor_σ, ← D.KY_eq] at h0 h1 h2
  have hc := IsRCartierPullback.smul_add_smul h0 h1 (1 - t / D.m) (t / D.m)
  have a1 : ((D.m : ℝ) - 0) / D.m = 1 := by field_simp; simp
  have a2 : ((D.m : ℝ) - D.m) / D.m = 0 := by simp
  have a3 : (D.m : ℝ) / D.m = 1 := div_self hm
  have a4 : ((D.m : ℝ) - t) / D.m = 1 - t / D.m := by field_simp
  have a5 : (0 : ℝ) / D.m = 0 := zero_div _
  rw [a1, a2, a3, a5] at hc
  rw [a4] at h2
  have e : (1 - t / D.m) • (Divisor.toRDivisor K +
        ((1 : ℝ) • QDivisor.toRDivisor A + B + (0 : ℝ) • D.H)) +
      (t / D.m) • (Divisor.toRDivisor K +
        ((0 : ℝ) • QDivisor.toRDivisor A + B + (1 : ℝ) • D.H)) =
      Divisor.toRDivisor K + ((1 - t / D.m) • QDivisor.toRDivisor A + B +
        (t / D.m) • D.H) := by
    module
  rw [e] at hc
  have := IsRCartierPullback.eq π h2 hc
  have e2 : (1 - t / D.m) • (Divisor.toRDivisor D.KY + D.Θ 0) +
      (t / D.m) • (Divisor.toRDivisor D.KY + D.Θ D.m) =
      Divisor.toRDivisor D.KY + ((1 - t / D.m) • D.Θ 0 + (t / D.m) • D.Θ D.m) := by
    module
  rw [e2] at this
  exact add_left_cancel this

/-- For an unbounded datum `D` and a prime divisor `P` of `Y`, the coefficient `(D.Γ t).coeff P` is
a continuous function of `t` on `[0, D.m]`. -/
@[mmp "lem_bnv_unbounded_continuous"]
public theorem UnboundedDatum.continuousOn_coeff_Γ {𝕜 : Type u} [Field 𝕜] {X Y : Scheme.{u}}
    {sX : X ⟶ Spec (.of 𝕜)} [AlgebraicGeometry.IsVariety 𝕜 sX] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    {n : ℕ} {K : Divisor X} {A : QDivisor X} {B : RDivisor X} {k : ℕ} {L : Divisor X}
    {π : Y ⟶ X} [AlgebraicGeometry.IsVariety 𝕜 (π ≫ sX)] [IsDominant π]
    (D : UnboundedDatum sX n K A B k L π) (P : Mori.PrimeDivisor Y) :
    ContinuousOn (fun t : ℝ => (D.Γ t).coeff P) (Set.Icc (0 : ℝ) D.m) := by
  have hΘ : ContinuousOn (fun t : ℝ => (D.Θ t).coeff P) (Set.Icc (0 : ℝ) D.m) := by
    have hc : Continuous fun t : ℝ => (1 - t / D.m) * (D.Θ 0).coeff P +
        (t / D.m) * (D.Θ D.m).coeff P := by fun_prop
    refine hc.continuousOn.congr fun t ht => ?_
    rw [D.Θ_eq_aux ht]
    simp [DivisorWithCoeffs.coeff]
  have key : ∀ t : ℝ, (D.Γ t).coeff P =
      (D.C.coeff P + (max ((D.Θ t).coeff P) 0 + D.pullbackA'Exc.coeff P +
          (D.η : ℝ) * (Divisor.toRDivisor D.F').coeff P - D.pullbackA'.coeff P)) -
        min (D.C.coeff P + (max ((D.Θ t).coeff P) 0 + D.pullbackA'Exc.coeff P +
          (D.η : ℝ) * (Divisor.toRDivisor D.F').coeff P - D.pullbackA'.coeff P))
          ((t + 1) * D.Nσ.coeff P + max (-(D.Θ t).coeff P) 0 + D.pullbackA'Exc.coeff P) := by
    intro t
    simp [D.Γ_eq, D.Φ_eq, D.R_eq, D.N_eq, DivisorWithCoeffs.coeff, negPart_def, posPart_def,
      Finsupp.sup_apply, Finsupp.inf_apply]
  simp only [key]
  fun_prop

end MMP.BCHM

end
