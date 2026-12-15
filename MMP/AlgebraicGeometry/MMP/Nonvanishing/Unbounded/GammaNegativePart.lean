module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.Unbounded.Defs
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NegativePart
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.Unbounded.PhiNegativePart
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.Unbounded.REffective
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NegativePartSub
public import MMP.AlgebraicGeometry.Singularities.Pair.LogSmooth
public import MMP.AlgebraicGeometry.Positivity.Ample.CartierThroughClosedAvoidingPoints
public import MMP.AlgebraicGeometry.GenericFibre.Cartier
public import MMP.AlgebraicGeometry.Morphisms.Birational.StrictTransformPrime

/-!
# The negative part of `K_Y + Γ_t` for an unbounded datum

Let `X` be a smooth projective complex variety, `Δ = A + B` with `A, B ≥ 0`, `(X, Δ)` log smooth
and `K_X + Δ` pseudo-effective, and let `(m, x, H, π, F', ε, η, C)` be an unbounded datum for
`(X, Δ, k)` along a log resolution `π : Y ⟶ X`, a term of `BCHM.UnboundedDatum`. For
`t ∈ [0, m - ε]`, with the divisors `R_t`, `Φ_t = C + R_t`, `N_t` and `Γ_t = Φ_t - Φ_t ∧ N_t` it
determines, the negative part of Nakayama's σ-decomposition of `K_Y + Γ_t` is
`N_σ(K_Y + Γ_t) = N_t - Φ_t ∧ N_t`.

Indeed `N_t = N_σ(K_Y + Φ_t)` is effective, and `Φ_t = C + R_t ≥ 0`, so `0 ≤ Φ_t ∧ N_t ≤ N_t`;
removing an effective divisor bounded by the negative part subtracts it from the negative part,
and `K_Y + Φ_t - Φ_t ∧ N_t = K_Y + Γ_t`.

## Main results

* `BCHM.UnboundedDatum.isSigmaNegativePart_add_Γ`: `N_t - Φ_t ∧ N_t = N_σ(K_Y + Γ_t)` for
  `t ∈ [0, m - ε]`.

## Implementation notes

The negative part is the relation `Mori.RDivisor.IsSigmaNegativePart` along the structure morphism
`π ≫ sX` of `Y`; it includes the pseudo-effectivity of `K_Y + Γ_t`. The coefficientwise minimum
`Φ_t ∧ N_t` is the lattice infimum `⊓`. The variety `X` is a complex variety, in `Scheme.{0}`, as
for Nakayama's σ-decomposition on smooth projective varieties. The hypotheses on `(X, Δ)` are those
of [BCHM]: `A ≥ 0`, `B ≥ 0`, `(X, Δ)` log smooth (which contains the smoothness of `X`) and
`K_X + Δ` pseudo-effective (which contains the projectivity of `X`).

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- A variety whose structure morphism is smooth in the sense of `IsSmoothScheme` is a smooth
variety. -/
private theorem isSmoothVariety_of_isSmoothScheme_aux' {Y : Scheme.{0}}
    {g : Y ⟶ Spec (.of ℂ)} (hv : AlgebraicGeometry.IsVariety ℂ g) (hsm : IsSmoothScheme g) :
    IsSmoothVariety ℂ g := by
  haveI := hv
  haveI : LocallyOfFiniteType g := hv.toLocallyOfFiniteType
  exact { toIsVariety := hv
          toSmooth := Scheme.Hom.smoothLocus_eq_top_iff.mp (by
            rw [← smoothLocus_eq_smoothLocus]
            exact hsm) }

/-- **The negative part of `K_Y + Γ_t`.** For an unbounded datum `D` for `(X, Δ, k)`,
`Δ = A + B`, along `π : Y ⟶ X`, where `A ≥ 0`, `B ≥ 0`, `(X, Δ)` is log smooth and `K_X + Δ` is
pseudo-effective, and for `t ∈ [0, m - ε]`, the negative part of `K_Y + Γ_t` is
`N_σ(K_Y + Γ_t) = N_t - Φ_t ∧ N_t`. -/
@[mmp "lem_bnv_unbounded_gamma_negative"]
public theorem UnboundedDatum.isSigmaNegativePart_add_Γ {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [AlgebraicGeometry.IsVariety ℂ sX] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    {n : ℕ} {K : Divisor X} {A : QDivisor X} {B : RDivisor X} {k : ℕ} {L : Divisor X}
    {π : Y ⟶ X} [AlgebraicGeometry.IsVariety ℂ (π ≫ sX)] [IsDominant π]
    (D : UnboundedDatum sX n K A B k L π) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hΔ : IsLogSmooth sX (QDivisor.toRDivisor A + B))
    (hpsef : (Divisor.toRDivisor K + (QDivisor.toRDivisor A + B)).IsPseudoEffectiveOver sX)
    {t : ℝ} (ht : t ∈ Set.Icc 0 ((D.m : ℝ) - D.ε)) :
    (Divisor.toRDivisor D.KY + D.Γ t).IsSigmaNegativePart (π ≫ sX) (D.N t - D.Φ t ⊓ D.N t) := by
  classical
  haveI : IsSmoothVariety ℂ sX :=
    isSmoothVariety_of_isSmoothScheme_aux' inferInstance hΔ.isSmoothScheme
  haveI : IsSmoothVariety ℂ (π ≫ sX) :=
    isSmoothVariety_of_isSmoothScheme_aux' inferInstance D.isLogResolution.2.2.1
  have htm : t ∈ Set.Icc (0 : ℝ) D.m :=
    ⟨ht.1, by linarith [ht.2, (by exact_mod_cast D.ε_pos : (0 : ℝ) < D.ε)]⟩
  have hNeg := UnboundedDatum.isSigmaNegativePart_KY_add_Φ hA hB hpsef D htm
  have hR := D.R_nonneg hA hB ht
  have hC : 0 ≤ D.C := by
    rw [D.C_eq]
    refine smul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) fun P => ?_
    rcases D.coeff_C' P with h | h
    · show (0 : ℝ) ≤ ((D.C'.coeff P : ℤ) : ℝ)
      rw [h]; simp
    · show (0 : ℝ) ≤ ((D.C'.coeff P : ℤ) : ℝ)
      rw [h]; simp
  have hΦ : 0 ≤ D.Φ t := by
    rw [D.Φ_eq]; exact add_nonneg hC hR
  have h := hNeg.sub (F := D.Φ t ⊓ D.N t) (le_inf hΦ hNeg.nonneg) inf_le_right
  have e : Divisor.toRDivisor D.KY + D.Γ t = Divisor.toRDivisor D.KY + D.Φ t - D.Φ t ⊓ D.N t := by
    rw [D.Γ_eq, add_sub_assoc]
  rw [e]
  exact h

end MMP.BCHM

end
