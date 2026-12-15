module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NegativePart
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Positivity.PseudoEffective.EffectivePseudoEffective
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.OrderPrimeDivisor
public import MMP.AlgebraicGeometry.Positivity.PseudoEffective.Add
public import MMP.AlgebraicGeometry.Positivity.PseudoEffective.Pullback
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrderExceptional

/-!
# Negative parts and exceptional divisors

Let `π : Y ⟶ X` be a birational morphism of smooth projective varieties over `ℂ`, `L` a
pseudo-effective `ℝ`-divisor on `X` with pull-back `π^*L`, and `G ≥ 0` an `ℝ`-divisor on `Y`
which is `π`-exceptional, `π_* G = 0`. If `N = N_σ(π^*L)`, then `N + G = N_σ(π^*L + G)`: adding
an effective exceptional divisor to a pull-back adds it to the negative part.

Coefficientwise this is `σ_Γ(π^*L + G) = σ_Γ(π^*L) + coeff_Γ(G)` for every prime divisor `Γ`
of `Y`, the numerical order of `π^*L + G` along an exceptional divisor; pseudo-effectivity of
`π^*L + G` holds since `G` is effective.

## Main results

* `Mori.RDivisor.IsSigmaNegativePart.add_of_isRCartierPullback`: `N = N_σ(π^*L)` implies
  `N + G = N_σ(π^*L + G)`.

## Implementation notes

Varieties are over `ℂ`, so `X` and `Y` live in `Scheme.{0}`, with structure morphisms
`sX : X ⟶ Spec ℂ` and `sY : Y ⟶ Spec ℂ`; that `π` is a morphism over `ℂ` is `π ≫ sX = sY`. The
pull-back `π^*L` is a divisor `P` with `Flips.IsRCartierPullback π L P`, and `π_*` is the
birational transform `Mori.RationalMap.transformDivisor` along `π`. Projectivity of `Y` is not a
separate hypothesis: it is part of the pseudo-effectivity of `P`, contained in `N = N_σ(P)`.

## References

* [N. Nakayama, *Zariski-decomposition and abundance*][Nakayama2004], III.1
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RDivisor

/-- **Negative parts and exceptional divisors.** Let `π : Y ⟶ X` be a birational morphism of
smooth projective varieties over `ℂ`, with structure morphisms `sX`, `sY` and `π ≫ sX = sY`,
`L` a pseudo-effective `ℝ`-divisor on `X` with pull-back `P = π^*L`, and `G ≥ 0` an `ℝ`-divisor
on `Y` with `π_* G = 0`. If `N = N_σ(P)`, then `N + G = N_σ(P + G)`. -/
@[mmp "lem_nak_n_sigma_exceptional"]
public theorem IsSigmaNegativePart.add_of_isRCartierPullback {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {sY : Y ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sY] [IsLocallyNoetherian Y]
    [CompactSpace Y] [IsNormal Y] {π : Y ⟶ X} (hπ : π ≫ sX = sY)
    (hπb : IsBirationalMorphism π) {L : RDivisor X} (hL : L.IsPseudoEffectiveOver sX)
    {P : RDivisor Y} (hP : MMP.Flips.IsRCartierPullback π L P) {G : RDivisor Y} (hG : 0 ≤ G)
    (hπG : RationalMap.transformDivisor (X := Y) π.toRationalMap G = 0) {N : RDivisor Y}
    (hN : P.IsSigmaNegativePart sY N) :
    (P + G).IsSigmaNegativePart sY (N + G) := by
  classical
  haveI : IsIntegral Y := (inferInstance : IsVariety ℂ sY).toIsIntegral
  have hY : IsGrothendieckProjective sY := hN.isPseudoEffectiveOver.1
  have hcart : ∀ D : Divisor Y, D.IsCartier :=
    (Divisor.cartier_weil_dictionary_of_isSmoothVariety ℂ sY).1
  have hGC : MMP.Flips.IsCartierCombination G :=
    Helpers_lem_bsl_snc_terminal.isCartierCombination_of_forall_isCartier hcart G
  refine ⟨RDivisor.IsPseudoEffectiveOver.add hN.isPseudoEffectiveOver
    (RDivisor.isPseudoEffectiveOver_of_nonneg _ hY hG), add_nonneg hN.nonneg hG, fun Γ => ?_⟩
  have h1 := hN.ofReal_coeff Γ
  have h2 := DivisorOver.sigma_add_of_isRCartierPullback hY hπ hπb hL hP hG hπG
    (DivisorOver.ofPrimeDivisor ℂ (⟨inferInstance, inferInstance⟩ : IsNormalVariety ℂ sY) Γ)
  have h3 := DivisorOver.ord_ofPrimeDivisor (k := ℂ) (sX := sY)
    (⟨inferInstance, inferInstance⟩ : IsNormalVariety ℂ sY) Γ hGC
  rw [h3, ← h1] at h2
  refine Eq.trans ?_ h2.symm
  have hc : (N + G).coeff Γ = N.coeff Γ + G.coeff Γ := by simp [Finsupp.add_apply]
  rw [hc]
  exact ENNReal.ofReal_add (hN.nonneg Γ) (hG Γ)

end MMP.Mori.RDivisor
