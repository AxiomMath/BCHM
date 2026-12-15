module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.OrderAlongDivisor
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrder
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Positivity.Big.AmpleBig
public import MMP.AlgebraicGeometry.Positivity.Big.BigPullback
public import MMP.AlgebraicGeometry.Positivity.PseudoEffective.EffectivePseudoEffective
public import MMP.AlgebraicGeometry.Positivity.AmpleHyperplaneDivisor
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.BirationalPullback
public import MMP.AlgebraicGeometry.Positivity.PseudoEffective.Add
public import MMP.AlgebraicGeometry.Positivity.PseudoEffective.Pullback
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackLinear
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrderBigPerturbation

/-!
# Numerical orders and exceptional divisors

Let `π : Y ⟶ X` be a birational morphism of smooth projective varieties over `ℂ`, `D` a
pseudo-effective `ℝ`-divisor on `X` with pull-back `π^*D`, and `G ≥ 0` an `ℝ`-divisor on `Y`
which is `π`-exceptional, `π_* G = 0`. For every divisor `E` over `Y`, the numerical order of
`π^*D + G` along `E` is `σ_E(π^*D + G) = σ_E(π^*D) + ord_E(G)`, both numerical orders being
computed on `Y`.

## Main results

* `Mori.DivisorOver.sigma_add_of_isRCartierPullback`:
  `σ_E(π^*D + G) = σ_E(π^*D) + ord_E(G)`.

## Implementation notes

Varieties are over `ℂ`, so `X` and `Y` live in `Scheme.{0}`, with structure morphisms
`sX : X ⟶ Spec ℂ` and `sY : Y ⟶ Spec ℂ`; that `π` is a morphism over `ℂ` is `π ≫ sX = sY`, and a
divisor over `Y` is a `Mori.DivisorOver ℂ sY`. Pseudo-effectivity of `D` contains the projectivity
of `X`; projectivity of `Y` is `IsGrothendieckProjective sY`. The pull-back `π^*D` is a divisor `P`
with `Flips.IsRCartierPullback π D P`, and `π_*` is the birational transform
`Mori.RationalMap.transformDivisor` along `π`. On the smooth variety `Y` every `ℝ`-divisor is
`ℝ`-Cartier, so `ord_E(G) ≥ 0` for `G ≥ 0`, and `ENNReal.ofReal` loses nothing.

## References

* N. Nakayama, *Zariski-decomposition and abundance*, MSJ Memoirs 14 (2004), §III.1
-/

open CategoryTheory AlgebraicGeometry

open scoped ENNReal

namespace MMP.Mori.DivisorOver

/-- **Numerical orders and exceptional divisors.** Let `π : Y ⟶ X` be a birational morphism of
smooth projective varieties over `ℂ`, with structure morphisms `sX`, `sY` and `π ≫ sX = sY`,
`D` a pseudo-effective `ℝ`-divisor on `X` with pull-back `P = π^*D`, `G ≥ 0` an `ℝ`-divisor on `Y`
with `π_* G = 0`, and `E` a divisor over `Y`. Then `σ_E(P + G) = σ_E(P) + ord_E(G)`. -/
@[mmp "lem_nak_sigma_exceptional_add"]
public theorem sigma_add_of_isRCartierPullback {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {sY : Y ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sY] [IsLocallyNoetherian Y]
    [CompactSpace Y] [IsNormal Y] (hY : IsGrothendieckProjective sY) {π : Y ⟶ X}
    (hπ : π ≫ sX = sY) (hπb : IsBirationalMorphism π) {D : RDivisor X}
    (hD : D.IsPseudoEffectiveOver sX) {P : RDivisor Y} (hP : MMP.Flips.IsRCartierPullback π D P)
    {G : RDivisor Y} (hG : 0 ≤ G)
    (hπG : RationalMap.transformDivisor (X := Y) π.toRationalMap G = 0)
    (E : DivisorOver ℂ sY) :
    E.sigma (P + G) = E.sigma P + ENNReal.ofReal (E.ord G) := by
  classical
  subst hπ
  haveI : IsIntegral X := (inferInstance : IsVariety ℂ sX).toIsIntegral
  haveI : IsIntegral Y := (inferInstance : IsVariety ℂ (π ≫ sX)).toIsIntegral
  haveI : IsDominant π := hπb.isDominant
  have hX : IsGrothendieckProjective sX := hD.1
  haveI : IsProper (π ≫ sX) := IsProjective.isProper hY
  haveI : IsProper sX := IsProjective.isProper hX
  haveI : IsProper π := IsProper.of_comp π sX
  haveI : IsNormal (Spec (CommRingCat.of ℂ)) :=
    AlgebraicGeometry.isNormal_spec_of_isIntegrallyClosed ℂ
  have hXn : IsNormalVariety ℂ sX := ⟨inferInstance, inferInstance⟩
  have hYn : IsNormalVariety ℂ (π ≫ sX) := ⟨inferInstance, inferInstance⟩
  have hcart : ∀ D : Divisor Y, D.IsCartier :=
    (Divisor.cartier_weil_dictionary_of_isSmoothVariety ℂ (π ≫ sX)).1
  have hCC : ∀ D : RDivisor Y, MMP.Flips.IsCartierCombination D := fun D =>
    (Helpers_lem_bsl_snc_terminal.isCartierCombination_of_forall_isCartier hcart) D
  have hord0 : E.ord (0 : RDivisor Y) = 0 := by
    have := ord_smul_add_smul E (hCC 0) (hCC 0) 1 1
    simp at this
    linarith
  obtain ⟨-, -, H, -, -, hH, -⟩ :=
    MMP.Flips.exists_isRelativelyAmpleCartier_divisorialSheaf_iso_pullback_twistOne sX hX
  have hHamp : MMP.Flips.IsRelativelyAmple sX (Divisor.toRDivisor H) :=
    ⟨1, fun _ => 1, fun _ => H, le_rfl, fun _ => one_pos, fun _ => hH, by simp⟩
  have hHc : MMP.Flips.IsCartierCombination (Divisor.toRDivisor H) :=
    ⟨1, fun _ => 1, fun _ => H, fun _ => hH.1, by simp [MMP.Flips.toRDivisor_eq_mapCoeffs]⟩
  obtain ⟨GH, hGH, -⟩ := MMP.Flips.existsUnique_isRCartierPullback π hHc
  have hBX : (Divisor.toRDivisor H).IsBigOver sX := RDivisor.isBigOver_of_isRelativelyAmple sX hX hHamp
  have hB : GH.IsBigOver (π ≫ sX) :=
    RDivisor.IsBigOver.of_isRCartierPullback hY rfl hπb hBX hGH
  have hPp : P.IsPseudoEffectiveOver (π ≫ sX) :=
    RDivisor.IsPseudoEffectiveOver.of_isRCartierPullback hY rfl hπb hD hP
  have hPG : (P + G).IsPseudoEffectiveOver (π ≫ sX) :=
    RDivisor.IsPseudoEffectiveOver.add hPp (RDivisor.isPseudoEffectiveOver_of_nonneg _ hY hG)
  have t1 := tendsto_asymptoticOrder_add_smul_of_isBigOver E hPp hB
  have t2 := tendsto_asymptoticOrder_add_smul_of_isBigOver E hPG hB
  set E' := MMP.Mori.IsPair.compDivisorOver π hYn hπb E with hE'
  have key : ∀ ε : ℝ, 0 < ε →
      E.asymptoticOrder (P + ε • GH) = E'.asymptoticOrder (1 • D + ε • Divisor.toRDivisor H) ∧
      E.asymptoticOrder (P + G + ε • GH) =
        E'.asymptoticOrder (1 • D + ε • Divisor.toRDivisor H) + ENNReal.ofReal (E.ord G) := by
    intro ε _
    have hlin := MMP.Flips.IsRCartierPullback.smul_add_smul hP hGH 1 ε
    have h0 := asymptoticOrder_add_of_isRCartierPullback hXn hYn hπb hlin
      (le_refl (0 : RDivisor Y)) (hCC 0) (by simp) E
    have h1 := asymptoticOrder_add_of_isRCartierPullback hXn hYn hπb hlin hG (hCC G) hπG E
    rw [hord0] at h0
    simp only [one_smul, ENNReal.ofReal_zero, add_zero] at h0 h1 ⊢
    refine ⟨h0, ?_⟩
    rw [add_right_comm]
    exact h1
  have e1 : Filter.Tendsto (fun ε : ℝ => E'.asymptoticOrder (1 • D + ε • Divisor.toRDivisor H))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (E.sigma P)) :=
    t1.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε => (key ε hε).1)
  have e2 : Filter.Tendsto (fun ε : ℝ => E'.asymptoticOrder (1 • D + ε • Divisor.toRDivisor H) +
      ENNReal.ofReal (E.ord G)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (E.sigma (P + G))) :=
    t2.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε => (key ε hε).2)
  exact tendsto_nhds_unique e2 (e1.add_const _)

end MMP.Mori.DivisorOver
