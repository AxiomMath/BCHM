module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NegativePart
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyDefs
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrderExceptional
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NegativePartExceptional
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.NefNoNegativePart
public import MMP.AlgebraicGeometry.Positivity.NefPseudoEffective
public import MMP.AlgebraicGeometry.Positivity.NefPullback
public import MMP.AlgebraicGeometry.Positivity.BigPullbackBirational

/-!
# The negative part of a nef pull-back plus an exceptional divisor

Let `W` be a smooth projective complex variety, `q : W ⟶ Y` a birational morphism onto a
`ℚ`-factorial normal projective variety `Y`, `M` a nef `ℝ`-Cartier divisor on `Y` and `E ≥ 0` an
`ℝ`-divisor on `W` with `q_* E = 0`. Then `E = N_σ(q^* M + E)`.

For a prime divisor `Γ` of `W` and an ample Cartier divisor `H` on `Y`, the exceptional divisor
`E` contributes exactly its coefficient to the asymptotic order along `Γ`:
`σ_Γ(q^* M + E + ε q^* H) = σ_Γ(q^* M + ε q^* H) + coeff_Γ E` for every `ε > 0`. Letting `ε → 0`
gives `σ_Γ(q^* M + E) = σ_Γ(q^* M) + coeff_Γ E`, and `σ_Γ(q^* M) = 0` since `q^* M` is nef.

## Main results

* `Mori.RDivisor.isSigmaNegativePart_add_of_isRCartierPullback`: `E = N_σ(q^* M + E)`.

## Implementation notes

The varieties live in `Scheme.{0}` over `ℂ`, with structure morphisms `sW` and `sY` and
`q ≫ sY = sW`. Projectivity is `IsGrothendieckProjective`, smoothness of `W` is
`AlgebraicGeometry.IsSmoothVariety ℂ sW`, and `ℚ`-factoriality of `Y` is `Fourfold.IsQFactorial`,
which contains normality of `Y`. Nefness of `M` is `Flips.IsRelativelyNef` relative to `sY` itself;
it contains a presentation of `M` as a real combination of Cartier divisors, so the `ℝ`-Cartier
hypothesis on `M` is not stated separately. The pull-back `q^* M` is an `ℝ`-divisor `qM` with
`Flips.IsRCartierPullback q M qM`, and `q_* E` is the birational transform
`Mori.RationalMap.transformDivisor` along `q`. The morphism `q` is proper, since `sW` is proper and
`sY` separated, so this is not a hypothesis.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RDivisor

/-- A normal projective variety over a field has an ample Cartier divisor. -/
private theorem exists_isRelativelyAmpleCartier_aux {k : Type} [Field k] {X : Scheme.{0}}
    [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    {sX : X ⟶ Spec (.of k)} (hX : IsGrothendieckProjective sX) :
    ∃ H : Divisor X, MMP.Flips.IsRelativelyAmpleCartier sX H := by
  classical
  obtain ⟨⟨L, hL, hrel, -⟩, -⟩ := MMP.Foundations.IsProjective.exists_isRelativelyAmple hX
  haveI := hL
  obtain ⟨H, hHc, ⟨e⟩⟩ := MMP.Mori.exists_isCartier_divisorialSheaf_iso_of_isInvertible L
  refine ⟨H, ?_⟩
  haveI := hHc.isInvertibleModule_divisorialSheaf
  refine ⟨hHc, fun U hU => ?_⟩
  exact (Stacks.RelativeVeryAmple.isAmple_congr _ _
    ((RingedSpaceModuleAdjunction.modulePullback (sX ⁻¹ᵁ U).ι.toLRSHom.toShHom).mapIso e)).mpr
    (hrel.isAmple_preimage sX L U hU)

/-- **The negative part of a nef pull-back plus an exceptional divisor.** Let `W` be a smooth
projective complex variety, `q : W ⟶ Y` a birational morphism onto a `ℚ`-factorial normal
projective variety `Y`, `M` a nef `ℝ`-Cartier divisor on `Y` with pull-back `qM = q^* M`, and
`E ≥ 0` an `ℝ`-divisor on `W` with `q_* E = 0`. Then `E = N_σ(q^* M + E)`. -/
@[mmp "lem_bnv_n_sigma_model"]
public theorem isSigmaNegativePart_add_of_isRCartierPullback {W Y : Scheme.{0}}
    {sW : W ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sW] [IsLocallyNoetherian W] [CompactSpace W]
    [IsNormal W] (hW : IsGrothendieckProjective sW)
    {sY : Y ⟶ Spec (.of ℂ)} [IsLocallyNoetherian Y] [IsNormal Y] [IsVariety ℂ sY] (hY : IsGrothendieckProjective sY) (hYQ : Fourfold.IsQFactorial sY)
    {q : W ⟶ Y} (hq : IsBirationalMorphism q) (hqs : q ≫ sY = sW)
    {M : RDivisor Y} (hM : Flips.IsRelativelyNef ℂ sY sY M)
    {qM : RDivisor W} (hqM : Flips.IsRCartierPullback q M qM)
    {E : RDivisor W} (hE : 0 ≤ E)
    (hqE : RationalMap.transformDivisor (X := W) q.toRationalMap E = 0) :
    IsSigmaNegativePart sW (qM + E) E := by
  classical
  subst hqs
  haveI : IsIntegral Y := (inferInstance : IsVariety ℂ sY).toIsIntegral
  haveI : IsIntegral W := (inferInstance : IsVariety ℂ (q ≫ sY)).toIsIntegral
  haveI : IsDominant q := hq.isDominant
  haveI : IsProper (q ≫ sY) := IsProjective.isProper hW
  haveI : IsProper sY := IsProjective.isProper hY
  haveI : IsProper q := IsProper.of_comp q sY
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  haveI : IsNormal (Spec (CommRingCat.of ℂ)) :=
    AlgebraicGeometry.isNormal_spec_of_isIntegrallyClosed ℂ
  have hXn : IsNormalVariety ℂ sY := ⟨inferInstance, inferInstance⟩
  have hYn : IsNormalVariety ℂ (q ≫ sY) := ⟨inferInstance, inferInstance⟩
  have hnef : Flips.IsRelativelyNef ℂ (q ≫ sY) (q ≫ sY) qM :=
    Flips.IsRCartierPullback.isRelativelyNef_of_isRelativelyNef (πY := q ≫ sY) (πZ := sY)
      rfl rfl hqM hM
  have hN0 : IsSigmaNegativePart (q ≫ sY) qM 0 :=
    isSigmaNegativePart_zero_of_isRelativelyNef hW hnef
  have hPp : qM.IsPseudoEffectiveOver (q ≫ sY) := hN0.isPseudoEffectiveOver
  have hcart : ∀ D : Divisor W, D.IsCartier :=
    (Divisor.cartier_weil_dictionary_of_isSmoothVariety ℂ (q ≫ sY)).1
  have hCC : ∀ D : RDivisor W, MMP.Flips.IsCartierCombination D := fun D =>
    (Helpers_lem_bsl_snc_terminal.isCartierCombination_of_forall_isCartier hcart) D
  obtain ⟨H, hH⟩ := exists_isRelativelyAmpleCartier_aux hY
  have hHamp : MMP.Flips.IsRelativelyAmple sY (Divisor.toRDivisor H) :=
    ⟨1, fun _ => 1, fun _ => H, le_rfl, fun _ => one_pos, fun _ => hH, by simp⟩
  have hHc : MMP.Flips.IsCartierCombination (Divisor.toRDivisor H) :=
    ⟨1, fun _ => 1, fun _ => H, fun _ => hH.1, by simp [MMP.Flips.toRDivisor_eq_mapCoeffs]⟩
  obtain ⟨GH, hGH, -⟩ := MMP.Flips.existsUnique_isRCartierPullback q hHc
  have hBX : (Divisor.toRDivisor H).IsBigOver sY :=
    RDivisor.isBigOver_of_isRelativelyAmple sY hY hHamp
  haveI : IsGrothendieckProjective q := IsProjective.of_comp q sY hW
  have hB : GH.IsBigOver (q ≫ sY) :=
    IsBigOver.comp_of_isRCartierPullback (k := ℂ) (U := Spec (.of ℂ)) (sX := sY)
      this hq hBX hGH
  have hPE : (qM + E).IsPseudoEffectiveOver (q ≫ sY) :=
    RDivisor.IsPseudoEffectiveOver.add hPp (RDivisor.isPseudoEffectiveOver_of_nonneg _ hW hE)
  refine ⟨hPE, hE, fun Γ => ?_⟩
  have h1 := hN0.ofReal_coeff Γ
  set Dv := DivisorOver.ofPrimeDivisor ℂ (⟨inferInstance, inferInstance⟩ : IsNormalVariety ℂ (q ≫ sY)) Γ
    with hDv
  have h3 := DivisorOver.ord_ofPrimeDivisor (k := ℂ) (sX := q ≫ sY)
    (⟨inferInstance, inferInstance⟩ : IsNormalVariety ℂ (q ≫ sY)) Γ (hCC E)
  have hord0 : Dv.ord (0 : RDivisor W) = 0 := by
    have := DivisorOver.ord_smul_add_smul Dv (hCC 0) (hCC 0) 1 1
    simp at this
    linarith
  have t1 := DivisorOver.tendsto_asymptoticOrder_add_smul_of_isBigOver Dv hPp hB
  have t2 := DivisorOver.tendsto_asymptoticOrder_add_smul_of_isBigOver Dv hPE hB
  set Dv' := MMP.Mori.IsPair.compDivisorOver q hYn hq Dv with hDv'
  have key : ∀ ε : ℝ, 0 < ε →
      Dv.asymptoticOrder (qM + ε • GH) =
        Dv'.asymptoticOrder (1 • M + ε • Divisor.toRDivisor H) ∧
      Dv.asymptoticOrder (qM + E + ε • GH) =
        Dv'.asymptoticOrder (1 • M + ε • Divisor.toRDivisor H) +
          ENNReal.ofReal (Dv.ord E) := by
    intro ε _
    have hlin := MMP.Flips.IsRCartierPullback.smul_add_smul hqM hGH 1 ε
    have h0 := DivisorOver.asymptoticOrder_add_of_isRCartierPullback hXn hYn hq hlin
      (le_refl (0 : RDivisor W)) (hCC 0) (by simp) Dv
    have h1 := DivisorOver.asymptoticOrder_add_of_isRCartierPullback hXn hYn hq hlin hE (hCC E) hqE Dv
    rw [hord0] at h0
    simp only [one_smul, ENNReal.ofReal_zero, add_zero] at h0 h1 ⊢
    refine ⟨h0, ?_⟩
    rw [add_right_comm]
    exact h1
  have e1 : Filter.Tendsto
      (fun ε : ℝ => Dv'.asymptoticOrder (1 • M + ε • Divisor.toRDivisor H))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Dv.sigma qM)) :=
    t1.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε => (key ε hε).1)
  have e2 : Filter.Tendsto
      (fun ε : ℝ => Dv'.asymptoticOrder (1 • M + ε • Divisor.toRDivisor H) +
        ENNReal.ofReal (Dv.ord E))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Dv.sigma (qM + E))) :=
    t2.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε => (key ε hε).2)
  have h4 := tendsto_nhds_unique e2 (e1.add_const _)
  rw [h3, ← h1] at h4
  rw [h4]
  simp

end MMP.Mori.RDivisor
