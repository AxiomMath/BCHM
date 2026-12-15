module
public import MMP.AlgebraicGeometry.Singularities.Dlt.QFactorialKltPerturbation
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepQFactorial
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepDescent
public import MMP.AlgebraicGeometry.Positivity.NefDescent
public import MMP.AlgebraicGeometry.Positivity.NefPullback
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepCommonResolution
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LcModelNoExtractedDivisor

/-!
# Nefness of the scaled adjoint divisor after a step of a minimal model program

Let `X` be a normal variety of dimension `n` with canonical divisor `K_X`, `(X, Δ)` a dlt log
pair, `C` an `ℝ`-divisor on `X`, `t` a real number and `φ : X ⤏ Y` a step of a
`(K_X + Δ)`-minimal model program over `U` with extremal ray `R`, contraction `f : X ⟶ Z`,
`π_Z : Z ⟶ U` and `f_Y : Y ⟶ Z`. If `K_X + Δ + t C` is nef over `U` and `(K_X + Δ + t C) · R = 0`,
then `K_Y + φ_* Δ + t φ_* C` is `ℝ`-Cartier and nef over `U` for every canonical divisor `K_Y` of
`Y`.

## Main results

* `IsMMPStep.isCartierCombination_and_isRelativelyNef_add_smul`: for a step `φ : X ⤏ Y` of a
  `(K_X + Δ)`-minimal model program over `U` with extremal ray `R` on a dlt pair `(X, Δ)`, if
  `K_X + Δ + t C` is nef over `U` and `(K_X + Δ + t C) · R = 0`, then `K_Y + φ_* Δ + t φ_* C` is
  `ℝ`-Cartier and nef over `U`.

## Implementation notes

The structure morphism of `Y` over `U` is `π_Z ∘ f_Y`. The condition `(K_X + Δ + t C) · R = 0`
is given by real numbers `rⱼ` and Cartier divisors `Lⱼ` with `K_X + Δ + t C = ∑ⱼ rⱼ Lⱼ` and
`∑ⱼ rⱼ deg_u 𝒪_X(Lⱼ) = 0` for every curve class `u ∈ R`, where `deg_u` is the degree on `u`. The
varieties are over `ℂ` and in `Scheme.{0}`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

section Aux

/-- Adding a real combination of principal divisors preserves relative nefness. -/
private theorem isRelativelyNef_add_sum_principal {W V : Scheme.{0}}
    {sW : W ⟶ Spec (.of ℂ)} [QuasiCompact sW] [IsLocallyNoetherian W] [IsNormal W]
    [CompactSpace W] {p : W ⟶ V} {M : RDivisor W} (hM : IsRelativelyNef ℂ sW p M) {m : ℕ}
    (c : Fin m → ℝ) (ψ : Fin m → (RationalFunctions W)ˣ) :
    IsRelativelyNef ℂ sW p (M + ∑ i, c i • Divisor.toRDivisor (principalDivisor (ψ i))) := by
  have hcart : ∀ i, (principalDivisor (ψ i)).IsCartier := fun i =>
    Divisor.isCartier_principalDivisor (ψ i)
  have hNc : IsCartierCombination (∑ i, (-c i) • Divisor.toRDivisor (principalDivisor (ψ i))) :=
    ⟨m, fun i => -c i, fun i => principalDivisor (ψ i), hcart, by
      simp_rw [← toRDivisor_eq_mapCoeffs]⟩
  have key := isRelativelyNef_sub_of_eq_zero hM hNc (fun C _ m' r L x hx => by
    have h1 := isRIntersectionNumber_sum_degreeOn ℂ sW C (fun i => -c i)
      (fun i => principalDivisor (ψ i)) hcart
    rw [(IsRIntersectionNumber.eq_and_linear ℂ sW C).1 _ _ _ _ _ _ _ hx h1]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := Divisor.degreeOn_eq_zero_of_linearlyEquivalent sW C.ι C.dim_le (hcart i)
      (Divisor.linearlyEquivalent_principalDivisor_zero (ψ i))
    simp [this])
  convert key using 1
  simp [neg_smul, Finset.sum_neg_distrib]

/-- Subtracting a real combination of principal divisors preserves relative nefness. -/
private theorem isRelativelyNef_sub_sum_principal {W V : Scheme.{0}}
    {sW : W ⟶ Spec (.of ℂ)} [QuasiCompact sW] [IsLocallyNoetherian W] [IsNormal W]
    [CompactSpace W] {p : W ⟶ V} {M : RDivisor W} (hM : IsRelativelyNef ℂ sW p M) {m : ℕ}
    (c : Fin m → ℝ) (ψ : Fin m → (RationalFunctions W)ˣ) :
    IsRelativelyNef ℂ sW p (M - ∑ i, c i • Divisor.toRDivisor (principalDivisor (ψ i))) := by
  have := isRelativelyNef_add_sum_principal hM (fun i => -c i) ψ
  convert this using 1
  simp [neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- The push-forward of divisors commutes with the change of coefficients `ℤ → ℝ`. -/
private theorem transformDivisor_toRDivisor_aux {X' Y' : Scheme.{0}} (φ : X'.RationalMap Y')
    (D : Divisor X') :
    RationalMap.transformDivisor φ (Divisor.toRDivisor D) =
      Divisor.toRDivisor (RationalMap.transformDivisor φ D) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D D' h h' => simp only [map_add, h, h']
  | single P r =>
    have h1 : ∀ (Z : Scheme.{0}) (Q : Mori.PrimeDivisor Z),
        Divisor.toRDivisor (Finsupp.single Q r) = Finsupp.single Q (r : ℝ) := fun Z Q => by
      rw [Divisor.toRDivisor, DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
      exact Finsupp.mapRange_single
    rw [h1, Mori.RationalMap.transformDivisor_single, Mori.RationalMap.transformDivisor_single]
    rcases Mori.RationalMap.transformPrimeDivisor φ P with _ | Q
    · exact (map_zero Divisor.toRDivisor).symm
    · exact (h1 Y' Q).symm

/-- If `φ : X ⤏ Y` satisfies `IsMMPStep` and `Y` is `ℚ`-factorial, then the push-forward along
`φ` of a canonical divisor of `X` is a canonical divisor of `Y`. -/
private theorem isCanonicalDivisor_transformDivisor_step
    {X U Z Y : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    {sZ : Z ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    {π : X ⟶ U} {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
    {R : Set (RelativeNumericalCurveClasses sX π)} {f : X ⟶ Z} {πZ : Z ⟶ U} {fY : Y ⟶ Z}
    {φ : X.RationalMap Y} (hφ : IsMMPStep sX sU sZ sY π n K Δ R f πZ fY φ)
    (hQ : MMP.Fourfold.IsQFactorial sY) {KY : Divisor Y} (hKY : KY.IsCanonicalDivisor sY n)
    {K' : Divisor X} (hK' : K'.IsCanonicalDivisor sX n) :
    Divisor.IsCanonicalDivisor sY n (RationalMap.transformDivisor φ K') := by
  have hc := hφ.isContractionOfExtremalRay
  have hXn : IsNormalVariety ℂ sX := hc.isNormalVariety_source
  have hYn : IsNormalVariety ℂ sY := hφ.isNormalVariety
  have hbc := hφ.isBirationalContractionOver
  obtain ⟨W, p, q, hpq, -, -, hWl, hWnorm, hWc, -⟩ :=
    hφ.exists_isCommonResolution (hQ.isCartierCombination _)
  haveI := hWl
  haveI := hWnorm
  haveI := hWc
  have hWp : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  haveI : IsIntegral W := hWp.1.toIsIntegral
  haveI : IsIntegral Y := hYn.1.toIsIntegral
  haveI : LocallyOfFiniteType sY := hYn.1.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (p ≫ sX) := hWp.1.toLocallyOfFiniteType
  have hss : q ≫ sY = p ≫ sX := hpq.comp_eq_comp
  have hWq : IsNormalVariety ℂ (q ≫ sY) := by rw [hss]; exact hWp
  haveI : LocallyOfFiniteType (q ≫ sY) := hWq.1.toLocallyOfFiniteType
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  have hdimW : topologicalKrullDim W = n := by
    rw [← hK'.topologicalKrullDim_eq]
    haveI := hWp.1
    haveI := hXn.1
    exact (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX (p ≫ sX)
      hpq.isBirationalMorphism_fst).symm
  obtain ⟨K₀, hK₀⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isNormalVariety (p ≫ sX) hWp hdimW
  obtain ⟨KW, hKW, hpKW⟩ :=
    MMP.Fourfold.TerminalChainComparison.Main.exists_isCanonicalDivisor_transformDivisor_eq hXn hWp
      hpq.isBirationalMorphism_fst hK' hK₀
  have hKW' : KW.IsCanonicalDivisor (q ≫ sY) n := by rwa [hss]
  have hq := MMP.Fourfold.TerminalChainComparison.Main.isCanonicalDivisor_transformDivisor hYn hWq
    hpq.isBirationalMorphism_snd hKY hKW'
  have h1 := hpq.transformDivisor_snd_eq hXn hYn hbc (Divisor.toRDivisor KW)
  rw [transformDivisor_toRDivisor_aux, transformDivisor_toRDivisor_aux, hpKW,
    transformDivisor_toRDivisor_aux] at h1
  rw [← Divisor.toRDivisor_injective h1]
  exact hq

end Aux

/-- Let `(X, Δ)` be dlt, `C` an `ℝ`-divisor, `t` a real number and `φ : X ⤏ Y` satisfy
`IsMMPStep` for `K + Δ` over `U`, with extremal ray `R`, contraction `f : X ⟶ Z` and
`f_Y : Y ⟶ Z`. If `K + Δ + t C` is nef over `U` and `(K + Δ + t C) · R = 0`, then for a canonical
divisor `K_Y` of `Y` the divisor `K_Y + φ_* Δ + t φ_* C` is `ℝ`-Cartier and nef over `U` (for
`π_Z ∘ f_Y : Y ⟶ U`). -/
@[mmp "lem_bsl_scaling_step_nef"]
public theorem IsMMPStep.isCartierCombination_and_isRelativelyNef_add_smul
    {X U Z Y : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    {sZ : Z ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    {π : X ⟶ U} {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
    {R : Set (RelativeNumericalCurveClasses sX π)} {f : X ⟶ Z} {πZ : Z ⟶ U} {fY : Y ⟶ Z}
    {φ : X.RationalMap Y} (hφ : IsMMPStep sX sU sZ sY π n K Δ R f πZ fY φ)
    (hΔ : IsDivisoriallyLogTerminal sX Δ) {C : RDivisor X} {t : ℝ}
    (hnef : IsRelativelyNef ℂ sX π (Divisor.toRDivisor K + Δ + t • C))
    (hR : ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X) (hL : ∀ j, (L j).IsCartier),
      Divisor.toRDivisor K + Δ + t • C = ∑ j, r j • Divisor.toRDivisor (L j) ∧
        ∀ u ∈ R,
          ∑ j, r j * (haveI := (hL j).isInvertibleModule_divisorialSheaf
            RelativeNumericalCurveClasses.degree sX π (L j).divisorialSheaf u) = 0)
    {KY : Divisor Y} (hKY : KY.IsCanonicalDivisor sY n) :
    IsCartierCombination (Divisor.toRDivisor KY + RationalMap.transformDivisor φ Δ +
        t • RationalMap.transformDivisor φ C) ∧
      haveI : QuasiCompact sY := quasiCompact_of_compactSpace sY
      IsRelativelyNef ℂ sY (fY ≫ πZ) (Divisor.toRDivisor KY + RationalMap.transformDivisor φ Δ +
        t • RationalMap.transformDivisor φ C) := by
  classical
  have hc := hφ.isContractionOfExtremalRay
  have hXn : IsNormalVariety ℂ sX := hc.isNormalVariety_source
  have hYn : IsNormalVariety ℂ sY := hφ.isNormalVariety
  obtain ⟨hZn, hZp⟩ := hφ.isNormalVariety_and_isProjectiveVariety_target
  have hK : K.IsCanonicalDivisor sX n := hφ.isLogCanonical.2.1
  have hklt := hΔ.isKawamataLogTerminal_sub_smul_roundDown hφ.isQFactorial hK one_pos le_rfl
  have hQY := hφ.isQFactorial_target hklt
  haveI : IsIntegral Y := hYn.1.toIsIntegral
  haveI : LocallyOfFiniteType sY := hYn.1.toLocallyOfFiniteType
  haveI : QuasiCompact sY := quasiCompact_of_compactSpace sY
  refine ⟨hQY.isCartierCombination _, ?_⟩
  haveI : IsIntegral Z := hZn.1.toIsIntegral
  haveI : LocallyOfFiniteType sZ := hZn.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian sZ
  haveI : IsNormal Z := hZn.2
  haveI : QuasiCompact sZ := hZn.1.toQuasiCompact
  haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace sZ
  haveI : IsSeparated sZ := hZn.1.toIsSeparated
  haveI : QuasiCompact sX := hXn.1.toQuasiCompact
  haveI : IsProper f := hc.isContraction.isProper
  haveI : IsProper fY := hφ.isGrothendieckProjective.isProper
  have hsurj : Surjective f := by
    rcases hφ.divisorial_or_flip with ⟨hdiv, -, -⟩ | hflip
    · exact hdiv.isBirationalContraction.surjective_and_isBirational.1
    · exact hflip.isFlip.isSmall_source.surjective_and_isBirational.1
  haveI := hsurj
  have hfs : f ≫ sZ = sX := hc.isContraction.comp_eq
  have hfπ : f ≫ πZ = π := hc.comp_eq
  obtain ⟨D, GX, GY, m, c, χ, ψ, ψY, hGX, hGY, -, -, hG, hφG⟩ :=
    hφ.exists_isRCartierPullback_add_sum_smul_principalDivisor hklt hR
  have hGXnef : IsRelativelyNef ℂ sX π GX := by
    have := isRelativelyNef_sub_sum_principal hnef c ψ
    rwa [← eq_sub_of_add_eq hG.symm] at this
  have hDnef := isRelativelyNef_of_isRCartierPullback_of_surjective f hfs hfπ hGX hGXnef
  have hGYnef : IsRelativelyNef ℂ sY (fY ≫ πZ) GY :=
    IsRCartierPullback.isRelativelyNef_of_isRelativelyNef (h := fY) hφ.comp_eq rfl hGY hDnef
  obtain ⟨ψ0, hψ0⟩ := MMP.Threefold.Mori.linearlyEquivalent_of_isCanonicalDivisor sY hYn hKY
    (isCanonicalDivisor_transformDivisor_step hφ hQY hKY hK)
  have hs : ∀ (a : ℝ) (D' : RDivisor X),
      RationalMap.transformDivisor φ (a • D') = a • RationalMap.transformDivisor φ D' :=
    fun a D' => (RationalMap.transformDivisorₗ ℝ φ).map_smul a D'
  have hT : Divisor.toRDivisor KY + RationalMap.transformDivisor φ Δ +
      t • RationalMap.transformDivisor φ C =
      GY + ∑ i : Fin (m + 1), (Fin.cons (1 : ℝ) c : Fin (m + 1) → ℝ) i •
        Divisor.toRDivisor (principalDivisor
          ((Fin.cons ψ0 ψY : Fin (m + 1) → (RationalFunctions Y)ˣ) i)) := by
    have h1 : Divisor.toRDivisor KY = RationalMap.transformDivisor φ (Divisor.toRDivisor K) +
        Divisor.toRDivisor (principalDivisor ψ0) := by
      rw [transformDivisor_toRDivisor_aux, ← map_add, ← hψ0]
      simp
    rw [map_add, map_add, hs] at hφG
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, one_smul]
    rw [h1]
    calc _ = (RationalMap.transformDivisor φ (Divisor.toRDivisor K) +
          RationalMap.transformDivisor φ Δ + t • RationalMap.transformDivisor φ C) +
          Divisor.toRDivisor (principalDivisor ψ0) := by abel
      _ = _ := by rw [hφG]; abel
  rw [hT]
  exact isRelativelyNef_add_sum_principal hGYnef _ _

end MMP.BCHM
