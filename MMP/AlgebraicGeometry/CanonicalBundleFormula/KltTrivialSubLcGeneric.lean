module
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.KltTrivialFibration
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.SubLcOverGenericPoint
public import MMP.AlgebraicGeometry.FunctionField.ProperModelDivisorTransfer
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.LogDiscrepancyLocal
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.RestrictOpenDivisorOver
public import MMP.AlgebraicGeometry.Resolution.Principalization.SimultaneousLogResolution
public import MMP.AlgebraicGeometry.SpreadingOut.CanonicalDivisor
public import MMP.AlgebraicGeometry.Resolution.SNCWeight.Subtraction

/-!
# Klt-trivial fibrations are sub-lc over the generic point of the base

Let `f : (X, B) → Y` be a klt-trivial fibration over a field of characteristic zero, with
canonical divisor `K_X = div_X(Ω)`. Then the pair `(X, B)` is sub-lc over the generic point of
`Y`: there is an open `U ⊆ Y` with `f⁻¹(U)` non-empty such that `(X, B|_{f⁻¹(U)})` is sub-lc
over `U`.

## Main results

* `Flips.IsKltTrivialFibration.isSubLcOverGenericPoint`: a klt-trivial fibration
  `f : (X, B) → Y` is sub-lc over the generic point of `Y`.

## Implementation notes

[Ambro2004] works over `ℂ`; here the base field is an arbitrary field of characteristic zero,
which is what the existence of log resolutions requires. The canonical divisor is `div_X(Ω)` and
the boundary `B` is regarded as an `ℝ`-divisor, as in `Flips.IsKltTrivialFibration`.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry
open scoped WithZero

namespace MMP.Flips

open MMP.Mori

/-- A `ℚ`-Cartier `ℚ`-divisor is an `ℝ`-Cartier combination. -/
private theorem isCartierCombination_of_isQCartier_aux {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] {B : QDivisor X} (hB : B.IsQCartier) :
    IsCartierCombination (QDivisor.toRDivisor B) := by
  obtain ⟨m₀, hm₀, M, hM, hMc⟩ := hB.exists_pos
  have hm₀r : (m₀ : ℝ) ≠ 0 := by exact_mod_cast hm₀.ne'
  have key : QDivisor.toRDivisor B = ∑ j : Fin 1, (m₀ : ℝ)⁻¹ • Divisor.toRDivisor M := by
    ext Γ
    have h1 := congrArg (fun G : QDivisor X => G.coeff Γ) hM
    simp only [Divisor.coeff_toQDivisor, DivisorWithCoeffs.coeff_smul, zsmul_eq_mul,
      Int.cast_natCast] at h1
    have h2 : (M.coeff Γ : ℝ) = m₀ * (B.coeff Γ : ℝ) := by exact_mod_cast h1
    simp only [QDivisor.coeff_toRDivisor, Fin.sum_univ_one, DivisorWithCoeffs.coeff_smul,
      Divisor.coeff_toRDivisor, smul_eq_mul]
    rw [h2]
    field_simp
  exact ⟨1, fun _ => (m₀ : ℝ)⁻¹, fun _ => M, fun _ => hMc, by
    simpa only [toRDivisor_eq_mapCoeffs] using key⟩

/-- Restriction to an open subscheme is additive and compatible with `toRDivisor`. -/
private theorem restrictOpen_toRDivisor_add_aux {Z : Scheme.{u}} (V : Z.Opens) (K : Divisor Z)
    (B : RDivisor Z) :
    DivisorWithCoeffs.restrictOpen V (Divisor.toRDivisor K + B) =
      Divisor.toRDivisor (K.restrictOpen V) + DivisorWithCoeffs.restrictOpen V B := by
  ext P
  simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor,
    DivisorWithCoeffs.coeff_restrictOpen]

/-- The restriction of an `ℝ`-Cartier combination to a dense open subscheme is one. -/
private theorem isCartierCombination_restrictOpen_aux {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] {D : RDivisor X} (h : IsCartierCombination D)
    (V : X.Opens) [Nonempty V] [IsDominant V.ι] :
    IsCartierCombination (DivisorWithCoeffs.restrictOpen V D) := by
  obtain ⟨m, r, L, hL, rfl⟩ := h
  refine ⟨m, r, fun j => (L j).restrictOpen V,
    fun j => Helpers_lem_bcv_model_dlt_lc.isCartier_restrictOpen (hL j) V, ?_⟩
  ext P
  simp only [← toRDivisor_eq_mapCoeffs, coeff_sum_smul_toRDivisor,
    DivisorWithCoeffs.coeff_restrictOpen]

/-- A log discrepancy over a smooth variety with an snc divisor is nonnegative as soon as the
coefficients of the boundary along the snc components containing the centre are `< 1`. -/
private theorem logDiscrepancy_nonneg_of_isSNCDivisor {k : Type u} [Field k] [PerfectField k]
    {Y : Scheme.{u}} (sY : Y ⟶ Spec (.of k)) [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    [CompactSpace Y] [LocallyOfFiniteType sY] (hY : Mori.IsVariety k sY)
    (hsm : IsSmoothScheme sY) {S : Divisor Y} (hS : IsSNCDivisor sY S) {B : RDivisor Y}
    (hBS : ∀ P, B.coeff P ≠ 0 → P ∈ S.support) (ν : ProperDivisorOver k sY) {d : ℕ}
    {K : Divisor Y} {b : ℝ} (hb : IsLogDiscrepancy sY d K B ν.valuation b)
    (hlt : ∀ P ∈ S.support, (ν.center : Set Y) ⊆ P.support → B.coeff P < 1) : 0 ≤ b := by
  obtain ⟨l, n, hbeq, -, hn, -, -⟩ :=
    exists_logDiscrepancy_eq_add_sum_of_isSNCDivisor sY hY hsm hS hBS ν hb
  rw [hbeq]
  refine add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun P hP => ?_)
  by_cases h0 : n P = 0
  · simp [h0]
  · have hc : (ν.center : Set Y) ⊆ P.support := by
      by_contra hc
      exact h0 ((hn P hP).mpr hc)
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith [hlt P hP hc])

/-- A valuation of a field is determined by its comap along a surjective ring map. -/
private theorem valuation_eq_of_comap_eq_aux {K L : Type*} [Field K] [Field L]
    (ψ : K →+* L) (hψ : Function.Surjective ψ) {F G : Valuation L ℤᵐ⁰}
    (h : F.comap ψ = G.comap ψ) : F = G := by
  ext y
  obtain ⟨x, rfl⟩ := hψ y
  exact congrArg (fun w : Valuation K ℤᵐ⁰ => w x) h

/-- The divisorial valuation of a prime divisor `E'` of an open subscheme `V ⊆ Y` is that of its
closure `E` in `Y`, through the identification `k(Y) ≅ k(V)`. -/
private theorem divisorialValuation_primeDivisorMap_aux {Y V : Scheme.{u}} [IsIntegral Y]
    [IsIntegral V] [IsLocallyNoetherian Y] [IsLocallyNoetherian V] [IsNormal Y] [IsNormal V]
    (j : V ⟶ Y) [IsOpenImmersion j] [IsDominant j] (E' : Mori.PrimeDivisor V) :
    Mori.PrimeDivisor.divisorialValuation (OpenWeilRestriction.primeDivisorMap j E') =
      E'.divisorialValuation.comap (functionFieldMap j) := by
  ext g
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  rw [Valuation.comap_apply, Mori.PrimeDivisor.divisorialValuation_eq_exp_neg_ord _ hg,
    Mori.PrimeDivisor.divisorialValuation_eq_exp_neg_ord _ ((map_ne_zero _).2 hg),
    MMP.Positivity.ord_functionFieldMap_of_isIso j E' _
      (OpenWeilRestriction.genericPoint_primeDivisorMap j E').symm]

/-- `E` and `E ∩ f⁻¹(U)` have the same valuation. -/
private theorem valuation_eq_comap_aux {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] (D : ProperDivisorOver k sX) (U : X.Opens)
    [Nonempty U] [IsDominant U.ι] (hY : IsNormalVariety k ((D.f ∣_ U) ≫ U.ι ≫ sX))
    (hf : IsBirationalMorphism (D.f ∣_ U)) (E' : Mori.PrimeDivisor (D.f ⁻¹ᵁ U).toScheme)
    (hE' : OpenWeilRestriction.primeDivisorMap (D.f ⁻¹ᵁ U).ι E' = D.E) :
    D.valuation =
      (DivisorOver.valuation (⟨_, D.f ∣_ U, hY, hf, E'⟩ : DivisorOver k (U.ι ≫ sX))).comap
        (functionFieldMap U.ι) := by
  have := D.isIntegral
  have := D.isNormal
  have := D.isLocallyNoetherian
  have := D.isDominant
  have := hY.1.toIsIntegral
  have := hY.2
  haveI : LocallyOfFiniteType ((D.f ∣_ U) ≫ U.ι ≫ sX) := hY.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian (D.f ⁻¹ᵁ U).toScheme :=
    LocallyOfFiniteType.isLocallyNoetherian ((D.f ∣_ U) ≫ U.ι ≫ sX)
  have : IsDominant (D.f ∣_ U) := hf.isDominant
  haveI : Nonempty (D.f ⁻¹ᵁ U) := ⟨E'.genericPoint⟩
  haveI := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty (D.f ⁻¹ᵁ U)
  ext g
  change D.E.divisorialValuation (functionFieldMap D.f g) =
    E'.divisorialValuation (functionFieldMap (D.f ∣_ U) (functionFieldMap U.ι g))
  rw [MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply,
    MMP.Positivity.DivisorOver.functionFieldMap_congr (morphismRestrict_ι D.f U),
    ← MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply, ← hE',
    divisorialValuation_primeDivisorMap_aux]
  rfl

/-- **Sub-lc over the complement of the images of the non-dominant components.** Let
`μ : X' ⟶ X` be a proper birational morphism from a smooth variety, `G` an snc divisor on `X'`
and `Γ` an `ℝ`-divisor supported on `G` with `K_{X'} + Γ = μ^*(K_X + B)`. If the coefficients of
`Γ` along the components dominating the base are `< 1`, then `(X, B)` is sub-lc over the
complement of the closures of the images of the non-dominating components of `G`. -/
private theorem exists_isSubLcOver_of_resolution {k : Type u} [Field k] [CharZero k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] {Y : Scheme.{u}} [IsIntegral Y] {f : X ⟶ Y}
    [IsDominant f] (hX : IsNormalVariety k sX) {n : ℕ} {Ω : RationalPluriForms sX n 1}
    (hΩ : Ω ≠ 0) (hK : (divisorOfForm Ω).IsCanonicalDivisor sX n) {B : RDivisor X}
    (hKB : IsCartierCombination (Divisor.toRDivisor (divisorOfForm Ω) + B))
    {X' : Scheme.{u}} (μ : X' ⟶ X) [IsProper μ] [IsIntegral X'] [IsLocallyNoetherian X']
    [IsNormal X'] [CompactSpace X'] [LocallyOfFiniteType (μ ≫ sX)]
    (hY' : IsNormalVariety k (μ ≫ sX)) (hμ : IsBirationalMorphism μ)
    (hsm : IsSmoothScheme (μ ≫ sX)) {G : Divisor X'} (hG : IsSNCDivisor (μ ≫ sX) G)
    {Γ : RDivisor X'}
    (hΓ : haveI : IsDominant μ := hμ.isDominant
      IsRCartierPullback μ (Divisor.toRDivisor (divisorOfForm Ω) + B)
        (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX μ Ω)) + Γ))
    (hKY : haveI : IsDominant μ := hμ.isDominant
      (divisorOfForm (pullbackRationalPluriForms sX μ Ω)).IsCanonicalDivisor (μ ≫ sX) n)
    (hΓG : ∀ P, Γ.coeff P ≠ 0 → P ∈ G.support)
    (hlt : ∀ P : Mori.PrimeDivisor X', f (μ P.genericPoint) = genericPoint Y →
      Γ.coeff P < 1) :
    ∃ (U : Y.Opens) (_ : Nonempty (f ⁻¹ᵁ U)),
      IsSubLcOver sX f U n (divisorOfForm Ω) (DivisorWithCoeffs.restrictOpen (f ⁻¹ᵁ U) B) := by
  classical
  haveI : IsDominant μ := hμ.isDominant
  let T : Finset (Mori.PrimeDivisor X') :=
    G.support.filter fun P => f (μ P.genericPoint) ≠ genericPoint Y
  let Z : Set Y := ⋃ P ∈ T, closure {f (μ P.genericPoint)}
  have hZ : IsClosed Z := isClosed_biUnion_finset fun P _ => isClosed_closure
  let U : Y.Opens := ⟨Zᶜ, hZ.isOpen_compl⟩
  have hηU : genericPoint Y ∈ U := by
    intro hmem
    obtain ⟨P, hP, hP'⟩ := Set.mem_iUnion₂.mp hmem
    have h1 : f (μ P.genericPoint) ⤳ genericPoint Y := specializes_iff_mem_closure.mpr hP'
    exact (Finset.mem_filter.mp hP).2 ((h1.antisymm (genericPoint_specializes _)).eq)
  have hne : Nonempty (f ⁻¹ᵁ U) := ⟨⟨genericPoint X, by
    change f (genericPoint X) ∈ U
    rw [map_genericPoint_of_isDominant f]
    exact hηU⟩⟩
  refine ⟨U, hne, ?_⟩
  set V : X.Opens := f ⁻¹ᵁ U
  haveI : IsDominant V.ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty V
  haveI : IsNoetherian X := {}
  haveI : CompactSpace V :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  have hbijV : Function.Bijective (functionFieldMap V.ι) :=
    Helpers_lem_bcv_model_dlt_lc.functionFieldMap_ι_bijective V
  have hKBV : IsCartierCombination (Divisor.toRDivisor (divisorOfForm Ω |>.restrictOpen V) +
      DivisorWithCoeffs.restrictOpen V B) := by
    rw [← restrictOpen_toRDivisor_add_aux]
    exact isCartierCombination_restrictOpen_aux hKB V
  unfold IsSubLcOver
  refine ⟨hX, hK, hKBV, ?_⟩
  intro E hE F hF b hb
  have hcen : E.f E.E.genericPoint ∈ (E.center : Set X) := by
    rw [ProperDivisorOver.center_eq_toDivisorOver_center,
      DivisorOver.center_eq_closure_genericPoint]
    exact subset_closure rfl
  have hU' : ((E.center : Set X) ∩ V).Nonempty := ⟨E.f E.E.genericPoint, hcen, hE⟩
  obtain ⟨hYE, hfE, hpE, E', hE'⟩ := ProperDivisorOver.exists_restrictOpen E V hU'
  have hFval : F = (ProperDivisorOver.mk ⟨_, E.f ∣_ V, hYE, hfE, E'⟩ hpE).valuation :=
    valuation_eq_of_comap_eq_aux (functionFieldMap V.ι) hbijV.2
      (hF.trans (valuation_eq_comap_aux E V hYE hfE E' hE'))
  have hb' := hFval ▸ hb
  have hbE := (ProperDivisorOver.isLogDiscrepancy_restrict_iff hX hK hKB E V hU' hYE hfE E' hE'
    b).mp hb'
  obtain ⟨a, ha, rfl⟩ := hbE
  letI := functionFieldAlgebra sX
  letI := functionFieldAlgebra (μ ≫ sX)
  haveI : AlgebraicGeometry.IsVariety k (μ ≫ sX) := hY'.1
  let ψ : X'.functionField ≃ₐ[k] X.functionField :=
    (functionFieldAlgEquiv sX μ hμ.functionFieldMap_bijective).symm
  have hψ' : ∀ x : X.functionField, ψ (functionFieldMap μ x) = x := fun x =>
    (functionFieldAlgEquiv sX μ hμ.functionFieldMap_bijective).symm_apply_apply x
  have hψ : (ψ : X'.functionField →+* X.functionField).comp (functionFieldMap μ) =
      functionFieldMap (𝟙 X) := by
    ext x
    simp [hψ', functionFieldMap_id_apply]
  obtain ⟨D', hD'v, hD'f⟩ := ProperDivisorOver.exists_valuation_eq_comap_of_isProper
    (s₁ := sX)
    (s₂ := μ ≫ sX) (𝟙 X) μ ψ hψ E
  have hEv : D'.valuation.comap (functionFieldMap μ) = E.valuation := by
    rw [hD'v]
    ext x
    exact congrArg E.valuation (hψ' x)
  rw [← hEv] at ha
  have ha' := (isDiscrepancy_comap_functionFieldMap_iff hX hΩ hK hKB μ hY' hμ hΓ hKY D' a).mp ha
  refine logDiscrepancy_nonneg_of_isSNCDivisor (μ ≫ sX) hY'.1 hsm hG hΓG D'
    (b := 1 + a) ⟨a, ha', rfl⟩ fun P hP hsub => ?_
  have hc : D'.f D'.E.genericPoint ∈ P.support := by
    refine hsub ?_
    rw [ProperDivisorOver.center_eq_toDivisorOver_center,
      DivisorOver.center_eq_closure_genericPoint]
    exact subset_closure rfl
  refine hlt P ?_
  by_contra hne
  have hspec : P.genericPoint ⤳ D'.f D'.E.genericPoint := by
    rw [PrimeDivisor.support_eq_closure] at hc
    exact specializes_iff_mem_closure.mpr hc
  have hspec' : f (μ P.genericPoint) ⤳ f (μ (D'.f D'.E.genericPoint)) :=
    hspec.map (f.continuous.comp μ.continuous)
  have hcU : f (μ (D'.f D'.E.genericPoint)) ∈ U := by
    rw [hD'f]
    exact hE
  have hPU : f (μ P.genericPoint) ∈ U := hspec'.mem_open U.isOpen hcU
  exact hPU (Set.mem_iUnion₂.mpr ⟨P, Finset.mem_filter.mpr ⟨hP, hne⟩, subset_closure rfl⟩)

section Geometry

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsNormal X] [LocallyOfFiniteType sX]

/-- A prime divisor `E` of `Y` that is not exceptional over `X` is the strict transform of a prime
divisor `P` of `X`, and the coefficient of `f⁻¹_* D` along `E` is that of `D` along `P`. -/
private theorem exists_strictTransform_of_not_isExceptional_aux (hX : IsNormalVariety k sX)
    {n : ℕ} (hn : topologicalKrullDim X = n) {Y : Scheme.{u}} (f : Y ⟶ X) [IsProper f]
    (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f) [IsIntegral Y]
    {E : Mori.PrimeDivisor Y} (hE : ¬ IsExceptionalPrimeDivisor sX f E) :
    ∃ P : Mori.PrimeDivisor X,
      ∀ (D : DivisorWithCoeffs ℝ X), birationalInverseTransform f hf D E = D P := by
  have : IsSeparated sX := hX.1.toIsSeparated
  have : IsSeparated (f ≫ sX) := hY.1.toIsSeparated
  have : IsSeparated (X ↘ ⊤_ Scheme) := by
    rw [show (X ↘ ⊤_ Scheme) = sX ≫ (Spec (.of k) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  have : IsSeparated (Y ↘ ⊤_ Scheme) := by
    rw [show (Y ↘ ⊤_ Scheme) = (f ≫ sX) ≫ (Spec (.of k) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  obtain ⟨P, hP, -⟩ := exists_primeDivisor_of_not_isExceptionalPrimeDivisor hX hn f hY hf hE
  refine ⟨P, fun D => ?_⟩
  exact MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq
    (transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY.1 hf hP)
    (fun P' hP' => AlgebraicGeometry.PrimeDivisor.genericPoint_injective
      ((map_genericPoint_eq_of_transformPrimeDivisor_inverse hf hP').symm.trans hP)) D

/-- The pull-back `div_Y(f^*ω)` of a rational top form is a canonical divisor of `Y`. -/
private theorem isCanonicalDivisor_divisorOfForm_pullback_aux [PerfectField k]
    [CompactSpace X] (hX : IsNormalVariety k sX) {n : ℕ} {ω : RationalPluriForms sX n 1}
    (hω : ω ≠ 0) (hK : (divisorOfForm ω).IsCanonicalDivisor sX n) {Y : Scheme.{u}} (f : Y ⟶ X)
    [IsProper f] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    [LocallyOfFiniteType (f ≫ sX)] [IsDominant f] (hY : IsNormalVariety k (f ≫ sX))
    (hf : IsBirationalMorphism f) :
    (divisorOfForm (pullbackRationalPluriForms sX f ω)).IsCanonicalDivisor (f ≫ sX) n := by
  have hn := hK.topologicalKrullDim_eq
  have hd := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX) hn
  have hnY : topologicalKrullDim Y = n := by
    haveI := hX.1
    haveI := hY.1
    exact (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX (f ≫ sX) hf).symm.trans
      hn
  have hσ0 := MMP.Fourfold.SNCWeight.SNCModel.pullbackRationalPluriForms_ne_zero' f
    hf.functionFieldMap_bijective hd hω
  obtain ⟨K₀, hK₀⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isNormalVariety (f ≫ sX) hY hnY
  exact hK₀.of_linearlyEquivalent (by
    simpa using MMP.Positivity.linearlyEquivalent_divisorOfForm_zsmul hY hK₀ hσ0)

/-- At a non-exceptional prime divisor `P` of `Y`, the coefficient of the crepant pull-back `Γ`
of `Θ` is the coefficient of the strict transform of `Θ`. -/
private theorem coeff_crepant_eq_birationalInverseTransform_aux [PerfectField k]
    [CompactSpace X] (hX : IsNormalVariety k sX) {n : ℕ} {ω : RationalPluriForms sX n 1}
    (hω0 : ω ≠ 0) (hK : (divisorOfForm ω).IsCanonicalDivisor sX n) {Θ : RDivisor X}
    (hKΘ : IsCartierCombination (Divisor.toRDivisor (divisorOfForm ω) + Θ)) {Y : Scheme.{u}}
    (f : Y ⟶ X) [IsProper f] (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f)
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    [LocallyOfFiniteType (f ≫ sX)] [IsDominant f] {Γ : RDivisor Y}
    (hΓ : IsRCartierPullback f (Divisor.toRDivisor (divisorOfForm ω) + Θ)
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f ω)) + Γ))
    {P : Mori.PrimeDivisor Y} (hP : ¬ IsExceptionalPrimeDivisor sX f P) :
    Γ.coeff P = (birationalInverseTransform f hf Θ).coeff P := by
  classical
  obtain ⟨Ex, aE, GP', hEx, hGP', -, hform⟩ := discrepancy_formula hX Θ ω hω0 hK hKΘ f hY hf
  have hGG := IsRCartierPullback.eq f hGP' hΓ
  have hPEx : P ∉ Ex := fun h => hP ((hEx P).mp h)
  have hsum0 : (∑ E ∈ Ex, Finsupp.single E (aE E)) P = 0 := by
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun E hE => ?_
    rw [Finsupp.single_apply, if_neg]
    rintro rfl
    exact hPEx hE
  have h := DFunLike.congr_fun hform P
  simp only [Finsupp.add_apply, hsum0, add_zero, hGG] at h
  change Γ P = (birationalInverseTransform f hf Θ) P
  change ((divisorOfForm (pullbackRationalPluriForms sX f ω)) P : ℝ) +
    (birationalInverseTransform f hf Θ) P =
    ((divisorOfForm (pullbackRationalPluriForms sX f ω)) P : ℝ) + Γ P at h
  linarith

end Geometry

/-- **Klt-trivial fibrations are sub-lc over the generic point.** Let `f : (X, B) → Y` be a
klt-trivial fibration over a field `k` of characteristic zero, with top form `Ω` of dimension `n`
and data `(r, φ, D)`. Then `(X, B)` is sub-lc over the generic point of `Y`, the canonical
divisor being `div_X(Ω)`. -/
@[mmp "lem_cbf_klt_trivial_sub_lc"]
public theorem IsKltTrivialFibration.isSubLcOverGenericPoint {k : Type u} [Field k] [CharZero k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)}
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] {f : X ⟶ Y} [IsDominant f] {n : ℕ}
    {Ω : RationalPluriForms sX n 1} {B : QDivisor X} {r : ℕ} {φ : (RationalFunctions X)ˣ}
    {D : QDivisor Y} (h : IsKltTrivialFibration sX sY f n Ω B r φ D) :
    IsSubLcOverGenericPoint sX f n (divisorOfForm Ω) (QDivisor.toRDivisor B) := by
  classical
  obtain ⟨-, hX, -, hΩ, hK, hQC, -, -, -, hdisc, -⟩ := h
  have hKB : IsCartierCombination
      (Divisor.toRDivisor (divisorOfForm Ω) + QDivisor.toRDivisor B) := by
    have := isCartierCombination_of_isQCartier_aux hQC
    simpa only [map_add, QDivisor.toRDivisor_toQDivisor] using this
  refine ⟨hKB, ?_⟩
  let S : Finset (Mori.PrimeDivisor X) := (QDivisor.toRDivisor B).support
  let G₀ : RDivisor X := ∑ P ∈ S, Finsupp.single P (1 : ℝ)
  have hG₀ : ∀ P, G₀ P = if P ∈ S then 1 else 0 := by
    intro P
    simp only [G₀, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
  have hG₀b : IsBoundary G₀ := fun P => by
    change 0 ≤ G₀ P ∧ G₀ P ≤ 1
    rw [hG₀]
    split_ifs <;> norm_num
  obtain ⟨X', μ, hres, hproj⟩ := exists_isLogResolution_isProjectiveMorphism sX hX G₀ hG₀b
  obtain ⟨-, hYvar, hYsm, hfp, hfb, G, -, hGiff, hGsnc⟩ := hres
  haveI := hfp
  haveI : IsNormal X' :=
    isNormal_of_isRegular X' (MMP.Threefold.Resolution.isRegular_of_isSmoothScheme hYsm)
  haveI : IsIntegral X' := hYvar.toIsIntegral
  haveI : LocallyOfFiniteType (μ ≫ sX) := hYvar.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian X' := LocallyOfFiniteType.isLocallyNoetherian (μ ≫ sX)
  haveI : CompactSpace X' := hYvar.toQuasiCompact.compactSpace_of_compactSpace
  haveI : IsDominant μ := hfb.isDominant
  have hY' : IsNormalVariety k (μ ≫ sX) := ⟨hYvar, inferInstance⟩
  have hn := hK.topologicalKrullDim_eq
  have hKY := isCanonicalDivisor_divisorOfForm_pullback_aux hX hΩ hK μ hY' hfb
  obtain ⟨Γ₀, hΓ₀⟩ := (existsUnique_isRCartierPullback μ hKB).exists
  set KY := divisorOfForm (pullbackRationalPluriForms sX μ Ω)
  set Γ : RDivisor X' := Γ₀ - Divisor.toRDivisor KY with hΓdef
  have hΓ : IsRCartierPullback μ
      (Divisor.toRDivisor (divisorOfForm Ω) + QDivisor.toRDivisor B)
      (Divisor.toRDivisor KY + Γ) := by
    simpa only [hΓdef, add_sub_cancel] using hΓ₀
  have hΓG : ∀ P, Γ.coeff P ≠ 0 → P ∈ G.support := by
    intro P hP
    by_cases hex : IsExceptionalPrimeDivisor sX μ P
    · rw [Finsupp.mem_support_iff]
      have := (hGiff P).mpr (Or.inr hex)
      rw [DivisorWithCoeffs.coeff_apply] at this
      rw [this]
      exact one_ne_zero
    · rw [Finsupp.mem_support_iff]
      have h1 := coeff_crepant_eq_birationalInverseTransform_aux hX hΩ hK hKB μ hY' hfb hΓ hex
      obtain ⟨Q, hQ⟩ := exists_strictTransform_of_not_isExceptional_aux hX hn μ hY' hfb hex
      rw [h1, DivisorWithCoeffs.coeff_apply, hQ] at hP
      have hQS : Q ∈ S := Finsupp.mem_support_iff.mpr hP
      have h2 := (hGiff P).mpr (Or.inl (by
        rw [DivisorWithCoeffs.coeff_apply, hQ, hG₀, if_pos hQS]
        exact one_ne_zero))
      rw [DivisorWithCoeffs.coeff_apply] at h2
      rw [h2]
      exact one_ne_zero
  have hKDY : IsCartierCombination (Divisor.toRDivisor KY + Γ) := by
    obtain ⟨m', r', L', L'', hLc, -, hpb, heq⟩ := hΓ
    refine ⟨m', r', L'', fun j => (hpb j).2.isCartier (hLc j), ?_⟩
    rw [heq]
    simp only [toRDivisor_eq_mapCoeffs]
  have hlt : ∀ P : Mori.PrimeDivisor X', f (μ P.genericPoint) = genericPoint Y →
      Γ.coeff P < 1 := by
    intro P hP
    have hσ0 := MMP.Fourfold.SNCWeight.SNCModel.pullbackRationalPluriForms_ne_zero' μ
      hfb.functionFieldMap_bijective
      (toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX) hn) hΩ
    let ER : ProperDivisorOver k (μ ≫ sX) :=
      ⟨DivisorOver.ofPrimeDivisor k hY' P, (inferInstance : IsProper (𝟙 X'))⟩
    have hER : ER.valuation = P.divisorialValuation := Valuation.ext fun φ => by
      change P.divisorialValuation (functionFieldMap (𝟙 X') φ) = _
      rw [functionFieldMap_id_apply]
    have h1 := isDiscrepancy_divisorialValuation hY' _ hσ0 hKY hKDY P
    rw [← hER] at h1
    have h2 := (isDiscrepancy_comap_functionFieldMap_iff hX hΩ hK hKB μ hY' hfb hΓ hKY ER _).mpr
      h1
    let DE : ProperDivisorOver k sX := ProperDivisorOver.mk ⟨X', μ, hY', hfb, P⟩ hfp
    have hDE : DE.valuation = ER.valuation.comap (functionFieldMap μ) := by
      rw [hER]
      exact Valuation.ext fun φ => rfl
    have h3 := hdisc DE hP _ (hDE ▸ h2)
    linarith
  exact exists_isSubLcOver_of_resolution hX hΩ hK hKB μ hY' hfb hYsm hGsnc hΓ hKY hΓG hlt

end MMP.Flips
