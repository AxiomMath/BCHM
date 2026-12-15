module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Discriminant.Defs
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibration
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.KltTrivialFibration
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.ModuliPart
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.RootCover.NormalizedData
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.Defs
public import MMP.AlgebraicGeometry.Divisor.PreimageDivisor
public import MMP.AlgebraicGeometry.Intersection.Nef
public import MMP.AlgebraicGeometry.Toroidal.SemistableReduction.EquivariantWeakSemistableReduction
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.ModuliPartNef
public import MMP.AlgebraicGeometry.Positivity.Ample.NefDescendsSurjective
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.RootCover.NormalizedDataExists
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.RootCover.NormalProjective
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.RootCover.GenericFibreGeometricallyIntegral
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.RootCover.RootsOfUnityAction
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.RootCover.Finite
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.RootCover.RootFieldIsField
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Discriminant.KltTrivialQDivisor
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibrationVariety
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibrationDominant
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibrationGenericallyFinite
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibrationContraction
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.KltTrivialBaseChange
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.KltTrivialSubLcGeneric
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.InducedModuliPartQDivisor
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Discriminant.InducedQDivisor
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.FiniteBaseChangeDiscriminant
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Discriminant.BirationalPushforward
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Discriminant.CoeffLtOne
public import MMP.AlgebraicGeometry.Divisor.PullbackComponentOrd
public import MMP.AlgebraicGeometry.Divisor.OrderOverIsoLocus
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.FiniteSurjectivePrimeImage
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.FormalSumPullback
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforwardSections
public import MMP.AlgebraicGeometry.Resolution.Surface.PointBlowupCurvePullback
public import MMP.RingTheory.Kaehler.PluriformProduct
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.Uniqueness
public import MMP.AlgebraicGeometry.Singularities.LocalGenerator
public import MMP.AlgebraicGeometry.Geometrically.AlgClosedBaseChange.TopForms
public import MMP.AlgebraicGeometry.MMP.Fourfold.GoodModelFixedParts
import all MMP.AlgebraicGeometry.Divisor.QCartierFiniteDescent
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.Discriminant.ThresholdTransfer
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.KltTrivialBaseChange

/-!
# A semistable root model over a smooth model of the base

Let `f : (X, B) → Y` be a klt-trivial fibration of normal projective complex varieties, with form
`Ω` and data `(r, φ, D)`, such that `a_ℓ(F, X, B) > 0` for every divisor `F` of `k(X)` with
nonempty centre on `X`. Then there exist `θ ∈ k(Y)^×` and normalized data `(b, φ', D')` for `f`
with `D' = D - (1/r) div_Y(θ)`, a smooth projective variety `W` with a projective birational
morphism `σ : W ⟶ Y`, an snc divisor `Σ_W` on `W`, a non-zero rational top form `ω_W` on `W`, a
finite surjective morphism `τ : T ⟶ W` and a semistable root model
`(T, τ^* ω_W, τ ≫ σ, Σ_T, V, h, ρ, ν)` of `f` for the data `(b, φ', D')`, such that, for the
fibration `f_W : (X_W, B_{X_W}) → W` induced by `σ`, with discriminant `B_W` and moduli part `M_W`
with respect to `K_W = div_W(ω_W)`:

* `Σ_T = τ⁻¹(Σ_W)_red`;
* `M_W` and `M_T` are `ℚ`-divisors with `τ^* M_W = M_T`;
* `M_W` is nef;
* `Supp B_W ⊆ Σ_W`, and every coefficient of `B_W` is `< 1`.

## Main results

* `Flips.IsKltTrivialFibration.exists_isSemistableRootModel`: a klt-trivial fibration with positive
  log discrepancies admits normalized data and a semistable root model over a smooth projective
  model `W` of the base, on which the moduli part is nef and the discriminant has snc support and
  coefficients `< 1`.

## Implementation notes

* Normalized data `(b, φ', D')` for `f` are data for which `f` is still a klt-trivial fibration
  (`Flips.IsKltTrivialFibration`) and which are normalized (`Flips.IsNormalizedData`); `div_Y(θ)`
  is `Mori.principalDivisor θ`.
* The condition `a_ℓ(F, X, B) > 0` quantifies over every valuation `F` of `k(X)` and every value
  `b` with `Flips.IsLogDiscrepancy` for `F`; that relation already contains the requirement that
  `F` be a divisor with nonempty centre on `X`.
* `ω_W` is a rational `n_W`-form with `n_W = dim W`, and `τ^* ω_W` is
  `Mori.pullbackRationalPluriForms s_W τ ω_W`, a form for the structure morphism `τ ≫ s_W` of `T`;
  the reduced divisor `τ⁻¹(Σ_W)_red` is `Mori.preimageDivisor τ (Supp Σ_W)`.
* The fibration induced by `α = τ ≫ σ` is part of the semistable root model
  (`Flips.IsSemistableRootModel`), with boundary a `ℚ`-divisor `B_{X_T}`; the fibration induced by
  `σ` is determined up to isomorphism, so the conclusions about it are stated for every
  `f_W : (X_W, B_{X_W}) → W`, with `ν_{X,W} : X_W ⟶ X` and data `(φ_W, D_W)`, satisfying
  `Flips.IsInducedFibration` for the data `(b, φ', D')`. The canonical divisors of `X_T` and `X_W`
  are the divisors of the pull-backs of `Ω`.
* The moduli parts `Flips.moduliPart` are functions on prime divisors; "`τ^* M_W = M_T`" means that
  they are the coefficient functions of `ℚ`-divisors `M_W`, `M_T` with `Mori.QDivisor.IsPullback`,
  and "`M_W` is nef" is `Mori.QDivisor.IsNef` for that `M_W`. `Supp B_W ⊆ Σ_W` reads: every prime
  divisor with nonzero coefficient in `B_W` is a component of `Σ_W`.
* That `σ` is a morphism of `ℂ`-varieties is the equation `σ ≫ s_Y = s_W`. The base field is `ℂ`,
  and all schemes live in `Scheme.{0}`.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
open scoped WithZero

namespace MMP.Flips

open MMP.Mori


section RootModelOverModel

variable {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X]
  [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
  {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
  [CompactSpace Y]
  {f : X ⟶ Y} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : QDivisor X}
  {b : ℕ} {φ : (RationalFunctions X)ˣ} {D : QDivisor Y}

/-- The morphism `Spec k(X)[t]/(t^b - φ) ⟶ X` whose normalization is the root cover. -/
local macro "rmomJ" X:term:max b:term:max φ:term:max : term =>
  `((Spec.map (CommRingCat.ofHom (algebraMap ($X).functionField
      (AdjoinRoot (Polynomial.X ^ $b -
        Polynomial.C (rationalFunctionsEquivFunctionField $X ($φ : RationalFunctions $X)))))) ≫
    ($X).fromSpecStalk (genericPoint $X)))

set_option maxHeartbeats 1000000 in
/-- Properties of the root cover `π : X̃ ⟶ X` of normalized data. -/
private theorem rmom_rootCover (hK : IsKltTrivialFibration sX sY f n Ω B b φ D)
    (hφ : IsNormalizedData f b φ) (hb : 0 < b) (hX : Mori.IsProjectiveVariety ℂ sX) :
    Fact (Irreducible (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))) ∧
      IsNormal (rmomJ X b φ).normalization ∧ IsFinite (rmomJ X b φ).fromNormalization ∧
      Surjective (rmomJ X b φ).fromNormalization ∧
      Mori.IsProjectiveVariety ℂ (((rmomJ X b φ).fromNormalization ≫ f) ≫ sY) ∧
      Surjective ((rmomJ X b φ).fromNormalization ≫ f) ∧
      AlgebraicGeometry.GeometricallyIntegral
        (((rmomJ X b φ).fromNormalization ≫ f).fiberToSpecResidueField (genericPoint Y)) := by
  classical
  letI := functionFieldAlgebra sX
  have hsplit : (Polynomial.X ^ b - 1 : X.functionField[X]).Splits := by
    have := (IsAlgClosed.splits (Polynomial.X ^ b - 1 : ℂ[X])).map
      (algebraMap ℂ X.functionField)
    simpa using this
  have hfield : IsField (AdjoinRoot (Polynomial.X ^ b -
      C (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)))) :=
    IsNormalizedData.isField_adjoinRoot hφ hb hsplit
  have hirr : Irreducible (Polynomial.X ^ b -
      C (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X))) :=
    AdjoinRoot.isField_iff_irreducible.mp hfield
  haveI : Fact (Irreducible (Polynomial.X ^ b -
      C (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)))) := ⟨hirr⟩
  haveI : AlgebraicGeometry.IsVariety ℂ sX := hX.toIsVariety
  obtain ⟨hfin, hsurj, hnorm, -⟩ := isFinite_surjective_isNormal_normalization_adjoinRoot sX
    (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)))
  have hproj := (isNormalVariety_and_isProjectiveVariety_normalization_adjoinRoot sX hX hirr).2
  have hfs : f ≫ sY = sX := hK.1.comp_eq
  have hfsurj : Function.Surjective f := hK.1.surjective
  refine ⟨⟨hirr⟩, hnorm, hfin, ⟨hsurj⟩, ?_, ⟨hfsurj.comp hsurj⟩, ?_⟩
  · rw [Category.assoc, hfs]
    exact hproj
  · exact IsNormalizedData.geometricallyIntegral_fiberToSpecResidueField_normalization sY
      hK.1.isIso_app hφ hb hsplit

/-- The action of `μ_b` on the root cover, over `Y`. -/
private theorem rmom_action (sX : X ⟶ Spec (.of ℂ)) (f : X ⟶ Y) (b : ℕ)
    (φ : (RationalFunctions X)ˣ) :
    ∃ act : rootsOfUnity b ℂ →* Aut (rmomJ X b φ).normalization,
      (∀ g, (act g).asIso = (letI := functionFieldAlgebra sX
        rootCoverAut ℂ X b (rationalFunctionsEquivFunctionField X φ) g)) ∧
      ∀ g, (act g).asIso.hom ≫ (rmomJ X b φ).fromNormalization ≫ f =
        (rmomJ X b φ).fromNormalization ≫ f := by
  letI := functionFieldAlgebra sX
  refine ⟨MonoidHom.mk' (fun g => Aut.of
      (rootCoverAut ℂ X b (rationalFunctionsEquivFunctionField X φ) g)) ?_, fun g => rfl,
    fun g => ?_⟩
  · intro g g'
    exact Aut.ext (rootCoverAut_mul ℂ X b _ g g').symm
  · show (rootCoverAut ℂ X b (rationalFunctionsEquivFunctionField X φ) g).hom ≫ _ ≫ f = _
    rw [← Category.assoc]
    congr 1
    dsimp only [rootCoverAut]
    rw [Scheme.Hom.normalizationDesc_comp]

/-- The discriminant of `f` is a `ℚ`-divisor with proper support. -/
private theorem rmom_badLocus (hK : IsKltTrivialFibration sX sY f n Ω B b φ D) :
    ∃ BY : QDivisor Y, (∀ P : Mori.PrimeDivisor Y,
      discriminant sX f n (divisorOfForm Ω) (QDivisor.toRDivisor B) P = (BY.coeff P : ℝ)) ∧
      BY.supp ≠ ⊤ := by
  obtain ⟨BY, hBY⟩ := hK.exists_qDivisor_discriminant_eq
  refine ⟨BY, hBY, fun htop => ?_⟩
  have hZ : (Set.univ : Set Y) ∈ irreducibleComponents Y := by
    simp [irreducibleComponents_eq_singleton]
  have := notMem_supp_of_isDominant (𝟙 Y) BY ⟨Set.univ, hZ⟩
  rw [htop] at this
  exact this trivial

/-- Instances carried by a smooth projective variety. -/
private theorem rmom_varietyFacts {W : Scheme.{0}} {sW : W ⟶ Spec (.of ℂ)}
    (hW : Mori.IsProjectiveVariety ℂ sW) (hsm : IsSmoothScheme sW) :
    IsIntegral W ∧ IsLocallyNoetherian W ∧ IsNormal W ∧ CompactSpace W ∧
      LocallyOfFiniteType sW ∧ QuasiCompact sW ∧ IsNormalVariety ℂ sW := by
  haveI : AlgebraicGeometry.IsVariety ℂ sW := hW.toIsVariety
  obtain ⟨h1, h2⟩ := MMP.Threefold.Resolution.isLocallyNoetherian_and_isNormal_of_isSmoothScheme hsm
  exact ⟨inferInstance, h1, h2, QuasiCompact.compactSpace_of_compactSpace sW, inferInstance,
    inferInstance, ⟨inferInstance, h2⟩⟩

/-- A birational morphism of varieties preserves the dimension. -/
private theorem rmom_dim_eq_of_birational {W : Scheme.{0}} [IsIntegral W] {sW : W ⟶ Spec (.of ℂ)}
    [LocallyOfFiniteType sW] {σ : W ⟶ Y} (hσs : σ ≫ sY = sW) [LocallyOfFiniteType sY]
    (hσ : IsBirationalMorphism σ) :
    topologicalKrullDim W = topologicalKrullDim Y := by
  subst hσs
  haveI : IsDominant σ := hσ.isDominant
  rw [MMP.Fourfold.topologicalKrullDim_eq_toNat_trdeg (σ ≫ sY),
    MMP.Fourfold.topologicalKrullDim_eq_toNat_trdeg sY,
    MMP.Mori.trdeg_functionField_eq_of_bijective sY σ hσ.functionFieldMap_bijective]

/-- A non-zero rational top form. -/
private theorem rmom_exists_form {W : Scheme.{0}} {sW : W ⟶ Spec (.of ℂ)} [IsIntegral W]
    [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W] [LocallyOfFiniteType sW]
    (hW : IsNormalVariety ℂ sW) {m : ℕ} (hm : topologicalKrullDim W = m) :
    ∃ ω : RationalPluriForms sW m 1, ω ≠ 0 := by
  obtain ⟨bb⟩ := MMP.Positivity.exists_basis_topForms hW hm
  exact ⟨ZTensorPower.basis bb 1 (), (ZTensorPower.basis bb 1).ne_zero ()⟩

/-- The main component of the weak semistable reduction is an irreducible component of
`X̃ ×_Y T` dominating `T`, onto which `V` is birational, and `ρ` is dominant. -/
private theorem rmom_mainComponent {Xt T V : Scheme.{0}} [IrreducibleSpace Xt] (ft : Xt ⟶ Y)
    [IsDominant ft] (α : T ⟶ Y) [IsDominant α] [IrreducibleSpace T] [IrreducibleSpace V]
    (ρ : V ⟶ Xt) (h : V ⟶ T) [Surjective h] (hρ : ρ ≫ ft = h ≫ α)
    (μ : V ⟶ (MMP.baseChangeMainComponent ft α).subscheme)
    (hμ1 : μ ≫ (MMP.baseChangeMainComponent ft α).subschemeι ≫ pullback.fst ft α = ρ)
    (hμ2 : μ ≫ (MMP.baseChangeMainComponent ft α).subschemeι ≫ pullback.snd ft α = h)
    (hμ : Mori.IsBirationalMorphism μ) :
    IsDominant ρ ∧
    ∃ (Z : Set ↥(pullback ft α)) (hZ : Z ∈ irreducibleComponents _),
      Dense (pullback.snd ft α '' Z) ∧
      ∃ ℓ : V ⟶ (Scheme.IdealSheafData.vanishingIdeal
          ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩).subscheme,
        ℓ ≫ Scheme.IdealSheafData.subschemeι _ = pullback.lift ρ h hρ ∧
        IsBirationalMorphism ℓ := by
  let I := MMP.baseChangeMainComponent ft α
  let Z : Set ↥(pullback ft α) := closure ((pullback.snd ft α) ⁻¹' {genericPoint T})
  have hZc : IsClosed Z := isClosed_closure
  have hrange : Set.range I.subschemeι = Z := by
    exact (Scheme.IdealSheafData.range_subschemeι I).trans
      (Scheme.IdealSheafData.coe_support_vanishingIdeal _)
  have key : ∀ {A : Type} {B : Type} [TopologicalSpace A] [TopologicalSpace B]
      [IrreducibleSpace A] [QuasiSober A] [T0Space B] (g : A → B) (hc : Continuous g)
      (hd : DenseRange g), IsGenericPoint (g (genericPoint A)) (Set.univ : Set B) := by
    intro A B _ _ _ _ _ g hc hd
    have := (genericPoint_spec A).image hc
    rw [Set.image_univ, hd.closure_range] at this
    exact this
  have h1 : ft (genericPoint Xt) = α (genericPoint T) :=
    (key ft ft.continuous IsDominant.denseRange).eq (key α α.continuous IsDominant.denseRange)
  obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback (f := ft) (g := α)
    (genericPoint Xt) (genericPoint T) h1
  have hzZ : z ∈ Z := subset_closure (by simp [hz2])
  have hμd : IsDominant μ := Mori.IsBirationalMorphism.isDominant hμ
  refine ⟨?_, Z, ?_, ?_, μ, ?_, hμ⟩
  · obtain ⟨w, hw⟩ : z ∈ Set.range I.subschemeι := hrange ▸ hzZ
    have hdom : IsDominant (I.subschemeι ≫ pullback.fst ft α) := by
      refine ⟨?_⟩
      rw [DenseRange, dense_iff_closure_eq]
      have hsub : ({genericPoint Xt} : Set Xt) ⊆ Set.range (I.subschemeι ≫ pullback.fst ft α) :=
        Set.singleton_subset_iff.2 ⟨w, by rw [Scheme.Hom.comp_apply, hw, hz1]⟩
      have := closure_mono hsub
      rw [(genericPoint_spec Xt).def] at this
      exact Set.eq_univ_of_univ_subset this
    have : IsDominant (μ ≫ (I.subschemeι ≫ pullback.fst ft α)) := inferInstance
    rw [← hμ1]
    exact this
  · have hZeq : Z = closure (Set.range (μ ≫ I.subschemeι)) := by
      apply le_antisymm
      · rw [← hrange]
        intro x hx
        obtain ⟨y, rfl⟩ := hx
        have hy : y ∈ closure (Set.range μ) := by
          rw [IsDominant.denseRange.closure_range]; trivial
        have := image_closure_subset_closure_image (f := I.subschemeι) I.subschemeι.continuous
          ⟨y, hy, rfl⟩
        rwa [← Set.range_comp] at this
      · refine closure_minimal ?_ hZc
        rintro _ ⟨v, rfl⟩
        rw [← hrange]; exact ⟨μ v, rfl⟩
    have hirr : IsIrreducible Z := by
      rw [hZeq]
      rw [← Set.image_univ]
      exact ((IrreducibleSpace.isIrreducible_univ V).image _
        (μ ≫ I.subschemeι).continuous.continuousOn).closure
    refine ⟨hirr, fun Z' hZ' hZZ' => ?_⟩
    have hcl := hZ'.closure
    have hgen := hZ'.isGenericPoint_genericPoint_closure
    have hsp : hZ'.genericPoint ⤳ z := hgen.specializes (subset_closure (hZZ' hzZ))
    have hsp2 : pullback.snd ft α hZ'.genericPoint ⤳ genericPoint T := by
      rw [← hz2]; exact hsp.map (pullback.snd ft α).continuous
    have heq : pullback.snd ft α hZ'.genericPoint = genericPoint T :=
      (hsp2.antisymm ((genericPoint_spec T).specializes (Set.mem_univ _))).eq
    have hmem : hZ'.genericPoint ∈ Z := subset_closure (by simp [heq])
    calc Z' ⊆ closure Z' := subset_closure
      _ = closure {hZ'.genericPoint} := hgen.def.symm
      _ ⊆ Z := closure_minimal (Set.singleton_subset_iff.2 hmem) hZc
  · have : genericPoint T ∈ pullback.snd ft α '' Z := ⟨z, hzZ, hz2⟩
    refine Dense.mono (s₁ := {genericPoint T}) (Set.singleton_subset_iff.2 this) ?_
    rw [dense_iff_closure_eq, (genericPoint_spec T).def]
  · apply pullback.hom_ext
    · simp only [pullback.lift_fst]; exact (Category.assoc _ _ _).trans hμ1
    · simp only [pullback.lift_snd]; exact (Category.assoc _ _ _).trans hμ2

/-- The pull-back of a `ℚ`-Cartier `ℚ`-divisor is an `ℝ`-Cartier pull-back. -/
private theorem rmomIND_isRCartierPullback_pullback {X Y : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] {f : Y ⟶ X}
    {D : QDivisor X} (hDq : D.IsQCartier) (hB : ∀ Z, f (componentGenericPoint Y Z) ∉ D.supp) :
    MMP.Flips.IsRCartierPullback f (QDivisor.toRDivisor D)
      (QDivisor.toRDivisor (D.pullback hDq hB)) := by
  have hG := QDivisor.isPullback_pullback hDq hB
  have hm := QDivisor.cartierIndex_pos hDq
  obtain ⟨D₀, hD₀, hD₀c⟩ := QDivisor.isCartierDivisor_cartierIndex_smul hDq
  obtain ⟨D₀', hD₀', hp⟩ := hG _ hm D₀ hD₀ hD₀c
  have hmR : ((D.cartierIndex hDq : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  refine ⟨1, fun _ => ((D.cartierIndex hDq : ℕ) : ℝ)⁻¹, fun _ => D₀, fun _ => D₀',
    fun _ => hD₀c, ?_, fun _ => ⟨_, hp⟩, ?_⟩
  · rw [Fin.sum_univ_one]
    ext P
    have := congrArg (fun T : QDivisor X => T.coeff P) hD₀
    simp only [Divisor.coeff_toQDivisor, DivisorWithCoeffs.coeff_smul, zsmul_eq_mul,
      Int.cast_natCast] at this
    simp only [QDivisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_smul, Divisor.coeff_toRDivisor,
      smul_eq_mul]
    rw [show ((D₀.coeff P : ℤ) : ℝ) = (((D₀.coeff P : ℤ) : ℚ) : ℝ) by push_cast; rfl, this]
    push_cast
    field_simp
  · rw [Fin.sum_univ_one]
    ext P
    have := congrArg (fun T : QDivisor Y => T.coeff P) hD₀'
    simp only [Divisor.coeff_toQDivisor, DivisorWithCoeffs.coeff_smul, zsmul_eq_mul,
      Int.cast_natCast] at this
    simp only [QDivisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_smul, Divisor.coeff_toRDivisor,
      smul_eq_mul]
    rw [show ((D₀'.coeff P : ℤ) : ℝ) = (((D₀'.coeff P : ℤ) : ℚ) : ℝ) by push_cast; rfl, this]
    push_cast
    field_simp

/-- The fibration induced by a dominant morphism of finite type from a variety exists. -/
private theorem rmomIND_exists_of_lft (hK : IsKltTrivialFibration sX sY f n Ω B b φ D)
    {T : Scheme.{0}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T]
    {sT : T ⟶ Spec (.of ℂ)} (hT : Mori.IsVariety ℂ sT) (α : T ⟶ Y) [IsDominant α]
    [LocallyOfFiniteType α] :
    ∃ (XT : Scheme.{0}) (_ : IsIntegral XT) (_ : IsLocallyNoetherian XT) (_ : IsNormal XT)
      (_ : CompactSpace XT) (νT : XT ⟶ X) (_ : IsDominant νT)
      (_ : LocallyOfFiniteType (νT ≫ sX)) (fT : XT ⟶ T) (BXT : QDivisor XT)
      (φT : (RationalFunctions XT)ˣ) (DT : QDivisor T),
      IsInducedFibration sX f α n Ω (QDivisor.toRDivisor B) φ D νT fT
        (QDivisor.toRDivisor BXT) φT DT := by
  obtain ⟨hf, -, -, -, -, hPq, -, hDq, -⟩ := hK
  have hZv := IsContraction.isVariety_subscheme_vanishingIdeal_closure_range hf hT α
  set g : pullback f (T.fromSpecStalk (genericPoint T) ≫ α) ⟶ pullback f α :=
    pullback.map _ _ _ _ (𝟙 X) (T.fromSpecStalk (genericPoint T)) (𝟙 Y) (by simp) (by simp)
    with hg
  set Z := Scheme.IdealSheafData.vanishingIdeal
    (⟨closure (Set.range g), isClosed_closure⟩ : TopologicalSpace.Closeds _) with hZ
  set Zs := Z.subscheme with hZs
  haveI hZi : IsIntegral Zs := hZv.toIsIntegral
  letI : Zs.Over (Spec (.of ℂ)) := ⟨Z.subschemeι ≫ pullback.snd f α ≫ sT⟩
  haveI : MMP.Intersection.IsIntegralAlgebraicScheme ℂ Zs :=
    { locallyOfFiniteType := hZv.toLocallyOfFiniteType
      quasiCompact := hZv.toQuasiCompact }
  obtain ⟨⟨hXn, -⟩, hfin, hbir⟩ :=
    MMP.Intersection.Scheme.isNormalVariety_integralNormalization_and_isFinite_and_isBirational
      ℂ Zs
  letI : (MMP.Intersection.Scheme.integralNormalization Zs).Over (Spec (.of ℂ)) :=
      ⟨MMP.Intersection.Scheme.fromIntegralNormalization Zs ≫ Zs ↘ Spec (.of ℂ)⟩
  haveI hi : IsIntegral (MMP.Intersection.Scheme.integralNormalization Zs) := hXn.toIsIntegral
  haveI hl : LocallyOfFiniteType
      (MMP.Intersection.Scheme.fromIntegralNormalization Zs ≫ Zs ↘ Spec (.of ℂ)) :=
    hXn.locallyOfFiniteType
  haveI hq : QuasiCompact
      (MMP.Intersection.Scheme.fromIntegralNormalization Zs ≫ Zs ↘ Spec (.of ℂ)) :=
    hXn.quasiCompact
  haveI hn : IsNormal (MMP.Intersection.Scheme.integralNormalization Zs) :=
    isNormal_normalization_of_isField (Field.toIsField _) _
  haveI hln : IsLocallyNoetherian (MMP.Intersection.Scheme.integralNormalization Zs) :=
    LocallyOfFiniteType.isLocallyNoetherian
      (MMP.Intersection.Scheme.fromIntegralNormalization Zs ≫ Zs ↘ Spec (.of ℂ))
  haveI hc : CompactSpace (MMP.Intersection.Scheme.integralNormalization Zs) :=
    QuasiCompact.compactSpace_of_compactSpace
      (MMP.Intersection.Scheme.fromIntegralNormalization Zs ≫ Zs ↘ Spec (.of ℂ))
  haveI hj : IsDominant (MMP.Intersection.Scheme.fromIntegralNormalization Zs) :=
    IsBirational.isDominant hbir
  haveI : IsFinite (MMP.Intersection.Scheme.fromIntegralNormalization Zs) := hfin
  haveI : IsDominant (Z.subschemeι ≫ pullback.fst f α) :=
    isDominant_subschemeι_comp_pullback_fst f α
  set νT : MMP.Intersection.Scheme.integralNormalization Zs ⟶ X :=
    (Zs.fromSpecStalk (genericPoint Zs)).fromNormalization ≫ Z.subschemeι ≫ pullback.fst f α
    with hνT
  haveI hνd : IsDominant νT :=
    inferInstanceAs (IsDominant (MMP.Intersection.Scheme.fromIntegralNormalization Zs ≫
      Z.subschemeι ≫ pullback.fst f α))
  haveI hνl : LocallyOfFiniteType (νT ≫ sX) :=
    inferInstanceAs (LocallyOfFiniteType ((MMP.Intersection.Scheme.fromIntegralNormalization Zs ≫
      Z.subschemeι ≫ pullback.fst f α) ≫ sX))
  set P : QDivisor X := Divisor.toQDivisor (divisorOfForm Ω) + B with hP
  have hPs : ∀ W, νT (componentGenericPoint _ W) ∉ P.supp :=
    notMem_supp_of_isDominant νT P
  have hDs : ∀ W, α (componentGenericPoint T W) ∉ D.supp :=
    notMem_supp_of_isDominant α D
  refine ⟨_, hi, hln, hn, hc, νT, hνd, hνl,
    (Zs.fromSpecStalk (genericPoint Zs)).fromNormalization ≫ Z.subschemeι ≫ pullback.snd f α,
    P.pullback hPq hPs - Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX νT Ω)),
    _, D.pullback hDq hDs, hZi, Iso.refl _, (Category.id_comp _).symm,
    (Category.id_comp _).symm, ?_, rfl, hDs,
    QDivisor.isPullback_pullback hDq hDs⟩
  have h := rmomIND_isRCartierPullback_pullback hPq hPs
  have e1 : QDivisor.toRDivisor P =
      Divisor.toRDivisor (divisorOfForm Ω) + QDivisor.toRDivisor B := by
    rw [hP, map_add, QDivisor.toRDivisor_toQDivisor]
  rw [e1] at h
  convert h using 2
  rw [map_sub, QDivisor.toRDivisor_toQDivisor, add_sub_cancel]

/-- A morphism is a local isomorphism at every point mapping into its biregular locus. -/
private theorem rmomSUPP_isIso_stalkMap {A B : Scheme.{0}} (g : A ⟶ B) {x : A}
    (hx : g x ∈ Mori.biregularLocus g) : IsIso (g.stalkMap x) := by
  have : IsIso (g ∣_ Mori.biregularLocus g) := Mori.isBiregular_biregularLocus g
  exact ((MorphismProperty.isomorphisms CommRingCat).arrow_mk_iso_iff
    (morphismRestrictStalkMap g (Mori.biregularLocus g) ⟨x, hx⟩)).mp
    (((isIso_iff_isIso_stalkMap _).mp this).2 ⟨x, hx⟩)

/-- A prime divisor whose generic point lies on a prime divisor `P` is `P`. -/
private theorem rmomSUPP_primeDivisor_eq {A : Scheme.{0}}
    {E P : Mori.PrimeDivisor A} (hE : E.genericPoint ∈ P.support) : E = P := by
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hE
  have hle : E.genericPoint ≤ P.genericPoint := specializes_iff_mem_closure.mpr hE
  by_contra hne
  have hlt : E.genericPoint < P.genericPoint := lt_of_le_not_ge hle fun h =>
    hne (AlgebraicGeometry.PrimeDivisor.genericPoint_injective
      (Specializes.antisymm (show E.genericPoint ⤳ P.genericPoint from h)
        (show P.genericPoint ⤳ E.genericPoint from hle)).eq)
  have h2 := Order.coheight_add_one_le hlt
  rw [MMP.Mori.PrimeDivisor.coheight_genericPoint,
    MMP.Mori.PrimeDivisor.coheight_genericPoint] at h2
  exact absurd h2 (by decide)

/-- The generic point of a prime divisor lies on it. -/
private theorem rmomSUPP_genericPoint_mem_support {A : Scheme.{0}} (E : Mori.PrimeDivisor A) :
    E.genericPoint ∈ E.support := by
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
  exact subset_closure rfl

/-- The support of the discriminant on `W` lies in `Σ_W`. -/
private theorem rmom_supp (hK : IsKltTrivialFibration sX sY f n Ω B b φ D)
    {BY : QDivisor Y}
    (hBY : ∀ P : Mori.PrimeDivisor Y,
      discriminant sX f n (divisorOfForm Ω) (QDivisor.toRDivisor B) P = (BY.coeff P : ℝ))
    {W : Scheme.{0}} {sW : W ⟶ Spec (.of ℂ)} [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W]
    (hW : IsNormalVariety ℂ sW) {σ : W ⟶ Y} (hσs : σ ≫ sY = sW) [IsProper σ]
    (hσ : IsBirationalMorphism σ) {SW : Divisor W}
    (hσZ : σ ⁻¹' (BY.supp : Set Y) ⊆ SW.supp) (hσEx : (Mori.exceptionalSet σ : Set W) ⊆ SW.supp)
    {XW : Scheme.{0}} [IsIntegral XW] [IsLocallyNoetherian XW] [IsNormal XW]
    [CompactSpace XW] {νW : XW ⟶ X} [IsDominant νW] [LocallyOfFiniteType (νW ≫ sX)]
    {fW : XW ⟶ W} {BXW : QDivisor XW} {φW : (RationalFunctions XW)ˣ} {DW : QDivisor W}
    (hind : IsInducedFibration sX f σ n Ω (QDivisor.toRDivisor B) φ D νW fW
      (QDivisor.toRDivisor BXW) φW DW)
    (P : Mori.PrimeDivisor W)
    (hP : discriminant (νW ≫ sX) fW n (divisorOfForm (pullbackRationalPluriForms sX νW Ω))
      (QDivisor.toRDivisor BXW) P ≠ 0) :
    P ∈ SW.support := by
  classical
  haveI hσd : IsDominant σ := hσ.isDominant
  have hY : IsNormalVariety ℂ sY := hK.2.2.1
  have hα : letI := functionFieldMapAlgebra σ
      Module.Finite Y.functionField W.functionField := by
    letI := functionFieldMapAlgebra σ
    have hs : Function.Surjective (Algebra.linearMap Y.functionField W.functionField) :=
      hσ.functionFieldMap_bijective.2
    exact Module.Finite.of_surjective (Algebra.linearMap Y.functionField W.functionField) hs
  obtain ⟨BW, hBW⟩ := hK.exists_qDivisor_discriminant_eq_of_isInducedFibration hW hσs hα hind
  have htr := hK.transformDivisor_eq_of_isInducedFibration hW hσs hσ hind hBW hBY
  have hBWP : BW.coeff P ≠ 0 := by
    intro h0
    apply hP
    rw [hBW P, h0]
    simp
  by_contra hPS
  have hη : P.genericPoint ∉ SW.supp := by
    intro h
    obtain ⟨E, hE, hmem⟩ := DivisorWithCoeffs.mem_supp_iff.mp h
    rw [← rmomSUPP_primeDivisor_eq hmem] at hE
    exact hPS (Finsupp.mem_support_iff.mpr hE)
  have hreg : σ P.genericPoint ∈ Mori.biregularLocus σ := by
    by_contra h
    exact hη (hσEx (Mori.mem_exceptionalSet.mpr h))
  haveI hisoP : IsIso (σ.stalkMap P.genericPoint) := rmomSUPP_isIso_stalkMap σ hreg
  have hco : Order.coheight (σ P.genericPoint) = 1 := by
    have h1 : ringKrullDim (W.presheaf.stalk P.genericPoint) =
        ringKrullDim (Y.presheaf.stalk (σ P.genericPoint)) :=
      (ringKrullDim_eq_of_ringEquiv
        (asIso (σ.stalkMap P.genericPoint)).commRingCatIsoToRingEquiv).symm
    rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight,
      P.coheight_genericPoint] at h1
    exact_mod_cast h1.symm
  set PY := AlgebraicGeometry.PrimeDivisor.ofCoheightOne (σ P.genericPoint) hco
  have hPY : PY.genericPoint = σ P.genericPoint :=
    AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ hco
  have hWn : IsNormalVariety ℂ (σ ≫ sY) := hσs ▸ hW
  obtain ⟨E, hE, hisoE, htrE⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply hY hWn hσ PY
  haveI := hisoE
  have : IsSeparated σ := inferInstance
  have hdvr := MMP.Mori.PrimeDivisor.isDiscreteValuationRing_localRing (PY : Mori.PrimeDivisor Y)
  haveI : ValuationRing (Y.presheaf.stalk (σ P.genericPoint)) := by
    rw [← hPY]; infer_instance
  have hEP : P.genericPoint = E.genericPoint :=
    MMP.Positivity.eq_of_isIso_stalkMap σ hσ.functionFieldMap_bijective
      (x₁ := P.genericPoint) (x₂ := E.genericPoint) (hE.trans hPY)
  have hEP' : E = P := AlgebraicGeometry.PrimeDivisor.genericPoint_injective hEP.symm
  have hcoef : BY.coeff PY ≠ 0 := by
    rw [← htr, DivisorWithCoeffs.coeff_apply, htrE, hEP']
    exact hBWP
  have hmemY : σ P.genericPoint ∈ BY.supp :=
    DivisorWithCoeffs.mem_supp_iff.mpr ⟨PY, hcoef, hPY ▸ rmomSUPP_genericPoint_mem_support PY⟩
  exact hη (hσZ hmemY)

/-- The `Classical.epsilon`-chosen rational function of order one along `P` has order one. -/
private theorem rmomBR_ord_epsilon_eq_one {T : Scheme.{0}} [IsIntegral T] [IsLocallyNoetherian T]
    [IsNormal T] (P : Mori.PrimeDivisor T) :
    T.ord (Classical.epsilon fun u : T.functionField => T.ord u P.genericPoint = 1)
      P.genericPoint = 1 := by
  have := P.isDiscreteValuationRing_localRing
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible P.localRing
  exact Classical.epsilon_spec (p := fun u : T.functionField => T.ord u P.genericPoint = 1)
    ⟨_, P.ord_algebraMap_of_irreducible hϖ⟩

/-- The pull-back of a formal sum at a prime divisor over `P`. -/
private theorem rmomBR_formalSumPullback_apply_of_map_eq {R : Type*} [AddCommGroup R]
    {W T : Scheme.{0}}
    [IsIntegral T] [IsLocallyNoetherian T] [IsIntegral W] [IsLocallyNoetherian W]
    (g : W ⟶ T) [IsDominant g] (F : Mori.PrimeDivisor T → R) (P : Mori.PrimeDivisor T)
    (Γ : Mori.PrimeDivisor W) (hΓ : g Γ.genericPoint = P.genericPoint) :
    formalSumPullback g F Γ =
      W.ord (functionFieldMap g
        (Classical.epsilon fun u : T.functionField => T.ord u P.genericPoint = 1))
        Γ.genericPoint • F P := by
  have hc : Order.coheight (g Γ.genericPoint) = 1 := by
    rw [hΓ]; exact P.coheight_genericPoint
  have hPP : AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ hc = P :=
    AlgebraicGeometry.PrimeDivisor.genericPoint_injective
      ((AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ hc).trans hΓ)
  simp only [formalSumPullback, AddMonoidHom.coe_mk, ZeroHom.coe_mk, dif_pos hc]
  rw [hPP]

/-- The pull-back of a Cartier divisor along a finite surjective morphism of normal varieties
has the coefficients of the formal pull-back. -/
private theorem rmom_coeff_isPullback_eq_formalSumPullback {W T : Scheme.{0}} [IsIntegral W]
    [IsLocallyNoetherian W] [IsNormal W] [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T]
    {sW : W ⟶ Spec (.of ℂ)} (hWv : Mori.IsVariety ℂ sW) (τ : T ⟶ W) [IsFinite τ] [Surjective τ]
    {L : Divisor W} (hL : L.IsCartier)
    {hB : ∀ Z : irreducibleComponents T, τ (componentGenericPoint T Z) ∉ L.supp}
    {L' : Divisor T} (h : L.IsPullback τ hB L') (Q : Mori.PrimeDivisor T) :
    ((L'.coeff Q : ℤ) : ℝ) = formalSumPullback τ (fun P => ((L.coeff P : ℤ) : ℝ)) Q := by
  haveI : IsDominant τ := inferInstance
  obtain ⟨P, -, hP⟩ := MMP.Mori.PrimeDivisor.exists_support_eq_image_of_isFinite hWv τ Q
  rw [rmomBR_formalSumPullback_apply_of_map_eq τ _ P Q hP]
  set U := hL.localOpen (τ Q.genericPoint)
  set φ := hL.localEq (τ Q.genericPoint)
  have hφ : L.IsLocalEquation U φ := hL.isLocalEquation_localEq _
  have hQU : Q.genericPoint ∈ τ ⁻¹ᵁ U := hL.mem_localOpen (τ Q.genericPoint)
  have hE : (Q.support ∩ τ ⁻¹ᵁ U).Nonempty := (Q.genericPoint_mem_iff (τ ⁻¹ᵁ U)).mp hQU
  have hPU : (P.support ∩ U).Nonempty := (P.genericPoint_mem_iff U).mp (hP ▸ hQU)
  have h1 := h U φ hφ Q hE
  rw [Q.ordUnit_pullbackComponent_eq_ord hB hφ hE P.component] at h1
  have h2 : L.coeff P = W.ord (MMP.Threefold.Mori.Helpers.evalFF P.component
      (φ : RationalFunctions W)) P.genericPoint := by
    rw [hφ P hPU, MMP.Threefold.Mori.Helpers.ord_eq_scheme_ord]
  have hf : MMP.Threefold.Mori.Helpers.evalFF P.component (φ : RationalFunctions W) ≠ 0 :=
    (φ.isUnit.map (MMP.Threefold.Mori.Helpers.evalFF P.component)).ne_zero
  have h3 := MMP.Mori.ord_functionFieldMap_eq_mul τ P Q hP (rmomBR_ord_epsilon_eq_one P) hf
  rw [h1, h3, h2, zsmul_eq_mul]
  push_cast
  ring

/-- Coefficients of an integral multiple. -/
private theorem rmomFSP_coeff_real {W : Scheme.{0}} {L : Divisor W} {M : QDivisor W} {m : ℕ}
    (hL : Divisor.toQDivisor L = (m : ℤ) • M) (P : Mori.PrimeDivisor W) :
    ((L.coeff P : ℤ) : ℝ) = (m : ℝ) * ((M.coeff P : ℚ) : ℝ) := by
  have h := congrArg (fun G : QDivisor W => G.coeff P) hL
  simp only [Divisor.coeff_toQDivisor, DivisorWithCoeffs.coeff_smul, zsmul_eq_mul] at h
  have h' := congrArg (fun q : ℚ => (q : ℝ)) h
  simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] at h'
  rw [h']
  push_cast
  ring

/-- The coefficient function of an integral multiple. -/
private theorem rmomFSP_fun_eq {W : Scheme.{0}} {L : Divisor W} {M : QDivisor W} {m : ℕ}
    (hL : Divisor.toQDivisor L = (m : ℤ) • M) :
    (fun P => ((L.coeff P : ℤ) : ℝ)) = m • ⇑(QDivisor.toRDivisor M) := by
  funext P
  rw [rmomFSP_coeff_real hL P, Pi.smul_apply, nsmul_eq_mul]
  rfl

/-- The `ℚ`-divisor pull-back along a finite surjective morphism is determined by the formal
pull-back of the coefficients. -/
private theorem rmom_isPullback_of_fsp {W T : Scheme.{0}} [IsIntegral W] [IsLocallyNoetherian W]
    [IsNormal W] [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T]
    {sW : W ⟶ Spec (.of ℂ)} (hWv : Mori.IsVariety ℂ sW) (τ : T ⟶ W) [IsFinite τ] [Surjective τ]
    {MW : QDivisor W} {MT : QDivisor T}
    (h : formalSumPullback τ (⇑(QDivisor.toRDivisor MW)) = ⇑(QDivisor.toRDivisor MT)) :
    ∃ hMW, MW.IsPullback τ hMW MT := by
  haveI : IsDominant τ := inferInstance
  refine ⟨fun Z => notMem_supp_of_isDominant τ MW Z, ?_⟩
  intro m hm L hL hLc
  have hBL : ∀ Z : irreducibleComponents T, τ (componentGenericPoint T Z) ∉ L.supp :=
    fun Z => notMem_supp_of_isDominant τ L Z
  refine ⟨L.pullback hLc hBL, ?_, Divisor.isPullback_pullback hLc _⟩
  ext Q
  have hb := rmom_coeff_isPullback_eq_formalSumPullback hWv τ hLc
    (Divisor.isPullback_pullback hLc hBL) Q
  rw [rmomFSP_fun_eq hL, map_nsmul, h, Pi.smul_apply, nsmul_eq_mul] at hb
  change _ = (m : ℝ) * ((MT.coeff Q : ℚ) : ℝ) at hb
  simp only [Divisor.coeff_toQDivisor, DivisorWithCoeffs.coeff_smul, zsmul_eq_mul]
  have : (((L.pullback hLc hBL).coeff Q : ℚ) : ℝ) = (((m : ℤ) : ℚ) * MT.coeff Q : ℚ) := by
    push_cast
    rw [hb]
  exact_mod_cast this

/-- Pull-backs of a `ℚ`-Cartier `ℚ`-divisor along `σ` and `τ ≫ σ`, with `τ` finite surjective,
are related by the formal pull-back along `τ`. -/
private theorem rmom_fsp_pullback {W T : Scheme.{0}} [IsIntegral W] [IsLocallyNoetherian W]
    [IsNormal W] [CompactSpace W] [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T]
    [CompactSpace T] {sW : W ⟶ Spec (.of ℂ)} (hWv : Mori.IsVariety ℂ sW)
    (σ : W ⟶ Y) [IsDominant σ] (τ : T ⟶ W) [IsFinite τ] [Surjective τ] {D : QDivisor Y}
    (hD : D.IsQCartier) {DW : QDivisor W}
    {hDW : ∀ Z : irreducibleComponents W, σ (componentGenericPoint W Z) ∉ D.supp}
    (hσ : D.IsPullback σ hDW DW) {DT : QDivisor T}
    {hDT : ∀ Z : irreducibleComponents T, (τ ≫ σ) (componentGenericPoint T Z) ∉ D.supp}
    (hα : D.IsPullback (τ ≫ σ) hDT DT) :
    formalSumPullback τ (⇑(QDivisor.toRDivisor DW)) = ⇑(QDivisor.toRDivisor DT) := by
  haveI : IsDominant τ := inferInstance
  obtain ⟨m, hm, E, hE, hEc⟩ := hD.exists_pos
  obtain ⟨EW, hEW, hpW⟩ := hσ m hm E hE hEc
  have hEWc : EW.IsCartier := hpW.isCartier hEc
  have hBW : ∀ Z : irreducibleComponents T, τ (componentGenericPoint T Z) ∉ EW.supp :=
    fun Z => notMem_supp_of_isDominant τ EW Z
  obtain ⟨ET', hET', hpT⟩ := hα m hm E hE hEc
  have hcomp := MMP.ProgramBaseChange.divisor_isPullback_comp (f := σ) (g := τ)
    (e := τ ≫ σ) rfl hpW (Divisor.isPullback_pullback hEWc hBW)
    (fun Z => notMem_supp_of_isDominant (τ ≫ σ) E Z)
  have heq : EW.pullback hEWc hBW = ET' := hcomp.eq hEc hpT
  funext Q
  have hb := rmom_coeff_isPullback_eq_formalSumPullback hWv τ hEWc
    (Divisor.isPullback_pullback hEWc hBW) Q
  rw [rmomFSP_fun_eq hEW, map_nsmul, Pi.smul_apply, nsmul_eq_mul, heq,
    rmomFSP_coeff_real hET' Q] at hb
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  exact (mul_left_cancel₀ hm' hb).symm

/-- Pull-back of rational forms along a composite of generically finite dominant morphisms of
varieties of the same dimension (characteristic zero). -/
private theorem rmom_pullbackForms_comp {X Y Z : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    [IsIntegral Z] {sX : X ⟶ Spec (.of ℂ)} [LocallyOfFiniteType sX] (f : Y ⟶ X) (g : Z ⟶ Y)
    [IsDominant f] [IsDominant g] [LocallyOfFiniteType (f ≫ sX)]
    [LocallyOfFiniteType (g ≫ f ≫ sX)] {d : ℕ} (hX : topologicalKrullDim X = d)
    (hY : topologicalKrullDim Y = d) (hZ : topologicalKrullDim Z = d) {m : ℤ}
    (τ : RationalPluriForms sX d m) :
    pullbackRationalPluriForms (f ≫ sX) g (pullbackRationalPluriForms sX f τ) =
      (pullbackRationalPluriForms sX (g ≫ f) τ : RationalPluriForms (g ≫ f ≫ sX) d m) := by
  let := functionFieldAlgebra sX
  let := functionFieldAlgebra (f ≫ sX)
  let := functionFieldAlgebra (g ≫ f ≫ sX)
  let := functionFieldMapAlgebra f
  let := functionFieldMapAlgebra g
  let := functionFieldMapAlgebra (g ≫ f)
  have := isScalarTower_functionFieldMap sX f
  have := isScalarTower_functionFieldMap (f ≫ sX) g
  have : IsScalarTower ℂ X.functionField Z.functionField :=
    isScalarTower_functionFieldMap sX (g ≫ f)
  have : IsScalarTower X.functionField Y.functionField Z.functionField :=
    IsScalarTower.of_algebraMap_eq fun a =>
      (MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply g f a).symm
  obtain ⟨ω0, hω0⟩ := exists_isPullbackGenerator_of_topologicalKrullDim_eq sX f hX hY
  obtain ⟨ω1, hω1⟩ := exists_isPullbackGenerator_of_topologicalKrullDim_eq (f ≫ sX) g hY hZ
  have hω' : IsPullbackGenerator Z.functionField
      (topFormsMap ℂ X.functionField Y.functionField d ω0) :=
    MMP.Threefold.Mori.Helpers.IsPullbackGenerator.of_span hω1 hω0.2.1 hω0.2.2
  exact MMP.Threefold.Mori.Helpers.pullbackForms_comp hω0 hω' τ

/-- The square of an induced fibration commutes. -/
private theorem rmom_ind_comm {Y' : Scheme.{0}} [IsIntegral Y'] [IsLocallyNoetherian Y']
    [IsNormal Y'] {α : Y' ⟶ Y} {B0 : RDivisor X} {X' : Scheme.{0}} [IsIntegral X']
    [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X'] {νX : X' ⟶ X} [IsDominant νX]
    [LocallyOfFiniteType (νX ≫ sX)] {f' : X' ⟶ Y'} {B' : RDivisor X'}
    {φ' : (RationalFunctions X')ˣ} {D' : QDivisor Y'}
    (h : IsInducedFibration sX f α n Ω B0 φ D νX f' B' φ' D') : νX ≫ f = f' ≫ α := by
  obtain ⟨_, e, hν, hf', -⟩ := h
  rw [hν, hf']
  simp only [Category.assoc, pullback.condition]

/-- Crepant pull-backs compose: the crepant pull-back to `X_T` is the pull-back of the crepant
pull-back to `X_W`. -/
private theorem rmom_crepant {XW XT : Scheme.{0}} [IsIntegral XW] [IsLocallyNoetherian XW]
    [IsNormal XW] [CompactSpace XW] [IsIntegral XT] [IsLocallyNoetherian XT] [IsNormal XT]
    [CompactSpace XT] (νW : XW ⟶ X) [IsDominant νW] (r : XT ⟶ XW) [IsDominant r]
    {P : QDivisor X} (hP : P.IsQCartier) {GW : QDivisor XW} {GT : QDivisor XT}
    (hW : IsRCartierPullback νW (QDivisor.toRDivisor P) (QDivisor.toRDivisor GW))
    (hT : IsRCartierPullback (r ≫ νW) (QDivisor.toRDivisor P) (QDivisor.toRDivisor GT)) :
    ∃ hB, GW.IsPullback r hB GT := by
  obtain ⟨hBW, hPW, -⟩ := exists_isPullback_of_isRCartierPullback νW hP hW
  obtain ⟨hBT, hPT, -⟩ := exists_isPullback_of_isRCartierPullback (r ≫ νW) hP hT
  have hB' : ∀ Z : irreducibleComponents XT,
      (𝟙 XT ≫ r ≫ νW) (componentGenericPoint XT Z) ∉ P.supp := fun Z => by
    rw [Category.id_comp]; exact hBT Z
  exact isPullback_of_comp_eq (𝟙 XT) (r ≫ νW) νW r (by simp) hP hPW
    (isPullback_congr_hom (hB' := hB') (Category.id_comp _).symm hPT)

set_option maxHeartbeats 1000000 in
/-- **Finite base change on the model.** `τ^*(K_W + B_W) = K_T + B_T`. -/
private theorem rmom_fsp_KB (hK : IsKltTrivialFibration sX sY f n Ω B b φ D)
    [PerfectField Y.functionField]
    {W : Scheme.{0}} {sW : W ⟶ Spec (.of ℂ)} [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W]
    [CompactSpace W] [LocallyOfFiniteType sW] (hWnv : IsNormalVariety ℂ sW)
    {σ : W ⟶ Y} (hσs : σ ≫ sY = sW) [IsProper σ] [IsDominant σ]
    (hσfin : letI := functionFieldMapAlgebra σ
      Module.Finite Y.functionField W.functionField)
    {nW : ℕ} (hnW : topologicalKrullDim W = nW) {ωW : RationalPluriForms sW nW 1}
    (hωW : ωW ≠ 0)
    {T : Scheme.{0}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T]
    {τ : T ⟶ W} [IsFinite τ] [Surjective τ] (hTnv : IsNormalVariety ℂ (τ ≫ sW))
    [IsProper (τ ≫ σ)] [IsDominant (τ ≫ σ)]
    (hαfin : letI := functionFieldMapAlgebra (τ ≫ σ)
      Module.Finite Y.functionField T.functionField)
    {XT : Scheme.{0}} [IsIntegral XT] [IsLocallyNoetherian XT] [IsNormal XT] [CompactSpace XT]
    {νT : XT ⟶ X} [IsDominant νT] [LocallyOfFiniteType (νT ≫ sX)] {fT : XT ⟶ T}
    {BXT : QDivisor XT} {φT : (RationalFunctions XT)ˣ} {DT : QDivisor T}
    (hindT : IsInducedFibration sX f (τ ≫ σ) n Ω (QDivisor.toRDivisor B) φ D νT fT
      (QDivisor.toRDivisor BXT) φT DT)
    {XW : Scheme.{0}} [IsIntegral XW] [IsLocallyNoetherian XW] [IsNormal XW]
    [CompactSpace XW] {νW : XW ⟶ X} [IsDominant νW] [LocallyOfFiniteType (νW ≫ sX)]
    {fW : XW ⟶ W} {BXW : QDivisor XW} {φW : (RationalFunctions XW)ˣ} {DW : QDivisor W}
    (hind : IsInducedFibration sX f σ n Ω (QDivisor.toRDivisor B) φ D νW fW
      (QDivisor.toRDivisor BXW) φW DW) :
    formalSumPullback τ (⇑(Divisor.toRDivisor (divisorOfForm ωW)) +
        discriminant (νW ≫ sX) fW n (divisorOfForm (pullbackRationalPluriForms sX νW Ω))
          (QDivisor.toRDivisor BXW)) =
      ⇑(Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sW τ ωW))) +
        discriminant (νT ≫ sX) fT n (divisorOfForm (pullbackRationalPluriForms sX νT Ω))
          (QDivisor.toRDivisor BXT) := by
  classical
  obtain ⟨hνWp, hfWd, -⟩ := IsInducedFibration.facts hind hσfin
  obtain ⟨hνTp, hfTd, -⟩ := IsInducedFibration.facts hindT hαfin
  haveI := hfWd; haveI := hfTd; haveI := hνWp; haveI := hνTp
  have hKW := hK.of_isInducedFibration hWnv hσs hσfin hind
  have hKT := hK.of_isInducedFibration hTnv (by rw [Category.assoc, hσs]) hαfin hindT
  have hsub := hKW.isSubLcOverGenericPoint
  obtain ⟨hcW, hnvW, -, hΩW, hcanW, hqW, -⟩ := hKW
  obtain ⟨hcT, hnvT, -, -, hcanT, -, -⟩ := hKT
  haveI := hcW.isProper
  haveI := hcT.isProper
  haveI : Surjective fW := ⟨hcW.surjective⟩
  haveI : Surjective fT := ⟨hcT.surjective⟩
  have hKX : (Divisor.toQDivisor (divisorOfForm Ω) + B).IsQCartier := hK.2.2.2.2.2.1
  obtain ⟨r, hr1, hr2, hrd⟩ := IsInducedFibration.exists_lift hind hσfin νT (fT ≫ τ)
    (by rw [rmom_ind_comm hindT, Category.assoc])
  haveI := hrd
  subst hr1
  haveI : IsSeparated νW := inferInstance
  haveI : IsProper r := IsProper.of_comp (f := r) (g := νW)
  haveI : Surjective r := by
    refine ⟨?_⟩
    have h1 := r.isClosedMap.isClosed_range.closure_eq
    rw [r.denseRange.closure_range] at h1
    exact Set.range_eq_univ.mp h1.symm
  haveI : LocallyOfFiniteType (r ≫ νW ≫ sX) := by
    rw [← Category.assoc]; infer_instance
  haveI : LocallyOfFiniteType r := LocallyOfFiniteType.of_comp (f := r) (g := νW ≫ sX)
    inferInstance
  have hX₂ : IsNormalVariety ℂ (r ≫ νW ≫ sX) := (Category.assoc r νW sX) ▸ hnvT
  have hν : letI := functionFieldMapAlgebra r
      Module.Finite XW.functionField XT.functionField :=
    MMP.Mori.finite_functionField_of_topologicalKrullDim_eq (νW ≫ sX) r
      (hcanT.topologicalKrullDim_eq.trans hcanW.topologicalKrullDim_eq.symm)
  have hKY := isCanonicalDivisor_divisorOfForm' hWnv hnW hωW
  have hform := rmom_pullbackForms_comp (sX := sX) νW r hK.2.2.2.2.1.topologicalKrullDim_eq
    hcanW.topologicalKrullDim_eq hcanT.topologicalKrullDim_eq Ω
  have hRW := (hind.choose_spec.choose_spec.2.2.1)
  have hRT := (hindT.choose_spec.choose_spec.2.2.1)
  have htoR : ∀ {Z : Scheme.{0}} [IsLocallyNoetherian Z] [IsNormal Z] (K : Divisor Z)
      (G : QDivisor Z), Divisor.toRDivisor K + QDivisor.toRDivisor G =
        QDivisor.toRDivisor (Divisor.toQDivisor K + G) := by
    intro Z _ _ K G
    rw [map_add, QDivisor.toRDivisor_toQDivisor]
  rw [htoR, htoR] at hRW hRT
  obtain ⟨hB, hcrep⟩ := rmom_crepant νW r hKX hRW hRT
  rw [← hform] at hcrep
  have key := IsSubLcOverGenericPoint.formalSumPullback_add_discriminant (k := ℂ)
    (sX₁ := νW ≫ sX) hnvW hWnv fW hcW.comp_eq fT τ hTnv r hX₂ hν hr2
    (pullbackRationalPluriForms sX νW Ω) hΩW hcanW ωW hωW hKY BXW hqW hsub (Or.inl hcW) BXT
    ⟨hB, hcrep⟩
  rw [hform] at key
  exact key

/-- The moduli parts on `W` and `T` are `ℚ`-divisors with `τ^* M_W = M_T`, and `M_W` is nef. -/
private theorem rmom_pullback_nef (hX : Mori.IsProjectiveVariety ℂ sX)
    (hY : Mori.IsProjectiveVariety ℂ sY)
    (hK : IsKltTrivialFibration sX sY f n Ω B b φ D) (hφ : IsNormalizedData f b φ)
    {W : Scheme.{0}} {sW : W ⟶ Spec (.of ℂ)} [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W]
    [CompactSpace W] [LocallyOfFiniteType sW] [QuasiCompact sW]
    (hWp : Mori.IsProjectiveVariety ℂ sW) (hWs : IsSmoothScheme sW)
    {σ : W ⟶ Y} (hσs : σ ≫ sY = sW) [IsProper σ] (hσ : IsBirationalMorphism σ)
    {nW : ℕ} (hnW : topologicalKrullDim W = nW) {ωW : RationalPluriForms sW nW 1}
    (hωW : ωW ≠ 0)
    {T : Scheme.{0}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T]
    {τ : T ⟶ W} [IsFinite τ] [Surjective τ] {SigmaT : Divisor T}
    {V : Scheme.{0}} {gV : rootsOfUnity b ℂ → (V ≅ V)} {h : V ⟶ T}
    {ρ : V ⟶ (rmomJ X b φ).normalization}
    {XT : Scheme.{0}} [IsIntegral XT] [IsLocallyNoetherian XT] [IsNormal XT] [CompactSpace XT]
    {νT : XT ⟶ X} [IsDominant νT] [LocallyOfFiniteType (νT ≫ sX)] {fT : XT ⟶ T}
    {BXT : QDivisor XT} {φT : (RationalFunctions XT)ˣ} {DT : QDivisor T} {ν : V ⟶ XT}
    (hM : IsSemistableRootModel sX sY f n Ω (QDivisor.toRDivisor B) b φ D (τ ≫ sW) nW
      (pullbackRationalPluriForms sW τ ωW) (τ ≫ σ) SigmaT gV h ρ νT fT
      (QDivisor.toRDivisor BXT) φT DT ν)
    {XW : Scheme.{0}} [IsIntegral XW] [IsLocallyNoetherian XW] [IsNormal XW]
    [CompactSpace XW] {νW : XW ⟶ X} [IsDominant νW] [LocallyOfFiniteType (νW ≫ sX)]
    {fW : XW ⟶ W} {BXW : QDivisor XW} {φW : (RationalFunctions XW)ˣ} {DW : QDivisor W}
    (hind : IsInducedFibration sX f σ n Ω (QDivisor.toRDivisor B) φ D νW fW
      (QDivisor.toRDivisor BXW) φW DW) :
    ∃ (MW : QDivisor W) (MT : QDivisor T),
      (∀ P : Mori.PrimeDivisor W,
        moduliPart (νW ≫ sX) fW n (divisorOfForm (pullbackRationalPluriForms sX νW Ω))
          (QDivisor.toRDivisor BXW) DW (divisorOfForm ωW) P = (MW.coeff P : ℝ)) ∧
      (∀ Q : Mori.PrimeDivisor T,
        moduliPart (νT ≫ sX) fT n (divisorOfForm (pullbackRationalPluriForms sX νT Ω))
          (QDivisor.toRDivisor BXT) DT
          (divisorOfForm (pullbackRationalPluriForms sW τ ωW)) Q = (MT.coeff Q : ℝ)) ∧
      (∃ hMW, MW.IsPullback τ hMW MT) ∧ MW.IsNef ℂ sW := by
  classical
  have hYv : Mori.IsVariety ℂ sY := hY.toIsVariety
  haveI : LocallyOfFiniteType sY := hYv.toLocallyOfFiniteType
  haveI : PerfectField Y.functionField := by
    letI := functionFieldAlgebra sY
    haveI : CharZero Y.functionField :=
      charZero_of_injective_algebraMap (algebraMap ℂ Y.functionField).injective
    infer_instance
  have hWnv : IsNormalVariety ℂ sW := ⟨hWp.toIsVariety, inferInstance⟩
  haveI : IsDominant σ := hσ.isDominant
  have hσfin : letI := functionFieldMapAlgebra σ
      Module.Finite Y.functionField W.functionField := by
    letI := functionFieldMapAlgebra σ
    have hs : Function.Surjective (Algebra.linearMap Y.functionField W.functionField) :=
      hσ.functionFieldMap_bijective.2
    exact Module.Finite.of_surjective (Algebra.linearMap Y.functionField W.functionField) hs
  have hTnv : IsNormalVariety ℂ (τ ≫ sW) :=
    ⟨hM.isProjectiveVariety_T.toIsVariety, inferInstance⟩
  haveI : IsDominant (τ ≫ σ) := inferInstance
  have hσs' : (τ ≫ σ) ≫ sY = τ ≫ sW := by rw [Category.assoc, hσs]
  have hindT := hM.isInducedFibration
  obtain ⟨MW, hMW⟩ := hK.exists_qDivisor_moduliPart_eq_of_isInducedFibration hWnv hσs hσfin hind
    (divisorOfForm ωW)
  obtain ⟨MT, hMT⟩ := hK.exists_qDivisor_moduliPart_eq_of_isInducedFibration hTnv hσs'
    hM.finite_functionField hindT (divisorOfForm (pullbackRationalPluriForms sW τ ωW))
  have hfsp : formalSumPullback τ (⇑(QDivisor.toRDivisor MW)) = ⇑(QDivisor.toRDivisor MT) := by
    have e1 : ⇑(QDivisor.toRDivisor MW) =
        moduliPart (νW ≫ sX) fW n (divisorOfForm (pullbackRationalPluriForms sX νW Ω))
          (QDivisor.toRDivisor BXW) DW (divisorOfForm ωW) := by
      funext P; rw [hMW P]; rfl
    have e2 : ⇑(QDivisor.toRDivisor MT) =
        moduliPart (νT ≫ sX) fT n (divisorOfForm (pullbackRationalPluriForms sX νT Ω))
          (QDivisor.toRDivisor BXT) DT
          (divisorOfForm (pullbackRationalPluriForms sW τ ωW)) := by
      funext P; rw [hMT P]; rfl
    rw [e1, e2]
    have hKB := rmom_fsp_KB hK hWnv hσs hσfin hnW hωW hTnv hM.finite_functionField hindT hind
    obtain ⟨hDW, hDWp⟩ := hind.choose_spec.choose_spec.2.2.2.2
    obtain ⟨hDT, hDTp⟩ := hindT.choose_spec.choose_spec.2.2.2.2
    have hDD := rmom_fsp_pullback hWp.toIsVariety σ τ hK.2.2.2.2.2.2.2.1 hDWp hDTp
    simp only [moduliPart]
    rw [sub_sub, map_sub, hDD, hKB, ← sub_sub]
  refine ⟨MW, MT, hMW, hMT, rmom_isPullback_of_fsp hWp.toIsVariety τ hfsp, ?_⟩
  obtain ⟨hMWb, hMWpb⟩ := rmom_isPullback_of_fsp hWp.toIsVariety τ hfsp
  have hMTn : MT.IsNef ℂ (τ ≫ sW) := hM.isNef_moduliPart hX hY hK hφ MT (fun P => hMT P)
  haveI : IsProper sW := inferInstance
  exact QDivisor.IsPullback.isNef_of_surjective τ rfl
    (MMP.Fourfold.isQCartier_of_isSmoothScheme hWs MW) hMWpb hMTn

set_option maxHeartbeats 1000000 in
/-- The conclusion of the lemma, for normalized data. -/
private theorem rmom_main (hK : IsKltTrivialFibration sX sY f n Ω B b φ D)
    (hφ : IsNormalizedData f b φ) (hb : 0 < b)
    (hX : Mori.IsProjectiveVariety ℂ sX) (hY : Mori.IsProjectiveVariety ℂ sY)
    (hlog : ∀ (F : Valuation X.functionField ℤᵐ⁰) (c : ℝ),
      IsLogDiscrepancy sX n (divisorOfForm Ω) (QDivisor.toRDivisor B) F c → 0 < c) :
      ∃ (W : Scheme.{0}) (sW : W ⟶ Spec (.of ℂ)) (_ : IsIntegral W) (_ : IsLocallyNoetherian W)
        (_ : IsNormal W) (_ : CompactSpace W) (_ : LocallyOfFiniteType sW) (_ : QuasiCompact sW)
        (σ : W ⟶ Y) (SW : Divisor W) (nW : ℕ) (ωW : RationalPluriForms sW nW 1),
        Mori.IsProjectiveVariety ℂ sW ∧ IsSmoothScheme sW ∧ σ ≫ sY = sW ∧ IsProjective σ ∧
          IsBirationalMorphism σ ∧ IsSNCDivisor sW SW ∧ topologicalKrullDim W = nW ∧ ωW ≠ 0 ∧
        ∃ (T : Scheme.{0}) (_ : IsIntegral T) (_ : IsLocallyNoetherian T) (_ : IsNormal T)
          (_ : CompactSpace T) (τ : T ⟶ W) (_ : IsFinite τ) (_ : Surjective τ)
          (V : Scheme.{0}) (gV : rootsOfUnity b ℂ → (V ≅ V)) (h : V ⟶ T)
          (ρ : V ⟶ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
              (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
            X.fromSpecStalk (genericPoint X)).normalization)
          (XT : Scheme.{0}) (_ : IsIntegral XT) (_ : IsLocallyNoetherian XT) (_ : IsNormal XT)
          (_ : CompactSpace XT) (νT : XT ⟶ X) (_ : IsDominant νT)
          (_ : LocallyOfFiniteType (νT ≫ sX)) (fT : XT ⟶ T) (BXT : QDivisor XT)
          (φT : (RationalFunctions XT)ˣ) (DT : QDivisor T) (ν : V ⟶ XT),
          IsSemistableRootModel sX sY f n Ω (QDivisor.toRDivisor B) b φ D (τ ≫ sW) nW
            (pullbackRationalPluriForms sW τ ωW) (τ ≫ σ) (preimageDivisor τ SW.supp) gV h ρ νT
            fT (QDivisor.toRDivisor BXT) φT DT ν ∧
          ∀ (XW : Scheme.{0}) [IsIntegral XW] [IsLocallyNoetherian XW] [IsNormal XW]
            [CompactSpace XW] (νW : XW ⟶ X) [IsDominant νW] [LocallyOfFiniteType (νW ≫ sX)]
            (fW : XW ⟶ W) (BXW : QDivisor XW) (φW : (RationalFunctions XW)ˣ) (DW : QDivisor W),
            IsInducedFibration sX f σ n Ω (QDivisor.toRDivisor B) φ D νW fW
                (QDivisor.toRDivisor BXW) φW DW →
            ∃ (MW : QDivisor W) (MT : QDivisor T),
              (∀ P : Mori.PrimeDivisor W,
                moduliPart (νW ≫ sX) fW n (divisorOfForm (pullbackRationalPluriForms sX νW Ω))
                  (QDivisor.toRDivisor BXW) DW (divisorOfForm ωW) P = (MW.coeff P : ℝ)) ∧
              (∀ Q : Mori.PrimeDivisor T,
                moduliPart (νT ≫ sX) fT n (divisorOfForm (pullbackRationalPluriForms sX νT Ω))
                  (QDivisor.toRDivisor BXT) DT
                  (divisorOfForm (pullbackRationalPluriForms sW τ ωW)) Q = (MT.coeff Q : ℝ)) ∧
              (∃ hMW, MW.IsPullback τ hMW MT) ∧
              MW.IsNef ℂ sW ∧
              (∀ P : Mori.PrimeDivisor W,
                discriminant (νW ≫ sX) fW n (divisorOfForm (pullbackRationalPluriForms sX νW Ω))
                  (QDivisor.toRDivisor BXW) P ≠ 0 → P ∈ SW.support) ∧
              ∀ P : Mori.PrimeDivisor W,
                discriminant (νW ≫ sX) fW n (divisorOfForm (pullbackRationalPluriForms sX νW Ω))
                  (QDivisor.toRDivisor BXW) P < 1 := by
  classical
  obtain ⟨hirr, hnormXt, hfinπ, hsurjπ, hXtproj, hsurjft, hgeom⟩ := rmom_rootCover hK hφ hb hX
  obtain ⟨act, hact, hactf⟩ := rmom_action sX f b φ
  obtain ⟨BY, hBY, hBYne⟩ := rmom_badLocus hK
  haveI : NeZero b := ⟨hb.ne'⟩
  obtain ⟨W, SW, σ, hWsnc, hWproj, hσproj, hσbir, hσZ, hσEx, T, τ, hTproj, hτfin, hτsurj,
    hTsnc, hTsupp, V, h, actV, ρ, hVproj, hws, hinv, heqv, hρ, hTirr, μ, hμ1, hμ2, hμproj,
    hμbir⟩ :=
    MMP.exists_equivariant_weakSemistableReduction sY ((rmomJ X b φ).fromNormalization ≫ f) hY
      hXtproj hsurjft hgeom act hactf BY.supp hBYne
  obtain ⟨hWi, hWln, hWn, hWc, hWlft, hWqc, hWnv⟩ := rmom_varietyFacts hWproj hWsnc.isSmoothScheme
  haveI := hWi; haveI := hWln; haveI := hWn; haveI := hWc; haveI := hWlft; haveI := hWqc
  have hYv : Mori.IsVariety ℂ sY := hY.toIsVariety
  haveI : LocallyOfFiniteType sY := hYv.toLocallyOfFiniteType
  haveI : IsProper σ := hσproj.isProper
  haveI : IsDominant σ := hσbir.isDominant
  obtain ⟨nW, hnW⟩ : ∃ m : ℕ, topologicalKrullDim W = m :=
    ⟨_, MMP.Fourfold.topologicalKrullDim_eq_toNat_trdeg (σ ≫ sY)⟩
  obtain ⟨ωW, hωW⟩ := rmom_exists_form hWnv hnW
  obtain ⟨hTi, hTln, hTn, hTc, hTlft, hTqc, hTnv⟩ := rmom_varietyFacts hTproj hTsnc.isSmoothScheme
  haveI := hTi; haveI := hTln; haveI := hTn; haveI := hTc; haveI := hTlft; haveI := hTqc
  haveI := hτfin; haveI := hτsurj
  haveI : IsDominant τ := inferInstance
  have hTdim : topologicalKrullDim T = nW :=
    (topologicalKrullDim_eq_of_isFinite_of_isDominant τ).trans hnW
  have hYdim : topologicalKrullDim Y = nW :=
    (rmom_dim_eq_of_birational (sW := σ ≫ sY) rfl hσbir).symm.trans hnW
  haveI : LocallyOfFiniteType (τ ≫ σ) := by
    haveI : LocallyOfFiniteType ((τ ≫ σ) ≫ sY) := by
      rw [Category.assoc]; infer_instance
    exact LocallyOfFiniteType.of_comp (f := τ ≫ σ) (g := sY) inferInstance
  have hα : letI := functionFieldMapAlgebra (τ ≫ σ)
      Module.Finite Y.functionField T.functionField :=
    MMP.Mori.finite_functionField_of_topologicalKrullDim_eq sY (τ ≫ σ)
      (hTdim.trans hYdim.symm)
  obtain ⟨XT, hXTi, hXTln, hXTn, hXTc, νT, hνTd, hνTl, fT, BXT, φT, DT, hindT⟩ :=
    rmomIND_exists_of_lft hK hTproj.toIsVariety (τ ≫ σ)
  haveI := hXTi; haveI := hXTln; haveI := hXTn; haveI := hXTc; haveI := hνTd; haveI := hνTl
  have hVnv := hws.isNormalVariety
  haveI : IsIntegral V := hVnv.1.toIsIntegral
  haveI : IsNormal V := hVnv.2
  haveI : Surjective h := hws.surjective
  haveI := hirr
  haveI := hsurjπ
  haveI : IsDominant ((rmomJ X b φ).fromNormalization ≫ f) := inferInstance
  obtain ⟨hρdom, hcomp⟩ := rmom_mainComponent _ (τ ≫ σ) ρ h hρ μ hμ1 hμ2 hμbir
  haveI := hρdom
  haveI : PerfectField Y.functionField := by
    letI := functionFieldAlgebra sY
    haveI : CharZero Y.functionField :=
      charZero_of_injective_algebraMap (algebraMap ℂ Y.functionField).injective
    infer_instance
  obtain ⟨ν, hν1, hν2, -⟩ := IsInducedFibration.exists_lift hindT hα
    (ρ ≫ (rmomJ X b φ).fromNormalization) h (by simpa only [Category.assoc] using hρ)
  haveI : Surjective σ := by
    refine ⟨?_⟩
    have h1 := σ.isClosedMap.isClosed_range.closure_eq
    rw [σ.denseRange.closure_range] at h1
    exact Set.range_eq_univ.mp h1.symm
  have hM : IsSemistableRootModel sX sY f n Ω (QDivisor.toRDivisor B) b φ D (τ ≫ σ ≫ sY) nW
      (pullbackRationalPluriForms (σ ≫ sY) τ ωW) (τ ≫ σ) (preimageDivisor τ SW.supp)
      (fun g => (actV g).asIso) h ρ νT fT (QDivisor.toRDivisor BXT) φT DT ν :=
    { isProjectiveVariety_T := hTproj
      isSmoothScheme_T := hTsnc.isSmoothScheme
      topologicalKrullDim_T := hTdim
      ωT_ne_zero := pullbackRationalPluriForms_ne_zero_of_dim_eq' τ hnW hTdim hωW
      α_comp_sY := by rw [Category.assoc]
      surjective_α := inferInstance
      finite_functionField := hα
      isSNCDivisor := hTsnc.isSNCDivisor
      isNormalVariety_V := hVnv
      isProjectiveVariety_V := hVproj
      gV_mul := fun g g' => by rw [map_mul, Aut.mul_asIso]; rfl
      gV_comp_h := hinv
      isWeaklySemistableWithReducedFibres := hws
      gV_comp_ρ := fun g => by rw [heqv g, hact g]
      ρ_comp := by simpa only [Category.assoc] using hρ
      exists_isBirationalMorphism := hcomp
      isInducedFibration := hindT
      ν_comp_fT := hν2
      ν_comp_νX := hν1 }
  refine ⟨W, σ ≫ sY, hWi, hWln, hWn, hWc, hWlft, hWqc, σ, SW, nW, ωW, hWproj,
    hWsnc.isSmoothScheme, rfl, hσproj, hσbir, hWsnc.isSNCDivisor, hnW, hωW, T, hTi, hTln, hTn,
    hTc, τ, hτfin, hτsurj, V, fun g => (actV g).asIso, h, ρ, XT, hXTi, hXTln, hXTn, hXTc, νT,
    hνTd, hνTl, fT, BXT, φT, DT, ν, hM, ?_⟩
  intro XW _ _ _ _ νW _ _ fW BXW φW DW hindW
  obtain ⟨MW, MT, h1, h2, h3, h4⟩ := rmom_pullback_nef hX hY hK hφ hWproj hWsnc.isSmoothScheme
    rfl hσbir hnW hωW hM hindW
  exact ⟨MW, MT, h1, h2, h3, h4, fun P hP => rmom_supp hK hBY hWnv rfl hσbir hσZ hσEx hindW P hP,
    fun P => hK.discriminant_lt_one_of_isInducedFibration hlog hWnv rfl hσbir hindW P⟩

end RootModelOverModel

/-- **A semistable root model over a smooth model of the base.** Let `f : (X, B) → Y` be a
klt-trivial fibration of normal projective complex varieties, with form `Ω` and data `(r, φ, D)`,
such that `a_ℓ(F, X, B) > 0` for every divisor `F` of `ℂ(X)` with nonempty centre on `X`. Then
there are `θ ∈ K(Y)^×`, normalized data `(b, φ', D')` with `D' = D - (1/r) div_Y(θ)`, a smooth
projective variety `W` with a projective birational `ℂ`-morphism `σ : W ⟶ Y`, an snc divisor `Σ_W`,
a non-zero rational top form `ω_W` on `W`, a finite surjective `τ : T ⟶ W` and a semistable root
model `(T, τ^* ω_W, τ ≫ σ, τ⁻¹(Σ_W)_red, V, h, ρ, ν)` of `f` for `(b, φ', D')`, such that for every
fibration `f_W : (X_W, B_{X_W}) → W` induced by `σ` for `(b, φ', D')`, the moduli parts `M_W` (with
respect to `div_W(ω_W)`) and `M_T` (with respect to `div_T(τ^* ω_W)`) are `ℚ`-divisors with
`τ^* M_W = M_T`, `M_W` is nef, every prime divisor with nonzero coefficient in the discriminant
`B_W` is a component of `Σ_W`, and every coefficient of `B_W` is `< 1`. -/
@[mmp "lem_msp_root_model_over_model"]
public theorem IsKltTrivialFibration.exists_isSemistableRootModel
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX]
    {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    [CompactSpace Y]
    {f : X ⟶ Y} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : QDivisor X}
    {r : ℕ} {φ : (RationalFunctions X)ˣ} {D : QDivisor Y}
    (hf : IsKltTrivialFibration sX sY f n Ω B r φ D)
    (hX : Mori.IsProjectiveVariety ℂ sX) (hY : Mori.IsProjectiveVariety ℂ sY)
    (hlog : ∀ (F : Valuation X.functionField ℤᵐ⁰) (c : ℝ),
      IsLogDiscrepancy sX n (divisorOfForm Ω) (QDivisor.toRDivisor B) F c → 0 < c) :
    ∃ (θ : (RationalFunctions Y)ˣ) (b : ℕ) (φ' : (RationalFunctions X)ˣ),
      IsKltTrivialFibration sX sY f n Ω B b φ'
          (D - (r : ℚ)⁻¹ • Divisor.toQDivisor (principalDivisor θ)) ∧
        IsNormalizedData f b φ' ∧
      ∃ (W : Scheme.{0}) (sW : W ⟶ Spec (.of ℂ)) (_ : IsIntegral W) (_ : IsLocallyNoetherian W)
        (_ : IsNormal W) (_ : CompactSpace W) (_ : LocallyOfFiniteType sW) (_ : QuasiCompact sW)
        (σ : W ⟶ Y) (SW : Divisor W) (nW : ℕ) (ωW : RationalPluriForms sW nW 1),
        Mori.IsProjectiveVariety ℂ sW ∧ IsSmoothScheme sW ∧ σ ≫ sY = sW ∧ IsProjective σ ∧
          IsBirationalMorphism σ ∧ IsSNCDivisor sW SW ∧ topologicalKrullDim W = nW ∧ ωW ≠ 0 ∧
        ∃ (T : Scheme.{0}) (_ : IsIntegral T) (_ : IsLocallyNoetherian T) (_ : IsNormal T)
          (_ : CompactSpace T) (τ : T ⟶ W) (_ : IsFinite τ) (_ : Surjective τ)
          (V : Scheme.{0}) (gV : rootsOfUnity b ℂ → (V ≅ V)) (h : V ⟶ T)
          (ρ : V ⟶ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
              (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ'))))) ≫
            X.fromSpecStalk (genericPoint X)).normalization)
          (XT : Scheme.{0}) (_ : IsIntegral XT) (_ : IsLocallyNoetherian XT) (_ : IsNormal XT)
          (_ : CompactSpace XT) (νT : XT ⟶ X) (_ : IsDominant νT)
          (_ : LocallyOfFiniteType (νT ≫ sX)) (fT : XT ⟶ T) (BXT : QDivisor XT)
          (φT : (RationalFunctions XT)ˣ) (DT : QDivisor T) (ν : V ⟶ XT),
          IsSemistableRootModel sX sY f n Ω (QDivisor.toRDivisor B) b φ'
            (D - (r : ℚ)⁻¹ • Divisor.toQDivisor (principalDivisor θ)) (τ ≫ sW) nW
            (pullbackRationalPluriForms sW τ ωW) (τ ≫ σ) (preimageDivisor τ SW.supp) gV h ρ νT
            fT (QDivisor.toRDivisor BXT) φT DT ν ∧
          ∀ (XW : Scheme.{0}) [IsIntegral XW] [IsLocallyNoetherian XW] [IsNormal XW]
            [CompactSpace XW] (νW : XW ⟶ X) [IsDominant νW] [LocallyOfFiniteType (νW ≫ sX)]
            (fW : XW ⟶ W) (BXW : QDivisor XW) (φW : (RationalFunctions XW)ˣ) (DW : QDivisor W),
            IsInducedFibration sX f σ n Ω (QDivisor.toRDivisor B) φ'
                (D - (r : ℚ)⁻¹ • Divisor.toQDivisor (principalDivisor θ)) νW fW
                (QDivisor.toRDivisor BXW) φW DW →
            ∃ (MW : QDivisor W) (MT : QDivisor T),
              -- `M_W` is the `ℚ`-divisor `MW`
              (∀ P : Mori.PrimeDivisor W,
                moduliPart (νW ≫ sX) fW n (divisorOfForm (pullbackRationalPluriForms sX νW Ω))
                  (QDivisor.toRDivisor BXW) DW (divisorOfForm ωW) P = (MW.coeff P : ℝ)) ∧
              -- `M_T` is the `ℚ`-divisor `MT`
              (∀ Q : Mori.PrimeDivisor T,
                moduliPart (νT ≫ sX) fT n (divisorOfForm (pullbackRationalPluriForms sX νT Ω))
                  (QDivisor.toRDivisor BXT) DT
                  (divisorOfForm (pullbackRationalPluriForms sW τ ωW)) Q = (MT.coeff Q : ℝ)) ∧
              -- `τ^* M_W = M_T`
              (∃ hMW, MW.IsPullback τ hMW MT) ∧
              -- `M_W` is nef
              MW.IsNef ℂ sW ∧
              -- `Supp B_W ⊆ Σ_W`
              (∀ P : Mori.PrimeDivisor W,
                discriminant (νW ≫ sX) fW n (divisorOfForm (pullbackRationalPluriForms sX νW Ω))
                  (QDivisor.toRDivisor BXW) P ≠ 0 → P ∈ SW.support) ∧
              -- every coefficient of `B_W` is `< 1`
              ∀ P : Mori.PrimeDivisor W,
                discriminant (νW ≫ sX) fW n (divisorOfForm (pullbackRationalPluriForms sX νW Ω))
                  (QDivisor.toRDivisor BXW) P < 1 := by
  obtain ⟨b, hb1, -, φ', θ, hK, hφ⟩ := hf.exists_isNormalizedData
  exact ⟨θ, b, φ', hK, hφ, rmom_main hK hφ (by omega) hX hY hlog⟩

end MMP.Flips
