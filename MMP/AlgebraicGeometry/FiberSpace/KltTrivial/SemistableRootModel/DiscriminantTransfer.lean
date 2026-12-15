module
public import MMP.Attr
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.CrepantBoundary
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.Defs
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.FiniteBaseChangeDiscriminant
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.KltTrivialBaseChange
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.KltTrivialSubLcGeneric
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibrationContraction
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibrationGenericallyFinite
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.KltTrivialBaseChange
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.FiniteBaseChangeSubLc
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.FiniteBaseChangeLocalEquations
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibrationFunctionField
import all MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.HorizontalBoundary
import all MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.EffectiveFunctionRegularForm
import all MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.FunctionFieldFinite

/-!
# The discriminant of the induced fibration is computed on a semistable root model

Let `f : (X, B) → Y` be a klt-trivial fibration of normal varieties over a field `k` of
characteristic zero, with `K_X = div_X(Ω)` and data `(b, φ, D)`, let `π : X̃ → X` be its root
cover, and let `(T, ω_T, α, Σ_T, V, h, ρ, ν)` be a semistable root model of `f`, with induced
fibration `f_T : (X_T, B_{X_T}) → T` and discriminant `B_T`. Put `p = π ∘ ρ : V → X`. Then
`p^* Ω` is a non-zero rational top form on `V`, `K_V = div_V(p^* Ω)` is a canonical divisor of
`V`, the model boundary `B_V` satisfies `K_V + B_V = p^*(K_X + B)`, which is `ℚ`-Cartier, and
the discriminant `B_T` of `f_T` is the discriminant of `h : (V, B_V) → T` computed with `K_V`:
for every prime divisor `P` of `T`, `coeff_P(B_T) = 1 - λ_P`, where `λ_P` is the threshold of
`(V, B_V)` over `P` with respect to `h`.

## Main results

* `IsSemistableRootModel.discriminant_eq_one_sub_lcThresholdOver_crepantBoundary`:
  `p^* Ω ≠ 0`, `div_V(p^* Ω)` is canonical, `div_V(p^* Ω) + B_V = p^*(K_X + B)` is
  `ℚ`-Cartier, and `coeff_P(B_T) = 1 - λ_P(h, B_V)` for every prime divisor `P` of `T`.

## Implementation notes

* The morphism `p = π ∘ ρ` is `ρ ≫ π` in diagrammatic order, with `π` the `fromNormalization`
  of the root cover, and `V` is regarded as a `k`-variety through `p ≫ s_X`, as in
  `crepantBoundary`.
* The equation `K_V + B_V = p^*(K_X + B)` is the `ℚ`-Cartier pull-back relation
  `Mori.QDivisor.IsPullback`; the threshold `λ_P` is `lcThresholdOver` of `h` with the boundary
  `B_V` regarded as an `ℝ`-divisor.
* [Ambro2004] works over `ℂ`; the argument only uses that `k` has characteristic zero. Neither
  projectivity of `X` and `Y` nor normalization of the data `(b, φ, D)` is needed.
* The hypotheses on `V` and on `π ∘ ρ` that are needed to form `B_V` (normality, dominance,
  finite type) are instance arguments; they hold for every semistable root model.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

namespace MMP.Flips

open MMP.Mori

/-- The pull-back of a formal sum along the identity is the identity. -/
private theorem formalSumPullback_id_apply {R : Type*} [AddCommGroup R] {T : Scheme.{u}}
    [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] (G : Mori.PrimeDivisor T → R)
    (P : Mori.PrimeDivisor T) : formalSumPullback (𝟙 T) G P = G P := by
  obtain ⟨u, hu⟩ : ∃ u, u = Classical.epsilon
      fun u : T.functionField => T.ord u P.genericPoint = 1 := ⟨_, rfl⟩
  have hu1 : T.ord u P.genericPoint = 1 :=
    hu ▸ Classical.epsilon_spec (exists_ord_genericPoint_eq_one P)
  have h : Order.coheight ((𝟙 T) P.genericPoint) = 1 := P.coheight_genericPoint
  have hP1 : AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ h = P :=
    AlgebraicGeometry.PrimeDivisor.genericPoint_injective
      ((AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ h).trans rfl)
  simp only [formalSumPullback, AddMonoidHom.coe_mk, ZeroHom.coe_mk, dif_pos h]
  rw [hP1, ← hu, functionFieldMap_id_apply, hu1, one_smul]

/-- The pull-back of a top form along the identity is the form. -/
private theorem pullbackRationalPluriForms_id_of_dim {k : Type u} [Field k] [CharZero k]
    {T : Scheme.{u}} [IsIntegral T] {sT : T ⟶ Spec (.of k)} [LocallyOfFiniteType sT] {nT : ℕ}
    (ωT : RationalPluriForms sT nT 1) (hT : topologicalKrullDim T = nT) :
    pullbackRationalPluriForms sT (𝟙 T) ωT = ωT := by
  refine pullbackRationalPluriForms_id ?_ ωT
  letI := functionFieldAlgebra sT
  have := toENat_trdeg_functionField (sX := sT)
  rw [hT] at this
  have h2 : Cardinal.toENat (Algebra.trdeg k T.functionField) = nT := by exact_mod_cast this
  simpa using congrArg ENat.toNat h2

set_option maxHeartbeats 800000 in
/-- **The discriminant of the induced fibration is computed on the model.** Let
`f : (X, B) → Y` be a klt-trivial fibration of normal varieties over a field of characteristic
zero, with `K_X = div_X(Ω)` and data `(b, φ, D)`, let `π : X̃ ⟶ X` be its root cover and
`(T, ω_T, α, Σ_T, V, ĝ_V, h, ρ, ν)` a semistable root model of `f`, with induced fibration
`f_T : (X_T, B_{X_T}) → T`. Put `p = ρ ≫ π`. Then `p^* Ω ≠ 0`, `K_V = div_V(p^* Ω)` is a
canonical divisor of `V`, `K_V + B_V = p^*(K_X + B)` for the model boundary
`B_V = crepantBoundary sX Ω B hB p` and is `ℚ`-Cartier, and for every prime divisor `P` of `T`
the coefficient of `P` in the discriminant `B_T` of `f_T` is `1 - λ_P`, with `λ_P` the
threshold of `(V, B_V)` over `P` with respect to `h`. -/
@[mmp "lem_msp_lct_on_model_discriminant_transfer"]
public theorem IsSemistableRootModel.discriminant_eq_one_sub_lcThresholdOver_crepantBoundary
    {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : X ⟶ Y} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : QDivisor X} {b : ℕ}
    {φ : (RationalFunctions X)ˣ} {D : QDivisor Y}
    (hK : IsKltTrivialFibration sX sY f n Ω B b φ D)
    (hB : (Divisor.toQDivisor (divisorOfForm Ω) + B).IsQCartier)
    {T : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T]
    {sT : T ⟶ Spec (.of k)} {nT : ℕ} {ωT : RationalPluriForms sT nT 1} {α : T ⟶ Y}
    {SigmaT : Divisor T} {V : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V]
    [CompactSpace V] {gV : rootsOfUnity b k → (V ≅ V)} {h : V ⟶ T}
    {ρ : V ⟶ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization}
    [IsDominant (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization)]
    [LocallyOfFiniteType ((ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization) ≫ sX)]
    {XT : Scheme.{u}} [IsIntegral XT] [IsLocallyNoetherian XT] [IsNormal XT] [CompactSpace XT]
    {νX : XT ⟶ X} [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)] {fT : XT ⟶ T}
    {BXT : RDivisor XT} {φT : (RationalFunctions XT)ˣ} {DT : QDivisor T} {ν : V ⟶ XT}
    (hM : IsSemistableRootModel sX sY f n Ω (QDivisor.toRDivisor B) b φ D sT nT ωT α SigmaT gV h
      ρ νX fT BXT φT DT ν) :
    pullbackRationalPluriForms sX (ρ ≫ (Spec.map (CommRingCat.ofHom
        (algebraMap X.functionField (AdjoinRoot (Polynomial.X ^ b -
          C (rationalFunctionsEquivFunctionField X φ))))) ≫
        X.fromSpecStalk (genericPoint X)).fromNormalization) Ω ≠ 0 ∧
    (divisorOfForm (pullbackRationalPluriForms sX (ρ ≫ (Spec.map (CommRingCat.ofHom
        (algebraMap X.functionField (AdjoinRoot (Polynomial.X ^ b -
          C (rationalFunctionsEquivFunctionField X φ))))) ≫
        X.fromSpecStalk (genericPoint X)).fromNormalization) Ω)).IsCanonicalDivisor
      ((ρ ≫ (Spec.map (CommRingCat.ofHom
        (algebraMap X.functionField (AdjoinRoot (Polynomial.X ^ b -
          C (rationalFunctionsEquivFunctionField X φ))))) ≫
        X.fromSpecStalk (genericPoint X)).fromNormalization) ≫ sX) n ∧
    (∃ hD, (Divisor.toQDivisor (divisorOfForm Ω) + B).IsPullback (ρ ≫ (Spec.map
        (CommRingCat.ofHom (algebraMap X.functionField (AdjoinRoot (Polynomial.X ^ b -
          C (rationalFunctionsEquivFunctionField X φ))))) ≫
        X.fromSpecStalk (genericPoint X)).fromNormalization) hD
      (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX (ρ ≫ (Spec.map
          (CommRingCat.ofHom (algebraMap X.functionField (AdjoinRoot (Polynomial.X ^ b -
            C (rationalFunctionsEquivFunctionField X φ))))) ≫
          X.fromSpecStalk (genericPoint X)).fromNormalization) Ω)) +
        crepantBoundary sX Ω B hB (ρ ≫ (Spec.map (CommRingCat.ofHom
          (algebraMap X.functionField (AdjoinRoot (Polynomial.X ^ b -
            C (rationalFunctionsEquivFunctionField X φ))))) ≫
          X.fromSpecStalk (genericPoint X)).fromNormalization))) ∧
    (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX (ρ ≫ (Spec.map
        (CommRingCat.ofHom (algebraMap X.functionField (AdjoinRoot (Polynomial.X ^ b -
          C (rationalFunctionsEquivFunctionField X φ))))) ≫
        X.fromSpecStalk (genericPoint X)).fromNormalization) Ω)) +
      crepantBoundary sX Ω B hB (ρ ≫ (Spec.map (CommRingCat.ofHom
        (algebraMap X.functionField (AdjoinRoot (Polynomial.X ^ b -
          C (rationalFunctionsEquivFunctionField X φ))))) ≫
        X.fromSpecStalk (genericPoint X)).fromNormalization)).IsQCartier ∧
    ∀ P : Mori.PrimeDivisor T,
      discriminant (νX ≫ sX) fT n (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) BXT P =
        1 - lcThresholdOver ((ρ ≫ (Spec.map (CommRingCat.ofHom
          (algebraMap X.functionField (AdjoinRoot (Polynomial.X ^ b -
            C (rationalFunctionsEquivFunctionField X φ))))) ≫
          X.fromSpecStalk (genericPoint X)).fromNormalization) ≫ sX) h n
          (divisorOfForm (pullbackRationalPluriForms sX (ρ ≫ (Spec.map (CommRingCat.ofHom
            (algebraMap X.functionField (AdjoinRoot (Polynomial.X ^ b -
              C (rationalFunctionsEquivFunctionField X φ))))) ≫
            X.fromSpecStalk (genericPoint X)).fromNormalization) Ω))
          (QDivisor.toRDivisor (crepantBoundary sX Ω B hB (ρ ≫ (Spec.map (CommRingCat.ofHom
            (algebraMap X.functionField (AdjoinRoot (Polynomial.X ^ b -
              C (rationalFunctionsEquivFunctionField X φ))))) ≫
            X.fromSpecStalk (genericPoint X)).fromNormalization))) P := by
  classical
  obtain ⟨hcontr, hXv, hYv, hΩ0, hKcan, hKB, hb0, hDq, ⟨hD0, hpb⟩, hC1, hC2⟩ := id hK
  haveI := hM.isProjectiveVariety_T
  haveI := hM.isProjectiveVariety_V
  haveI : IsProper sT :=
    (IsProjectiveMorphism.isProjective hM.isProjectiveVariety_T.isProjective).isProper
  haveI : IsProper (h ≫ sT) :=
    (IsProjectiveMorphism.isProjective hM.isProjectiveVariety_V.isProjective).isProper
  haveI : CompactSpace T := QuasiCompact.compactSpace_of_compactSpace sT
  haveI : IsSeparated sY := hcontr.isVariety_target.toIsSeparated
  haveI : Surjective α := hM.surjective_α
  haveI : IsProper (α ≫ sY) := by
    rw [hM.α_comp_sY]
    infer_instance
  haveI : IsProper α := IsProper.of_comp α sY
  set π := (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
      (AdjoinRoot (Polynomial.X ^ b -
        C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization with hπ
  have hsXeq : f ≫ sY = sX := hcontr.comp_eq
  have hstr : (ρ ≫ π) ≫ sX = h ≫ sT := by
    have h1 : (ρ ≫ π ≫ f) ≫ sY = (h ≫ α) ≫ sY := by rw [hM.ρ_comp]
    rw [Category.assoc, Category.assoc, hsXeq, Category.assoc, hM.α_comp_sY] at h1
    rw [Category.assoc]; exact h1
  obtain ⟨Z, hZ, hdense, ℓ, hℓ, hbirℓ⟩ := hM.exists_isBirationalMorphism
  obtain ⟨hgen, hu⟩ := hb_isGenericPoint_and_surjective_of_isBirationalMorphism Z hZ
    (pullback.lift ρ h hM.ρ_comp) ℓ hℓ hbirℓ
  have hsnd : h (genericPoint V) = genericPoint T := by
    have := hb_apply_eq_genericPoint_of_dense (pullback.snd (π ≫ f) α) Z _ hgen hdense
    rwa [← Scheme.Hom.comp_apply, pullback.lift_snd] at this
  haveI : IsDominant h := isDominant_of_apply_generic h hsnd
  have hn : topologicalKrullDim X = n := hKcan.topologicalKrullDim_eq
  haveI : LocallyOfFiniteType (ρ ≫ π) := locallyOfFiniteType_of_comp (ρ ≫ π) sX
  have hdimV : topologicalKrullDim V = topologicalKrullDim X :=
    topologicalKrullDim_eq_of_residue (sX := sX) π f α hM.finite_functionField ρ h
      hM.ρ_comp hu
  have hn' : topologicalKrullDim V = n := hdimV.trans hn
  have hfinV : letI := functionFieldMapAlgebra (ρ ≫ π)
      Module.Finite X.functionField V.functionField :=
    finite_functionField_of_topologicalKrullDim_eq sX (ρ ≫ π) hdimV
  have hW' : IsNormalVariety k ((ρ ≫ π) ≫ sX) := by
    rw [hstr]; exact hM.isNormalVariety_V
  have hsupp : ∀ Z : irreducibleComponents V, (ρ ≫ π) (componentGenericPoint V Z) ∉
      (Divisor.toQDivisor (divisorOfForm Ω) + B).supp := fun Z =>
    notMem_supp_qDivisor (ρ ≫ π) _ Z
  have hpull : ∃ hB' : (∀ Z : irreducibleComponents V, (ρ ≫ π) (componentGenericPoint V Z) ∉
      (Divisor.toQDivisor (divisorOfForm Ω) + B).supp),
      (Divisor.toQDivisor (divisorOfForm Ω) + B).IsPullback (ρ ≫ π) hB'
        (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX (ρ ≫ π) Ω)) +
          crepantBoundary sX Ω B hB (ρ ≫ π)) := by
    refine ⟨hsupp, ?_⟩
    have h1 := QDivisor.isPullback_pullback (f := ρ ≫ π) hB hsupp
    have e : Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX (ρ ≫ π) Ω)) +
        crepantBoundary sX Ω B hB (ρ ≫ π) =
        (Divisor.toQDivisor (divisorOfForm Ω) + B).pullback (f := ρ ≫ π) hB hsupp := by
      unfold crepantBoundary; abel
    rw [e]; exact h1
  have hΩ' : pullbackRationalPluriForms sX (ρ ≫ π) Ω ≠ 0 :=
    pullbackRationalPluriForms_ne_zero_of_dim_eq' (ρ ≫ π) hn hn' hΩ0
  have hKV := isCanonicalDivisor_divisorOfForm' hW' hn' hΩ'
  have hqV := isQCartier_of_isPullback hB hpull.choose_spec
  refine ⟨hΩ', hKV, hpull, hqV, ?_⟩
  obtain ⟨hZi, eN, hνXd, hfTd, hRC, hφTd, hDαd, hpbα⟩ := id hM.isInducedFibration
  have hYT : IsNormalVariety k sT := ⟨inferInstance, inferInstance⟩
  have hcomm : νX ≫ f = fT ≫ α := by
    rw [hνXd, hfTd]
    simp only [Category.assoc, pullback.condition]
  have hfTs : fT ≫ sT = νX ≫ sX := by
    rw [← hM.α_comp_sY, ← hsXeq, ← Category.assoc, ← hcomm, Category.assoc]
  have hcontrT : IsContraction k sT (νX ≫ sX) fT := by
    have h0 := hM.isInducedFibration.isContraction hcontr hYT.1
    rwa [hfTs] at h0
  haveI : IsProper fT := hcontrT.isProper
  haveI : Surjective fT := Scheme.Hom.surjective_of_isIso_app fT hcontrT.isIso_app
  haveI : IsDominant fT := inferInstance
  obtain ⟨hνXp, hνXs, hνXfin⟩ :=
    hM.isInducedFibration.isProper_surjective_finite_functionField hcontr hM.finite_functionField
  haveI := hνXp
  haveI := hνXs
  have hnXT : topologicalKrullDim XT = n :=
    (topologicalKrullDim_eq_of_finite_functionField' (sW := sX) νX hνXfin).trans hn
  have hηX : νX (ν (genericPoint V)) = genericPoint X := by
    rw [← Scheme.Hom.comp_apply, hM.ν_comp_νX]
    exact apply_genericPoint_eq_genericPoint _
  have hgenν : ν (genericPoint V) = genericPoint XT := by
    letI : Algebra X.functionField XT.functionField := (dominantFunctionFieldMap νX).toAlgebra
    have hfin' : Module.Finite X.functionField XT.functionField := by
      convert hνXfin using 3
      exact congrArg RingHom.toAlgebra (dominantFunctionFieldMap_eq_functionFieldMap νX)
    have h0 : Algebra.trdeg X.functionField XT.functionField = 0 :=
      trdeg_eq_zero_iff.mpr (Algebra.IsAlgebraic.of_finite _ _)
    exact eq_genericPoint_of_trdeg_functionField_eq_zero νX h0 _ hηX
  haveI hνdom : IsDominant ν := isDominant_of_apply_generic ν hgenν
  have hfinVT : letI := functionFieldMapAlgebra ν
      Module.Finite XT.functionField V.functionField :=
    rcf_finite_of_tower νX ν (rcf_finite_of_eq (ρ ≫ π) (ν ≫ νX) hM.ν_comp_νX.symm hfinV)
  haveI : IsProper h := IsProper.of_comp h sT
  haveI : Surjective h := ⟨by
    have h1 : IsClosed (Set.range h) := (Scheme.Hom.isClosedMap h).isClosed_range
    have h2 : DenseRange h := IsDominant.denseRange
    rw [← Set.range_eq_univ, ← h1.closure_eq, h2.closure_range]⟩
  have hνs : ν ≫ νX ≫ sX = h ≫ sT := by
    rw [← Category.assoc, hM.ν_comp_νX]; exact hstr
  haveI : IsSeparated (νX ≫ sX) := hcontrT.isVariety_source.toIsSeparated
  haveI : IsProper (ν ≫ νX ≫ sX) := by rw [hνs]; infer_instance
  haveI : IsProper ν := IsProper.of_comp ν (νX ≫ sX)
  haveI : Surjective ν := ⟨by
    have h1 : IsClosed (Set.range ν) := (Scheme.Hom.isClosedMap ν).isClosed_range
    have h2 : DenseRange ν := IsDominant.denseRange
    rw [← Set.range_eq_univ, ← h1.closure_eq, h2.closure_range]⟩
  have hsX : ∀ Z : irreducibleComponents XT, νX (componentGenericPoint XT Z) ∉
      (Divisor.toQDivisor (divisorOfForm Ω) + B).supp := fun Z =>
    notMem_supp_qDivisor νX _ Z
  obtain ⟨B', hBXT, hpb1⟩ : ∃ B' : QDivisor XT, BXT = QDivisor.toRDivisor B' ∧
      ∃ hs1, (Divisor.toQDivisor (divisorOfForm Ω) + B).IsPullback νX hs1
        (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) + B') := by
    have hpullX := QDivisor.isPullback_pullback (f := νX) hB hsX
    have e : Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) +
        crepantBoundary sX Ω B hB νX =
        (Divisor.toQDivisor (divisorOfForm Ω) + B).pullback (f := νX) hB hsX := by
      unfold crepantBoundary; abel
    refine ⟨crepantBoundary sX Ω B hB νX, ?_, hsX, e ▸ hpullX⟩
    have hRCQ := isRCartierPullback_of_isPullback' νX hB hpullX
    rw [← e] at hRCQ
    simp only [map_add, QDivisor.toRDivisor_toQDivisor] at hRCQ
    have h3 := IsRCartierPullback.eq νX hRC hRCQ
    exact add_left_cancel h3
  subst hBXT
  haveI : IsDominant α := inferInstance
  have hKlt : IsKltTrivialFibration (νX ≫ sX) sT fT n (pullbackRationalPluriForms sX νX Ω) B' b
      φT DT :=
    IsKltTrivialFibration.of_isInducedFibration hK hYT hM.α_comp_sY hM.finite_functionField
      hM.isInducedFibration
  have hSub := hKlt.isSubLcOverGenericPoint
  obtain ⟨hs1, hpb1'⟩ := hpb1
  suffices key : ∀ (q : V ⟶ X) [IsDominant q] [LocallyOfFiniteType (q ≫ sX)], ν ≫ νX = q →
      ∀ P : Mori.PrimeDivisor T,
        discriminant (νX ≫ sX) fT n (divisorOfForm (pullbackRationalPluriForms sX νX Ω))
          (QDivisor.toRDivisor B') P =
        1 - lcThresholdOver (q ≫ sX) h n (divisorOfForm (pullbackRationalPluriForms sX q Ω))
          (QDivisor.toRDivisor (crepantBoundary sX Ω B hB q)) P from key _ hM.ν_comp_νX
  intro q _ _ hq
  subst hq
  haveI : LocallyOfFiniteType (ν ≫ νX ≫ sX) := by rw [hνs]; infer_instance
  have hX₁ : IsNormalVariety k (νX ≫ sX) := ⟨hcontrT.isVariety_source, inferInstance⟩
  have hX₂ : IsNormalVariety k (ν ≫ νX ≫ sX) := by rw [hνs]; exact hM.isNormalVariety_V
  have hΩ₁ : pullbackRationalPluriForms sX νX Ω ≠ 0 :=
    pullbackRationalPluriForms_ne_zero_of_dim_eq' νX hn hnXT hΩ0
  have hK₁ := isCanonicalDivisor_divisorOfForm' hX₁ hnXT hΩ₁
  have hKY := isCanonicalDivisor_divisorOfForm' hYT hM.topologicalKrullDim_T hM.ωT_ne_zero
  have hKB₁ : (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) +
      B').IsQCartier := isQCartier_of_isPullback hB hpb1'
  have hs2 : ∀ Z : irreducibleComponents V, ν (componentGenericPoint V Z) ∉
      (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) + B').supp :=
    fun Z => notMem_supp_qDivisor ν _ Z
  have hpb2 := QDivisor.isPullback_pullback (f := ν) hKB₁ hs2
  have hs3 : ∀ Z : irreducibleComponents V, (ν ≫ νX) (componentGenericPoint V Z) ∉
      (Divisor.toQDivisor (divisorOfForm Ω) + B).supp := fun Z =>
    notMem_supp_qDivisor (ν ≫ νX) _ Z
  have hcompP := QDivisor.IsPullback.comp hpb1' hpb2 hs3
  have hpbV := QDivisor.isPullback_pullback (f := ν ≫ νX) hB hs3
  have huniq := (hB.existsUnique_isPullback hs3).unique hcompP hpbV
  have hcompForm : pullbackRationalPluriForms (νX ≫ sX) ν (pullbackRationalPluriForms sX νX Ω) =
      pullbackRationalPluriForms sX (ν ≫ νX) Ω :=
    IsSubLcOverGenericPoint.pullbackRationalPluriForms_comp' νX ν hn hnXT hn' Ω
  have hpbex : ∃ hB₁, (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) +
      B').IsPullback ν hB₁ (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms
        (νX ≫ sX) ν (pullbackRationalPluriForms sX νX Ω))) +
        crepantBoundary sX Ω B hB (ν ≫ νX)) := by
    refine ⟨hs2, ?_⟩
    have e : Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms (νX ≫ sX) ν
        (pullbackRationalPluriForms sX νX Ω))) + crepantBoundary sX Ω B hB (ν ≫ νX) =
        (Divisor.toQDivisor (divisorOfForm Ω) + B).pullback (f := ν ≫ νX) hB hs3 := by
      rw [hcompForm]; unfold crepantBoundary; exact add_sub_cancel _ _
    rw [e]
    exact huniq ▸ hpb2
  have hlem := IsSubLcOverGenericPoint.formalSumPullback_add_discriminant hX₁ hYT fT hfTs h
    (𝟙 T) (by rw [Category.id_comp]; exact hYT) ν hX₂ hfinVT
    (by rw [Category.comp_id]; exact hM.ν_comp_fT) (pullbackRationalPluriForms sX νX Ω) hΩ₁
    hK₁ ωT hM.ωT_ne_zero hKY B' hKB₁ hSub (Or.inr inferInstance)
    (crepantBoundary sX Ω B hB (ν ≫ νX))
  have hres := hlem hpbex
  intro P
  have hP := congrFun hres P
  rw [formalSumPullback_id_apply, Pi.add_apply, Pi.add_apply,
    pullbackRationalPluriForms_id_of_dim ωT hM.topologicalKrullDim_T] at hP
  have h2 := add_left_cancel hP
  rw [h2, hcompForm]
  rfl

end MMP.Flips
