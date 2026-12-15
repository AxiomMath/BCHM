module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.Defs
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.RootCover.Finite
public import MMP.AlgebraicGeometry.FunctionField.FiniteMorphismExtension
public import MMP.AlgebraicGeometry.Morphisms.GenericallyFinite
public import MMP.AlgebraicGeometry.Morphisms.Etale.DivisorLiftAux
import all MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.DominatesRootCover
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibrationFunctionField
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibrationGenericallyFinite

/-!
# Function fields of a semistable root model are finite over `k(X)` and `k(X_T)`

Let `f : X ⟶ Y` be a contraction of normal projective varieties over a field `k` of
characteristic zero, with normalized data `(b, φ)`, `b ≥ 1`, let `π : X̃ ⟶ X` be its root cover,
the normalization of `X` in `L = k(X)[t]/(t^b - φ)`, and let `(T, ω_T, α, Σ_T, V, h, ρ, ν)` be a
semistable root model of `f`, with induced fibration `f_T : X_T ⟶ T` and `ν_X : X_T ⟶ X`. Then
`ν : V ⟶ X_T` is dominant, the function field `k(V)` is a finite extension both of
`(πρ)^* k(X)` and of `ν^* k(X_T)`, and `dim V = dim X_T = dim X`.

`V` is birational to the irreducible component of `X̃ ×_Y T` dominating `T`, whose function
field is `k(X̃) ⊗_{k(Y)} k(T)`, a domain finite over `k(X̃)` since `k(T)` is finite over `k(Y)`,
hence a field finite over `ρ^* k(X̃)`; and `k(X̃)` is finite over `π^* k(X)`. Since `ν_X` is
proper, surjective and generically finite, `dim X_T = dim X`; the closure of `ν(V)` maps onto
`X` because `π ρ = ν_X ν` is surjective, so it has dimension `dim X_T` and equals `X_T`.

## Main results

* `Flips.IsSemistableRootModel.exists_isDominant_and_finite_functionField`: `k(V)` is finite
  over `k(X)` through `(πρ)^*`, `ν` is dominant and `k(V)` is finite over `k(X_T)` through `ν^*`,
  and `dim V = dim X_T = dim X`.

## Implementation notes

* A finite extension of function fields is `Module.Finite` for the algebra structure
  `Mori.functionFieldMapAlgebra` of a dominant morphism. Since `ν^*` is only defined once `ν` is
  known to be dominant, the finiteness over `k(X_T)` is stated under the dominance of `ν` asserted
  alongside it. The dominance of `π ∘ ρ`, which holds for every semistable root model, is an
  instance argument.
* Dimensions are `topologicalKrullDim`.
* [Ambro2004] states the finiteness of `k(V)` for a klt-trivial fibration of normal projective
  complex varieties with normalized data. Here `f` is only assumed to be a contraction
  (`Flips.IsContraction`) of projective varieties, `(b, φ)` is normalized with `b ≥ 1`, the
  polynomial `t^b - 1` splits over `k(X)` (replacing `μ_b ⊆ ℂ ⊆ ℂ(X)`) and `k` has characteristic
  zero. The form `Ω`, the boundary `B` and the divisor `D` enter only through
  `Flips.IsSemistableRootModel`.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

namespace MMP.Flips

open MMP.Mori

open scoped TensorProduct

/-- In the fibre product `X̃ ×_Y T`, if `z` is a generic point of an irreducible component lying
over the generic point of `T`, and the generic fibre of `X̃ ⟶ Y` is geometrically irreducible,
then `z` specializes to every point of `X̃ ×_Y T` over the generic point of `T`. -/
private theorem rcf_specializes_of_snd_eq {Xt Y T : Scheme.{u}} [IrreducibleSpace Xt]
    [IrreducibleSpace Y] [IrreducibleSpace T] (ft : Xt ⟶ Y) (α : T ⟶ Y)
    (hα : α (genericPoint T) = genericPoint Y)
    (gi : GeometricallyIrreducible (ft.fiberToSpecResidueField (genericPoint Y)))
    (z : ↥(pullback ft α)) (hz : pullback.snd ft α z = genericPoint T)
    (hmax : ∀ z', z' ⤳ z → z ⤳ z') (t : ↥(pullback ft α))
    (ht : pullback.snd ft α t = genericPoint T) : z ⤳ t := by
  classical
  have gi' : GeometricallyIrreducible (ft.fiberToSpecResidueField (α (genericPoint T))) := by
    rw [hα]; exact gi
  set η := genericPoint T with hη
  set κ := Spec.map (α.residueFieldMap η) with hκ
  let W := pullback (ft.fiberToSpecResidueField (α η)) κ
  haveI : IrreducibleSpace W := inferInstance
  have hA : IsPullback (Scheme.Hom.fiberι ft (α η)) (ft.fiberToSpecResidueField (α η)) ft
      (Y.fromSpecResidueField (α η)) := IsPullback.of_hasPullback _ _
  have hB : IsPullback (pullback.fst (ft.fiberToSpecResidueField (α η)) κ)
      (pullback.snd (ft.fiberToSpecResidueField (α η)) κ)
      (ft.fiberToSpecResidueField (α η)) κ := IsPullback.of_hasPullback _ _
  have hC := hB.paste_horiz hA
  have hcomm : κ ≫ Y.fromSpecResidueField (α η) = T.fromSpecResidueField η ≫ α :=
    α.SpecMap_residueFieldMap_fromSpecResidueField η
  let ι := T.fromSpecResidueField η
  let u : W ⟶ pullback ft α := pullback.lift
    (pullback.fst (ft.fiberToSpecResidueField (α η)) κ ≫ Scheme.Hom.fiberι ft (α η))
    (pullback.snd (ft.fiberToSpecResidueField (α η)) κ ≫ ι)
    (by rw [hC.w, Category.assoc, hcomm])
  have hu1 : u ≫ pullback.fst ft α = pullback.fst (ft.fiberToSpecResidueField (α η)) κ ≫
      Scheme.Hom.fiberι ft (α η) := pullback.lift_fst _ _ _
  have hu2 : u ≫ pullback.snd ft α = pullback.snd (ft.fiberToSpecResidueField (α η)) κ ≫ ι :=
    pullback.lift_snd _ _ _
  have hL : IsPullback u (pullback.snd (ft.fiberToSpecResidueField (α η)) κ)
      (pullback.snd ft α) ι := by
    refine IsPullback.of_right (h₁₂ := pullback.fst ft α) (h₂₂ := α) ?_ hu2
      (IsPullback.of_hasPullback ft α)
    rw [hu1, ← hcomm]
    exact hC
  obtain ⟨pt⟩ : Nonempty (Spec (T.residueField η)) := inferInstance
  have hpt : ι pt = η := Scheme.fromSpecResidueField_apply _ _
  have hpre : ∀ s : ↥(pullback ft α), pullback.snd ft α s = η → ∃ w : W, u w = s := by
    intro s hs
    obtain ⟨p, hp1, -⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := pullback.snd ft α) (g := ι) s pt (hs.trans hpt.symm)
    refine ⟨hL.isoPullback.inv p, ?_⟩
    rw [← Scheme.Hom.comp_apply, hL.isoPullback_inv_fst]
    exact hp1
  obtain ⟨w1, hw1⟩ := hpre z hz
  obtain ⟨w2, hw2⟩ := hpre t ht
  set w0 : W := genericPoint W with hw0
  have hs : u w0 ⤳ z := by
    rw [← hw1]
    exact (genericPoint_specializes w1).map u.continuous
  have hsz : u w0 = z := ((hs.antisymm (hmax _ hs)).eq)
  have hst : u w0 ⤳ t := by
    rw [← hw2]
    exact (genericPoint_specializes w2).map u.continuous
  rwa [hsz] at hst

/-- `k(V)` is finite over `k(X̃)` through `ρ^*` when `V` maps birationally onto an irreducible
component `Z` of `X̃ ×_Y T` dominating `T`, the generic fibre of `X̃ ⟶ Y` is geometrically
irreducible and `k(T)` is finite over `k(Y)`. -/
private theorem rcf_finite {Xt Y T V : Scheme.{u}} [IsIntegral Xt] [IsIntegral Y] [IsIntegral T]
    [IsIntegral V] [PerfectField Y.functionField] (ft : Xt ⟶ Y) (α : T ⟶ Y) [IsDominant ft]
    [IsDominant α]
    (hα : letI := functionFieldMapAlgebra α
      Module.Finite Y.functionField T.functionField)
    (gi : GeometricallyIrreducible (ft.fiberToSpecResidueField (genericPoint Y)))
    (ρ : V ⟶ Xt) [IsDominant ρ] (h : V ⟶ T) (w : ρ ≫ ft = h ≫ α)
    (C : TopologicalSpace.Closeds ↥(pullback ft α))
    (hZ : (C : Set ↥(pullback ft α)) ∈ irreducibleComponents ↥(pullback ft α))
    (hd : Dense (pullback.snd ft α '' (C : Set ↥(pullback ft α))))
    (ℓ : V ⟶ (Scheme.IdealSheafData.vanishingIdeal C).subscheme)
    (hℓ : ℓ ≫ Scheme.IdealSheafData.subschemeι _ = pullback.lift ρ h w)
    (hbir : IsBirationalMorphism ℓ) :
    letI := functionFieldMapAlgebra ρ
    Module.Finite Xt.functionField V.functionField := by
  classical
  set Z : Set ↥(pullback ft α) := (C : Set ↥(pullback ft α)) with hZdef
  have hZ' := hZ
  rw [irreducibleComponents_eq_maximals_closed] at hZ'
  obtain ⟨hZc, hZi⟩ := hZ'.1
  haveI : IsIntegral (Scheme.IdealSheafData.vanishingIdeal C).subscheme :=
    StacksTag09NX.isIntegral_subscheme_vanishingIdeal_of_isIrreducible C hZi
  set ι := Scheme.IdealSheafData.subschemeι (Scheme.IdealSheafData.vanishingIdeal C) with hι
  have e1 : ρ = (ℓ ≫ ι) ≫ pullback.fst ft α := by
    rw [hℓ, pullback.lift_fst]
  have e2 : h = (ℓ ≫ ι) ≫ pullback.snd ft α := by
    rw [hℓ, pullback.lift_snd]
  subst e1 e2
  haveI : IsDominant ℓ := hbir.isDominant
  have hα' : α (genericPoint T) = genericPoint Y := apply_genericPoint_eq_genericPoint α
  obtain ⟨z, hz⟩ := QuasiSober.sober hZi hZc
  have hzZ : z ∈ Z := hz.mem
  have hsnd : pullback.snd ft α z = genericPoint T := by
    have : closure {pullback.snd ft α z} = Set.univ := by
      apply Set.eq_univ_of_univ_subset
      rw [← hd.closure_eq]
      refine closure_minimal ?_ isClosed_closure
      rintro _ ⟨z', hz', rfl⟩
      exact ((hz.specializes hz').map (Scheme.Hom.continuous _)).mem_closure
    exact (isGenericPoint_def.mpr this).eq (genericPoint_spec T)
  have hmax : ∀ z', z' ⤳ z → z ⤳ z' := by
    intro z' hz'
    have h1 : Z ⊆ closure {z'} := by
      rw [← hz.def]
      exact closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hz'))
        isClosed_closure
    have h2 := hZ'.2 ⟨isClosed_closure, isIrreducible_singleton.closure⟩ h1
    exact specializes_iff_mem_closure.mpr (hz.def ▸ (h2 (subset_closure rfl)))
  have H1 : ∀ t : ↥(pullback ft α), pullback.snd ft α t = genericPoint T →
      t ∈ Set.range ι := by
    intro t ht
    have hs := rcf_specializes_of_snd_eq ft α hα' gi z hsnd hmax t ht
    rw [hι, Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact closure_minimal (Set.singleton_subset_iff.mpr hzZ) hZc
      (specializes_iff_mem_closure.mp hs)
  have H2 : ((ℓ ≫ ι) (genericPoint V)) =
      ι (genericPoint (Scheme.IdealSheafData.vanishingIdeal C).subscheme) := by
    rw [Scheme.Hom.comp_apply, apply_genericPoint_eq_genericPoint ℓ]
  have hbij := hbir.functionFieldMap_bijective
  have hres : Function.Surjective (ℓ.residueFieldMap (genericPoint V)) := by
    have hsq := genIso_square ℓ (genericPoint V) rfl
      (genericPoint (Scheme.IdealSheafData.vanishingIdeal C).subscheme) rfl
      (apply_genericPoint_eq_genericPoint ℓ)
    intro y
    obtain ⟨c, hc⟩ := (genIso V (genericPoint V) rfl).commRingCatIsoToRingEquiv.surjective y
    obtain ⟨b, hb⟩ := hbij.2 c
    refine ⟨(Scheme.residueFieldCongr (apply_genericPoint_eq_genericPoint ℓ)).inv
      ((genIso _ _ rfl).hom b), ?_⟩
    have := ConcreteCategory.congr_hom hsq b
    simp only [CommRingCat.comp_apply, CommRingCat.hom_ofHom] at this
    rw [← this, hb]
    exact hc
  have hιs : Function.Surjective (ι.residueFieldMap (ℓ (genericPoint V))) :=
    residueFieldMap_surjective _ _ (IsPreimmersion.toSurjectiveOnStalks.stalkMap_surjective _)
  have H3 : Function.Surjective ((ℓ ≫ ι).residueFieldMap (genericPoint V)) := by
    have hcomp : Function.Surjective
        ((Scheme.Hom.residueFieldMap ℓ (genericPoint V)).hom.comp
          (Scheme.Hom.residueFieldMap ι (ℓ (genericPoint V))).hom) := hres.comp hιs
    rw [Scheme.residueFieldMap_comp]
    exact hcomp
  obtain ⟨hdom, hex⟩ := core ι (ℓ ≫ ι) hα H1 H2 H3
  letI := functionFieldMapAlgebra ft
  letI := functionFieldMapAlgebra α
  letI := functionFieldMapAlgebra ((ℓ ≫ ι) ≫ pullback.fst ft α)
  haveI := hα
  obtain ⟨e, he⟩ := hex
  let ε' : (Xt.functionField ⊗[Y.functionField] T.functionField) ≃ₐ[Xt.functionField]
      V.functionField :=
    AlgEquiv.ofRingEquiv (f := e) (fun a => by
      have := he a 1
      rw [map_one, mul_one] at this
      exact this)
  exact Module.Finite.equiv ε'.toLinearEquiv

/-- Finiteness of function fields transfers along an equality of morphisms. -/
private theorem rcf_finite_of_eq {X V : Scheme.{u}} [IsIntegral X] [IsIntegral V]
    (p q : V ⟶ X) [IsDominant p] [IsDominant q] (hpq : p = q)
    (hp : letI := functionFieldMapAlgebra p
      Module.Finite X.functionField V.functionField) :
    letI := functionFieldMapAlgebra q
    Module.Finite X.functionField V.functionField := by
  subst hpq
  exact hp

/-- Finiteness of function fields composes. -/
private theorem rcf_finite_comp {X Z V : Scheme.{u}} [IsIntegral X] [IsIntegral Z]
    [IsIntegral V] (g : Z ⟶ X) (ν : V ⟶ Z) [IsDominant g] [IsDominant ν] [IsDominant (ν ≫ g)]
    (hg : letI := functionFieldMapAlgebra g
      Module.Finite X.functionField Z.functionField)
    (hν : letI := functionFieldMapAlgebra ν
      Module.Finite Z.functionField V.functionField) :
    letI := functionFieldMapAlgebra (ν ≫ g)
    Module.Finite X.functionField V.functionField := by
  letI := functionFieldMapAlgebra g
  letI := functionFieldMapAlgebra ν
  letI := functionFieldMapAlgebra (ν ≫ g)
  haveI : IsScalarTower X.functionField Z.functionField V.functionField :=
    IsScalarTower.of_algebraMap_eq fun a =>
      Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply ν g a
  haveI := hg
  haveI := hν
  exact Module.Finite.trans Z.functionField V.functionField

/-- Finiteness of the whole extension gives finiteness of the top part of a tower. -/
private theorem rcf_finite_of_tower {X Z V : Scheme.{u}} [IsIntegral X] [IsIntegral Z]
    [IsIntegral V] (g : Z ⟶ X) (ν : V ⟶ Z) [IsDominant g] [IsDominant ν] [IsDominant (ν ≫ g)]
    (h : letI := functionFieldMapAlgebra (ν ≫ g)
      Module.Finite X.functionField V.functionField) :
    letI := functionFieldMapAlgebra ν
    Module.Finite Z.functionField V.functionField := by
  letI := functionFieldMapAlgebra g
  letI := functionFieldMapAlgebra ν
  letI := functionFieldMapAlgebra (ν ≫ g)
  haveI : IsScalarTower X.functionField Z.functionField V.functionField :=
    IsScalarTower.of_algebraMap_eq fun a =>
      Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply ν g a
  haveI := h
  exact Module.Finite.of_restrictScalars_finite X.functionField Z.functionField V.functionField

/-- A finite extension of function fields of integral schemes locally of finite type over `k`
gives equal dimensions. -/
private theorem rcf_topologicalKrullDim_eq_of_finite {k : Type u} [Field k] {X V : Scheme.{u}}
    [IsIntegral X] [IsIntegral V] (sX : X ⟶ Spec (.of k)) [LocallyOfFiniteType sX]
    (p : V ⟶ X) [IsDominant p] [LocallyOfFiniteType (p ≫ sX)]
    (hfin : letI := functionFieldMapAlgebra p
      Module.Finite X.functionField V.functionField) :
    topologicalKrullDim V = topologicalKrullDim X := by
  letI := functionFieldAlgebra sX
  letI := functionFieldAlgebra (p ≫ sX)
  letI := functionFieldMapAlgebra p
  haveI := isScalarTower_functionFieldMap sX p
  haveI := hfin
  rw [← toENat_trdeg_functionField (sX := sX), ← toENat_trdeg_functionField (sX := p ≫ sX)]
  have h0 : Algebra.trdeg X.functionField V.functionField = 0 :=
    trdeg_eq_zero_iff.mpr (Algebra.IsAlgebraic.of_finite _ _)
  have h1 := trdeg_add_eq k X.functionField (A := V.functionField)
  rw [h0, add_zero] at h1
  rw [h1]

/-- **Function fields of a semistable root model are finite over `k(X)` and `k(X_T)`.** Let
`f : X ⟶ Y` be a contraction of normal projective varieties over a field of characteristic zero,
`(b, φ)` normalized for `f` with `b ≥ 1`, `t^b - 1` split over `k(X)`, and
`(T, ω_T, α, Σ_T, V, ĝ_V, h, ρ, ν)` a semistable root model of `f`, with root cover `π : X̃ ⟶ X`
and induced fibration `f_T : X_T ⟶ T`, `ν_X : X_T ⟶ X`. Then `k(V)` is a finite extension of
`(πρ)^* k(X)`, the morphism `ν : V ⟶ X_T` is dominant and `k(V)` is a finite extension of
`ν^* k(X_T)`, and `dim V = dim X_T = dim X`. -/
@[mmp "lem_msp_eigen_rank_one_function_field_finite"]
public theorem IsSemistableRootModel.exists_isDominant_and_finite_functionField
    {k : Type u} [Field k] [CharZero k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX]
    {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (hX : AlgebraicGeometry.IsProjectiveVariety k sX)
    (hY : AlgebraicGeometry.IsProjectiveVariety k sY)
    {f : X ⟶ Y} (hf : IsContraction k sY sX f)
    {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : RDivisor X} {b : ℕ}
    {φ : (RationalFunctions X)ˣ} {D : QDivisor Y}
    (hφ : IsNormalizedData f b φ) (hb : 0 < b)
    (hsplit : (Polynomial.X ^ b - 1 : X.functionField[X]).Splits)
    {T : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T]
    {sT : T ⟶ Spec (.of k)} {nT : ℕ} {ωT : RationalPluriForms sT nT 1} {α : T ⟶ Y}
    {SigmaT : Divisor T} {V : Scheme.{u}} [IsIntegral V] {gV : rootsOfUnity b k → (V ≅ V)}
    {h : V ⟶ T}
    {ρ : V ⟶ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization}
    [IsDominant (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization)]
    {XT : Scheme.{u}} [IsIntegral XT] [IsLocallyNoetherian XT] [IsNormal XT] [CompactSpace XT]
    {νX : XT ⟶ X} [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)] {fT : XT ⟶ T}
    {BXT : RDivisor XT} {φT : (RationalFunctions XT)ˣ} {DT : QDivisor T} {ν : V ⟶ XT}
    (hM : IsSemistableRootModel sX sY f n Ω B b φ D sT nT ωT α SigmaT gV h ρ νX fT BXT φT DT ν) :
    (letI := functionFieldMapAlgebra (ρ ≫ (Spec.map (CommRingCat.ofHom
        (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization)
     Module.Finite X.functionField V.functionField) ∧
    (∃ _ : IsDominant ν,
      letI := functionFieldMapAlgebra ν
      Module.Finite XT.functionField V.functionField) ∧
    topologicalKrullDim V = topologicalKrullDim XT ∧
    topologicalKrullDim XT = topologicalKrullDim X := by
  classical
  haveI := hX
  haveI := hY
  haveI := hM.isProjectiveVariety_T
  haveI := hM.isProjectiveVariety_V
  haveI hfdom : IsDominant f := isDominant_of_isIso_app f hf.isIso_app
  haveI : IsProper sX := (IsProjectiveMorphism.isProjective hX.isProjective).isProper
  haveI : IsProper sY := (IsProjectiveMorphism.isProjective hY.isProjective).isProper
  haveI : IsProper sT :=
    (IsProjectiveMorphism.isProjective hM.isProjectiveVariety_T.isProjective).isProper
  haveI : IsProper (h ≫ sT) :=
    (IsProjectiveMorphism.isProjective hM.isProjectiveVariety_V.isProjective).isProper
  have hfield : IsField (AdjoinRoot (Polynomial.X ^ b -
      C (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)))) :=
    IsNormalizedData.isField_adjoinRoot hφ hb hsplit
  haveI : Fact (Irreducible (Polynomial.X ^ b -
      C (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)))) :=
    ⟨AdjoinRoot.isField_iff_irreducible.mp hfield⟩
  have gi := rc_geometricallyIntegral sY hf.isIso_app hφ hb hsplit
  set j := Spec.map (CommRingCat.ofHom (algebraMap X.functionField
      (AdjoinRoot (Polynomial.X ^ b -
        C (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)))))) ≫
      X.fromSpecStalk (genericPoint X) with hj
  haveI : IsIntegral j.normalization := inferInstance
  obtain ⟨hπfin, hπsurj, -, -⟩ := isFinite_surjective_isNormal_normalization_adjoinRoot sX
    (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)))
  haveI : IsFinite j.fromNormalization := hπfin
  haveI : Surjective j.fromNormalization := ⟨hπsurj⟩
  haveI : IsDominant j.fromNormalization := inferInstance
  have hπ := finite_functionField_of_isFinite j.fromNormalization
  haveI : Surjective α := hM.surjective_α
  haveI : IsSeparated sY := hf.isVariety_target.toIsSeparated
  haveI : IsProper (α ≫ sY) := by
    rw [hM.α_comp_sY]
    infer_instance
  haveI : IsProper α := IsProper.of_comp α sY
  haveI hρs : Surjective ρ := hM.surjective_ρ hf hφ hb hsplit
  haveI : IsDominant ρ := inferInstance
  haveI : PerfectField Y.functionField := by
    letI := functionFieldAlgebra sY
    haveI : CharZero Y.functionField :=
      charZero_of_injective_algebraMap (algebraMap k Y.functionField).injective
    infer_instance
  obtain ⟨Z, hZ, hd, ℓ, hℓ, hbir⟩ := hM.exists_isBirationalMorphism
  have hρfin := rcf_finite (j.fromNormalization ≫ f) α hM.finite_functionField inferInstance ρ h
    hM.ρ_comp ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩ hZ hd ℓ hℓ hbir
  have hV1 := rcf_finite_comp j.fromNormalization ρ hπ hρfin
  obtain ⟨hνXp, hνXs, hνXfin⟩ :=
    hM.isInducedFibration.isProper_surjective_finite_functionField hf hM.finite_functionField
  have hsV : (ρ ≫ j.fromNormalization) ≫ sX = h ≫ sT := by
    rw [Category.assoc, ← hf.comp_eq, ← Category.assoc j.fromNormalization f sY,
      ← Category.assoc ρ, hM.ρ_comp, Category.assoc, hM.α_comp_sY]
  haveI : LocallyOfFiniteType ((ρ ≫ j.fromNormalization) ≫ sX) := by
    rw [hsV]; infer_instance
  have hdimV := rcf_topologicalKrullDim_eq_of_finite sX (ρ ≫ j.fromNormalization) hV1
  haveI : LocallyOfFiniteType νX := locallyOfFiniteType_of_comp νX sX
  have hdimXT := rcf_topologicalKrullDim_eq_of_finite sX νX hνXfin
  have hηX : νX (ν (genericPoint V)) = genericPoint X := by
    rw [← Scheme.Hom.comp_apply, hM.ν_comp_νX]
    exact apply_genericPoint_eq_genericPoint _
  have hgen : ν (genericPoint V) = genericPoint XT := by
    letI : Algebra X.functionField XT.functionField := (dominantFunctionFieldMap νX).toAlgebra
    have hfin' : Module.Finite X.functionField XT.functionField := by
      convert hνXfin using 3
      exact congrArg RingHom.toAlgebra (dominantFunctionFieldMap_eq_functionFieldMap νX)
    have h0 : Algebra.trdeg X.functionField XT.functionField = 0 :=
      trdeg_eq_zero_iff.mpr (Algebra.IsAlgebraic.of_finite _ _)
    exact eq_genericPoint_of_trdeg_functionField_eq_zero νX h0 _ hηX
  haveI hνdom : IsDominant ν := isDominant_of_apply_generic ν hgen
  have hVν := rcf_finite_of_eq (ρ ≫ j.fromNormalization) (ν ≫ νX) hM.ν_comp_νX.symm hV1
  exact ⟨hV1, ⟨hνdom, rcf_finite_of_tower νX ν hVν⟩, hdimV.trans hdimXT.symm, hdimXT⟩

end MMP.Flips

end
