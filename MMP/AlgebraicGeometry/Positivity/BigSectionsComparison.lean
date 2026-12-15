module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.MMP.Basic
public import MMP.AlgebraicGeometry.Morphisms.Birational.RationalMap
public import MMP.AlgebraicGeometry.Divisor.DivisorialSheaf
public import MMP.AlgebraicGeometry.Divisor.DivisorialSheafCoherent
public import MMP.AlgebraicGeometry.Positivity.RelativeNefBigSurface
public import MMP.AlgebraicGeometry.Divisor.PushforwardDivisorialSheafIso
public import MMP.AlgebraicGeometry.Morphisms.OpenSubschemeFunctionField
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux

/-!
# Comparison of bigness through sections

Let `π : X ⟶ U` and `π' : X' ⟶ U` be projective morphisms of normal varieties, let
`ψ : X ⤏ X'` be a birational map over `U`, through which the function fields `k(X) = k(X')` are
identified, and let `D`, `D'` be `ℝ`-divisors on `X`, `X'`. If `D` is big over `U` and, for every
integer `m ≥ 1` and every open `V ⊆ U`, every section of `𝒪_X(⌊mD⌋)` over `π⁻¹V` is a section of
`𝒪_{X'}(⌊mD'⌋)` over `π'⁻¹V`, then `D'` is big over `U`.

## Main results

* `Mori.RDivisor.IsBigOver.of_isBirational_of_mem_divisorialSubmodule`: for a birational map
  `X ⤏ X'` over `U` and `ℝ`-divisors `D` on `X` and `D'` on `X'`, if `D` is big over `U` and every
  section of `𝒪_X(⌊mD⌋)` is a section of `𝒪_{X'}(⌊mD'⌋)` for all `m ≥ 1`, then `D'` is big over
  `U`.

## Implementation notes

The identification `k(X') ≅ k(X)` through `ψ` is a ring map `t : k(X') →+* k(X)` such that the
point `Spec k(X) ⟶ X'` of `ψ` at the generic point of `X` is `Spec t` followed by the canonical
morphism from the spectrum of the stalk of `X'` at its generic point. It is bijective since `ψ` is
birational, so the inclusion of sections is stated as: for every `g ∈ k(X')`, if `t g` is a
section of `𝒪_X(⌊mD⌋)` over `π⁻¹V` then `g` is a section of `𝒪_{X'}(⌊mD'⌋)` over `π'⁻¹V`. A
rational function is read as a section of the sheaf of rational functions over an open by
restriction from the whole scheme, which is where `Mori.Divisor.divisorialSubmodule` places the
sections of a divisorial sheaf.

The projectivity of `π` is part of the bigness of `D`; the projectivity of `π'` is a hypothesis.
The varieties `X` and `X'` are normal varieties over a field `k`; the base `U` is an arbitrary
scheme.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RDivisor

section Aux

open MMP.Mori Helpers_lem_voc_sections_non_positive Helpers_lem_voc_fg_non_positive Helpers_lem_voc_section_algebra_non_positive

/-- The identification of function fields through a birational map is bijective. -/
private theorem bijective_of_isBirational {X X' : Scheme.{u}} [IsIntegral X] [IsIntegral X']
    {ψ : X.RationalMap X'} (hψ : RationalMap.IsBirational ψ)
    (t : X'.functionField →+* X.functionField)
    (ht : Spec.map (CommRingCat.ofHom t) ≫ X'.fromSpecStalk (genericPoint X') =
      ψ.fromFunctionField) :
    Function.Bijective t := by
  obtain ⟨e, he⟩ := hψ
  have hx : genericPoint X ∈ e.source := genericPoint_mem_of_dense e.dense_source
  have hy : genericPoint X' ∈ e.target := genericPoint_mem_of_dense e.dense_target
  have hφ : ψ.fromFunctionField = e.source.fromSpecStalkOfMem (genericPoint X) hx ≫
      e.iso.hom ≫ e.target.ι := by
    rw [← he, Scheme.RationalMap.fromFunctionField_toRationalMap,
      partialMap_fromFunctionField_eq' _ hx]
    rfl
  haveI : Nonempty e.source := ⟨⟨_, hx⟩⟩
  haveI : Nonempty e.target := ⟨⟨_, hy⟩⟩
  haveI : IsDominant e.source.ι := Opens.isDominant_ι_of_nonempty _
  haveI : IsDominant e.target.ι := Opens.isDominant_ι_of_nonempty _
  haveI : IsDominant (e.iso.hom ≫ e.target.ι) := inferInstance
  have key := functionFieldMap_ι_comp_eq t e.source hx (e.iso.hom ≫ e.target.ι)
    (ht.trans hφ)
  have h1 : Function.Bijective (functionFieldMap e.source.ι) :=
    functionFieldMap_bijective_of_isOpenImmersion e.source.ι ⊤ ⟨⟨_, hx⟩, trivial⟩
  have h2 : Function.Bijective (functionFieldMap (e.iso.hom ≫ e.target.ι)) :=
    functionFieldMap_bijective_of_isOpenImmersion _ ⊤ ⟨Classical.arbitrary _, trivial⟩
  refine ⟨t.injective, fun x => ?_⟩
  obtain ⟨y, hy⟩ := h2.2 (functionFieldMap e.source.ι x)
  refine ⟨y, h1.1 ?_⟩
  rw [← key] at hy
  exact hy

/-- The two points `Spec k(X) ⟶ U` of `π` and `π'` agree through the identification `t`. -/
private theorem comp_eq_of_isOver {X X' U : Scheme.{u}} [IsIntegral X] [IsIntegral X']
    {π : X ⟶ U} {π' : X' ⟶ U} {ψ : X.RationalMap X'} (hover : Flips.RationalMap.IsOver π π' ψ)
    (t : X'.functionField →+* X.functionField)
    (ht : Spec.map (CommRingCat.ofHom t) ≫ X'.fromSpecStalk (genericPoint X') =
      ψ.fromFunctionField) :
    Spec.map (CommRingCat.ofHom t) ≫ X'.fromSpecStalk (genericPoint X') ≫ π' =
      X.fromSpecStalk (genericPoint X) ≫ π := by
  rw [← Category.assoc, ht, ← Flips.RationalMap.fromFunctionField_compHom, hover,
    fromFunctionField_toRationalMap_hom']

/-- The generic points of `X` and `X'` have the same image in `U`. -/
private theorem map_genericPoint_eq {X X' U : Scheme.{u}} [IsIntegral X] [IsIntegral X']
    {π : X ⟶ U} {π' : X' ⟶ U} {ψ : X.RationalMap X'} (hover : Flips.RationalMap.IsOver π π' ψ)
    (t : X'.functionField →+* X.functionField)
    (ht : Spec.map (CommRingCat.ofHom t) ≫ X'.fromSpecStalk (genericPoint X') =
      ψ.fromFunctionField) :
    π (genericPoint X) = π' (genericPoint X') := by
  have h1 := comp_eq_of_isOver hover t ht
  have h2 : π' (X'.fromSpecStalk (genericPoint X')
      ((Spec.map (CommRingCat.ofHom t)) (IsLocalRing.closedPoint X.functionField))) =
      π (X.fromSpecStalk (genericPoint X) (IsLocalRing.closedPoint X.functionField)) :=
    congrArg (fun f => f (IsLocalRing.closedPoint X.functionField)) h1
  have h3 : (Spec.map (CommRingCat.ofHom t)) (IsLocalRing.closedPoint X.functionField) =
      IsLocalRing.closedPoint X'.functionField := Subsingleton.elim _ _
  rw [h3] at h2
  have h4 := Scheme.fromSpecStalk_closedPoint (x := genericPoint X')
  have h5 := Scheme.fromSpecStalk_closedPoint (x := genericPoint X)
  exact (congrArg π h5).symm.trans (h2.symm.trans (congrArg π' h4))

/-- Birational varieties have the same dimension. -/
private theorem topologicalKrullDim_eq_of_isBirational {k : Type u} [Field k]
    {X X' : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sX' : X' ⟶ Spec (.of k)}
    [IsVariety k sX] [IsVariety k sX']
    {ψ : X.RationalMap X'} (hψ : RationalMap.IsBirational ψ) :
    topologicalKrullDim X = topologicalKrullDim X' := by
  obtain ⟨e, -⟩ := hψ
  have hx : genericPoint X ∈ e.source := genericPoint_mem_of_dense e.dense_source
  have hy : genericPoint X' ∈ e.target := genericPoint_mem_of_dense e.dense_target
  haveI : Nonempty e.source := ⟨⟨_, hx⟩⟩
  haveI : Nonempty e.target := ⟨⟨_, hy⟩⟩
  rw [← Stacks.Intersection.RationalEquivalenceProduct.topologicalKrullDim_opens k sX e.source,
    ← Stacks.Intersection.RationalEquivalenceProduct.topologicalKrullDim_opens k sX' e.target]
  exact (Scheme.homeoOfIso e.iso).isHomeomorph.topologicalKrullDim_eq

/-- If an injective linear map has target killed by the maximal ideal and finite, then it does not
decrease the dimension of the residue-field base change. -/
private theorem finrank_baseChange_le {A M M' : Type*} [CommRing A] [IsLocalRing A]
    [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M'] [Module.Finite A M']
    (hM' : ∀ a ∈ IsLocalRing.maximalIdeal A, ∀ m : M', a • m = 0)
    (Φ : M →ₗ[A] M') (hΦ : Function.Injective Φ) :
    Module.finrank (IsLocalRing.ResidueField A) (TensorProduct A (IsLocalRing.ResidueField A) M) ≤
    Module.finrank (IsLocalRing.ResidueField A) (TensorProduct A (IsLocalRing.ResidueField A) M') := by
  let I := IsLocalRing.maximalIdeal A
  let f : TensorProduct A (A ⧸ I) M →ₗ[A] TensorProduct A (A ⧸ I) M' :=
    TensorProduct.map LinearMap.id Φ
  have hinj : Function.Injective f := by
    have hcomm : ∀ x, TensorProduct.quotTensorEquivQuotSMul M' I (f x) =
        Submodule.mapQ (I • (⊤ : Submodule A M)) (I • (⊤ : Submodule A M')) Φ
          (Submodule.smul_top_le_comap_smul_top I Φ)
          (TensorProduct.quotTensorEquivQuotSMul M I x) := by
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul r m =>
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
        simp [f, TensorProduct.quotTensorEquivQuotSMul_mk_tmul]
      | add x y hx hy => simp [map_add, hx, hy]
    intro x y hxy
    refine (TensorProduct.quotTensorEquivQuotSMul M I).injective ?_
    have h1 := hcomm (x - y)
    rw [map_sub, hxy, sub_self, map_sub] at h1
    obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _
      (TensorProduct.quotTensorEquivQuotSMul M I x)
    obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _
      (TensorProduct.quotTensorEquivQuotSMul M I y)
    rw [← hz, ← hw] at h1 ⊢
    rw [map_zero, ← Submodule.Quotient.mk_sub, Submodule.mapQ_apply, map_sub, eq_comm,
      Submodule.Quotient.mk_eq_zero] at h1
    have h2 : Φ z - Φ w = 0 :=
      Submodule.smul_induction_on h1 (fun a ha m _ => hM' a ha m)
        (fun x y hx hy => by rw [hx, hy, add_zero])
    rw [hΦ (sub_eq_zero.mp h2)]
  let F : TensorProduct A (IsLocalRing.ResidueField A) M →ₗ[IsLocalRing.ResidueField A]
      TensorProduct A (IsLocalRing.ResidueField A) M' := LinearMap.baseChange _ Φ
  haveI : Module.Finite (IsLocalRing.ResidueField A)
      (TensorProduct A (IsLocalRing.ResidueField A) M') := Module.Finite.base_change A _ M'
  exact LinearMap.finrank_le_finrank_of_injective (f := F) hinj

/-- The maximal ideal of the stalk of the base at the image of the generic point of an integral
scheme `X` acts by zero on the stalk of `π_* F`. -/
private theorem maximalIdeal_smul_stalk_pushforward {X S : Scheme.{u}} [IsIntegral X] (π : X ⟶ S)
    (F : X.Modules) (a : S.presheaf.stalk (π (genericPoint X)))
    (ha : a ∈ IsLocalRing.maximalIdeal (S.presheaf.stalk (π (genericPoint X))))
    (z : ((Scheme.Modules.pushforward π).obj F).presheaf.stalk (π (genericPoint X))) :
    a • z = 0 := by
  obtain ⟨V, hyV, r, rfl⟩ := S.presheaf.exists_germ_eq a
  obtain ⟨W, hWV, hyW, ζ, rfl⟩ := TopCat.Presheaf.exists_le_germ_eq
    ((Scheme.Modules.pushforward π).obj F).val.presheaf z hyV
  rw [← S.presheaf.germ_res_apply (homOfLE hWV) _ hyW r] at ha ⊢
  generalize (S.presheaf.map (homOfLE hWV).op) r = r' at ha ⊢
  have key := PresheafOfModules.germ_smul (R := S.presheaf)
    ((Scheme.Modules.pushforward π).obj F).val (π (genericPoint X)) W hyW r' ζ
  erw [← key]
  have hr : π.app W r' = 0 := by
    have hx : genericPoint X ∈ π ⁻¹ᵁ W := hyW
    refine germ_injective_of_isIntegral X (genericPoint X) hx ?_
    have h1 := congrArg (fun f => f r') (Scheme.Hom.germ_stalkMap π W (genericPoint X) hyW)
    simp only [CategoryTheory.comp_apply] at h1
    rw [map_zero, ← h1]
    by_contra hne
    obtain ⟨b, hb⟩ := (isField_stalk_genericPoint X).mul_inv_cancel hne
    have hu : IsUnit (ConcreteCategory.hom (Scheme.Hom.stalkMap π (genericPoint X))
        (ConcreteCategory.hom (S.presheaf.germ W (π (genericPoint X)) hyW) r')) :=
      isUnit_iff_exists_inv.mpr ⟨b, hb⟩
    exact ((IsLocalRing.mem_maximalIdeal _).mp ha)
      (isUnit_of_map_unit (ConcreteCategory.hom (Scheme.Hom.stalkMap π (genericPoint X))) _ hu)
  refine (congrArg (ConcreteCategory.hom (TopCat.Presheaf.germ
    ((Scheme.Modules.pushforward π).obj F).val.presheaf W (π (genericPoint X)) hyW)) ?_).trans
    (map_zero _)
  change (π.app W r') • (show Γ(F, π ⁻¹ᵁ W) from ζ) = 0
  rw [hr, zero_smul]

/-- The value at the closed point of `Spec R ⟶ Z ⟶ U` of a section of `U`. -/
private theorem stalkClosedPointTo_germ_comp {Z U : Scheme.{u}} {R : CommRingCat.{u}}
    [IsLocalRing R] (x : Z) (f : Z.presheaf.stalk x ⟶ R) [IsLocalHom f.hom] (π : Z ⟶ U)
    (V : U.Opens)
    (hV : ((Spec.map f ≫ Z.fromSpecStalk x) ≫ π) (IsLocalRing.closedPoint R) ∈ V)
    (r : Γ(U, V)) (hx : x ∈ π ⁻¹ᵁ V) :
    (Scheme.stalkClosedPointTo ((Spec.map f ≫ Z.fromSpecStalk x) ≫ π)).hom
      ((U.presheaf.germ V _ hV).hom r) =
      f.hom ((Z.presheaf.germ (π ⁻¹ᵁ V) x hx).hom (π.app V r)) := by
  rw [Scheme.stalkClosedPointTo_comp]
  have hy : (Spec.map f ≫ Z.fromSpecStalk x) (IsLocalRing.closedPoint R) ∈ π ⁻¹ᵁ V := hV
  have h2 := congrArg (fun φ => φ.hom r) (Scheme.Hom.germ_stalkMap π V _ hV)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
  have h3 := congrArg (fun φ => φ.hom (π.app V r))
    (Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk f (π ⁻¹ᵁ V) hy)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h3
  change (Scheme.stalkClosedPointTo (Spec.map f ≫ Z.fromSpecStalk x)).hom
    ((Scheme.Hom.stalkMap π _).hom ((U.presheaf.germ V _ hV).hom r)) = _
  erw [h2]
  exact h3

/-- The value at the closed point of equal morphisms `Spec R ⟶ U` of a section of `U`. -/
private theorem stalkClosedPointTo_germ_congr {U : Scheme.{u}} {R : CommRingCat.{u}}
    [IsLocalRing R] (f g : Spec R ⟶ U) (h : f = g) (V : U.Opens)
    (hf : f (IsLocalRing.closedPoint R) ∈ V) (hg : g (IsLocalRing.closedPoint R) ∈ V)
    (r : Γ(U, V)) :
    (Scheme.stalkClosedPointTo f).hom ((U.presheaf.germ V _ hf).hom r) =
      (Scheme.stalkClosedPointTo g).hom ((U.presheaf.germ V _ hg).hom r) := by
  subst h
  rfl

/-- The identification of function fields is compatible with the maps from the base. -/
private theorem germ_compat {X X' U : Scheme.{u}} [IsIntegral X] [IsIntegral X']
    (π : X ⟶ U) (π' : X' ⟶ U) (t : X'.functionField →+* X.functionField)
    (h1 : Spec.map (CommRingCat.ofHom t) ≫ X'.fromSpecStalk (genericPoint X') ≫ π' =
      X.fromSpecStalk (genericPoint X) ≫ π)
    (V : U.Opens) (hx : genericPoint X ∈ π ⁻¹ᵁ V) (hx' : genericPoint X' ∈ π' ⁻¹ᵁ V)
    (r : Γ(U, V)) :
    t ((X'.presheaf.germ (π' ⁻¹ᵁ V) _ hx').hom (π'.app V r)) =
      (X.presheaf.germ (π ⁻¹ᵁ V) _ hx).hom (π.app V r) := by
  haveI : IsLocalHom (CommRingCat.ofHom t).hom := by
    refine ⟨fun a ha => ?_⟩
    by_cases h0 : a = 0
    · subst h0
      have h1 : IsUnit (0 : X.functionField) := by simpa using ha
      exact absurd h1 not_isUnit_zero
    · exact Ne.isUnit h0
  have h2 : (Spec.map (CommRingCat.ofHom t) ≫ X'.fromSpecStalk (genericPoint X')) ≫ π' =
      (Spec.map (𝟙 (X.presheaf.stalk (genericPoint X))) ≫ X.fromSpecStalk (genericPoint X)) ≫ π := by
    rw [Category.assoc, h1, Spec.map_id, Category.id_comp]
  have hV : ((Spec.map (CommRingCat.ofHom t) ≫ X'.fromSpecStalk (genericPoint X')) ≫ π')
      (IsLocalRing.closedPoint X.functionField) ∈ V := by
    have h3 : (Spec.map (CommRingCat.ofHom t)) (IsLocalRing.closedPoint X.functionField) =
        IsLocalRing.closedPoint X'.functionField := Subsingleton.elim _ _
    change π' (X'.fromSpecStalk (genericPoint X')
      ((Spec.map (CommRingCat.ofHom t)) (IsLocalRing.closedPoint X.functionField))) ∈ V
    rw [h3]
    have h4 := Scheme.fromSpecStalk_closedPoint (x := genericPoint X')
    erw [h4]
    exact hx'
  have hV2 : ((Spec.map (𝟙 (X.presheaf.stalk (genericPoint X))) ≫
      X.fromSpecStalk (genericPoint X)) ≫ π) (IsLocalRing.closedPoint X.functionField) ∈ V := by
    have h4 := Scheme.fromSpecStalk_closedPoint (x := genericPoint X)
    change π (X.fromSpecStalk (genericPoint X) (IsLocalRing.closedPoint X.functionField)) ∈ V
    erw [h4]
    exact hx
  have A := stalkClosedPointTo_germ_comp (genericPoint X') (CommRingCat.ofHom t) π' V hV r hx'
  have B := stalkClosedPointTo_germ_comp (genericPoint X) (𝟙 (X.presheaf.stalk (genericPoint X))) π V hV2 r hx
  have C := stalkClosedPointTo_germ_congr _ _ h2 V hV hV2 r
  exact A.symm.trans (C.trans B)

section Stalk

variable {Z : Scheme.{u}} {F G : Z.Modules}

private lemma germM_smul' (M : Z.Modules) (y : Z) (W : Z.Opens) (hy : y ∈ W) (r : Γ(Z, W))
    (m : Γ(M, W)) :
    TopCat.Presheaf.germ M.val.presheaf W y hy (r • m) =
      Z.presheaf.germ W y hy r • TopCat.Presheaf.germ M.val.presheaf W y hy m :=
  PresheafOfModules.germ_smul M.val y W hy r m

/-- The map on stalks (as abelian groups) induced by a morphism of modules. -/
private noncomputable def stalkMapAb (φ : F ⟶ G) (y : Z) :
    TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf y ⟶
      TopCat.Presheaf.stalk (C := Ab.{u}) G.val.presheaf y :=
  (TopCat.Presheaf.stalkFunctor Ab.{u} y).map φ.mapPresheaf

private lemma stalkMapAb_germ (φ : F ⟶ G) (y : Z) {W : Z.Opens} (hy : y ∈ W) (ξ : Γ(F, W)) :
    stalkMapAb φ y (TopCat.Presheaf.germ F.val.presheaf W y hy ξ) =
      TopCat.Presheaf.germ G.val.presheaf W y hy (φ.app W ξ) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply W y hy φ.mapPresheaf ξ

private lemma stalkMapAb_smul (φ : F ⟶ G) (y : Z) (ρ : Z.presheaf.stalk y)
    (n : TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf y) :
    stalkMapAb φ y (ρ • n) = ρ • stalkMapAb φ y n := by
  obtain ⟨V, hyV, ξ, hξ⟩ := Z.presheaf.exists_germ_eq ρ
  obtain ⟨W, hWV, hyW, ζ, hζ⟩ := TopCat.Presheaf.exists_le_germ_eq F.val.presheaf n hyV
  subst hξ
  subst hζ
  have key : ∀ (r : Γ(Z, W)) (m : Γ(F, W)),
      stalkMapAb φ y (Z.presheaf.germ W y hyW r •
          TopCat.Presheaf.germ F.val.presheaf W y hyW m) =
        Z.presheaf.germ W y hyW r •
          stalkMapAb φ y (TopCat.Presheaf.germ F.val.presheaf W y hyW m) := by
    intro r m
    rw [← germM_smul' F y W hyW r m, stalkMapAb_germ φ y hyW,
      stalkMapAb_germ φ y hyW m, ← germM_smul' G y W hyW r (φ.app W m)]
    congr 1
    exact Scheme.Modules.Hom.app_smul φ r m
  rw [← Z.presheaf.germ_res_apply (homOfLE hWV) y hyW ξ]
  exact key _ ζ

/-- The stalk map of a morphism of modules is injective when the maps on sections over the
neighbourhoods of the point are. -/
private theorem stalkMapAb_injective (φ : F ⟶ G) (y : Z)
    (h : ∀ V : Z.Opens, y ∈ V → Function.Injective (φ.app V)) :
    Function.Injective (ConcreteCategory.hom (stalkMapAb φ y)) := by
  refine (injective_iff_map_eq_zero (ConcreteCategory.hom (stalkMapAb φ y))).2 fun z hz => ?_
  obtain ⟨W, hW, ζ, rfl⟩ := TopCat.Presheaf.germ_exist F.val.presheaf z
  replace hz := (stalkMapAb_germ φ y hW ζ).symm.trans hz
  have h0 : TopCat.Presheaf.germ G.val.presheaf W y hW (φ.app W ζ) =
      TopCat.Presheaf.germ G.val.presheaf W y hW 0 := by rw [hz, map_zero]
  obtain ⟨W', hW', i, j, hij⟩ := TopCat.Presheaf.germ_eq G.val.presheaf y hW hW _ _ h0
  have hnat := ConcreteCategory.congr_hom (φ.mapPresheaf.naturality i.op) ζ
  have h1 : φ.app W' (F.val.presheaf.map i.op ζ) = 0 := by
    have : φ.app W' (F.val.presheaf.map i.op ζ) = G.val.presheaf.map i.op (φ.app W ζ) := hnat
    rw [this, hij]
    exact map_zero _
  have h2 : F.val.presheaf.map i.op ζ = 0 := h W' hW' (h1.trans (map_zero _).symm)
  rw [← TopCat.Presheaf.germ_res_apply F.val.presheaf i y hW' ζ, h2, map_zero]

/-- The map on stalks induced by a morphism of modules, as a linear map over the stalk of the
structure sheaf. -/
private noncomputable def stalkMapL (φ : F ⟶ G) (y : Z) :
    F.presheaf.stalk y →ₗ[Z.presheaf.stalk y] G.presheaf.stalk y :=
  { toFun := stalkMapAb φ y
    map_add' := map_add _
    map_smul' := stalkMapAb_smul φ y }

/-- The fibre rank does not decrease along a morphism of modules which is injective on stalks,
when the target stalk is finite and killed by the maximal ideal. -/
private theorem fiberRank_le_of_stalkMapAb_injective (φ : F ⟶ G) (y : Z)
    (hinj : Function.Injective (ConcreteCategory.hom (stalkMapAb φ y)))
    [Module.Finite (Z.presheaf.stalk y) (G.presheaf.stalk y)]
    (hG : ∀ a ∈ IsLocalRing.maximalIdeal (Z.presheaf.stalk y), ∀ m : G.presheaf.stalk y,
      a • m = 0) :
    Scheme.Modules.fiberRank F y ≤ Scheme.Modules.fiberRank G y := by
  unfold Scheme.Modules.fiberRank
  exact finrank_baseChange_le hG (stalkMapL φ y) hinj

/-- A retraction of modules induces a surjection on stalks. -/
private theorem stalkMapL_surjective_of_comp_eq_id (φ : F ⟶ G) (ψ : G ⟶ F) (h : φ ≫ ψ = 𝟙 F)
    (y : Z) : Function.Surjective (stalkMapL ψ y) := by
  intro z
  obtain ⟨W, hW, ζ, rfl⟩ := TopCat.Presheaf.germ_exist F.val.presheaf z
  refine ⟨TopCat.Presheaf.germ G.val.presheaf W y hW (φ.app W ζ), ?_⟩
  change stalkMapAb ψ y _ = _
  rw [stalkMapAb_germ]
  have h2 : ψ.app W (φ.app W ζ) = ζ :=
    ConcreteCategory.congr_hom (show φ.app W ≫ ψ.app W = 𝟙 _ from by
      rw [← Scheme.Modules.Hom.comp_app, h]; rfl) ζ
  rw [h2]

end Stalk

/-- A module over a local ring which is killed by the maximal ideal is finite as soon as its base
change to the residue field is. -/
private theorem moduleFinite_of_finite_baseChange {A M : Type*} [CommRing A] [IsLocalRing A]
    [AddCommGroup M] [Module A M]
    (hM : ∀ a ∈ IsLocalRing.maximalIdeal A, ∀ m : M, a • m = 0)
    (h : Module.Finite (IsLocalRing.ResidueField A)
      (TensorProduct A (IsLocalRing.ResidueField A) M)) : Module.Finite A M := by
  let I := IsLocalRing.maximalIdeal A
  have hI : I • (⊤ : Submodule A M) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    exact Submodule.smul_induction_on hx (fun a ha m _ => hM a ha m)
      (fun x y hx hy => by rw [hx, hy, add_zero])
  let e : TensorProduct A (A ⧸ I) M ≃ₗ[A] M ⧸ (I • (⊤ : Submodule A M)) :=
    TensorProduct.quotTensorEquivQuotSMul M I
  haveI : Module.Finite A (IsLocalRing.ResidueField A) :=
    Module.Finite.of_surjective (Algebra.linearMap A (IsLocalRing.ResidueField A))
      Ideal.Quotient.mk_surjective
  have h2 : Module.Finite A (TensorProduct A (IsLocalRing.ResidueField A) M) :=
    Module.Finite.trans (IsLocalRing.ResidueField A) _
  have h3 : Module.Finite A (TensorProduct A (A ⧸ I) M) := h2
  haveI : Module.Finite A (M ⧸ (I • (⊤ : Submodule A M))) :=
    Module.Finite.equiv e
  exact Module.Finite.equiv
    ((Submodule.quotEquivOfEq _ _ hI).trans (Submodule.quotEquivOfEqBot ⊥ rfl))

/-- The base change to the residue field of a module killed by the maximal ideal which is not
finite has dimension `0`. -/
private theorem finrank_baseChange_eq_zero_of_not_finite {A M : Type*} [CommRing A]
    [IsLocalRing A] [AddCommGroup M] [Module A M]
    (hM : ∀ a ∈ IsLocalRing.maximalIdeal A, ∀ m : M, a • m = 0) (hnf : ¬ Module.Finite A M) :
    Module.finrank (IsLocalRing.ResidueField A)
      (TensorProduct A (IsLocalRing.ResidueField A) M) = 0 :=
  Module.finrank_of_not_finite fun h => hnf (moduleFinite_of_finite_baseChange hM h)

open CategoryTheory.Limits in
/-- **Finiteness of the stalk of a direct image at the image of the generic point.** For a proper
morphism `f` from an integral locally Noetherian scheme and a coherent module `G`, the stalk of
`f_* G` at `f(ξ)` is a finite module, with no hypothesis on the base. -/
private theorem moduleFinite_stalk_pushforward {X Y : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] (f : X ⟶ Y) [IsProper f] (G : X.Modules) [G.IsCoherent] :
    Module.Finite (Y.presheaf.stalk (f (genericPoint X)))
      (((Scheme.Modules.pushforward f).obj G).presheaf.stalk (f (genericPoint X))) := by
  by_contra hnf
  haveI : IsSeparated f := inferInstance
  haveI : QuasiSeparated f := IsSeparated.instQuasiSeparated f
  haveI : G.IsQuasicoherent := isQuasicoherent_of_isCoherent G
  let G2 : X.Modules := G ⊞ X.unitModule
  haveI : G2.IsQuasicoherent := Scheme.Modules.isQuasicoherent_biprod _ _
  have hcomp : (Scheme.Modules.pushforward f).map (biprod.inl : G ⟶ G2) ≫
      (Scheme.Modules.pushforward f).map (biprod.fst : G2 ⟶ G) = 𝟙 _ := by
    rw [← (Scheme.Modules.pushforward f).map_comp, biprod.inl_fst,
      (Scheme.Modules.pushforward f).map_id]
  have hnf2 : ¬ Module.Finite (Y.presheaf.stalk (f (genericPoint X)))
      (((Scheme.Modules.pushforward f).obj G2).presheaf.stalk (f (genericPoint X))) := fun h2 =>
    hnf (Module.Finite.of_surjective _
      (stalkMapL_surjective_of_comp_eq_id _ _ hcomp (f (genericPoint X))))
  have hrank : MMP.Mori.relativeGenericRank f G2 = 0 := by
    unfold MMP.Mori.relativeGenericRank Scheme.Modules.fiberRank
    exact finrank_baseChange_eq_zero_of_not_finite
      (maximalIdeal_smul_stalk_pushforward f G2) hnf2
  have h1 := MMP.Mori.relativeGenericRank_eq_finrank_fibre f G2
  rw [hrank] at h1
  haveI : IsLocallyNoetherian (f.fiber (f (genericPoint X))) :=
    isLocallyNoetherian_fiber_of_locallyOfFiniteType f _
  haveI : IsProper (f.fiberToSpecResidueField (f (genericPoint X))) :=
    MMP.Flips.isProper_fiberToSpecResidueField f _
  haveI : Nonempty (f.fiber (f (genericPoint X))) := by
    have hmem : genericPoint X ∈ Set.range (f.fiberι (f (genericPoint X))) := by
      rw [Scheme.Hom.range_fiberι]; rfl
    obtain ⟨p, -⟩ := hmem
    exact ⟨p⟩
  haveI : ((Scheme.Modules.pullback (f.fiberι (f (genericPoint X)))).obj G).IsCoherent :=
    isCoherent_pullback _ G
  haveI := finiteDimensional_cohomologyOverField_of_isProper
    (Y.residueField (f (genericPoint X)))
    (f.fiberToSpecResidueField (f (genericPoint X)))
    ((Scheme.Modules.pullback (f.fiberι (f (genericPoint X)))).obj G) 0
  have hposU : 0 < Module.finrank (Y.residueField (f (genericPoint X)))
      (cohomologyOverField (Y.residueField (f (genericPoint X)))
        (f.fiberToSpecResidueField (f (genericPoint X)))
        ((Scheme.Modules.pullback (f.fiberι (f (genericPoint X)))).obj X.unitModule) 0) := by
    rw [finrank_cohomologyOverField_eq_of_iso _ _
      (Scheme.Modules.pullbackUnitIso (f.fiberι (f (genericPoint X)))) 0]
    exact finrank_cohomologyOverField_unit_zero_pos _ _
  haveI := Module.finite_of_finrank_pos hposU
  obtain ⟨eL⟩ := nonempty_cohomologyOverField_biprod_linearEquiv
    (Y.residueField (f (genericPoint X))) (f.fiberToSpecResidueField (f (genericPoint X)))
    ((Scheme.Modules.pullback (f.fiberι (f (genericPoint X)))).obj G)
    ((Scheme.Modules.pullback (f.fiberι (f (genericPoint X)))).obj X.unitModule) 0
  haveI := preservesBinaryBiproduct_of_preservesBiproduct
    (Scheme.Modules.pullback (f.fiberι (f (genericPoint X)))) G X.unitModule
  let eB : (Scheme.Modules.pullback (f.fiberι (f (genericPoint X)))).obj G2 ≅
      (Scheme.Modules.pullback (f.fiberι (f (genericPoint X)))).obj G ⊞
        (Scheme.Modules.pullback (f.fiberι (f (genericPoint X)))).obj X.unitModule :=
    (Scheme.Modules.pullback (f.fiberι (f (genericPoint X)))).mapBiprod G X.unitModule
  have h2 := finrank_cohomologyOverField_eq_of_iso (Y.residueField (f (genericPoint X)))
    (f.fiberToSpecResidueField (f (genericPoint X))) eB 0
  rw [h2, eL.finrank_eq, Module.finrank_prod] at h1
  omega

/-- **Comparison of generic ranks along an inclusion of sections.** -/
private theorem relativeGenericRank_le_of_hom {X X' U : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral X'] [IsLocallyNoetherian X']
    [IsNormal X'] (π : X ⟶ U) (π' : X' ⟶ U) [IsProper π']
    (hη : π (genericPoint X) = π' (genericPoint X')) (A : Divisor X) (A' : Divisor X')
    [A'.divisorialSheaf.IsCoherent] (τ : X.functionField →+* X'.functionField)
    (hC : ∀ (V : U.Opens) (r : Γ(U, V)), ∃ c : X.functionField,
      restrictFunctionField X (π ⁻¹ᵁ V) c = algebraMap Γ(X, π ⁻¹ᵁ V) _ (π.app V r) ∧
      restrictFunctionField X' (π' ⁻¹ᵁ V) (τ c) = algebraMap Γ(X', π' ⁻¹ᵁ V) _ (π'.app V r))
    (hV : ∀ (V : U.Opens) (c : X.functionField),
      restrictFunctionField X (π ⁻¹ᵁ V) c ∈ A.divisorialSubmodule (π ⁻¹ᵁ V) →
        restrictFunctionField X' (π' ⁻¹ᵁ V) (τ c) ∈ A'.divisorialSubmodule (π' ⁻¹ᵁ V)) :
    MMP.Mori.relativeGenericRank π A.divisorialSheaf ≤
      MMP.Mori.relativeGenericRank π' A'.divisorialSheaf := by
  obtain ⟨Φ, hΦ⟩ := exists_hom_pushforward_divisorialSheaf π π' hη A A' τ hC hV
  unfold MMP.Mori.relativeGenericRank
  suffices key : ∀ y : U, π' (genericPoint X') = y →
      Scheme.Modules.fiberRank ((Scheme.Modules.pushforward π).obj A.divisorialSheaf) y ≤
        Scheme.Modules.fiberRank ((Scheme.Modules.pushforward π').obj A'.divisorialSheaf) y by
    rw [hη]
    exact key _ rfl
  rintro y rfl
  haveI := moduleFinite_stalk_pushforward π' A'.divisorialSheaf
  refine fiberRank_le_of_stalkMapAb_injective Φ _ (stalkMapAb_injective Φ _ ?_) ?_
  · intro V hxV s1 s2 h
    obtain ⟨x1, hx1⟩ := s1
    obtain ⟨x2, hx2⟩ := s2
    obtain ⟨c1, rfl⟩ := restrictFunctionField_surjective X (π ⁻¹ᵁ V) x1
    obtain ⟨c2, rfl⟩ := restrictFunctionField_surjective X (π ⁻¹ᵁ V) x2
    have e1 := hΦ V c1 hx1
    have e2 := hΦ V c2 hx2
    have hx' : genericPoint X' ∈ π' ⁻¹ᵁ V := hxV
    have h1 : restrictFunctionField X' (π' ⁻¹ᵁ V) (τ c1) =
        restrictFunctionField X' (π' ⁻¹ᵁ V) (τ c2) := by
      rw [← e1, ← e2, h]
    have h2 := τ.injective ((bijective_restrict _ hx').1 h1)
    subst h2
    rfl
  · exact maximalIdeal_smul_stalk_pushforward π' A'.divisorialSheaf

end Aux

/-- **Comparison of bigness through sections.** Let `π : X ⟶ U`, `π' : X' ⟶ U` be projective
morphisms of normal varieties, `ψ : X ⤏ X'` a birational map over `U` with identification of
function fields `t : k(X') →+* k(X)`, and `D`, `D'` `ℝ`-divisors on `X`, `X'`. If `D` is big over
`U` and for every `m ≥ 1` and every open `V ⊆ U` the sections of `𝒪_X(⌊mD⌋)` over `π⁻¹V` are
sections of `𝒪_{X'}(⌊mD'⌋)` over `π'⁻¹V`, then `D'` is big over `U`. -/
@[mmp "lem_bcv_poly_big_comparison"]
public theorem IsBigOver.of_isBirational_of_mem_divisorialSubmodule {k : Type u} [Field k]
    {X X' U : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X']
    {sX : X ⟶ Spec (.of k)} {sX' : X' ⟶ Spec (.of k)}
    (hX : IsNormalVariety k sX) (hX' : IsNormalVariety k sX')
    {π : X ⟶ U} {π' : X' ⟶ U} (hπ' : IsGrothendieckProjective π')
    {ψ : X.RationalMap X'} (hψ : RationalMap.IsBirational ψ)
    (hover : Flips.RationalMap.IsOver π π' ψ)
    (t : X'.functionField →+* X.functionField)
    (ht : Spec.map (CommRingCat.ofHom t) ≫ X'.fromSpecStalk (genericPoint X') =
      ψ.fromFunctionField)
    {D : RDivisor X} {D' : RDivisor X'} (hD : D.IsBigOver π)
    (hsec : ∀ m : ℕ, 0 < m → ∀ (V : U.Opens) (g : X'.functionField),
      (rationalFunctionsPresheaf X).map (homOfLE le_top : π ⁻¹ᵁ V ⟶ ⊤).op
          ((rationalFunctionsPresheafTopEquiv X).symm
            ((rationalFunctionsEquivFunctionField X).symm (t g)))
          ∈ (DivisorWithCoeffs.roundDown ((m : ℝ) • D)).divisorialSubmodule (π ⁻¹ᵁ V) →
        (rationalFunctionsPresheaf X').map (homOfLE le_top : π' ⁻¹ᵁ V ⟶ ⊤).op
            ((rationalFunctionsPresheafTopEquiv X').symm
              ((rationalFunctionsEquivFunctionField X').symm g))
          ∈ (DivisorWithCoeffs.roundDown ((m : ℝ) • D')).divisorialSubmodule (π' ⁻¹ᵁ V)) :
    D'.IsBigOver π' := by
  haveI := hX.1
  haveI := hX'.1
  haveI : IsProper π' := AlgebraicGeometry.IsProjective.isProper hπ'
  have htb := bijective_of_isBirational hψ t ht
  have hpt := map_genericPoint_eq hover t ht
  have h1 := comp_eq_of_isOver hover t ht
  obtain ⟨-, hdom, a, b, ha, hb, hlim⟩ := hD
  have hdom' : IsDominant π' := by
    rw [isDominant_iff_closure_genericPoint] at hdom ⊢
    rwa [← hpt]
  have hdim : topologicalKrullDim X = topologicalKrullDim X' :=
    topologicalKrullDim_eq_of_isBirational (sX := sX) (sX' := sX') hψ
  refine ⟨hπ', hdom', a, b, hdim ▸ ha, hb, ?_⟩
  refine lt_of_lt_of_le hlim (Filter.limsup_le_limsup ?_)
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  refine ENNReal.div_le_div_right (Nat.cast_le.mpr ?_) _
  haveI : (DivisorWithCoeffs.roundDown ((m : ℝ) • D')).divisorialSheaf.IsCoherent :=
    (MMP.Threefold.isCoherent_divisorialSheaf_and_isIso_divisorialSheafTensorMul sX' hX'.1 _ 0).1
  let τ : X.functionField →+* X'.functionField := (RingEquiv.ofBijective t htb).symm.toRingHom
  have hτ : ∀ c, τ (t c) = c := fun c => (RingEquiv.ofBijective t htb).symm_apply_apply c
  have hτ' : ∀ c, t (τ c) = c := fun c => (RingEquiv.ofBijective t htb).apply_symm_apply c
  refine relativeGenericRank_le_of_hom π π' hpt _ _ τ ?_ ?_
  · intro V r
    by_cases hy : π (genericPoint X) ∈ V
    · have hx : genericPoint X ∈ π ⁻¹ᵁ V := hy
      have hx' : genericPoint X' ∈ π' ⁻¹ᵁ V := by
        change π' (genericPoint X') ∈ V
        rw [← hpt]
        exact hy
      have hc := germ_compat π π' t h1 V hx hx' r
      refine ⟨(X.presheaf.germ (π ⁻¹ᵁ V) _ hx).hom (π.app V r), ?_, ?_⟩
      · funext Z
        exact Helpers_lem_voc_sections_non_positive.germ_eq_rationalFunctionsEquivFunctionField_symm
          _ _ hx Z.1 Z.2
      · rw [← hc, hτ]
        funext Z
        exact Helpers_lem_voc_sections_non_positive.germ_eq_rationalFunctionsEquivFunctionField_symm
          _ _ hx' Z.1 Z.2
    · have hx : genericPoint X ∉ π ⁻¹ᵁ V := hy
      have hx' : genericPoint X' ∉ π' ⁻¹ᵁ V := by
        change π' (genericPoint X') ∉ V
        rw [← hpt]
        exact hy
      haveI := Helpers_lem_voc_section_algebra_non_positive.subsingleton_rationalFunctionsPresheaf_obj
        (X := X) (π ⁻¹ᵁ V) hx
      haveI := Helpers_lem_voc_section_algebra_non_positive.subsingleton_rationalFunctionsPresheaf_obj
        (X := X') (π' ⁻¹ᵁ V) hx'
      exact ⟨0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · intro V c hc
    have := hsec m hm V (τ c)
    rw [hτ'] at this
    exact this hc

end MMP.Mori.RDivisor
