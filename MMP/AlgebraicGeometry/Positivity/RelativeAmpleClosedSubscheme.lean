module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Divisor.Pullback
public import MMP.AlgebraicGeometry.Divisor.DivisorialPullback
public import MMP.AlgebraicGeometry.Intersection.QCartierCurveProjection

/-!
# Relative ampleness restricts to closed subschemes

Let `g : X ⟶ U` be a morphism and `H` a `g`-ample Cartier divisor on the normal Noetherian
scheme `X`. If `j : T ⟶ X` is a closed immersion of a normal Noetherian scheme `T` such that no
irreducible component of `T` lies in `Supp H`, then the pull-back `j^*H` is `(j ≫ g)`-ample.
This is the relative form of the fact that the restriction of an ample invertible sheaf to a
closed subscheme is ample, applied over each affine open of `U`.

## Main results

* `IsRelativelyAmpleCartier.pullback_of_isClosedImmersion`: if `H` is `g`-ample and no
  irreducible component of `T` lies in `Supp H`, then `j^*H` is `(j ≫ g)`-ample.

## Implementation notes

Stacks Tag 01PU and Tag 01VJ treat the restriction of an ample invertible sheaf to a closed
subscheme. Here `g` is an arbitrary morphism, and `X`, `T`, `U` need not be integral. Divisors are
Weil divisors on normal schemes, so `T` is assumed normal, and "`Supp H` does not contain `T`" is
the condition that the generic point of every component of `T` maps outside `Supp H`, which is the
hypothesis under which `Divisor.pullback` is defined.

The isomorphism `𝒪_T(j^*H) ≅ j^*𝒪_X(H)` holds without assuming `T` integral: both modules are
invertible with local generators on the pre-images of the charts of `H`, and the transition units
of the two families agree at every generic point of `T`.

## References

* [The Stacks project], Tag 01PU and Tag 01VJ
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

section Ratio

variable {Y : Scheme.{u}} [IsLocallyNoetherian Y] [IsNormal Y] {D : Divisor Y}

/-- At the generic point of a component, the ratio of two generators of `𝒪_Y(D)` coming from
local equations `φ₁`, `φ₂` is `φ₂ / φ₁`. -/
private theorem germ_generatorRatioUnit {U₁ U₂ A : Y.Opens} {φ₁ φ₂ : (RationalFunctions Y)ˣ}
    (h₁ : D.IsLocalEquation U₁ φ₁) (h₂ : D.IsLocalEquation U₂ φ₂) (hA₁ : A ≤ U₁) (hA₂ : A ≤ U₂)
    (Z : irreducibleComponents Y) (hZ : componentGenericPoint Y Z ∈ A) :
    Y.presheaf.germ A _ hZ (Units.val (Stacks.SheafOfModules.generatorRatioUnit
      D.divisorialSheaf A
      (Stacks.SheafOfModules.generatorRestrict D.divisorialSheaf hA₂ h₂.generator)
      (Stacks.SheafOfModules.generatorRestrict D.divisorialSheaf hA₁ h₁.generator))) =
      ((φ₂ * φ₁⁻¹ : (RationalFunctions Y)ˣ) : RationalFunctions Y) Z := by
  have key := Stacks.SheafOfModules.generatorRatio_spec D.divisorialSheaf _
    (Stacks.SheafOfModules.generatorRestrict D.divisorialSheaf hA₂ h₂.generator)
    (Stacks.SheafOfModules.generatorRestrict D.divisorialSheaf hA₁ h₁.generator)
  have h := congrFun (congrArg (fun s => Divisor.sectionVal (D := D) s) key) ⟨Z, hZ⟩
  change ((φ₁⁻¹ : (RationalFunctions Y)ˣ) : RationalFunctions Y) Z =
    Y.presheaf.germ _ _ hZ (Stacks.SheafOfModules.generatorRatio D.divisorialSheaf _ _ _) *
      ((φ₂⁻¹ : (RationalFunctions Y)ˣ) : RationalFunctions Y) Z at h
  have hv := Stacks.SheafOfModules.generatorRatioUnit_val D.divisorialSheaf _
    (Stacks.SheafOfModules.generatorRestrict D.divisorialSheaf hA₂ h₂.generator)
    (Stacks.SheafOfModules.generatorRestrict D.divisorialSheaf hA₁ h₁.generator)
  erw [hv]
  rw [Units.val_mul, Pi.mul_apply]
  have hu : ((φ₂⁻¹ : (RationalFunctions Y)ˣ) : RationalFunctions Y) Z *
      ((φ₂ : (RationalFunctions Y)ˣ) : RationalFunctions Y) Z = 1 := by
    rw [← Pi.mul_apply, Units.inv_mul, Pi.one_apply]
  rw [mul_comm, h, mul_assoc, hu, mul_one]

end Ratio

section PullbackRatio

variable {T X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] (f : T ⟶ X)
  {B : Divisor X} (hBc : B.IsCartier)

/-- The pulled-back generator of `f^* 𝒪_X(B)` on the pre-image of the chart at `x`. -/
private noncomputable def chartGenerator (x : X) :
    Stacks.SheafOfModules.GeneratorSections T.toRingedSpace
      ((RingedSpaceModuleAdjunction.modulePullback f.toLRSHom.toShHom).obj B.divisorialSheaf)
      (f ⁻¹ᵁ hBc.localOpen x) :=
  Stacks.SheafOfModules.pullbackGenerator f B.divisorialSheaf hBc.isInvertible_divisorialSheaf _
    (hBc.isLocalEquation_localEq x).generator

/-- At the generic point of a component of `T`, the ratio of two pulled-back generators is the
quotient of the pull-backs of the two local equations. -/
private theorem germ_ratio_chartGenerator
    (hB : ∀ Z : irreducibleComponents T, f (componentGenericPoint T Z) ∉ B.supp)
    {A : T.Opens} {x₁ x₂ : X} (hA₁ : A ≤ f ⁻¹ᵁ hBc.localOpen x₁)
    (hA₂ : A ≤ f ⁻¹ᵁ hBc.localOpen x₂)
    (Z : irreducibleComponents T) (hZ : componentGenericPoint T Z ∈ A) :
    T.presheaf.germ A _ hZ (Units.val (Stacks.SheafOfModules.generatorRatioUnit
      ((RingedSpaceModuleAdjunction.modulePullback f.toLRSHom.toShHom).obj B.divisorialSheaf) A
      (Stacks.SheafOfModules.generatorRestrict _ hA₂ (chartGenerator f hBc x₂))
      (Stacks.SheafOfModules.generatorRestrict _ hA₁ (chartGenerator f hBc x₁)))) =
    ((pullbackComponent f hB (hBc.isLocalEquation_localEq x₂) Z (hA₂ hZ) *
      (pullbackComponent f hB (hBc.isLocalEquation_localEq x₁) Z (hA₁ hZ))⁻¹ :
        (T.presheaf.stalk (componentGenericPoint T Z))ˣ) :
        T.presheaf.stalk (componentGenericPoint T Z)) := by
  have hinv := hBc.isInvertible_divisorialSheaf
  set V : X.Opens := hBc.localOpen x₁ ⊓ hBc.localOpen x₂ with hV
  have hAV : A ≤ f ⁻¹ᵁ V := fun a ha => ⟨hA₁ ha, hA₂ ha⟩
  have e₁ : Stacks.SheafOfModules.generatorRestrict
      ((RingedSpaceModuleAdjunction.modulePullback f.toLRSHom.toShHom).obj B.divisorialSheaf)
      hA₁ (chartGenerator f hBc x₁) =
      Stacks.SheafOfModules.generatorRestrict
      ((RingedSpaceModuleAdjunction.modulePullback f.toLRSHom.toShHom).obj B.divisorialSheaf)
      hAV (Stacks.SheafOfModules.pullbackGenerator f B.divisorialSheaf hinv V
        (Stacks.SheafOfModules.generatorRestrict B.divisorialSheaf inf_le_left
          (hBc.isLocalEquation_localEq x₁).generator)) := by
    exact ((congrArg _ (Stacks.SheafOfModules.pullbackGenerator_restrict f B.divisorialSheaf hinv
      inf_le_left (hBc.isLocalEquation_localEq x₁).generator)).symm.trans
      (Stacks.SheafOfModules.generatorRestrict_trans _ _ hAV _)).symm
  have e₂ : Stacks.SheafOfModules.generatorRestrict
      ((RingedSpaceModuleAdjunction.modulePullback f.toLRSHom.toShHom).obj B.divisorialSheaf)
      hA₂ (chartGenerator f hBc x₂) =
      Stacks.SheafOfModules.generatorRestrict
      ((RingedSpaceModuleAdjunction.modulePullback f.toLRSHom.toShHom).obj B.divisorialSheaf)
      hAV (Stacks.SheafOfModules.pullbackGenerator f B.divisorialSheaf hinv V
        (Stacks.SheafOfModules.generatorRestrict B.divisorialSheaf inf_le_right
          (hBc.isLocalEquation_localEq x₂).generator)) := by
    exact ((congrArg _ (Stacks.SheafOfModules.pullbackGenerator_restrict f B.divisorialSheaf hinv
      inf_le_right (hBc.isLocalEquation_localEq x₂).generator)).symm.trans
      (Stacks.SheafOfModules.generatorRestrict_trans _ _ hAV _)).symm
  rw [e₁, e₂]
  erw [Stacks.SheafOfModules.generatorRatioUnit_restrict]
  erw [Stacks.SheafOfModules.generatorRatioUnit_pullbackGenerator]
  have hfZ : f (componentGenericPoint T Z) ∈ V := hAV hZ
  set R := Stacks.SheafOfModules.generatorRatioUnit B.divisorialSheaf V
    (Stacks.SheafOfModules.generatorRestrict B.divisorialSheaf (inf_le_right : V ≤ _)
      (hBc.isLocalEquation_localEq x₂).generator)
    (Stacks.SheafOfModules.generatorRestrict B.divisorialSheaf (inf_le_left : V ≤ _)
      (hBc.isLocalEquation_localEq x₁).generator) with hR
  change T.presheaf.germ A _ hZ (T.presheaf.map (homOfLE hAV).op
    ((Scheme.Hom.app f V).hom (Units.val R))) = _
  rw [TopCat.Presheaf.germ_res_apply, ← Scheme.Hom.germ_stalkMap_apply f V _ hfZ]
  have hW : f (componentGenericPoint T Z) ∈ (pointComponent (f (componentGenericPoint T Z))).1 :=
    mem_pointComponent _
  obtain ⟨a₂, ha₂⟩ := (hBc.isLocalEquation_localEq x₂).exists_unit_stalk (hA₂ hZ) (hB Z) hW
  obtain ⟨a₁, ha₁⟩ := (hBc.isLocalEquation_localEq x₁).exists_unit_stalk (hA₁ hZ) (hB Z) hW
  erw [pullbackComponent_eq hB (hBc.isLocalEquation_localEq x₂) (hA₂ hZ) hW a₂ ha₂,
    pullbackComponent_eq hB (hBc.isLocalEquation_localEq x₁) (hA₁ hZ) hW a₁ ha₁, ← map_inv,
    ← map_mul]
  change _ = (f.stalkMap (componentGenericPoint T Z)).hom ((a₂ * a₁⁻¹ : (X.presheaf.stalk _)ˣ) :
    X.presheaf.stalk _)
  congr 1
  apply stalkToRationalFunctions_injective hW
  have hWV : componentGenericPoint X (pointComponent (f (componentGenericPoint T Z))) ∈ V :=
    ((isGenericPoint_componentGenericPoint X _).specializes hW).mem_open
      (TopologicalSpace.Opens.isOpen _) hfZ
  set P := pointComponent (f (componentGenericPoint T Z))
  set g := (stalkToRationalFunctions X hW).hom
  have hl : g (X.presheaf.germ V _ hfZ (Units.val R)) =
      X.presheaf.germ V _ hWV (Units.val R) :=
    TopCat.Presheaf.germ_stalkSpecializes_apply _ _ _ _
  rw [hl, hR, germ_generatorRatioUnit (hBc.isLocalEquation_localEq x₁)
    (hBc.isLocalEquation_localEq x₂) inf_le_left inf_le_right P hWV, Units.val_mul, Pi.mul_apply,
    Units.val_mul, map_mul, ha₂]
  congr 1
  refine left_inv_eq_right_inv (a := g a₁) ?_ (by rw [← map_mul, Units.mul_inv, map_one])
  rw [ha₁, ← Pi.mul_apply, Units.inv_mul, Pi.one_apply]

include hBc in
/-- The generators of `𝒪_T(B')` and of `f^* 𝒪_X(B)` over the pre-images of the charts of `B` have
the same ratios. -/
private theorem generatorRatioUnit_pullback_eq [IsLocallyNoetherian T] [IsNormal T]
    {hB : ∀ Z : irreducibleComponents T, f (componentGenericPoint T Z) ∉ B.supp}
    {B' : Divisor T} (h : B.IsPullback f hB B') {i j : X} {A : T.Opens}
    (hi : A ≤ f ⁻¹ᵁ hBc.localOpen i) (hj : A ≤ f ⁻¹ᵁ hBc.localOpen j) :
    Stacks.SheafOfModules.generatorRatioUnit B'.divisorialSheaf A
      (Stacks.SheafOfModules.generatorRestrict _ hj
        (h.isLocalEquation (hBc.isLocalEquation_localEq j)).generator)
      (Stacks.SheafOfModules.generatorRestrict _ hi
        (h.isLocalEquation (hBc.isLocalEquation_localEq i)).generator) =
    Stacks.SheafOfModules.generatorRatioUnit
      ((RingedSpaceModuleAdjunction.modulePullback f.toLRSHom.toShHom).obj B.divisorialSheaf) A
      (Stacks.SheafOfModules.generatorRestrict _ hj (chartGenerator f hBc j))
      (Stacks.SheafOfModules.generatorRestrict _ hi (chartGenerator f hBc i)) := by
  apply Units.ext
  apply toRationalFunctionsPresheaf_app_injective A
  funext ⟨Z, hZ⟩
  erw [toRationalFunctionsPresheaf_app_apply, toRationalFunctionsPresheaf_app_apply]
  erw [germ_generatorRatioUnit (h.isLocalEquation (hBc.isLocalEquation_localEq i))
    (h.isLocalEquation (hBc.isLocalEquation_localEq j)) hi hj Z hZ,
    germ_ratio_chartGenerator f hBc hB hi hj Z hZ]
  have hmap : Units.map (RationalFunctions.component T Z).toMonoidHom
      (pullbackLocalEquation f hB (hBc.isLocalEquation_localEq j) *
        (pullbackLocalEquation f hB (hBc.isLocalEquation_localEq i))⁻¹) =
      pullbackComponent f hB (hBc.isLocalEquation_localEq j) Z (hj hZ) *
        (pullbackComponent f hB (hBc.isLocalEquation_localEq i) Z (hi hZ))⁻¹ := by
    rw [map_mul, map_inv, pullbackLocalEquation_apply f hB _ Z (hj hZ),
      pullbackLocalEquation_apply f hB _ Z (hi hZ)]
  exact congrArg Units.val hmap

include hBc in
/-- **The divisorial sheaf of the pull-back is the pull-back of the divisorial sheaf.** If `B'` is
the pull-back of a Cartier divisor `B` along `f : T ⟶ X`, then `𝒪_T(B') ≅ f^* 𝒪_X(B)`. -/
private theorem nonempty_divisorialSheaf_iso_modulePullback [IsLocallyNoetherian T] [IsNormal T]
    {hB : ∀ Z : irreducibleComponents T, f (componentGenericPoint T Z) ∉ B.supp}
    {B' : Divisor T} (h : B.IsPullback f hB B') :
    Nonempty (B'.divisorialSheaf ≅
      (RingedSpaceModuleAdjunction.modulePullback f.toLRSHom.toShHom).obj B.divisorialSheaf) := by
  have hcover : ⊤ ≤ ⨆ x : X, f ⁻¹ᵁ hBc.localOpen x := fun t _ =>
    TopologicalSpace.Opens.mem_iSup.2 ⟨f t, hBc.mem_localOpen (f t)⟩
  have eL := (Stacks.SheafOfModules.generatorCocycle _
    (chartGenerator f hBc)).glueIsoOfChartGenerators
    (chartGenerator f hBc)
    (fun i j A hi hj => (Stacks.SheafOfModules.generatorCocycle_transition _
      (chartGenerator f hBc) i j A hi hj).symm) hcover
  have eH := (Stacks.SheafOfModules.generatorCocycle _
    (chartGenerator f hBc)).glueIsoOfChartGenerators
    (fun x => (h.isLocalEquation (hBc.isLocalEquation_localEq x)).generator)
    (fun i j A hi hj => (generatorRatioUnit_pullback_eq f hBc h hi hj).trans
      (Stacks.SheafOfModules.generatorCocycle_transition _ (chartGenerator f hBc) i j A hi hj).symm)
    hcover
  exact ⟨eH.symm ≪≫ eL⟩

end PullbackRatio

section Main

/-- Restricting `f^* M` to the pre-image of an open `U'` is pulling `M|_{U'}` back along the
restriction of `f`. -/
private noncomputable def pullbackRestrictIso {T X : Scheme.{u}} (j : T ⟶ X) (U' : X.Opens)
    (M : X.Modules) :
    (RingedSpaceModuleAdjunction.modulePullback (j ⁻¹ᵁ U').ι.toLRSHom.toShHom).obj
      ((RingedSpaceModuleAdjunction.modulePullback j.toLRSHom.toShHom).obj M) ≅
    (RingedSpaceModuleAdjunction.modulePullback (j ∣_ U').toLRSHom.toShHom).obj
      ((RingedSpaceModuleAdjunction.modulePullback U'.ι.toLRSHom.toShHom).obj M) :=
  (modulePullbackIsoSchemePullback (j ⁻¹ᵁ U').ι).app _ ≪≫
  (Scheme.Modules.pullback (j ⁻¹ᵁ U').ι).mapIso ((modulePullbackIsoSchemePullback j).app M) ≪≫
  (Scheme.Modules.pullbackComp (j ⁻¹ᵁ U').ι j).app M ≪≫
  (Scheme.Modules.pullbackCongr (morphismRestrict_ι j U').symm).app M ≪≫
  ((Scheme.Modules.pullbackComp (j ∣_ U') U'.ι).app M).symm ≪≫
  ((Scheme.Modules.pullback (j ∣_ U')).mapIso
    ((modulePullbackIsoSchemePullback U'.ι).app M)).symm ≪≫
  ((modulePullbackIsoSchemePullback (j ∣_ U')).app _).symm

/-- **Relative ampleness restricts to closed subschemes.** If `H` is a `g`-ample Cartier divisor
on `X` and `j : T ⟶ X` is a closed immersion such that no irreducible component of `T` lies in
`Supp H`, then the pull-back `j^*H` is `(j ≫ g)`-ample. -/
@[mmp "lem_bsl_stacks_ample_restriction"]
public theorem IsRelativelyAmpleCartier.pullback_of_isClosedImmersion
    {T X U : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T]
    (j : T ⟶ X) [IsClosedImmersion j] (g : X ⟶ U) {H : Divisor X}
    (hH : IsRelativelyAmpleCartier g H)
    (hT : ∀ Z : irreducibleComponents T, j (componentGenericPoint T Z) ∉ H.supp) :
    IsRelativelyAmpleCartier (j ≫ g) (H.pullback hH.1 hT) := by
  have hpb : H.IsPullback j hT (H.pullback hH.1 hT) := Divisor.isPullback_pullback hH.1 hT
  have hc' : (H.pullback hH.1 hT).IsCartier := hpb.isCartier hH.1
  refine ⟨hc', ?_⟩
  haveI := hc'.isInvertibleModule_divisorialSheaf
  haveI := hH.1.isInvertibleModule_divisorialSheaf
  intro V hV
  obtain ⟨e⟩ := nonempty_divisorialSheaf_iso_modulePullback j hH.1 hpb
  have hA := hH.2 V hV
  have h2 := Stacks.AmplePullback.isAmple_modulePullback_of_isClosedImmersion
    (j ∣_ (g ⁻¹ᵁ V)) _ hA
  exact (Stacks.RelativeVeryAmple.isAmple_congr _ _
    ((RingedSpaceModuleAdjunction.modulePullback
      (j ⁻¹ᵁ g ⁻¹ᵁ V).ι.toLRSHom.toShHom).mapIso e ≪≫ pullbackRestrictIso j (g ⁻¹ᵁ V) _)).mpr h2

end Main

end MMP.Flips
