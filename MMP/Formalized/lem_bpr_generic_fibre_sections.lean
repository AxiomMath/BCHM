module
public import MMP.Formalized.lem_bpr_generic_fibre_stalk_sections
public import MMP.Formalized.lem_bpr_generic_fibre_global_sections
public import MMP.Formalized.lem_bpr_generic_fibre_function_field

/-!
# Sections of a divisorial sheaf on the generic fibre

Let `π : X ⟶ U` be a morphism from an irreducible normal Noetherian scheme to an integral scheme,
let `η` be the generic point of `U`, `K = κ(η)` its residue field and `j : X_η ⟶ X` the generic
fibre. For a divisor `M` on `X`, the number `h⁰_η(𝒪_X(M))`, the dimension over `K` of the stalk
`(π_* 𝒪_X(M))_η`, equals `dim_K H⁰(X_η, 𝒪_{X_η}(j^♮ M))`, where `j^♮ M` is the restriction of `M`
to the generic fibre. Both spaces are, inside the common function field `K(X) = K(X_η)`, the
rational functions `φ` with `div φ + M` nonnegative along every horizontal prime divisor.

## Main results

* `Mori.Divisor.relativeGenericRank_divisorialSheaf_eq_h0_restrictAlong_fiberι`:
  `h⁰_η(𝒪_X(M)) = h⁰(X_η, 𝒪_{X_η}(j^♮ M))`.

## Implementation notes

[BCHM] works with a dominant projective morphism from a normal complex variety to a variety. The
generic fibre is `π.fiber (genericPoint U)`, a scheme over `Spec κ(η)` through
`π.fiberToSpecResidueField`, and its global sections of `𝒪_{X_η}(j^♮ M)` are a `κ(η)`-vector space
through this morphism. The restriction `j^♮ M` and the divisorial sheaf on `X_η` are defined when
`X_η` is an irreducible, Noetherian, normal scheme and `j` is dominant; these properties of the
generic fibre are taken as instance hypotheses. They hold in the setting of [BCHM], and they make
dominance of `π` automatic (the generic fibre is nonempty). Projectivity of `π` and the base field
`ℂ` are not needed: a prime divisor not meeting the generic fibre has image in the proper closed
subset `closure {π(ξ_P)}` of `U`, which is avoided by an open neighbourhood of `η`.

Quasi-compactness of `X` (a variety in [BCHM]) is needed: `X` is then Noetherian, so a rational
function has only finitely many vertical poles, and these are avoided over an open neighbourhood of
`η`. Without it the statement fails: blowing up `ℙ¹ × 𝔸¹` over `ℚ` at the infinitely many points
`(0, n)`, `n ∈ ℕ`, and taking `M` the strict transform of `{x = 0}`, the generic fibre `ℙ¹_{ℚ(y)}`
has `h⁰ = 2`, while regularity along each exceptional curve forces the stalk `(π_* 𝒪_X(M))_η` to be
`ℚ(y) · 1`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace MMP.Mori.Divisor

section SpecField

variable {U Y : Scheme.{u}} (η : U) (f : Y ⟶ Spec (U.residueField η))

/-- The residue map `𝒪_{U,η} → κ(η)`, seen through the closed point of `Spec κ(η)`. -/
private noncomputable def residueRingHom : U.presheaf.stalk η →+* U.residueField η :=
  (Scheme.stalkClosedPointTo (U.fromSpecResidueField η)).hom.comp
    (U.presheaf.stalkSpecializes (specializes_of_eq
      (Scheme.fromSpecResidueField_apply η (IsLocalRing.closedPoint (U.residueField η))))).hom

private theorem comp_fromSpecResidueField_stalk (y : Y)
    (t : U.presheaf.stalk η) (h : ((f ≫ U.fromSpecResidueField η) y) ⤳ η) :
    ((f ≫ U.fromSpecResidueField η).stalkMap y).hom (U.presheaf.stalkSpecializes h t) =
      (f.stalkMap y).hom ((Spec (U.residueField η)).presheaf.stalkSpecializes
        (specializes_of_eq (Subsingleton.elim (f y) (IsLocalRing.closedPoint (U.residueField η))))
        ((stalkClosedPointIso (U.residueField η)).inv (residueRingHom η t))) := by
  set g := U.fromSpecResidueField η with hg
  set cp := IsLocalRing.closedPoint (U.residueField η) with hcp
  have hfy : f y ⤳ cp := specializes_of_eq (Subsingleton.elim (f y) cp)
  have hgc : g cp ⤳ η := specializes_of_eq (Scheme.fromSpecResidueField_apply η cp)
  have h1 : U.presheaf.stalkSpecializes h t =
      U.presheaf.stalkSpecializes (hfy.map g.continuous) (U.presheaf.stalkSpecializes hgc t) := by
    rw [TopCat.Presheaf.stalkSpecializes_comp_apply]
    rfl
  have h2 := Scheme.Hom.stalkSpecializes_stalkMap_apply g (f y) cp hfy
    (U.presheaf.stalkSpecializes hgc t)
  have h3 : (g.stalkMap cp).hom (U.presheaf.stalkSpecializes hgc t) =
      (stalkClosedPointIso (U.residueField η)).inv (residueRingHom η t) := by
    change _ = (stalkClosedPointIso (U.residueField η)).inv
      ((Scheme.stalkClosedPointTo g).hom (U.presheaf.stalkSpecializes _ t))
    rw [Scheme.stalkClosedPointTo.eq_1]
    simp
    rfl
  have key := congrArg (fun φ : U.presheaf.stalk ((f ≫ g) y) ⟶ Y.presheaf.stalk y =>
    ConcreteCategory.hom φ (U.presheaf.stalkSpecializes h t)) (Scheme.Hom.stalkMap_comp f g y)
  refine key.trans ?_
  change (f.stalkMap y).hom ((g.stalkMap (f y)).hom _) = _
  rw [h1, h2, h3]

private theorem residueRingHom_eq (t : U.presheaf.stalk η) :
    residueRingHom η t = (U.residue η).hom t := by
  obtain ⟨V, hV, s, rfl⟩ := TopCat.Presheaf.germ_exist U.presheaf t
  have hcp : (U.fromSpecResidueField η) (IsLocalRing.closedPoint (U.residueField η)) ∈ V :=
    (congrArg (· ∈ V) (Scheme.fromSpecResidueField_apply η
      (IsLocalRing.closedPoint (U.residueField η)))).mpr hV
  haveI : IsLocalHom (CommRingCat.Hom.hom (U.residue η)) :=
    inferInstanceAs (IsLocalHom (IsLocalRing.residue (U.presheaf.stalk η)))
  have h := Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk (U.residue η) V hcp
  have h' := ConcreteCategory.congr_hom h s
  change (Scheme.stalkClosedPointTo (U.fromSpecResidueField η)).hom
    ((U.presheaf.stalkSpecializes _).hom ((U.presheaf.germ V η hV).hom s)) = _
  rw [TopCat.Presheaf.germ_stalkSpecializes_apply]
  exact h'

private theorem residueRingHom_bijective (hF : IsField (U.presheaf.stalk η)) :
    Function.Bijective (residueRingHom η) := by
  have he : (residueRingHom η : U.presheaf.stalk η → U.residueField η) =
      (U.residue η).hom := funext (residueRingHom_eq η)
  rw [he]
  refine ⟨?_, Scheme.residue_surjective U η⟩
  letI := hF.toField
  exact RingHom.injective _

private theorem germ_top_eq (y : Y) (c : U.residueField η) :
    Y.presheaf.germ ⊤ y trivial (f.appTop ((Scheme.ΓSpecIso (U.residueField η)).inv c)) =
      (f.stalkMap y).hom ((Spec (U.residueField η)).presheaf.stalkSpecializes
        (specializes_of_eq (Subsingleton.elim (f y) (IsLocalRing.closedPoint (U.residueField η))))
        ((stalkClosedPointIso (U.residueField η)).inv c)) := by
  have hg : (stalkClosedPointIso (U.residueField η)).inv c =
      (Spec (U.residueField η)).presheaf.germ ⊤ (IsLocalRing.closedPoint (U.residueField η))
        trivial ((Scheme.ΓSpecIso (U.residueField η)).inv c) := by
    rw [← ΓSpecIso_hom_stalkClosedPointIso_inv]
    simp
  rw [hg]
  refine (Scheme.Hom.germ_stalkMap_apply f ⊤ y trivial _).symm.trans ?_
  exact congrArg _ (TopCat.Presheaf.germ_stalkSpecializes_apply (Spec (U.residueField η)).presheaf
    (U := ⊤) (hy := trivial) _ _).symm

end SpecField

section Pullback

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian X] [IsNormal X]
  [CompactSpace X] (j : Y ⟶ X) [IsDominant j]

private theorem pullbackRat_apply_of_unit (u : (RationalFunctions X)ˣ)
    (Z : irreducibleComponents Y)
    (a : (X.presheaf.stalk (j (componentGenericPoint Y Z)))ˣ)
    (ha : (stalkToRationalFunctions X (mem_pointComponent (j (componentGenericPoint Y Z)))).hom
      (a : X.presheaf.stalk (j (componentGenericPoint Y Z))) =
      (u : RationalFunctions X) (pointComponent (j (componentGenericPoint Y Z)))) :
    pullbackRat j u Z = (j.stalkMap (componentGenericPoint Y Z)).hom
      (a : X.presheaf.stalk (j (componentGenericPoint Y Z))) := by
  have hu := MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant j (principalDivisor u)
  have hcoe := coe_pullbackRationalFunction j u hu
  have key := pullbackComponent_eq hu (Divisor.isLocalEquation_principalDivisor u ⊤)
    (Z := Z) trivial (mem_pointComponent _) a ha
  rw [← hcoe]
  change ((pullbackComponent j hu (Divisor.isLocalEquation_principalDivisor u ⊤) Z trivial :
    (Y.presheaf.stalk (componentGenericPoint Y Z))ˣ) : Y.presheaf.stalk (componentGenericPoint Y Z)) = _
  rw [key]
  rfl

private theorem subsingleton_irreducibleComponents (Z : Scheme.{u}) [IrreducibleSpace Z] :
    Subsingleton (irreducibleComponents Z) := by
  have h1 := irreducibleComponents_eq_singleton (X := Z)
  refine ⟨fun a b => Subtype.ext ?_⟩
  have ha : a.1 ∈ ({Set.univ} : Set (Set Z)) := by rw [← h1]; exact a.2
  have hb : b.1 ∈ ({Set.univ} : Set (Set Z)) := by rw [← h1]; exact b.2
  exact (Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm

/-- On an integral scheme, a nonzero rational function is a unit. -/
private theorem isUnit_of_ne_zero' {Z : Scheme.{u}} [IsIntegral Z] (φ : RationalFunctions Z)
    (h : φ ≠ 0) : IsUnit φ := by
  haveI := subsingleton_irreducibleComponents Z
  obtain ⟨Z', hZ⟩ := Function.ne_iff.mp h
  refine Pi.isUnit_iff.mpr fun Z'' => ?_
  obtain rfl : Z'' = Z' := Subsingleton.elim _ _
  obtain ⟨b, hb⟩ := (RationalFunctions.isField_stalk Z Z'').mul_inv_cancel hZ
  exact ⟨⟨_, b, hb, by rw [mul_comm]; exact hb⟩, rfl⟩

private theorem pullbackRat_injective : Function.Injective (pullbackRat j) := by
  rw [injective_iff_map_eq_zero]
  intro φ hφ
  by_contra hne
  have hu : IsUnit (pullbackRat j φ) := (isUnit_of_ne_zero' φ hne).map _
  rw [hφ] at hu
  have hZ := Pi.isUnit_iff.mp hu (pointComponent (genericPoint Y))
  haveI := (RationalFunctions.isField_stalk Y (pointComponent (genericPoint Y))).nontrivial
  exact not_isUnit_zero hZ

private theorem pullbackRat_surjective
    (hiso : ∀ Z : irreducibleComponents Y, IsIso (j.stalkMap (componentGenericPoint Y Z))) :
    Function.Surjective (pullbackRat j) := by
  haveI := subsingleton_irreducibleComponents Y
  intro ψ
  by_cases hψ0 : ψ = 0
  · exact ⟨0, by rw [hψ0, map_zero]⟩
  have hψ : IsUnit ψ := isUnit_of_ne_zero' ψ hψ0
  set Z0 : irreducibleComponents Y := pointComponent (genericPoint Y) with hZ0
  set e := (asIso (j.stalkMap (componentGenericPoint Y Z0))) with he
  set a₀ : X.presheaf.stalk (j (componentGenericPoint Y Z0)) := e.inv.hom (ψ Z0) with ha₀
  have ha₀u : IsUnit a₀ := (Pi.isUnit_iff.mp hψ Z0).map _
  have hs : ∀ W : irreducibleComponents X,
      componentGenericPoint X W ⤳ j (componentGenericPoint Y Z0) := fun W => by
    rw [MMP.Fourfold.componentGenericPoint_eq_genericPoint]
    exact genericPoint_specializes _
  let φ : RationalFunctions X := fun W => (X.presheaf.stalkSpecializes (hs W)).hom a₀
  have hφu : IsUnit φ := Pi.isUnit_iff.mpr fun W => ha₀u.map (X.presheaf.stalkSpecializes (hs W)).hom
  have ha : (stalkToRationalFunctions X (mem_pointComponent (j (componentGenericPoint Y Z0)))).hom
      (ha₀u.unit : X.presheaf.stalk (j (componentGenericPoint Y Z0))) =
      (hφu.unit : RationalFunctions X) (pointComponent (j (componentGenericPoint Y Z0))) := by
    rw [IsUnit.unit_spec, IsUnit.unit_spec]
    rfl
  have key := pullbackRat_apply_of_unit j hφu.unit Z0 ha₀u.unit ha
  refine ⟨φ, ?_⟩
  funext Z
  obtain rfl : Z = Z0 := Subsingleton.elim _ _
  have hv : (hφu.unit : RationalFunctions X) = φ := IsUnit.unit_spec _
  rw [← hv, key, IsUnit.unit_spec]
  exact ConcreteCategory.congr_hom e.inv_hom_id (ψ Z0)

end Pullback

section Stalk

variable {X U : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] (π : X ⟶ U) (M : Divisor X)
  (x0 : U) (hx0 : ∀ Z : irreducibleComponents X, π (componentGenericPoint X Z) = x0)

include hx0 in
private theorem mem_preimage_of_mem {V : U.Opens} (hV : x0 ∈ V) (Z : irreducibleComponents X) :
    componentGenericPoint X Z ∈ π ⁻¹ᵁ V := by
  show π (componentGenericPoint X Z) ∈ V
  rw [hx0 Z]; exact hV

/-- Evaluation of a section over `π⁻¹ V` at all components. -/
private def evHom (V : U.Opens) (hV : x0 ∈ V) :
    M.divisorialSubmodule (π ⁻¹ᵁ V) →+ RationalFunctions X where
  toFun σ := fun Z => σ.1 ⟨Z, mem_preimage_of_mem π x0 hx0 hV Z⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private noncomputable def stalkToRat :
    TopCat.Presheaf.stalk (C := Ab.{u})
      ((Scheme.Modules.pushforward π).obj M.divisorialSheaf).val.presheaf x0 ⟶
      AddCommGrpCat.of (RationalFunctions X) :=
  Limits.colimit.desc _
    { pt := AddCommGrpCat.of (RationalFunctions X)
      ι :=
        { app := fun V => AddCommGrpCat.ofHom (evHom π M x0 hx0 V.unop.1 V.unop.2)
          naturality := by
            intro V W i
            ext σ
            rfl } }

private theorem stalkToRat_germ (V : U.Opens) (hV : x0 ∈ V)
    (σ : M.divisorialSubmodule (π ⁻¹ᵁ V)) :
    (ConcreteCategory.hom (stalkToRat π M x0 hx0))
      (ConcreteCategory.hom (TopCat.Presheaf.germ
        ((Scheme.Modules.pushforward π).obj M.divisorialSheaf).val.presheaf V x0 hV) σ) =
      evHom π M x0 hx0 V hV σ := by
  have h := Limits.colimit.ι_desc (F := (OpenNhds.inclusion x0).op ⋙
    ((Scheme.Modules.pushforward π).obj M.divisorialSheaf).val.presheaf)
    (Limits.Cocone.mk (AddCommGrpCat.of (RationalFunctions X))
      { app := fun V => AddCommGrpCat.ofHom (evHom π M x0 hx0 V.unop.1 V.unop.2)
        naturality := by
          intro V W i
          ext σ
          rfl }) (op ⟨V, hV⟩)
  exact ConcreteCategory.congr_hom h σ

private theorem stalkToRat_injective :
    Function.Injective (ConcreteCategory.hom (stalkToRat π M x0 hx0)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨V, hV, σ, rfl⟩ := TopCat.Presheaf.germ_exist
    ((Scheme.Modules.pushforward π).obj M.divisorialSheaf).val.presheaf x
  have hx' : evHom π M x0 hx0 V hV σ = 0 := (stalkToRat_germ π M x0 hx0 V hV σ).symm.trans hx
  have : σ = 0 := by
    refine Subtype.ext (funext fun Z => ?_)
    exact congrFun hx' Z.1
  rw [this, map_zero]

private theorem exists_stalkToRat_eq_iff (φ : RationalFunctions X) :
    (∃ x, ConcreteCategory.hom (stalkToRat π M x0 hx0) x = φ) ↔
      ∃ V : U.Opens, x0 ∈ V ∧
        rationalFunctionsRestrict (π ⁻¹ᵁ V) φ ∈ M.divisorialSubmodule (π ⁻¹ᵁ V) := by
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨V, hV, σ, rfl⟩ := TopCat.Presheaf.germ_exist
      ((Scheme.Modules.pushforward π).obj M.divisorialSheaf).val.presheaf x
    refine ⟨V, hV, ?_⟩
    have h := stalkToRat_germ π M x0 hx0 V hV σ
    rw [h]
    exact σ.2
  · rintro ⟨V, hV, h⟩
    refine ⟨TopCat.Presheaf.germ ((Scheme.Modules.pushforward π).obj
      M.divisorialSheaf).val.presheaf V x0 hV ⟨_, h⟩, ?_⟩
    exact stalkToRat_germ π M x0 hx0 V hV ⟨_, h⟩

/-- The ring map `𝒪_{U,x₀} → K(X)` given by `π`. -/
private noncomputable def stalkToRatRing : U.presheaf.stalk x0 →+* RationalFunctions X :=
  RingHom.pi fun Z => ((π.stalkMap (componentGenericPoint X Z)).hom).comp
    (U.presheaf.stalkSpecializes (specializes_of_eq (hx0 Z))).hom

private theorem stalkToRatRing_germ (V : U.Opens) (hV : x0 ∈ V) (r : Γ(U, V))
    (Z : irreducibleComponents X) :
    stalkToRatRing π x0 hx0 (U.presheaf.germ V x0 hV r) Z =
      X.presheaf.germ (π ⁻¹ᵁ V) (componentGenericPoint X Z) (mem_preimage_of_mem π x0 hx0 hV Z)
        (π.app V r) := by
  change (π.stalkMap (componentGenericPoint X Z)).hom
    ((U.presheaf.stalkSpecializes (specializes_of_eq (hx0 Z))).hom
      ((U.presheaf.germ V x0 hV).hom r)) = _
  rw [TopCat.Presheaf.germ_stalkSpecializes_apply]
  exact Scheme.Hom.germ_stalkMap_apply π V _ _ r

private theorem stalkToRat_smul (r : U.presheaf.stalk x0)
    (x : TopCat.Presheaf.stalk (C := Ab.{u})
      ((Scheme.Modules.pushforward π).obj M.divisorialSheaf).val.presheaf x0) :
    letI := ((Scheme.Modules.pushforward π).obj M.divisorialSheaf).val.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier x0
    ConcreteCategory.hom (stalkToRat π M x0 hx0) (r • x) =
      stalkToRatRing π x0 hx0 r * ConcreteCategory.hom (stalkToRat π M x0 hx0) x := by
  obtain ⟨V1, hV1, σ, rfl⟩ := TopCat.Presheaf.germ_exist
    ((Scheme.Modules.pushforward π).obj M.divisorialSheaf).val.presheaf x
  obtain ⟨V2, hV2, r0, rfl⟩ := TopCat.Presheaf.germ_exist U.presheaf r
  have hV : x0 ∈ V1 ⊓ V2 := ⟨hV1, hV2⟩
  have e1 := TopCat.Presheaf.germ_res_apply
    ((Scheme.Modules.pushforward π).obj M.divisorialSheaf).val.presheaf
    (homOfLE (inf_le_left : V1 ⊓ V2 ≤ V1)) x0 hV σ
  have e2 := TopCat.Presheaf.germ_res_apply U.presheaf
    (homOfLE (inf_le_right : V1 ⊓ V2 ≤ V2)) x0 hV r0
  rw [← e1, ← e2]
  have e3 := PresheafOfModules.germ_smul ((Scheme.Modules.pushforward π).obj M.divisorialSheaf).val x0
    (V1 ⊓ V2) hV
    (U.presheaf.map (homOfLE (inf_le_right : V1 ⊓ V2 ≤ V2)).op r0)
    (((Scheme.Modules.pushforward π).obj M.divisorialSheaf).val.presheaf.map
      (homOfLE (inf_le_left : V1 ⊓ V2 ≤ V1)).op σ)
  refine (congrArg _ e3).symm.trans ?_
  refine (stalkToRat_germ π M x0 hx0 (V1 ⊓ V2) hV _).trans ?_
  refine Eq.trans ?_ (congrArg (fun t => _ * t) (stalkToRat_germ π M x0 hx0 (V1 ⊓ V2) hV _).symm)
  funext Z
  rw [Pi.mul_apply, stalkToRatRing_germ]
  rfl

end Stalk

section Compat

private theorem stalkMap_stalkSpecializes_congr {Y U : Scheme.{u}} (g1 g2 : Y ⟶ U) (h : g1 = g2)
    (y : Y) (x : U) (h1 : g1 y ⤳ x) (h2 : g2 y ⤳ x) (t : U.presheaf.stalk x) :
    (g1.stalkMap y).hom (U.presheaf.stalkSpecializes h1 t) =
      (g2.stalkMap y).hom (U.presheaf.stalkSpecializes h2 t) := by
  subst h; rfl

variable {X Y U : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian X] [IsNormal X]
  [CompactSpace X] (π : X ⟶ U) (j : Y ⟶ X) [IsDominant j] (η : U)
  (hx0 : ∀ Z : irreducibleComponents X, π (componentGenericPoint X Z) = η)
  (f : Y ⟶ Spec (U.residueField η)) (hfac : j ≫ π = f ≫ U.fromSpecResidueField η)
  (hF : IsField (U.presheaf.stalk η))

include hx0 hfac hF in
private theorem pullbackRat_stalkToRatRing (r : U.presheaf.stalk η) (Z : irreducibleComponents Y) :
    pullbackRat j (stalkToRatRing π η hx0 r) Z =
      Y.presheaf.germ ⊤ (componentGenericPoint Y Z) trivial
        (f.appTop ((Scheme.ΓSpecIso (U.residueField η)).inv (residueRingHom η r))) := by
  rw [germ_top_eq η f]
  set y := componentGenericPoint Y Z with hy
  have hjz : j y = genericPoint X := by
    rw [hy, MMP.Fourfold.componentGenericPoint_eq_genericPoint]
    exact map_genericPoint_of_isDominant j
  have hπj : π (j y) = η := by
    have := hx0 (pointComponent (j y))
    rwa [MMP.Fourfold.componentGenericPoint_eq_genericPoint, ← hjz] at this
  have hπj' : π (j y) ⤳ η := specializes_of_eq hπj
  by_cases hr : r = 0
  · subst hr
    simp
  have hru : IsUnit r := by
    letI := hF.toField
    exact isUnit_iff_ne_zero.mpr hr
  set a₀ := (π.stalkMap (j y)).hom ((U.presheaf.stalkSpecializes hπj').hom r) with ha₀
  have ha₀u : IsUnit a₀ := (hru.map _).map _
  set u : (RationalFunctions X)ˣ := (hru.map (stalkToRatRing π η hx0)).unit with hu
  have ha : (stalkToRationalFunctions X (mem_pointComponent (j y))).hom
      (ha₀u.unit : X.presheaf.stalk (j y)) = (u : RationalFunctions X) (pointComponent (j y)) := by
    rw [IsUnit.unit_spec, hu, IsUnit.unit_spec]
    have hs : componentGenericPoint X (pointComponent (j y)) ⤳ j y :=
      (isGenericPoint_componentGenericPoint X _).specializes (mem_pointComponent _)
    have h1 := Scheme.Hom.stalkSpecializes_stalkMap_apply π
      (componentGenericPoint X (pointComponent (j y))) (j y) hs
      ((U.presheaf.stalkSpecializes hπj').hom r)
    refine h1.symm.trans ?_
    change _ = (π.stalkMap (componentGenericPoint X (pointComponent (j y)))).hom
      ((U.presheaf.stalkSpecializes (specializes_of_eq (hx0 _))).hom r)
    rw [TopCat.Presheaf.stalkSpecializes_comp_apply]
  have key := pullbackRat_apply_of_unit j u Z ha₀u.unit ha
  have hcoe : (u : RationalFunctions X) = stalkToRatRing π η hx0 r := IsUnit.unit_spec _
  rw [← hcoe, key, IsUnit.unit_spec]
  have h'' : (f ≫ U.fromSpecResidueField η) y ⤳ η := by rw [← hfac]; exact hπj'
  have hcomp := congrArg (fun φ : U.presheaf.stalk ((j ≫ π) y) ⟶ Y.presheaf.stalk y =>
    φ.hom (U.presheaf.stalkSpecializes hπj' r)) (Scheme.Hom.stalkMap_comp j π y)
  have hcong := stalkMap_stalkSpecializes_congr (j ≫ π) (f ≫ U.fromSpecResidueField η) hfac y η
    hπj' h'' r
  have hres := comp_fromSpecResidueField_stalk η f y r h''
  exact hcomp.symm.trans (hcong.trans hres)

end Compat

/-- For a morphism `π : X ⟶ U` from an irreducible normal Noetherian scheme to an
integral scheme, with generic fibre `j : X_η ⟶ X` over `η = genericPoint U`, and a divisor `M`
on `X`, the dimension `h⁰_η(𝒪_X(M))` over `κ(η)` of `(π_* 𝒪_X(M))_η` equals the dimension over
`κ(η)` of `H⁰(X_η, 𝒪_{X_η}(j^♮ M))`. -/
@[mmp "lem_bpr_generic_fibre_sections"]
public theorem relativeGenericRank_divisorialSheaf_eq_h0_restrictAlong_fiberι
    {X U : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] [IrreducibleSpace X]
    [IsIntegral U] (π : X ⟶ U)
    [NoetherianSpace (π.fiber (genericPoint U))] [IrreducibleSpace (π.fiber (genericPoint U))]
    [IsLocallyNoetherian (π.fiber (genericPoint U))] [IsNormal (π.fiber (genericPoint U))]
    [IsDominant (π.fiberι (genericPoint U))] (M : Divisor X) :
    relativeGenericRank π M.divisorialSheaf =
      h0 (U.residueField (genericPoint U)) (π.fiberToSpecResidueField (genericPoint U))
        (DivisorWithCoeffs.restrictAlong (π.fiberι (genericPoint U)) M) := by
  haveI : IsReduced X := inferInstance
  haveI : IsIntegral X := isIntegral_of_irreducibleSpace_of_isReduced X
  haveI : IsReduced (π.fiber (genericPoint U)) := inferInstance
  haveI : IsIntegral (π.fiber (genericPoint U)) :=
    isIntegral_of_irreducibleSpace_of_isReduced _
  haveI : IsNoetherian (π.fiber (genericPoint U)) := ⟨⟩
  set η := genericPoint U with hη
  set j := π.fiberι η with hj
  set f := π.fiberToSpecResidueField η with hf
  have hfac : j ≫ π = f ≫ U.fromSpecResidueField η := Scheme.Hom.fiber_fac π η
  set M' : Divisor (π.fiber η) := DivisorWithCoeffs.restrictAlong j M with hM'
  haveI : IsDominant π := by
    obtain ⟨y⟩ : Nonempty (π.fiber η) := inferInstance
    have hy : π (j y) = η :=
      (congrArg (fun g : π.fiber η ⟶ U => g y) hfac).trans
        (Scheme.fromSpecResidueField_apply η _)
    have hcl : closure {η} = Set.univ := (genericPoint_spec U).def
    refine ⟨?_⟩
    rw [DenseRange, dense_iff_closure_eq]
    refine Set.eq_univ_of_univ_subset ?_
    rw [← hcl]
    exact closure_mono (Set.singleton_subset_iff.mpr ⟨j y, hy⟩)
  have hgen : π (genericPoint X) = η := map_genericPoint_of_isDominant π
  have hx0 : ∀ Z : irreducibleComponents X, π (componentGenericPoint X Z) = η := fun Z => by
    rw [MMP.Fourfold.componentGenericPoint_eq_genericPoint]; exact hgen
  have hF : IsField (U.presheaf.stalk η) := isField_stalk_genericPoint U
  have hset : ∀ φ : RationalFunctions X,
      (∃ x, ConcreteCategory.hom (stalkToRat π M η hx0) x = φ) ↔
        pullbackRat j φ ∈ MMP.Fourfold.divisorialSections
          (DivisorWithCoeffs.restrictAlong j M) := by
    intro φ
    rw [exists_stalkToRat_eq_iff]
    have h1 := Set.ext_iff.mp (pushforward_stalk_genericPoint_eq π M) φ
    have h2 := Set.ext_iff.mp
      (pullbackRat_preimage_divisorialSections_restrictAlong_fiberι π M) φ
    refine h1.trans (Iff.trans ?_ h2.symm)
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_image, Set.mem_setOf_eq]
    aesop
  have hmem : ∀ x, (rationalFunctionsPresheafTopEquiv (π.fiber η)).symm
      (pullbackRat j (ConcreteCategory.hom (stalkToRat π M η hx0) x)) ∈
        M'.divisorialSubmodule ⊤ := fun x =>
    MMP.Fourfold.mem_divisorialSections.mp ((hset _).mp ⟨x, rfl⟩)
  let g : TopCat.Presheaf.stalk (C := Ab.{u})
      ((Scheme.Modules.pushforward π).obj M.divisorialSheaf).val.presheaf η →+
      M'.divisorialSubmodule ⊤ :=
    AddMonoidHom.codRestrict
      ((rationalFunctionsPresheafTopEquiv (π.fiber η)).symm.toRingHom.toAddMonoidHom.comp
        ((pullbackRat j).toAddMonoidHom.comp (stalkToRat π M η hx0).hom))
      (M'.divisorialSubmodule ⊤) hmem
  have hg_inj : Function.Injective g := by
    intro x y hxy
    have h1 := congrArg Subtype.val hxy
    have h2 : pullbackRat j (ConcreteCategory.hom (stalkToRat π M η hx0) x) =
        pullbackRat j (ConcreteCategory.hom (stalkToRat π M η hx0) y) :=
      (rationalFunctionsPresheafTopEquiv (π.fiber η)).symm.injective h1
    exact stalkToRat_injective π M η hx0 (pullbackRat_injective j h2)
  have hg_surj : Function.Surjective g := by
    intro w
    have hiso : ∀ Z : irreducibleComponents (π.fiber η),
        IsIso (j.stalkMap (componentGenericPoint (π.fiber η) Z)) := by
      intro Z
      have h := (MMP.Scheme.Hom.fiberι_genericPoint_eq_and_isIso_stalkMap π).2
      rw [MMP.Fourfold.componentGenericPoint_eq_genericPoint]
      exact h
    obtain ⟨φ, hφ⟩ := pullbackRat_surjective j hiso
      (rationalFunctionsPresheafTopEquiv (π.fiber η) w.1)
    have hmemφ : pullbackRat j φ ∈ MMP.Fourfold.divisorialSections M' := by
      rw [hφ, MMP.Fourfold.mem_divisorialSections]
      rw [RingEquiv.symm_apply_apply]
      exact w.2
    obtain ⟨x, hx⟩ := (hset φ).mpr hmemφ
    refine ⟨x, Subtype.ext ?_⟩
    change (rationalFunctionsPresheafTopEquiv (π.fiber η)).symm
      (pullbackRat j (ConcreteCategory.hom (stalkToRat π M η hx0) x)) = w.1
    rw [hx, hφ]
    simp
  letI : Module (U.residueField η) (M'.divisorialSubmodule ⊤) :=
    Module.compHom _ (scalarsToGlobalSections (U.residueField η) f)
  letI := ((Scheme.Modules.pushforward π).obj M.divisorialSheaf).val.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier η
  have hsemi : ∀ (r : U.presheaf.stalk η) (x : TopCat.Presheaf.stalk (C := Ab.{u})
      ((Scheme.Modules.pushforward π).obj M.divisorialSheaf).val.presheaf η),
      g (r • x) = residueRingHom η r • g x := by
    intro r x
    refine Subtype.ext (funext fun Z => ?_)
    change pullbackRat j (ConcreteCategory.hom (stalkToRat π M η hx0) (r • x)) Z.1 = _
    rw [stalkToRat_smul π M η hx0 r x, map_mul, Pi.mul_apply,
      pullbackRat_stalkToRatRing π j η hx0 f hfac hF r Z.1]
    rfl
  have hrank := rank_eq_of_equiv_equiv (residueRingHom η)
    (AddEquiv.ofBijective g ⟨hg_inj, hg_surj⟩) (residueRingHom_bijective η hF) hsemi
  unfold relativeGenericRank h0
  rw [hgen, fiberRank_eq_finrank_stalk_of_isField _ _ hF]
  exact congrArg Cardinal.toNat hrank

end MMP.Mori.Divisor

end
