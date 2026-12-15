module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.DiagonalizableAction.PointStabilizer
public import MMP.AlgebraicGeometry.Toroidal.Torification.TorificIdeal
public import MMP.AlgebraicGeometry.DiagonalizableAction.ClosedOrbits
public import MMP.AlgebraicGeometry.DiagonalizableAction.SemiInvariantUnit
public import MMP.AlgebraicGeometry.DiagonalizableAction.ActionGrading
public import MMP.AlgebraicGeometry.Morphisms.VarietyFibreDimension
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Defs

/-!
# The torific ideal is trivial where the action is free

Let a split torus `T = Spec k[M]` over an algebraically closed field `k` of characteristic zero act
on a `k`-scheme `Z` locally of finite type, with a good quotient `π : Z → Y` (`IsGoodQuotient`),
such that every closed point of `Z` has finite stabilizer. Let `z` be a closed point of `Z` with
trivial stabilizer `T_z = 1`. Then for every finite family of characters `l_1, …, l_k` the point
`z` lies outside the zero locus `V(𝓘_S)` of the torific ideal `𝓘_S = torificIdeal Z π l`.

Indeed, let `V ⊆ Y` be an affine open with `z ∈ π⁻¹ V = Spec R`. The orbit of `z` is closed, so
the set `Γ'_z` of characters `χ` with some `r ∈ R_χ` not vanishing at `z` is a subgroup of finite
index of `M` whose common kernel is `T_z = 1`. In characteristic zero a nonzero finite group
`M / Γ'_z` has a nontrivial character to `kˣ`, which would be a nontrivial point of `T` in the
common kernel; hence `Γ'_z = M`. Choosing `r_j ∈ R_{l_j}` with `r_j(z) ≠ 0`, the product
`r_1 ⋯ r_k` is a section of `𝓘_S` over `π⁻¹ V` not vanishing at `z`.

## Main results

* `IsGoodQuotient.notMem_support_torificIdeal`: a closed point with trivial stabilizer lies outside
  the support of the torific ideal.

## Implementation notes

* As in `pointStabilizer`, the action is a `CategoryTheory.ModObj` of `Spec k[M]` on
  `Z : Over (Spec k)`, a closed point is a `k`-point `z : Spec k ⟶ Z`, and its underlying point of
  `Z` is the image of the closed point of `Spec k`. The zero locus `V(𝓘_S)` is
  `AlgebraicGeometry.Scheme.IdealSheafData.support`.
* In [Abramovich–Temkin] the base field is `ℂ`; here `k` is any algebraically closed field of
  characteristic zero. Characteristic zero cannot be dropped: in characteristic `p`, let `𝔾ₘ` act
  on `𝔾ₘ = Spec k[x, x⁻¹]` by `t · x = t^p x`. The stabilizers `μ_p(k)` are trivial, but
  `R_1 = 0`, so for the family `(1, -1)` the torific ideal is zero.
* In [Abramovich–Temkin] `l` is assumed to be a torific family (`IsTorificFamily`). The argument
  does not use it, so `l` is any finite family of characters.
* "Finite type over `k`" is weakened to `LocallyOfFiniteType`: the statement is local on `Y`.
* The torific ideal is defined as the largest ideal sheaf below the family of ideals
  `∏_j (R_{l_j} · R)`, `R = Γ(Z, π⁻¹ V)`. To bound it from below, for a good quotient the ideals
  `{g ∈ 𝒪_Y(V) | π^* g ∈ ∏_j (R_{l_j} · R)}` form an ideal sheaf on `Y`: a homogeneous section
  over `π⁻¹ D(g)` is a homogeneous section over `π⁻¹ V` divided by a power of `π^* g`, because the
  graded pieces of `R` are a direct sum decomposition and `π^* g` is invariant. The pullback of
  this ideal sheaf along the affine morphism `π` is an ideal sheaf on `Z` below the family, and it
  contains `π^* g` for every section `g` in the family.
* The action restricts to the stable affine open `π⁻¹ V = Spec R`, and the graded pieces of `Z`
  over `π⁻¹ V` are those of the restricted action on `Spec R`.

## References

* [Abramovich–Temkin] D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on
  toroidal schemes*, §4.2
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

attribute [local instance] Hom.group

universe u

namespace MMP

section Helpers

open Opposite CategoryTheory.Limits
open scoped MonObj

section restrict

variable {k : Type u} [Field k] {M : Type u} [AddCommMonoid M]

/-- The diagonalizable group scheme. -/
private noncomputable abbrev Gm (k : Type u) [Field k] (M : Type u) [AddCommMonoid M] :
    Over (Spec (.of k)) :=
  (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))

private noncomputable def algHom {X : Over (Spec (.of k))} {U : X.left.Opens}
    (hU : IsAffineOpen U) : k →+* Γ(X.left, U) :=
  (Spec.preimage (hU.fromSpec ≫ X.hom)).hom

private theorem fromSpec_comp_hom {X : Over (Spec (.of k))} {U : X.left.Opens}
    (hU : IsAffineOpen U) :
    hU.fromSpec ≫ X.hom = Spec.map (CommRingCat.ofHom (algHom hU)) := by
  show _ = Spec.map (Spec.preimage (hU.fromSpec ≫ X.hom))
  rw [Spec.map_preimage]

variable {X : Over (Spec (.of k))} [ModObj (Gm k M) X] {U : X.left.Opens} (hU : IsAffineOpen U)
  [Algebra k Γ(X.left, U)]
  (hcomp : hU.fromSpec ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k Γ(X.left, U))))

/-- The affine open as an object over `Spec k`. -/
private noncomputable abbrev Xa (X : Over (Spec (.of k))) (U : X.left.Opens)
    [Algebra k Γ(X.left, U)] : Over (Spec (.of k)) :=
  (Spec (.of Γ(X.left, U))).asOver (Spec (.of k))

include hcomp in
private noncomputable def ιa : Xa X U ⟶ X :=
  Over.homMk hU.fromSpec (by exact hcomp)

private noncomputable abbrev actL (X : Over (Spec (.of k))) [ModObj (Gm k M) X] :
    (Gm k M ⊗ X).left ⟶ X.left := (ModObj.smul (M := Gm k M) (X := X)).left

private noncomputable abbrev prL (X : Over (Spec (.of k))) :
    (Gm k M ⊗ X).left ⟶ X.left := (snd (Gm k M) X).left

include hcomp in
private theorem κ_snd :
    (Gm k M ◁ ιa hU hcomp).left ≫ prL (M := M) X =
      (snd (Gm k M) (Xa X U)).left ≫ hU.fromSpec := by
  have := whiskerLeft_snd (Gm k M) (ιa hU hcomp)
  exact congrArg Over.Hom.left this

include hcomp in
private theorem κ_fst :
    (Gm k M ◁ ιa hU hcomp).left ≫ (fst (Gm k M) X).left =
      (fst (Gm k M) (Xa X U)).left := by
  have := whiskerLeft_fst (Gm k M) (ιa hU hcomp)
  exact congrArg Over.Hom.left this

variable (hst : (actL (M := M) X) ⁻¹ᵁ U = (prL (M := M) X) ⁻¹ᵁ U)

include hcomp hst in
private theorem range_sub :
    Set.range ((Gm k M ◁ ιa hU hcomp).left ≫ actL (M := M) X) ⊆ Set.range hU.fromSpec := by
  rintro _ ⟨p, rfl⟩
  rw [hU.range_fromSpec]
  have h1 : ((Gm k M ◁ ιa hU hcomp).left ≫ prL (M := M) X) p ∈ (U : Set X.left) := by
    rw [κ_snd hU hcomp, ← hU.range_fromSpec]
    exact ⟨_, rfl⟩
  have h2 : (Gm k M ◁ ιa hU hcomp).left p ∈ (prL (M := M) X) ⁻¹ᵁ U := h1
  rw [← hst] at h2
  exact h2

include hcomp hst in
private noncomputable def smulLeft : (Gm k M ⊗ Xa X U).left ⟶ Spec Γ(X.left, U) :=
  IsOpenImmersion.lift hU.fromSpec ((Gm k M ◁ ιa hU hcomp).left ≫ actL (M := M) X)
    (range_sub hU hcomp hst)

include hcomp hst in
private theorem smulLeft_fac :
    smulLeft hU hcomp hst ≫ hU.fromSpec =
      (Gm k M ◁ ιa hU hcomp).left ≫ actL (M := M) X :=
  IsOpenImmersion.lift_fac _ _ _

include hcomp hst in
private noncomputable def smulA : Gm k M ⊗ Xa X U ⟶ Xa X U :=
  Over.homMk (smulLeft hU hcomp hst) (by
    show smulLeft hU hcomp hst ≫ Spec.map (CommRingCat.ofHom (algebraMap k Γ(X.left, U))) = _
    rw [← hcomp, ← Category.assoc, smulLeft_fac, Category.assoc]
    have h1 : actL (M := M) X ≫ X.hom = (Gm k M ⊗ X).hom := Over.w _
    have h2 : (Gm k M ◁ ιa hU hcomp).left ≫ (Gm k M ⊗ X).hom = (Gm k M ⊗ Xa X U).hom :=
      Over.w _
    rw [h1]
    exact h2)

include hcomp hst in
private theorem smulA_ι :
    smulA hU hcomp hst ≫ ιa hU hcomp =
      (Gm k M ◁ ιa hU hcomp) ≫ ModObj.smul (M := Gm k M) (X := X) :=
  Over.OverMorphism.ext (smulLeft_fac hU hcomp hst)

include hcomp in
private theorem mono_ιa : Mono (ιa hU hcomp) := by
  haveI : Mono (ιa hU hcomp).left := by
    show Mono hU.fromSpec
    haveI := hU.isOpenImmersion_fromSpec
    infer_instance
  exact Over.mono_of_mono_left _

include hcomp hst in
@[instance_reducible]
private noncomputable def modObjA : ModObj (Gm k M) (Xa X U) where
  smul := smulA hU hcomp hst
  one_smul := by
    haveI := mono_ιa hU hcomp
    show η[Gm k M] ▷ Xa X U ≫ smulA hU hcomp hst = (λ_ (Xa X U)).hom
    rw [← cancel_mono (ιa hU hcomp), Category.assoc, smulA_ι hU hcomp hst, ← Category.assoc,
      ← whisker_exchange, Category.assoc, ModObj.one_smul_self, leftUnitor_naturality]
  mul_smul := by
    haveI := mono_ιa hU hcomp
    show μ[Gm k M] ▷ Xa X U ≫ smulA hU hcomp hst =
      (α_ (Gm k M) (Gm k M) (Xa X U)).hom ≫ Gm k M ◁ smulA hU hcomp hst ≫ smulA hU hcomp hst
    rw [← cancel_mono (ιa hU hcomp), Category.assoc, smulA_ι hU hcomp hst, ← Category.assoc,
      ← whisker_exchange, Category.assoc, ModObj.mul_smul_self, ← Category.assoc,
      associator_naturality_right]
    simp only [Category.assoc]
    rw [smulA_ι hU hcomp hst, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, smulA_ι hU hcomp hst]

private theorem pb_congr {C : Type*} [Category C] {P A B Z : C} {f : P ⟶ A} {g : P ⟶ B}
    {h : A ⟶ Z} {i i' : B ⟶ Z} (e : i = i') (H : IsPullback f g h i) : IsPullback f g h i' :=
  e ▸ H

include hcomp in
private theorem isPullback_κ :
    IsPullback (Gm k M ◁ ιa hU hcomp).left (snd (Gm k M) (Xa X U)).left (prL (M := M) X)
      hU.fromSpec := by
  have hR : IsPullback (fst (Gm k M) X).left (snd (Gm k M) X).left (Gm k M).hom X.hom := by
    rw [Over.fst_left, Over.snd_left]
    exact IsPullback.of_hasPullback _ _
  have hO0 : IsPullback (fst (Gm k M) (Xa X U)).left (snd (Gm k M) (Xa X U)).left
      (Gm k M).hom (Xa X U).hom := by
    rw [Over.fst_left, Over.snd_left]
    exact IsPullback.of_hasPullback _ _
  have hO : IsPullback (fst (Gm k M) (Xa X U)).left (snd (Gm k M) (Xa X U)).left
      (Gm k M).hom (hU.fromSpec ≫ X.hom) := pb_congr hcomp.symm hO0
  refine IsPullback.of_right ?_ (κ_snd hU hcomp) hR
  rw [κ_fst hU hcomp]
  exact hO

include hcomp in
private theorem isOpenImmersion_κ : IsOpenImmersion (Gm k M ◁ ιa hU hcomp).left := by
  haveI := hU.isOpenImmersion_fromSpec
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) (isPullback_κ hU hcomp).flip
    (inferInstance : IsOpenImmersion hU.fromSpec)

include hcomp in
private theorem opensRange_κ :
    haveI := isOpenImmersion_κ (M := M) hU hcomp
    Scheme.Hom.opensRange (Gm k M ◁ ιa hU hcomp).left = (prL (M := M) X) ⁻¹ᵁ U := by
  haveI := hU.isOpenImmersion_fromSpec
  haveI := isOpenImmersion_κ (M := M) hU hcomp
  have h := (isPullback_κ (M := M) hU hcomp).isoPullback_hom_fst
  have hr := Scheme.Pullback.range_fst (prL (M := M) X) hU.fromSpec
  rw [hU.range_fromSpec] at hr
  ext z
  show z ∈ Set.range (Gm k M ◁ ιa hU hcomp).left ↔ prL (M := M) X z ∈ (U : Set X.left)
  rw [← Set.mem_preimage, ← hr]
  set e := (isPullback_κ (M := M) hU hcomp).isoPullback
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨e.hom w, ?_⟩
    rw [← h]
    rfl
  · rintro ⟨w, rfl⟩
    refine ⟨e.inv w, ?_⟩
    rw [← h]
    show (e.hom ≫ pullback.fst _ _) (e.inv w) = _
    rw [Scheme.Hom.comp_apply]
    congr 1
    exact congr($(e.inv_hom_id) w)

private theorem mem_iff {Y : Over (Spec (.of k))} [ModObj (Gm k M) Y] (χ : M) (V : Y.left.Opens)
    (s : Γ(Y.left, V)) :
    s ∈ homogeneousSections χ Y V ↔
      Scheme.Hom.appLE (actL (M := M) Y) V (actL (M := M) Y ⁻¹ᵁ V ⊓ prL (M := M) Y ⁻¹ᵁ V)
        inf_le_left s =
      (Gm k M ⊗ Y).left.presheaf.map (homOfLE (le_top :
          actL (M := M) Y ⁻¹ᵁ V ⊓ prL (M := M) Y ⁻¹ᵁ V ≤ ⊤)).op
        ((fst (Gm k M) Y).left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
          (AddMonoidAlgebra.of' k M χ))) *
      Scheme.Hom.appLE (prL (M := M) Y) V (actL (M := M) Y ⁻¹ᵁ V ⊓ prL (M := M) Y ⁻¹ᵁ V)
        inf_le_right s := by
  unfold homogeneousSections
  exact Iff.rfl

private theorem appLE_congr_hom {P Q : Scheme.{u}} {f g : P ⟶ Q} (h : f = g) (U : Q.Opens)
    (V : P.Opens) (e : V ≤ f ⁻¹ᵁ U) (e' : V ≤ g ⁻¹ᵁ U) :
    Scheme.Hom.appLE f U V e = Scheme.Hom.appLE g U V e' := by
  subst h
  rfl

private theorem nat_aux {P Q Y Z : Scheme.{u}} (κ : Q ⟶ P) (g : P ⟶ Y) (j : Z ⟶ Y) (g' : Q ⟶ Z)
    (hg : κ ≫ g = g' ≫ j) (U : Y.Opens) (O : P.Opens) (OA : Q.Opens) (W : Z.Opens)
    (e1 : O ≤ g ⁻¹ᵁ U) (hle : OA ≤ κ ⁻¹ᵁ O) (e1' : W ≤ j ⁻¹ᵁ U) (e2' : OA ≤ g' ⁻¹ᵁ W) :
    Scheme.Hom.appLE g U O e1 ≫ Scheme.Hom.appLE κ O OA hle =
      Scheme.Hom.appLE j U W e1' ≫ Scheme.Hom.appLE g' W OA e2' := by
  rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  exact appLE_congr_hom hg _ _ _ _

private theorem appLE_fromSpec {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (h : (⊤ : (Spec Γ(X, U)).Opens) ≤ hU.fromSpec ⁻¹ᵁ U) :
    Scheme.Hom.appLE hU.fromSpec U ⊤ h = (Scheme.ΓSpecIso Γ(X, U)).inv := by
  rw [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
  convert Category.comp_id _
  exact (congrArg (fun f => (Spec Γ(X, U)).presheaf.map f) (Subsingleton.elim _ (𝟙 _))).trans
    (CategoryTheory.Functor.map_id _ _)

private theorem appLE_injective_of_image_top {P Q : Scheme.{u}} (f : P ⟶ Q) [IsOpenImmersion f]
    (O : Q.Opens) (hO : f ''ᵁ ⊤ = O) (V : P.Opens) (hV : V = ⊤) (h : V ≤ f ⁻¹ᵁ O) :
    Function.Injective (Scheme.Hom.appLE f O V h) := by
  subst hO hV
  have := (f.appIso ⊤).hom
  have h2 := (ConcreteCategory.bijective_of_isIso (f.appIso ⊤).hom).1
  rw [Scheme.Hom.appIso_hom'] at h2
  exact h2

include hcomp hst in
private theorem cmp (χ : M) (s : Γ(X.left, U)) :
    s ∈ homogeneousSections χ X U ↔
      (letI := modObjA hU hcomp hst
       (Scheme.ΓSpecIso (.of Γ(X.left, U))).inv s ∈
         homogeneousSections χ (Xa X U) ⊤) := by
  letI := modObjA hU hcomp hst
  haveI := hU.isOpenImmersion_fromSpec
  haveI := isOpenImmersion_κ (M := M) hU hcomp
  refine (mem_iff (M := M) (Y := X) χ U s).trans
    (Iff.trans ?_ (mem_iff (M := M) (Y := Xa X U) χ ⊤ _).symm)
  set κ := (Gm k M ◁ ιa hU hcomp).left with hκ
  have hO : (actL (M := M) X ⁻¹ᵁ U ⊓ prL (M := M) X ⁻¹ᵁ U) = κ ''ᵁ ⊤ := by
    rw [hst, inf_idem, Scheme.Hom.image_top_eq_opensRange, opensRange_κ hU hcomp]
  have hOA : (actL (M := M) (Xa X U) ⁻¹ᵁ ⊤ ⊓ prL (M := M) (Xa X U) ⁻¹ᵁ ⊤) = ⊤ := by simp
  have hle : (actL (M := M) (Xa X U) ⁻¹ᵁ ⊤ ⊓ prL (M := M) (Xa X U) ⁻¹ᵁ ⊤) ≤
      κ ⁻¹ᵁ (actL (M := M) X ⁻¹ᵁ U ⊓ prL (M := M) X ⁻¹ᵁ U) := by
    rw [hO, hOA, Scheme.Hom.preimage_image_eq]
  have hinj := appLE_injective_of_image_top κ _ hO.symm _ hOA hle
  have e1' : (⊤ : (Spec Γ(X.left, U)).Opens) ≤ hU.fromSpec ⁻¹ᵁ U := by
    rw [hU.fromSpec_preimage_self]
  have e2a : (actL (M := M) (Xa X U) ⁻¹ᵁ ⊤ ⊓ prL (M := M) (Xa X U) ⁻¹ᵁ ⊤) ≤
      actL (M := M) (Xa X U) ⁻¹ᵁ ⊤ := inf_le_left
  have e2p : (actL (M := M) (Xa X U) ⁻¹ᵁ ⊤ ⊓ prL (M := M) (Xa X U) ⁻¹ᵁ ⊤) ≤
      prL (M := M) (Xa X U) ⁻¹ᵁ ⊤ := inf_le_right
  have hga : κ ≫ actL (M := M) X = actL (M := M) (Xa X U) ≫ hU.fromSpec :=
    (smulLeft_fac hU hcomp hst).symm
  have hgp : κ ≫ prL (M := M) X = prL (M := M) (Xa X U) ≫ hU.fromSpec := κ_snd hU hcomp
  have Na : ∀ s : Γ(X.left, U),
      Scheme.Hom.appLE κ _ _ hle (Scheme.Hom.appLE (actL (M := M) X) U _ inf_le_left s) =
        Scheme.Hom.appLE (actL (M := M) (Xa X U)) ⊤ _ e2a
          ((Scheme.ΓSpecIso (.of Γ(X.left, U))).inv s) := by
    intro s
    have := congr($(nat_aux κ (actL (M := M) X) hU.fromSpec (actL (M := M) (Xa X U)) hga U _ _ ⊤
      inf_le_left hle e1' e2a) s)
    rw [appLE_fromSpec hU e1'] at this
    exact this
  have Np : ∀ s : Γ(X.left, U),
      Scheme.Hom.appLE κ _ _ hle (Scheme.Hom.appLE (prL (M := M) X) U _ inf_le_right s) =
        Scheme.Hom.appLE (prL (M := M) (Xa X U)) ⊤ _ e2p
          ((Scheme.ΓSpecIso (.of Γ(X.left, U))).inv s) := by
    intro s
    have := congr($(nat_aux κ (prL (M := M) X) hU.fromSpec (prL (M := M) (Xa X U)) hgp U _ _ ⊤
      inf_le_right hle e1' e2p) s)
    rw [appLE_fromSpec hU e1'] at this
    exact this
  have Nc : Scheme.Hom.appLE κ _ _ hle
      ((Gm k M ⊗ X).left.presheaf.map (homOfLE (le_top :
          actL (M := M) X ⁻¹ᵁ U ⊓ prL (M := M) X ⁻¹ᵁ U ≤ ⊤)).op
        ((fst (Gm k M) X).left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
          (AddMonoidAlgebra.of' k M χ)))) =
      (Gm k M ⊗ Xa X U).left.presheaf.map (homOfLE (le_top :
          actL (M := M) (Xa X U) ⁻¹ᵁ ⊤ ⊓ prL (M := M) (Xa X U) ⁻¹ᵁ ⊤ ≤ ⊤)).op
        ((fst (Gm k M) (Xa X U)).left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
          (AddMonoidAlgebra.of' k M χ))) := by
    have h1 := ConcreteCategory.congr_hom
      (Scheme.Hom.map_appLE κ (U := actL (M := M) X ⁻¹ᵁ U ⊓ prL (M := M) X ⁻¹ᵁ U)
        (U' := ⊤) (V := actL (M := M) (Xa X U) ⁻¹ᵁ ⊤ ⊓ prL (M := M) (Xa X U) ⁻¹ᵁ ⊤) hle
        (homOfLE le_top).op)
      ((fst (Gm k M) X).left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
          (AddMonoidAlgebra.of' k M χ)))
    have h2 : (fst (Gm k M) (Xa X U)).left.appTop ((Scheme.ΓSpecIso
        (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M χ)) =
        κ.appTop ((fst (Gm k M) X).left.appTop ((Scheme.ΓSpecIso
        (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M χ))) := by
      rw [← κ_fst hU hcomp, Scheme.Hom.comp_appTop]
      rfl
    rw [h2]
    exact h1
  constructor
  · intro h
    rw [← Na s, ← Np s, h, map_mul, Nc]
  · intro h
    apply hinj
    rw [map_mul, Nc, Na s, Np s]
    exact h

end restrict

section grading

variable {k : Type u} [Field k] {M : Type u} [AddCommMonoid M] [DecidableEq M]
  {X : Over (Spec (.of k))} [ModObj (Gm k M) X] {U : X.left.Opens}

/-- On a stable affine open `U`, the graded pieces `homogeneousSections χ X U` form an internal
direct sum decomposition, compatible with products. -/
private theorem isInternal_homogeneousSections (hU : IsAffineOpen U)
    (hst : (actL (M := M) X) ⁻¹ᵁ U = (prL (M := M) X) ⁻¹ᵁ U) :
    DirectSum.IsInternal (fun χ : M => homogeneousSections χ X U) ∧
      (∀ (χ ψ : M) (s t : Γ(X.left, U)), s ∈ homogeneousSections χ X U →
        t ∈ homogeneousSections ψ X U → s * t ∈ homogeneousSections (χ + ψ) X U) ∧
      (1 : Γ(X.left, U)) ∈ homogeneousSections (0 : M) X U := by
  letI : Algebra k Γ(X.left, U) := (algHom hU).toAlgebra
  have hcomp : hU.fromSpec ≫ X.hom =
      Spec.map (CommRingCat.ofHom (algebraMap k Γ(X.left, U))) := fromSpec_comp_hom hU
  letI := modObjA hU hcomp hst
  obtain ⟨-, hrange⟩ := homogeneousSections_injective_and_range_eq (k := k) (M := M)
    Γ(X.left, U)
  have hmem := (Set.ext_iff.1 hrange _).1 ⟨‹ModObj (Gm k M) (Xa X U)›, rfl⟩
  obtain ⟨𝒜, h𝒜, hi, hg⟩ := hmem
  set e := Scheme.ΓSpecIso (.of Γ(X.left, U)) with he
  have hhom : ∀ χ (r : Γ(X.left, U)), r ∈ 𝒜 χ ↔ r ∈ homogeneousSections χ X U := by
    intro χ r
    rw [cmp hU hcomp hst χ r]
    have h1 : r ∈ (𝒜 χ).toAddSubgroup ↔ r ∈ 𝒜 χ := Iff.rfl
    rw [← h1, h𝒜]
    constructor
    · rintro ⟨s, hs, rfl⟩
      have h2 : e.inv ((CommRingCat.Hom.hom e.hom).toAddMonoidHom s) = s :=
        ConcreteCategory.congr_hom (Iso.hom_inv_id e) s
      exact h2.symm ▸ hs
    · intro hr
      exact ⟨e.inv r, hr, ConcreteCategory.congr_hom (Iso.inv_hom_id e) r⟩
  have hfun : (fun χ : M => homogeneousSections χ X U) = fun χ => (𝒜 χ).toAddSubgroup := by
    funext χ
    ext r
    exact (hhom χ r).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [hfun]
    exact hi
  · intro χ ψ s t hs ht
    exact (hhom (χ + ψ) _).1 (hg.mul_mem ((hhom χ s).2 hs) ((hhom ψ t).2 ht))
  · exact (hhom 0 1).1 hg.one_mem

end grading

section localize

private lemma res_res {X : Scheme.{u}} {U₁ U₂ U₃ : X.Opens} (h₁ : U₁ ≤ U₂) (h₂ : U₂ ≤ U₃)
    (s : Γ(X, U₃)) :
    X.presheaf.map (homOfLE h₁).op (X.presheaf.map (homOfLE h₂).op s) =
      X.presheaf.map (homOfLE (h₁.trans h₂)).op s := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

private lemma app_res {X Y : Scheme.{u}} (π : X ⟶ Y) {V W : Y.Opens} (h : W ≤ V) (s : Γ(Y, V)) :
    π.app W (Y.presheaf.map (homOfLE h).op s) =
      X.presheaf.map (homOfLE (show π ⁻¹ᵁ W ≤ π ⁻¹ᵁ V from fun x hx => h hx)).op (π.app V s) := by
  have := Scheme.Hom.naturality π (homOfLE h).op
  exact ConcreteCategory.congr_hom this s

private lemma res_eq_of_eq {X P : Scheme.{u}} (a pr : P ⟶ X) (c₀ : Γ(P, ⊤)) {V W : X.Opens}
    (h : W ≤ V) (s : Γ(X, V))
    (hs : P.presheaf.map (homOfLE (inf_le_left : a ⁻¹ᵁ V ⊓ pr ⁻¹ᵁ V ≤ a ⁻¹ᵁ V)).op (a.app V s) =
      P.presheaf.map (homOfLE (le_top : a ⁻¹ᵁ V ⊓ pr ⁻¹ᵁ V ≤ ⊤)).op c₀ *
        P.presheaf.map (homOfLE (inf_le_right : a ⁻¹ᵁ V ⊓ pr ⁻¹ᵁ V ≤ pr ⁻¹ᵁ V)).op
          (pr.app V s)) :
    P.presheaf.map (homOfLE (inf_le_left : a ⁻¹ᵁ W ⊓ pr ⁻¹ᵁ W ≤ a ⁻¹ᵁ W)).op
        (a.app W (X.presheaf.map (homOfLE h).op s)) =
      P.presheaf.map (homOfLE (le_top : a ⁻¹ᵁ W ⊓ pr ⁻¹ᵁ W ≤ ⊤)).op c₀ *
        P.presheaf.map (homOfLE (inf_le_right : a ⁻¹ᵁ W ⊓ pr ⁻¹ᵁ W ≤ pr ⁻¹ᵁ W)).op
          (pr.app W (X.presheaf.map (homOfLE h).op s)) := by
  have hj : a ⁻¹ᵁ W ⊓ pr ⁻¹ᵁ W ≤ a ⁻¹ᵁ V ⊓ pr ⁻¹ᵁ V :=
    inf_le_inf (fun x hx => h hx) (fun x hx => h hx)
  have := congrArg (fun z => P.presheaf.map (homOfLE hj).op z) hs
  simp only [map_mul, res_res] at this
  rw [app_res a h s, app_res pr h s, res_res, res_res]
  exact this

private lemma res_mem_homogeneousSections {k : Type u} [Field k] {M : Type u} [AddCommMonoid M]
    (χ : M) (X : Over (Spec (.of k)))
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X]
    {V W : X.left.Opens} (h : W ≤ V) {s : Γ(X.left, V)} (hs : s ∈ homogeneousSections χ X V) :
    X.left.presheaf.map (homOfLE h).op s ∈ homogeneousSections χ X W := by
  unfold homogeneousSections at hs ⊢
  change _ = _ at hs ⊢
  exact res_eq_of_eq _ _ _ h s hs

variable {k : Type u} [Field k] {M : Type u} [AddCommMonoid M] [DecidableEq M]
  {X : Over (Spec (.of k))} [ModObj (Gm k M) X] {Y : Scheme.{u}} (π : X.left ⟶ Y)

private lemma stable_preimage (hπ : actL (M := M) X ≫ π = prL (M := M) X ≫ π) (W : Y.Opens) :
    (actL (M := M) X) ⁻¹ᵁ (π ⁻¹ᵁ W) = (prL (M := M) X) ⁻¹ᵁ (π ⁻¹ᵁ W) := by
  rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hπ]

/-- A homogeneous section over `π⁻¹ D(h)` is a homogeneous section over `π⁻¹ V` divided by a power
of `π^* h`. -/
private lemma exists_homogeneous_of_basicOpen [IsAffineHom π]
    (hπ : actL (M := M) X ≫ π = prL (M := M) X ≫ π) {V : Y.Opens} (hV : IsAffineOpen V)
    (h : Γ(Y, V)) (hh : π.app V h ∈ homogeneousSections (0 : M) X (π ⁻¹ᵁ V)) (χ : M)
    (t : Γ(X.left, π ⁻¹ᵁ Y.basicOpen h))
    (ht : t ∈ homogeneousSections χ X (π ⁻¹ᵁ Y.basicOpen h)) :
    ∃ (n : ℕ) (r : Γ(X.left, π ⁻¹ᵁ V)), r ∈ homogeneousSections χ X (π ⁻¹ᵁ V) ∧
      X.left.presheaf.map (homOfLE (show π ⁻¹ᵁ Y.basicOpen h ≤ π ⁻¹ᵁ V from
        fun x hx => Y.basicOpen_le h hx)).op r =
      t * (X.left.presheaf.map (homOfLE (show π ⁻¹ᵁ Y.basicOpen h ≤ π ⁻¹ᵁ V from
        fun x hx => Y.basicOpen_le h hx)).op (π.app V h)) ^ n := by
  classical
  have hU : IsAffineOpen (π ⁻¹ᵁ V) := hV.preimage π
  have hD : IsAffineOpen (Y.basicOpen h) := hV.basicOpen h
  have hU' : IsAffineOpen (π ⁻¹ᵁ Y.basicOpen h) := hD.preimage π
  have hle : π ⁻¹ᵁ Y.basicOpen h ≤ π ⁻¹ᵁ V := fun x hx => Y.basicOpen_le h hx
  have heq : π ⁻¹ᵁ Y.basicOpen h = X.left.basicOpen (π.app V h) := Scheme.preimage_basicOpen π h
  letI : Algebra Γ(X.left, π ⁻¹ᵁ V) Γ(X.left, π ⁻¹ᵁ Y.basicOpen h) :=
    (X.left.presheaf.map (homOfLE hle).op).hom.toAlgebra
  haveI := hU.isLocalization_of_eq_basicOpen (π.app V h) (homOfLE hle) heq
  obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, ha⟩ := IsLocalization.surj (Submonoid.powers (π.app V h)) t
  have ha' : t * (X.left.presheaf.map (homOfLE hle).op (π.app V h)) ^ n =
      X.left.presheaf.map (homOfLE hle).op a := by
    have := ha
    change t * (X.left.presheaf.map (homOfLE hle).op).hom ((π.app V h) ^ n) =
      (X.left.presheaf.map (homOfLE hle).op).hom a at this
    rw [map_pow] at this
    exact this
  obtain ⟨hI, hmul, hone⟩ := isInternal_homogeneousSections (X := X) hU (stable_preimage π hπ V)
  obtain ⟨hI', hmul', hone'⟩ := isInternal_homogeneousSections (X := X) hU'
    (stable_preimage π hπ _)
  let 𝒜 := fun χ : M => homogeneousSections χ X (π ⁻¹ᵁ V)
  let 𝒜' := fun χ : M => homogeneousSections χ X (π ⁻¹ᵁ Y.basicOpen h)
  letI D := DirectSum.IsInternal.chooseDecomposition 𝒜 hI
  letI D' := DirectSum.IsInternal.chooseDecomposition 𝒜' hI'
  have hres : ∀ (ψ : M) (s : Γ(X.left, π ⁻¹ᵁ V)), s ∈ homogeneousSections ψ X (π ⁻¹ᵁ V) →
      X.left.presheaf.map (homOfLE hle).op s ∈ homogeneousSections ψ X (π ⁻¹ᵁ Y.basicOpen h) :=
    fun ψ s hs => res_mem_homogeneousSections ψ X hle hs
  have key : ∀ a : Γ(X.left, π ⁻¹ᵁ V),
      X.left.presheaf.map (homOfLE hle).op ((DirectSum.decompose 𝒜 a χ : 𝒜 χ) :
        Γ(X.left, π ⁻¹ᵁ V)) =
      ((DirectSum.decompose 𝒜' (X.left.presheaf.map (homOfLE hle).op a) χ : 𝒜' χ) :
        Γ(X.left, π ⁻¹ᵁ Y.basicOpen h)) := by
    intro a
    refine DirectSum.Decomposition.inductionOn 𝒜 ?_ ?_ ?_ a
    · simp
    · intro i m
      by_cases hi : i = χ
      · subst hi
        rw [DirectSum.decompose_of_mem_same 𝒜 m.2,
          DirectSum.decompose_of_mem_same 𝒜' (hres _ _ m.2)]
      · rw [DirectSum.decompose_of_mem_ne 𝒜 m.2 hi, map_zero,
          DirectSum.decompose_of_mem_ne 𝒜' (hres _ _ m.2) hi]
    · intro m m' hm hm'
      simp only [DirectSum.decompose_add, DirectSum.add_apply, AddSubmonoid.coe_add, map_add,
        AddSubgroup.coe_add, hm, hm']
  have hpow : ∀ n : ℕ, (X.left.presheaf.map (homOfLE hle).op (π.app V h)) ^ n ∈
      homogeneousSections (0 : M) X (π ⁻¹ᵁ Y.basicOpen h) := by
    intro n
    induction n with
    | zero => rw [pow_zero]; exact hone'
    | succ n ihn =>
      rw [pow_succ]
      have := hmul' 0 0 _ _ ihn (hres _ _ hh)
      rwa [add_zero] at this
  have hresa : X.left.presheaf.map (homOfLE hle).op a ∈
      homogeneousSections χ X (π ⁻¹ᵁ Y.basicOpen h) := by
    rw [← ha']
    have := hmul' χ 0 _ _ ht (hpow n)
    rwa [add_zero] at this
  refine ⟨n, (DirectSum.decompose 𝒜 a χ : 𝒜 χ), (DirectSum.decompose 𝒜 a χ).2, ?_⟩
  rw [key a, DirectSum.decompose_of_mem_same 𝒜' hresa, ha']

end localize

section torific

variable {k : Type u} [Field k] {M : Type u} [AddCommMonoid M]
  {X : Over (Spec (.of k))} [ModObj (Gm k M) X] {Y : Scheme.{u}} (π : X.left ⟶ Y)

/-- `∏_j (R_{l_j} · R)` for `R = Γ(X, π⁻¹ V)`. -/
private noncomputable def Kid {J : Type*} [Fintype J] (l : J → M) (V : Y.Opens) :
    Ideal Γ(X.left, π ⁻¹ᵁ V) :=
  ∏ j, Ideal.span (homogeneousSections (l j) X (π ⁻¹ᵁ V) : Set Γ(X.left, π ⁻¹ᵁ V))

/-- The ideal of functions on `V` whose pullback lies in `∏_j (R_{l_j} · R)`. -/
private noncomputable def Lid {J : Type*} [Fintype J] (l : J → M) (V : Y.Opens) : Ideal Γ(Y, V) :=
  (Kid π l V).comap (π.app V).hom

private lemma Kid_basicOpen {J : Type*} [Fintype J] (l : J → M) [DecidableEq M] [IsAffineHom π]
    (hπ : actL (M := M) X ≫ π = prL (M := M) X ≫ π) {V : Y.Opens} (hV : IsAffineOpen V)
    (h : Γ(Y, V)) (hh : π.app V h ∈ homogeneousSections (0 : M) X (π ⁻¹ᵁ V)) :
    Kid π l (Y.basicOpen h) = (Kid π l V).map
      (X.left.presheaf.map (homOfLE (show π ⁻¹ᵁ Y.basicOpen h ≤ π ⁻¹ᵁ V from
        fun x hx => Y.basicOpen_le h hx)).op).hom := by
  classical
  have hle : π ⁻¹ᵁ Y.basicOpen h ≤ π ⁻¹ᵁ V := fun x hx => Y.basicOpen_le h hx
  have hU : IsAffineOpen (π ⁻¹ᵁ V) := hV.preimage π
  have heq : π ⁻¹ᵁ Y.basicOpen h = X.left.basicOpen (π.app V h) := Scheme.preimage_basicOpen π h
  letI : Algebra Γ(X.left, π ⁻¹ᵁ V) Γ(X.left, π ⁻¹ᵁ Y.basicOpen h) :=
    (X.left.presheaf.map (homOfLE hle).op).hom.toAlgebra
  haveI := hU.isLocalization_of_eq_basicOpen (π.app V h) (homOfLE hle) heq
  have hunit : IsUnit ((X.left.presheaf.map (homOfLE hle).op).hom (π.app V h)) :=
    IsLocalization.Away.algebraMap_isUnit (S := Γ(X.left, π ⁻¹ᵁ Y.basicOpen h)) (π.app V h)
  unfold Kid
  change _ = (Ideal.mapHom (X.left.presheaf.map (homOfLE hle).op).hom) _
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  show _ = Ideal.map _ _
  rw [Ideal.map_span]
  apply le_antisymm
  · refine Ideal.span_le.2 fun t ht => ?_
    obtain ⟨n, r, hr, hrt⟩ := exists_homogeneous_of_basicOpen π hπ hV h hh (l j) t ht
    obtain ⟨v, hv⟩ := (hunit.pow n)
    have : t = (X.left.presheaf.map (homOfLE hle).op).hom r * ↑v⁻¹ := by
      have h1 : (X.left.presheaf.map (homOfLE hle).op).hom r = t * ↑v := by
        rw [hv]; exact hrt
      rw [h1, mul_assoc, v.mul_inv, mul_one]
    rw [this]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨r, hr, rfl⟩)
  · refine Ideal.span_le.2 ?_
    rintro _ ⟨r, hr, rfl⟩
    exact Ideal.subset_span (res_mem_homogeneousSections _ X hle hr)

private lemma Lid_basicOpen {J : Type*} [Fintype J] (l : J → M) [DecidableEq M] [IsAffineHom π]
    (hπ : actL (M := M) X ≫ π = prL (M := M) X ≫ π) {V : Y.Opens} (hV : IsAffineOpen V)
    (h : Γ(Y, V)) (hh : π.app V h ∈ homogeneousSections (0 : M) X (π ⁻¹ᵁ V)) :
    (Lid π l V).map (Y.presheaf.map (homOfLE (Y.basicOpen_le h)).op).hom =
      Lid π l (Y.basicOpen h) := by
  classical
  have hle : π ⁻¹ᵁ Y.basicOpen h ≤ π ⁻¹ᵁ V := fun x hx => Y.basicOpen_le h hx
  have hU : IsAffineOpen (π ⁻¹ᵁ V) := hV.preimage π
  have heq : π ⁻¹ᵁ Y.basicOpen h = X.left.basicOpen (π.app V h) := Scheme.preimage_basicOpen π h
  letI : Algebra Γ(X.left, π ⁻¹ᵁ V) Γ(X.left, π ⁻¹ᵁ Y.basicOpen h) :=
    (X.left.presheaf.map (homOfLE hle).op).hom.toAlgebra
  haveI := hU.isLocalization_of_eq_basicOpen (π.app V h) (homOfLE hle) heq
  letI : Algebra Γ(Y, V) Γ(Y, Y.basicOpen h) :=
    (Y.presheaf.map (homOfLE (Y.basicOpen_le h)).op).hom.toAlgebra
  haveI : IsLocalization.Away h Γ(Y, Y.basicOpen h) := hV.isLocalization_basicOpen h
  have hunitZ : IsUnit ((X.left.presheaf.map (homOfLE hle).op).hom (π.app V h)) :=
    IsLocalization.Away.algebraMap_isUnit (S := Γ(X.left, π ⁻¹ᵁ Y.basicOpen h)) (π.app V h)
  have hunitY : IsUnit ((Y.presheaf.map (homOfLE (Y.basicOpen_le h)).op).hom h) :=
    IsLocalization.Away.algebraMap_isUnit (S := Γ(Y, Y.basicOpen h)) h
  have hnat : ∀ b : Γ(Y, V), (π.app (Y.basicOpen h)).hom
      ((Y.presheaf.map (homOfLE (Y.basicOpen_le h)).op).hom b) =
      (X.left.presheaf.map (homOfLE hle).op).hom ((π.app V).hom b) :=
    fun b => app_res π (Y.basicOpen_le h) b
  have hK := Kid_basicOpen π l hπ hV h hh
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro b hb
    rw [Ideal.mem_comap]
    show _ ∈ Lid π l (Y.basicOpen h)
    unfold Lid
    rw [Ideal.mem_comap, hnat, hK]
    exact Ideal.mem_map_of_mem _ hb
  · intro u hu
    obtain ⟨⟨b, ⟨_, m, rfl⟩⟩, hub⟩ := IsLocalization.surj (Submonoid.powers h) u
    change u * (Y.presheaf.map (homOfLE (Y.basicOpen_le h)).op).hom (h ^ m) =
      (Y.presheaf.map (homOfLE (Y.basicOpen_le h)).op).hom b at hub
    have hu' : (π.app (Y.basicOpen h)).hom u ∈ Kid π l (Y.basicOpen h) := hu
    rw [hK] at hu'
    have h1 : (X.left.presheaf.map (homOfLE hle).op).hom ((π.app V).hom b) ∈
        (Kid π l V).map (X.left.presheaf.map (homOfLE hle).op).hom := by
      have e : (X.left.presheaf.map (homOfLE hle).op).hom ((π.app V).hom b) =
          (π.app (Y.basicOpen h)).hom u *
            ((X.left.presheaf.map (homOfLE hle).op).hom ((π.app V).hom h)) ^ m := by
        rw [← hnat, ← hub, map_mul, hnat]
        simp only [map_pow]
      rw [e]
      exact Ideal.mul_mem_right _ _ hu'
    obtain ⟨⟨c, ⟨_, p, rfl⟩⟩, hcp⟩ :=
      (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers (π.app V h))
        Γ(X.left, π ⁻¹ᵁ Y.basicOpen h)).1 h1
    have hcp' : (algebraMap Γ(X.left, π ⁻¹ᵁ V) Γ(X.left, π ⁻¹ᵁ Y.basicOpen h))
        ((π.app V).hom b * (π.app V).hom h ^ p) =
        (algebraMap Γ(X.left, π ⁻¹ᵁ V) Γ(X.left, π ⁻¹ᵁ Y.basicOpen h)) (c : _) := by
      have := hcp
      change (X.left.presheaf.map (homOfLE hle).op).hom ((π.app V).hom b) *
        (X.left.presheaf.map (homOfLE hle).op).hom ((π.app V).hom h ^ p) =
        (X.left.presheaf.map (homOfLE hle).op).hom (c : _) at this
      change (X.left.presheaf.map (homOfLE hle).op).hom ((π.app V).hom b *
        (π.app V).hom h ^ p) = (X.left.presheaf.map (homOfLE hle).op).hom (c : _)
      rw [map_mul]
      exact this
    obtain ⟨⟨_, q, rfl⟩, hq⟩ :=
      (IsLocalization.eq_iff_exists (Submonoid.powers (π.app V h))
        Γ(X.left, π ⁻¹ᵁ Y.basicOpen h)).1 hcp'
    have hmemL : h ^ (q + p) * b ∈ Lid π l V := by
      unfold Lid
      rw [Ideal.mem_comap, map_mul, map_pow]
      have : (π.app V).hom h ^ (q + p) * (π.app V).hom b =
          (π.app V).hom h ^ q * ((π.app V).hom b * (π.app V).hom h ^ p) := by ring
      rw [this]
      have hq' : (π.app V).hom h ^ q * ((π.app V).hom b * (π.app V).hom h ^ p) =
          (π.app V).hom h ^ q * (c : _) := hq
      rw [hq']
      exact Ideal.mul_mem_left _ _ c.2
    have hw : IsUnit ((Y.presheaf.map (homOfLE (Y.basicOpen_le h)).op).hom
        (h ^ (m + (q + p)))) := by
      rw [map_pow]
      exact hunitY.pow _
    have hmain : u * (Y.presheaf.map (homOfLE (Y.basicOpen_le h)).op).hom (h ^ (m + (q + p))) =
        (Y.presheaf.map (homOfLE (Y.basicOpen_le h)).op).hom (h ^ (q + p) * b) := by
      rw [pow_add, map_mul, ← mul_assoc, hub, map_mul]
      ring
    refine (Ideal.mul_unit_mem_iff_mem _ hw).1 ?_
    rw [hmain]
    exact Ideal.mem_map_of_mem _ hmemL

end torific

section comap

private theorem ideal_preimage_top {S P : Scheme.{u}} [IsAffine S] [IsAffine P] (k : P ⟶ S)
    (J : P.IdealSheafData) :
    J.ideal ⟨k ⁻¹ᵁ ⊤, (isAffineOpen_top S).preimage k⟩ = J.ideal ⟨⊤, isAffineOpen_top P⟩ := by
  congr 1

private theorem ofIdealTop_ideal_top {P : Scheme.{u}} [IsAffine P] (J : Ideal Γ(P, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop J).ideal ⟨⊤, isAffineOpen_top P⟩ = J := by
  rw [Scheme.IdealSheafData.ofIdealTop_ideal]
  simp

/-- The pullback of an ideal sheaf along a morphism of affine schemes is generated by the pullback
of its ideal of global sections. -/
private theorem ideal_comap_top {S P : Scheme.{u}} [IsAffine S] [IsAffine P] (f : P ⟶ S)
    (J : S.IdealSheafData) :
    (J.comap f).ideal ⟨⊤, isAffineOpen_top P⟩ =
      (J.ideal ⟨⊤, isAffineOpen_top S⟩).map f.appTop.hom := by
  apply le_antisymm
  · have h2 : J.comap f ≤ Scheme.IdealSheafData.ofIdealTop
        ((J.ideal ⟨⊤, isAffineOpen_top S⟩).map f.appTop.hom) := by
      rw [← Scheme.IdealSheafData.le_map_iff_comap_le]
      apply Scheme.IdealSheafData.le_of_isAffine
      show J.ideal ⟨⊤, isAffineOpen_top S⟩ ≤
        ((Scheme.IdealSheafData.ofIdealTop _).map f).ideal ⟨⊤, isAffineOpen_top S⟩
      rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom, ideal_preimage_top,
        ofIdealTop_ideal_top]
      exact Ideal.le_comap_map
    have := h2 ⟨⊤, isAffineOpen_top P⟩
    rwa [ofIdealTop_ideal_top] at this
  · have h1 : J ≤ (J.comap f).map f := Scheme.IdealSheafData.le_map_comap J f
    have h1' := h1 ⟨⊤, isAffineOpen_top S⟩
    rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom, ideal_preimage_top] at h1'
    exact Ideal.map_le_iff_le_comap.2 h1'

private theorem mem_ideal_iff {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (I : X.IdealSheafData) (a : Γ(X, U)) :
    a ∈ I.ideal ⟨U, hU⟩ ↔ (Scheme.ΓSpecIso Γ(X, U)).inv a ∈
      (I.comap hU.fromSpec).ideal ⟨⊤, isAffineOpen_top _⟩ := by
  haveI := hU.isOpenImmersion_fromSpec
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Ideal.mem_comap]
  have himg : hU.fromSpec ''ᵁ ⊤ = U := by
    rw [Scheme.Hom.image_top_eq_opensRange]
    ext x
    exact Set.ext_iff.1 hU.range_fromSpec x
  have hle : U ≤ hU.fromSpec ''ᵁ ⊤ := himg.symm.le
  set r : Γ(X, hU.fromSpec ''ᵁ ⊤) ⟶ Γ(X, U) := X.presheaf.map (homOfLE hle).op with hrdef
  have hr : r ≫ (Scheme.ΓSpecIso Γ(X, U)).inv = (Scheme.Hom.appIso hU.fromSpec ⊤).hom := by
    have e1' : (⊤ : (Spec Γ(X, U)).Opens) ≤ hU.fromSpec ⁻¹ᵁ U := by
      rw [hU.fromSpec_preimage_self]
    rw [Scheme.Hom.appIso_hom', hrdef, ← appLE_fromSpec hU e1']
    exact Scheme.Hom.map_appLE hU.fromSpec e1' (homOfLE hle).op
  have hrinj : Function.Injective r := by
    intro x y hxy
    have h2 : (Scheme.Hom.appIso hU.fromSpec ⊤).hom x =
        (Scheme.Hom.appIso hU.fromSpec ⊤).hom y := by
      rw [← hr]
      exact congrArg (Scheme.ΓSpecIso Γ(X, U)).inv hxy
    exact (ConcreteCategory.bijective_of_isIso (Scheme.Hom.appIso hU.fromSpec ⊤).hom).1 h2
  have hβ : ∀ y : Γ(X, U), r ((Scheme.Hom.appIso hU.fromSpec ⊤).inv
      ((Scheme.ΓSpecIso Γ(X, U)).inv y)) = y := by
    intro y
    have h1 : (Scheme.ΓSpecIso Γ(X, U)).inv (r ((Scheme.Hom.appIso hU.fromSpec ⊤).inv
        ((Scheme.ΓSpecIso Γ(X, U)).inv y))) = (Scheme.ΓSpecIso Γ(X, U)).inv y := by
      have := congr($(hr) ((Scheme.Hom.appIso hU.fromSpec ⊤).inv
        ((Scheme.ΓSpecIso Γ(X, U)).inv y)))
      rw [CommRingCat.comp_apply] at this
      rw [this]
      exact congr($((Scheme.Hom.appIso hU.fromSpec ⊤).inv_hom_id)
        ((Scheme.ΓSpecIso Γ(X, U)).inv y))
    exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso Γ(X, U)).inv).1 h1
  have hsurj : Function.Surjective r.hom := fun y =>
    ⟨(Scheme.Hom.appIso hU.fromSpec ⊤).inv ((Scheme.ΓSpecIso Γ(X, U)).inv y), hβ y⟩
  have hmap := Scheme.IdealSheafData.map_ideal (I := I) (U := ⟨U, hU⟩)
    (V := ⟨_, (isAffineOpen_top (Spec Γ(X, U))).image_of_isOpenImmersion hU.fromSpec⟩) hle
  constructor
  · intro ha
    rw [← hmap] at ha
    obtain ⟨b, hb, hba⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).1 ha
    have : b = (Scheme.Hom.appIso hU.fromSpec ⊤).inv ((Scheme.ΓSpecIso Γ(X, U)).inv a) :=
      hrinj (hba.trans (hβ a).symm)
    rw [this] at hb
    exact hb
  · intro hb
    rw [← hmap, ← hβ a]
    exact Ideal.mem_map_of_mem _ hb

/-- The pullback of an ideal sheaf along an affine morphism has sections over `π⁻¹ V` generated by
the pullback of the sections over `V`. -/
private theorem ideal_comap_le_map {Z Y : Scheme.{u}} (π : Z ⟶ Y) [IsAffineHom π]
    (I : Y.IdealSheafData) (V : Y.affineOpens) :
    (I.comap π).ideal ⟨π ⁻¹ᵁ V.1, V.2.preimage π⟩ ≤ (I.ideal V).map (π.app V.1).hom := by
  intro t ht
  have hW := V.2.preimage π
  have hV := V.2
  rw [mem_ideal_iff hW] at ht
  have hsq := IsAffineOpen.SpecMap_appLE_fromSpec π hV hW (le_refl (π ⁻¹ᵁ V.1))
  rw [← Scheme.IdealSheafData.comap_comp, ← hsq, Scheme.IdealSheafData.comap_comp,
    ideal_comap_top] at ht
  set φ := Scheme.Hom.appLE π V.1 (π ⁻¹ᵁ V.1) (le_refl (π ⁻¹ᵁ V.1)) with hφ
  have hJJ' : (I.ideal ⟨V.1, hV⟩).map (Scheme.ΓSpecIso Γ(Y, V.1)).inv.hom =
      (I.comap hV.fromSpec).ideal ⟨⊤, isAffineOpen_top _⟩ := by
    have : I.ideal ⟨V.1, hV⟩ = ((I.comap hV.fromSpec).ideal ⟨⊤, isAffineOpen_top _⟩).comap
        (Scheme.ΓSpecIso Γ(Y, V.1)).inv.hom :=
      Ideal.ext fun a => mem_ideal_iff hV I a
    rw [this]
    exact Ideal.map_comap_of_surjective _ (ConcreteCategory.bijective_of_isIso _).2 _
  rw [← hJJ', Ideal.map_map] at ht
  have hnat := Scheme.ΓSpecIso_inv_naturality φ
  have hcomp : (Scheme.Hom.appTop (Spec.map φ)).hom.comp (Scheme.ΓSpecIso Γ(Y, V.1)).inv.hom =
      (Scheme.ΓSpecIso Γ(Z, π ⁻¹ᵁ V.1)).inv.hom.comp φ.hom := by
    have := congrArg CommRingCat.Hom.hom hnat
    exact this.symm
  rw [hcomp, ← Ideal.map_map] at ht
  obtain ⟨x, hx, hxt⟩ := (Ideal.mem_map_iff_of_surjective _
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso Γ(Z, π ⁻¹ᵁ V.1)).inv).2).1 ht
  have hxt' : x = t := (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso Γ(Z, π ⁻¹ᵁ V.1)).inv).1 hxt
  subst hxt'
  rw [Scheme.Hom.app_eq_appLE π]
  exact hx

end comap

section torificMem

variable {k : Type u} [Field k] {M : Type u} [AddCommMonoid M]
  {X : Over (Spec (.of k))} [ModObj (Gm k M) X] {Y : Scheme.{u}} {π : X.left ⟶ Y}

/-- The ideal sheaf on `Y` with sections `Lid π l V` over affine opens `V`. -/
private noncomputable def Lsheaf {J : Type*} [Fintype J] (l : J → M) (hπ : IsGoodQuotient M π) :
    Y.IdealSheafData where
  ideal V := Lid π l V.1
  map_ideal_basicOpen V h := by
    classical
    haveI := hπ.1
    refine Lid_basicOpen π l hπ.2.1 V.2 h ?_
    have hr := (hπ.2.2 V.1 V.2).2
    have hmem : (π.app V.1).hom h ∈ Set.range (π.app V.1).hom := ⟨h, rfl⟩
    rw [hr] at hmem
    exact hmem

/-- Sections of `Y` over an affine open whose pullback lies in `∏_j (R_{l_j} · R)` pull back to
sections of the torific ideal. -/
private theorem mem_torificIdeal_of_mem_Lid {J : Type*} [Fintype J] (l : J → M)
    (hπ : IsGoodQuotient M π) (V : Y.affineOpens) {g : Γ(Y, V.1)} (hg : g ∈ Lid π l V.1) :
    (π.app V.1).hom g ∈
      (torificIdeal X π l).ideal ⟨π ⁻¹ᵁ V.1, @IsAffineOpen.preimage _ _ _ V.2 π hπ.1⟩ := by
  haveI := hπ.1
  have hN : (Lsheaf l hπ).comap π ≤ torificIdeal X π l := by
    unfold torificIdeal
    rw [Scheme.IdealSheafData.le_ofIdeals_iff]
    intro W
    refine le_iInf fun hex => ?_
    obtain ⟨V', hV'⟩ := hex
    obtain ⟨W, hW⟩ := W
    subst hV'
    refine (ideal_comap_le_map π (Lsheaf l hπ) V').trans ?_
    refine (Ideal.map_comap_le).trans ?_
    exact le_rfl
  refine hN ⟨_, _⟩ ?_
  have h1 := Scheme.IdealSheafData.le_map_comap (Lsheaf l hπ) π V
  rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom] at h1
  exact h1 hg

end torificMem

section points

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]

/-- The `k`-point of `Spec k[M]` given by a `k`-algebra map `k[M] → k`. -/
private noncomputable def pointOfAlgHom (g : AddMonoidAlgebra k M →ₐ[k] k) :
    𝟙_ (Over (Spec (.of k))) ⟶ Gm k M :=
  Over.homMk (Spec.map (CommRingCat.ofHom g.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom g.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))) = 𝟙 (Spec (.of k))
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun c => g.commutes c))

private lemma pointOfAlgHom_char (g : AddMonoidAlgebra k M →ₐ[k] k) (χ : M) :
    (pointOfAlgHom g).left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
      (AddMonoidAlgebra.of' k M χ)) =
      (Scheme.ΓSpecIso (.of k)).inv (g (AddMonoidAlgebra.of' k M χ)) := by
  have := congr($(Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom g.toRingHom))
    (AddMonoidAlgebra.of' k M χ))
  exact this.symm

/-- The identity of the group of `k`-points of `Spec k[M]` takes the value `1` on every
character. -/
private lemma one_char (χ : M) :
    (1 : 𝟙_ (Over (Spec (.of k))) ⟶ Gm k M).left.appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M χ)) = 1 := by
  have h1 : (1 : 𝟙_ (Over (Spec (.of k))) ⟶ Gm k M) =
      toUnit (𝟙_ (Over (Spec (.of k)))) ≫ MonObj.one := rfl
  have h2 : toUnit (𝟙_ (Over (Spec (.of k)))) = 𝟙 _ := Subsingleton.elim _ _
  rw [h1, h2, Category.id_comp]
  have h3 := AlgebraicGeometry.one_spec_asOver_spec_left (R := .of k)
    (A := .of (AddMonoidAlgebra k M))
  have h4 := congr($(Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (Bialgebra.counitAlgHom k (AddMonoidAlgebra k M)).toRingHom))
    (AddMonoidAlgebra.of' k M χ))
  have h5 : (CommRingCat.ofHom (Bialgebra.counitAlgHom k (AddMonoidAlgebra k M)).toRingHom)
      (AddMonoidAlgebra.of' k M χ) = 1 := by
    simp [AddMonoidAlgebra.of'_apply]
  rw [h3]
  refine h4.symm.trans ?_
  rw [CommRingCat.comp_apply, h5]
  exact map_one _

/-- In characteristic zero over an algebraically closed field, a finite-index subgroup `Γ` of the
character group whose common kernel in the torus is trivial is everything. -/
private lemma eq_top_of_trivial_kernel [IsAlgClosed k] [CharZero k] (Γ : AddSubgroup M)
    [Γ.FiniteIndex]
    (hker : ∀ t : 𝟙_ (Over (Spec (.of k))) ⟶ Gm k M,
      (∀ χ ∈ Γ, t.left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
        (AddMonoidAlgebra.of' k M χ)) = 1) → t = 1) : Γ = ⊤ := by
  classical
  by_contra hne
  obtain ⟨χ0, hχ0⟩ : ∃ χ0, χ0 ∉ Γ := by
    by_contra h
    exact hne (eq_top_iff.2 fun x _ => by_contra fun hx => h ⟨x, hx⟩)
  haveI : Finite (M ⧸ Γ) := AddSubgroup.finite_quotient_of_finiteIndex
  have hne1 : (Multiplicative.ofAdd (QuotientAddGroup.mk χ0 : M ⧸ Γ)) ≠ 1 := by
    intro h
    apply hχ0
    have : (QuotientAddGroup.mk χ0 : M ⧸ Γ) = 0 := h
    exact (QuotientAddGroup.eq_zero_iff χ0).1 this
  haveI : Finite (Multiplicative (M ⧸ Γ)) := inferInstanceAs (Finite (M ⧸ Γ))
  haveI : NeZero ((Monoid.exponent (Multiplicative (M ⧸ Γ)) : ℕ) : k) := ⟨by
    have : 0 < Monoid.exponent (Multiplicative (M ⧸ Γ)) :=
      Monoid.ExponentExists.exponent_pos (Monoid.ExponentExists.of_finite)
    exact_mod_cast this.ne'⟩
  haveI := IsSepClosed.hasEnoughRootsOfUnity k (Monoid.exponent (Multiplicative (M ⧸ Γ)))
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity
    (Multiplicative (M ⧸ Γ)) k hne1
  let ψ : Multiplicative M →* k :=
    (Units.coeHom k).comp (φ.comp (QuotientAddGroup.mk' Γ).toMultiplicative)
  let g : AddMonoidAlgebra k M →ₐ[k] k := AddMonoidAlgebra.lift k k M ψ
  have hg : ∀ χ, g (AddMonoidAlgebra.of' k M χ) = ψ (Multiplicative.ofAdd χ) := by
    intro χ
    simp [g, AddMonoidAlgebra.of'_apply]
  have ht1 : ∀ χ ∈ Γ, (pointOfAlgHom g).left.appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M χ)) = 1 := by
    intro χ hχ
    rw [pointOfAlgHom_char, hg]
    have : ψ (Multiplicative.ofAdd χ) = 1 := by
      simp only [ψ, MonoidHom.coe_comp, Function.comp_apply]
      have : (QuotientAddGroup.mk' Γ).toMultiplicative (Multiplicative.ofAdd χ) = 1 :=
        (QuotientAddGroup.eq_zero_iff χ).2 hχ
      rw [this, map_one]
      rfl
    rw [this]
    exact map_one _
  have h1 := hker _ ht1
  have h2 := congrArg (fun s : 𝟙_ (Over (Spec (.of k))) ⟶ Gm k M => s.left.appTop
    ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M χ0))) h1
  simp only at h2
  rw [pointOfAlgHom_char, hg, one_char] at h2
  have h3 : ψ (Multiplicative.ofAdd χ0) = 1 := by
    have h4 : (Scheme.ΓSpecIso (.of k)).inv (ψ (Multiplicative.ofAdd χ0)) =
        (Scheme.ΓSpecIso (.of k)).inv 1 := by rw [h2]; exact (map_one _).symm
    exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).1 h4
  apply hφ
  have h5 : ((φ ((QuotientAddGroup.mk' Γ).toMultiplicative (Multiplicative.ofAdd χ0)) : kˣ) : k) =
      1 := h3
  exact Units.val_eq_one.1 h5

end points

section restrictPoints

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
  {X : Over (Spec (.of k))} [ModObj (Gm k M) X] {U : X.left.Opens} (hU : IsAffineOpen U)
  [Algebra k Γ(X.left, U)]
  (hcomp : hU.fromSpec ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k Γ(X.left, U))))
  (hst : (actL (M := M) X) ⁻¹ᵁ U = (prL (M := M) X) ⁻¹ᵁ U)

include hcomp hst in
/-- The stabilizer of a `k`-point of the affine open `U` is the stabilizer of its image in `X`. -/
private lemma mem_stabilizer_Xa_iff (y : 𝟙_ (Over (Spec (.of k))) ⟶ Xa X U)
    (t : 𝟙_ (Over (Spec (.of k))) ⟶ Gm k M) :
    letI := modObjA hU hcomp hst
    t ∈ pointStabilizer (Gm k M) (Xa X U) y ↔
      t ∈ pointStabilizer (Gm k M) X (y ≫ ιa hU hcomp) := by
  letI := modObjA hU hcomp hst
  haveI := mono_ιa hU hcomp
  rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, Hom.smul_def, Hom.smul_def]
  have key : (lift t y ≫ ModObj.smul (M := Gm k M) (X := Xa X U)) ≫ ιa hU hcomp =
      lift t (y ≫ ιa hU hcomp) ≫ ModObj.smul (M := Gm k M) (X := X) := by
    rw [Category.assoc]
    have : ModObj.smul (M := Gm k M) (X := Xa X U) ≫ ιa hU hcomp =
        smulA hU hcomp hst ≫ ιa hU hcomp := rfl
    rw [this, smulA_ι hU hcomp hst, ← Category.assoc, lift_whiskerLeft]
  constructor
  · intro h
    rw [← key, h]
  · intro h
    apply (cancel_mono (ιa hU hcomp)).1
    rw [key, h]

include hcomp in
/-- A `k`-point of `X` landing in the affine open `U` lifts to a `k`-point of `U`. -/
private lemma exists_lift_point (z : 𝟙_ (Over (Spec (.of k))) ⟶ X)
    (hz : z.left (IsLocalRing.closedPoint k) ∈ U) :
    ∃ z' : 𝟙_ (Over (Spec (.of k))) ⟶ Xa X U, z' ≫ ιa hU hcomp = z := by
  haveI := hU.isOpenImmersion_fromSpec
  have hrange : Set.range z.left ⊆ Set.range hU.fromSpec := by
    rintro _ ⟨p, rfl⟩
    rw [hU.range_fromSpec]
    have hs : Subsingleton (Spec (.of k)) := inferInstance
    have : (p : Spec (.of k)) = IsLocalRing.closedPoint k := hs.elim _ _
    have h2 : z.left p = z.left (IsLocalRing.closedPoint k) := congrArg z.left this
    rw [h2]
    exact hz
  let lft : (𝟙_ (Over (Spec (.of k)))).left ⟶ Spec Γ(X.left, U) :=
    IsOpenImmersion.lift hU.fromSpec z.left hrange
  have hfac : lft ≫ hU.fromSpec = z.left := IsOpenImmersion.lift_fac _ _ _
  refine ⟨Over.homMk lft ?_, Over.OverMorphism.ext hfac⟩
  show lft ≫ Spec.map (CommRingCat.ofHom (algebraMap k Γ(X.left, U))) = _
  rw [← hcomp, ← Category.assoc, hfac]
  exact Over.w z

/-- If a section is nonvanishing (a unit) at a point of an affine open `Spec Γ(X, U)`, then its
image under `fromSpec` lies in the basic open of the section. -/
private lemma fromSpec_mem_basicOpen_of_isUnit {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (s : Γ(X, U)) {W : Scheme.{u}} (w : W ⟶ Spec Γ(X, U)) (c : W)
    (hw : IsUnit (w.appTop ((Scheme.ΓSpecIso Γ(X, U)).inv s))) :
    hU.fromSpec (w c) ∈ X.basicOpen s := by
  have h1 : c ∈ w ⁻¹ᵁ (Spec Γ(X, U)).basicOpen ((Scheme.ΓSpecIso Γ(X, U)).inv s) := by
    rw [Scheme.preimage_basicOpen]
    have : W.basicOpen (w.app ⊤ ((Scheme.ΓSpecIso Γ(X, U)).inv s)) = ⊤ :=
      Scheme.basicOpen_of_isUnit W hw
    rw [this]
    trivial
  rw [basicOpen_eq_of_affine] at h1
  have h2 : w c ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen s := by
    rw [hU.fromSpec_preimage_basicOpen]
    exact h1
  exact h2

include hcomp hst in
/-- Over an algebraically closed field of characteristic zero, at a `k`-point of a stable affine
open with trivial stabilizer, every degree has a homogeneous function not vanishing at the
point. -/
private lemma exists_point_nonvanishing [IsAlgClosed k] [CharZero k] [Module.Free ℤ M]
    [Module.Finite ℤ M] [LocallyOfFiniteType X.hom]
    (hfin : ∀ y : 𝟙_ (Over (Spec (.of k))) ⟶ X,
      (pointStabilizer (Gm k M) X y : Set (𝟙_ (Over (Spec (.of k))) ⟶ Gm k M)).Finite)
    (z : 𝟙_ (Over (Spec (.of k))) ⟶ X) (hzU : z.left (IsLocalRing.closedPoint k) ∈ U)
    (hz : pointStabilizer (Gm k M) X z = ⊥) :
    ∃ z' : 𝟙_ (Over (Spec (.of k))) ⟶ Xa X U, z' ≫ ιa hU hcomp = z ∧
      ∀ χ : M, ∃ s : Γ(X.left, U), s ∈ homogeneousSections χ X U ∧
        z'.left.appTop ((Scheme.ΓSpecIso (.of Γ(X.left, U))).inv s) ≠ 0 := by
  classical
  letI := modObjA hU hcomp hst
  obtain ⟨z', hz'⟩ := exists_lift_point hU hcomp z hzU
  refine ⟨z', hz', ?_⟩
  have hft : Algebra.FiniteType k Γ(X.left, U) := by
    have h1 : LocallyOfFiniteType (hU.fromSpec ≫ X.hom) := by
      haveI := hU.isOpenImmersion_fromSpec
      infer_instance
    rw [hcomp] at h1
    exact RingHom.finiteType_algebraMap.1
      ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 h1)
  haveI : AddMonoid.FG M := AddGroup.fg_iff_addMonoid_fg.1 (Module.Finite.iff_addGroup_fg.1 ‹_›)
  haveI : Algebra.FiniteType k (AddMonoidAlgebra k M) := AddMonoidAlgebra.finiteType_of_fg k M
  haveI : LocallyOfFiniteType (Gm k M).hom :=
    inferInstanceAs (LocallyOfFiniteType (Spec.map (CommRingCat.ofHom
      (algebraMap k (AddMonoidAlgebra k M)))))
  haveI : QuasiCompact (Gm k M).hom :=
    inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom
      (algebraMap k (AddMonoidAlgebra k M)))))
  haveI : LocallyOfFiniteType (Xa X U).hom :=
    inferInstanceAs (LocallyOfFiniteType (Spec.map (CommRingCat.ofHom
      (algebraMap k Γ(X.left, U)))))
  have hfinXa : ∀ y : 𝟙_ (Over (Spec (.of k))) ⟶ Xa X U,
      (pointStabilizer (Gm k M) (Xa X U) y :
        Set (𝟙_ (Over (Spec (.of k))) ⟶ Gm k M)).Finite :=
    fun y => (hfin (y ≫ ιa hU hcomp)).subset
      (fun t ht => (mem_stabilizer_Xa_iff hU hcomp hst y t).1 ht)
  have horbit := isClosed_range_orbitMap_of_finite_pointStabilizer (Gm k M) (Xa X U) hfinXa z'
  have hstab' : pointStabilizer (Gm k M) (Xa X U) z' = ⊥ := by
    ext t
    rw [Subgroup.mem_bot, mem_stabilizer_Xa_iff hU hcomp hst z' t, hz', hz, Subgroup.mem_bot]
  obtain ⟨Γ, hΓc, hΓfi, hΓker⟩ :=
    exists_addSubgroup_finiteIndex_eq_nonvanishing_degrees (k := k) (M := M)
      (R := Γ(X.left, U)) z' horbit (hfinXa z')
  haveI := hΓfi
  have hΓtop : Γ = ⊤ := eq_top_of_trivial_kernel Γ (fun t ht => by
    have : t ∈ pointStabilizer (Gm k M) (Xa X U) z' := (hΓker t).2 ht
    rw [hstab'] at this
    exact Subgroup.mem_bot.1 this)
  intro χ
  have hχ : χ ∈ (Γ : Set M) := by rw [hΓtop]; trivial
  rw [hΓc] at hχ
  obtain ⟨r, hr, hr0⟩ := hχ
  have hinv : (Scheme.ΓSpecIso (.of Γ(X.left, U))).inv
      ((Scheme.ΓSpecIso (.of Γ(X.left, U))).hom r) = r :=
    Iso.hom_inv_id_apply (Scheme.ΓSpecIso (.of Γ(X.left, U))) r
  refine ⟨(Scheme.ΓSpecIso (.of Γ(X.left, U))).hom r, ?_, ?_⟩
  · rw [cmp hU hcomp hst χ, hinv]
    exact hr
  · rw [hinv]
    exact hr0

end restrictPoints

private lemma isUnit_of_ne_zero_Γ_unit {k : Type u} [Field k]
    {v : Γ((𝟙_ (Over (Spec (.of k)))).left, ⊤)} (hv : v ≠ 0) : IsUnit v := by
  let e := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
  have h1 : e v ≠ 0 := fun h => hv (e.injective (h.trans (map_zero e).symm))
  have h2 : IsUnit (e v) := h1.isUnit
  have h3 := h2.map e.symm
  simpa using h3

end Helpers

/-- Let a split torus `T = Spec k[M]` over an algebraically closed field `k` of characteristic
zero act on a `k`-scheme `Z` locally of finite type with a good quotient `π : Z → Y`, every
`k`-point of `Z` having finite stabilizer. If the stabilizer of the `k`-point `z` is trivial, then
`z` lies outside the zero locus of the torific ideal of every finite family `l` of characters. -/
@[mmp "lem_tzn1_qt_torific_free"]
public theorem IsGoodQuotient.notMem_support_torificIdeal {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    {Z : Over (Spec (.of k))}
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) Z]
    [LocallyOfFiniteType Z.hom] {Y : Scheme.{u}} {π : Z.left ⟶ Y}
    (hπ : IsGoodQuotient M π)
    (hfin : ∀ y : 𝟙_ (Over (Spec (.of k))) ⟶ Z,
      (pointStabilizer ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) Z y :
        Set (𝟙_ (Over (Spec (.of k))) ⟶ (Spec (.of (AddMonoidAlgebra k M))).asOver
          (Spec (.of k)))).Finite)
    {ι : Type*} [Fintype ι] (l : ι → M) (z : 𝟙_ (Over (Spec (.of k))) ⟶ Z)
    (hz : pointStabilizer ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) Z z = ⊥) :
    z.left (IsLocalRing.closedPoint k) ∉ (torificIdeal Z π l).support := by
  classical
  haveI : IsAffineHom π := hπ.1
  obtain ⟨V, hV, hxV⟩ : ∃ V : Y.Opens, IsAffineOpen V ∧
      π (z.left (IsLocalRing.closedPoint k)) ∈ V := by
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (π (z.left (IsLocalRing.closedPoint k)))) isOpen_univ
    exact ⟨V, hV, hxV⟩
  have hU : IsAffineOpen (π ⁻¹ᵁ V) := hV.preimage π
  have hxU : z.left (IsLocalRing.closedPoint k) ∈ π ⁻¹ᵁ V := hxV
  have hst := stable_preimage (M := M) π hπ.2.1 V
  letI : Algebra k Γ(Z.left, π ⁻¹ᵁ V) := (algHom hU).toAlgebra
  have hcomp : hU.fromSpec ≫ Z.hom =
      Spec.map (CommRingCat.ofHom (algebraMap k Γ(Z.left, π ⁻¹ᵁ V))) := fromSpec_comp_hom hU
  obtain ⟨z', hz'ι, hnv⟩ := exists_point_nonvanishing hU hcomp hst hfin z hxU hz
  choose s hs hs0 using hnv
  obtain ⟨-, hmul, hone⟩ := isInternal_homogeneousSections (X := Z) hU hst
  have hprod : ∀ S : Finset ι, ∏ j ∈ S, s (l j) ∈
      homogeneousSections (∑ j ∈ S, l j) Z (π ⁻¹ᵁ V) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using hone
    | insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact hmul _ _ _ _ (hs _) ih
  have hq := hprod Finset.univ
  have hq' : (∏ j, s (l j)) * s (-(∑ j, l j)) ∈ homogeneousSections (0 : M) Z (π ⁻¹ᵁ V) := by
    have := hmul _ _ _ _ hq (hs (-(∑ j, l j)))
    rwa [add_neg_cancel] at this
  obtain ⟨g, hg⟩ : ∃ g : Γ(Y, V), (π.app V).hom g = (∏ j, s (l j)) * s (-(∑ j, l j)) := by
    have hr := (hπ.2.2 V hV).2
    have : (∏ j, s (l j)) * s (-(∑ j, l j)) ∈ Set.range (π.app V).hom := by
      rw [hr]
      exact hq'
    exact this
  have hgL : g ∈ Lid π l V := by
    unfold Lid Kid
    rw [Ideal.mem_comap, hg]
    exact Ideal.mul_mem_right _ _ (Ideal.prod_mem_prod fun j _ => Ideal.subset_span (hs _))
  have hmem := mem_torificIdeal_of_mem_Lid l hπ ⟨V, hV⟩ hgL
  intro hsupp
  have h1 := (Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨π ⁻¹ᵁ V, hU⟩) hxU).1 hsupp
  rw [Scheme.mem_zeroLocus_iff] at h1
  apply h1 ((π.app V).hom g) hmem
  rw [hg]
  have hx' : z.left (IsLocalRing.closedPoint k) =
      hU.fromSpec (z'.left (IsLocalRing.closedPoint k)) := by
    have := congrArg (fun f => f.left (IsLocalRing.closedPoint k)) hz'ι
    exact this.symm
  rw [hx']
  refine fromSpec_mem_basicOpen_of_isUnit hU _ z'.left (IsLocalRing.closedPoint k) ?_
  have hdom : IsDomain Γ((𝟙_ (Over (Spec (.of k)))).left, ⊤) :=
    MulEquiv.isDomain k (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.toMulEquiv
  haveI hnt : Nontrivial Γ((𝟙_ (Over (Spec (.of k)))).left, ⊤) := hdom.toNontrivial
  haveI hnz : NoZeroDivisors Γ((𝟙_ (Over (Spec (.of k)))).left, ⊤) := hdom.to_noZeroDivisors
  apply isUnit_of_ne_zero_Γ_unit
  simp only [map_mul, map_prod]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => hs0 _) (hs0 _)

end MMP
