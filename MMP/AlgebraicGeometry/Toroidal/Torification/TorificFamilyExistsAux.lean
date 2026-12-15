module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_qt_torific_set_exists`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_torific_set_exists` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_torific_set_exists

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
attribute [local instance] Hom.group
open MonObj


attribute [local instance] Hom.group



section restrict


variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]

/-- The diagonalizable group scheme. -/
noncomputable abbrev Gm (k : Type u) [Field k] (M : Type u) [AddCommGroup M] :
    Over (Spec (.of k)) :=
  (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))

noncomputable def algHom {X : Over (Spec (.of k))} {U : X.left.Opens}
    (hU : IsAffineOpen U) : k →+* Γ(X.left, U) :=
  (Spec.preimage (hU.fromSpec ≫ X.hom)).hom

theorem fromSpec_comp_hom {X : Over (Spec (.of k))} {U : X.left.Opens}
    (hU : IsAffineOpen U) :
    hU.fromSpec ≫ X.hom = Spec.map (CommRingCat.ofHom (algHom hU)) := by
  show _ = Spec.map (Spec.preimage (hU.fromSpec ≫ X.hom))
  rw [Spec.map_preimage]

variable {X : Over (Spec (.of k))} [ModObj (Gm k M) X] {U : X.left.Opens} (hU : IsAffineOpen U) [Algebra k Γ(X.left, U)] (hcomp : hU.fromSpec ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k Γ(X.left, U))))

/-- The affine open as an object over `Spec k`. -/
noncomputable abbrev Xa (X : Over (Spec (.of k))) (U : X.left.Opens)
    [Algebra k Γ(X.left, U)] : Over (Spec (.of k)) :=
  (Spec (.of Γ(X.left, U))).asOver (Spec (.of k))

include hcomp in
noncomputable def ιa : Xa X U ⟶ X :=
  Over.homMk hU.fromSpec (by exact hcomp)

noncomputable abbrev actL (X : Over (Spec (.of k))) [ModObj (Gm k M) X] :
    (Gm k M ⊗ X).left ⟶ X.left := (ModObj.smul (M := Gm k M) (X := X)).left

noncomputable abbrev prL (X : Over (Spec (.of k))) :
    (Gm k M ⊗ X).left ⟶ X.left := (snd (Gm k M) X).left

include hcomp in
theorem κ_snd :
    (Gm k M ◁ ιa hU hcomp).left ≫ prL (M := M) X =
      (snd (Gm k M) (Xa X U)).left ≫ hU.fromSpec := by
  have := whiskerLeft_snd (Gm k M) (ιa hU hcomp)
  exact congrArg Over.Hom.left this

variable (hst : (actL (M := M) X) ⁻¹ᵁ U = (prL (M := M) X) ⁻¹ᵁ U)

include hcomp hst in
theorem range_sub :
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
noncomputable def smulLeft : (Gm k M ⊗ Xa X U).left ⟶ Spec Γ(X.left, U) :=
  IsOpenImmersion.lift hU.fromSpec ((Gm k M ◁ ιa hU hcomp).left ≫ actL (M := M) X)
    (range_sub hU hcomp hst)

include hcomp hst in
theorem smulLeft_fac :
    smulLeft hU hcomp hst ≫ hU.fromSpec =
      (Gm k M ◁ ιa hU hcomp).left ≫ actL (M := M) X :=
  IsOpenImmersion.lift_fac _ _ _

include hcomp hst in
noncomputable def smulA : Gm k M ⊗ Xa X U ⟶ Xa X U :=
  Over.homMk (smulLeft hU hcomp hst) (by
    show smulLeft hU hcomp hst ≫ Spec.map (CommRingCat.ofHom (algebraMap k Γ(X.left, U))) = _
    rw [← hcomp, ← Category.assoc, smulLeft_fac, Category.assoc]
    have h1 : actL (M := M) X ≫ X.hom = (Gm k M ⊗ X).hom := Over.w _
    have h2 : (Gm k M ◁ ιa hU hcomp).left ≫ (Gm k M ⊗ X).hom = (Gm k M ⊗ Xa X U).hom :=
      Over.w _
    rw [h1]
    exact h2)

include hcomp hst in
theorem smulA_ι :
    smulA hU hcomp hst ≫ ιa hU hcomp =
      (Gm k M ◁ ιa hU hcomp) ≫ ModObj.smul (M := Gm k M) (X := X) :=
  Over.OverMorphism.ext (smulLeft_fac hU hcomp hst)

include hcomp in
theorem mono_ιa : Mono (ιa hU hcomp) := by
  haveI : Mono (ιa hU hcomp).left := by
    show Mono hU.fromSpec
    haveI := hU.isOpenImmersion_fromSpec
    infer_instance
  exact Over.mono_of_mono_left _

include hcomp hst in
@[instance_reducible]
noncomputable def modObjA : ModObj (Gm k M) (Xa X U) where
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

/-- The value `χ(t)` of a character `χ ∈ M` at a `k`-point `t` of `Spec k[M]`. -/
noncomputable abbrev ev (t : 𝟙_ (Over (Spec (.of k))) ⟶ Gm k M) (χ : M) :
    Γ((𝟙_ (Over (Spec (.of k)))).left, ⊤) :=
  t.left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
    (AddMonoidAlgebra.of' k M χ))



theorem isDomain_Γ_unit : IsDomain Γ((𝟙_ (Over (Spec (.of k)))).left, ⊤) :=
  MulEquiv.isDomain k (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.toMulEquiv

theorem ev_zero (t : 𝟙_ (Over (Spec (.of k))) ⟶ Gm k M) : ev t (0 : M) = 1 := by
  have : AddMonoidAlgebra.of' k M 0 = 1 := by
    simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.one_def]
  show t.left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
    (AddMonoidAlgebra.of' k M 0)) = 1
  rw [this, map_one]
  exact map_one (t.left.appTop).hom


end restrict

end Helpers_lem_tzn1_qt_torific_set_exists
