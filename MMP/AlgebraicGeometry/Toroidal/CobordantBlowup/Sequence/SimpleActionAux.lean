module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_cb_simple_stabilizers`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_cb_simple_stabilizers` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_cb_simple_stabilizers

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial




section SimpleStabilizerHelpers

/-! ### The torus `T_n` is a group object -/

noncomputable abbrev torusMon (k : Type u) [Field k] (n : ℕ) :
    Mon (Over (Spec (.of k))) :=
  Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
    (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n

theorem grpObj_tensor_gm {k : Type u} [Field k] (A : Over (Spec (.of k))) [m : MonObj A]
    (h : ∃ g : GrpObj A, g.toMonObj = m) :
    ∃ g : GrpObj (A ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))), g.toMonObj =
      (inferInstance : MonObj (A ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨inferInstance, rfl⟩

/-- The tori `T_n = 𝔾ₘ^n` are group objects, compatibly with their monoid structure. -/
theorem exists_grpObj_torus (k : Type u) [Field k] :
    ∀ n : ℕ, ∃ g : GrpObj (torusMon k n).X, g.toMonObj = (torusMon k n).mon := by
  intro n
  induction n with
  | zero => exact ⟨inferInstanceAs (GrpObj (𝟙_ (Over (Spec (.of k))))), rfl⟩
  | succ n ih => exact grpObj_tensor_gm (torusMon k n).X ih

/-! ### Henselizations -/




lemma pact_unit {k : Type u} [Field k] {W : Scheme.{u}} (p : W ⟶ Spec (.of k))
    (t : 𝟙_ (Over (Spec (.of k))) ⟶ 𝟙_ (Over (Spec (.of k)))) :
    lift (toUnit (Over.mk p) ≫ t) (𝟙 _) ≫
      ModObj.smul (M := 𝟙_ (Over (Spec (.of k)))) (X := Over.mk p) = 𝟙 _ := by
  simp [ModObj.smul]

lemma stalk_act_id {X : Scheme.{u}} (a : X ⟶ X) (ha : a = 𝟙 X) (x : X) (h : a x = x) :
    ((X.presheaf.stalkCongr (.of_eq h.symm)).hom ≫ a.stalkMap x).hom = RingHom.id _ := by
  subst ha
  rw [Scheme.Hom.stalkMap_id]
  ext t
  simp [TopCat.Presheaf.stalkCongr]


/-- The base chart morphism `V ⟶ 𝔸^r`. -/
noncomputable def baseChartMap_ss {k : Type u} [Field k] {B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) :
    V.toScheme ⟶ Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
  V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
        fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
        CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤))

/-- The structure morphism `𝔸^r ⟶ Spec k`. -/
noncomputable abbrev affineSpaceToBase_ss {k : Type u} [Field k] (r : ℕ) :
    Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))))

theorem baseChartMap_comp_ss {k : Type u} [Field k] {B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) :
    baseChartMap_ss sB V u ≫ affineSpaceToBase_ss r = V.ι ≫ sB := by
  have h1 : (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)))) ≫
      CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
        fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) =
      (Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop := by
    ext x
    simp [MvPolynomial.algebraMap_eq]
  dsimp only [baseChartMap_ss, affineSpaceToBase_ss]
  rw [Category.assoc]
  erw [← Spec.map_comp]
  erw [h1]
  rw [Spec.map_comp]
  exact (by
    intro X R s
    rw [← Scheme.toSpecΓ_naturality_assoc]
    simp : ∀ (X : Scheme.{u}) (R : CommRingCat.{u}) (s : X ⟶ Spec R),
      X.toSpecΓ ≫ Spec.map (s.appTop) ≫ Spec.map (Scheme.ΓSpecIso R).inv = s) _ _ _

theorem locallyOfFiniteType_affineSpaceToBase_ss {k : Type u} [Field k] (r : ℕ) :
    LocallyOfFiniteType (affineSpaceToBase_ss.{u} (k := k) r) := by
  rw [affineSpaceToBase_ss, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.2 inferInstance






/-- At a closed point of a scheme locally of finite type over an algebraically closed field `k`,
the residue field is `k`. -/
theorem isIso_residueFieldMap_of_isClosed {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : X)
    (hx : IsClosed ({x} : Set X)) : IsIso (f.residueFieldMap x) := by
  have := LocallyOfFiniteType.jacobsonSpace f
  have hcomp := (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f x).symm
  have he : IsIso ((Spec (.of k)).fromSpecResidueField (f x)) :=
    Flat.isIso_of_surjective_of_mono _
  have h1 := SpecMap_residueFieldIsoBase_inv f x hx
  have : IsIso (Spec.map (f.residueFieldMap x)) := by
    have : Spec.map (f.residueFieldMap x) =
        Spec.map (residueFieldIsoBase f x hx).inv ≫
          inv ((Spec (.of k)).fromSpecResidueField (f x)) := by
      rw [h1, hcomp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [this]
    infer_instance
  have : IsIso (Scheme.Spec.map (f.residueFieldMap x).op) := this
  have := isIso_of_fully_faithful Scheme.Spec (f.residueFieldMap x).op
  exact (isIso_op_iff _).mp this

/-! ### Equivariance of the blow-up map on `k`-points -/

/-- Equivariance of a morphism `σo` for the projection `G × 𝔾ₘ → G` gives the equivariance of the
actions of the `k`-points. -/
lemma equivariant_act {k : Type u} [Field k] {G Gm Y Wo : Over (Spec (.of k))}
    [MonObj G] [MonObj Gm] [ModObj (G ⊗ Gm) Y] [ModObj G Wo] (σo : Y ⟶ Wo)
    (hequiv : (ModObj.smul (M := G ⊗ Gm) (X := Y)).left ≫ σo.left =
      ((fst G Gm ⊗ₘ σo) ≫ ModObj.smul (M := G) (X := Wo)).left)
    (t : 𝟙_ (Over (Spec (.of k))) ⟶ G ⊗ Gm) :
    (lift (toUnit Y ≫ t) (𝟙 Y) ≫ ModObj.smul (M := G ⊗ Gm) (X := Y)).left ≫ σo.left =
      σo.left ≫
        (lift (toUnit Wo ≫ (t ≫ fst G Gm)) (𝟙 Wo) ≫ ModObj.smul (M := G) (X := Wo)).left := by
  have key : lift (toUnit Y ≫ t) (𝟙 Y) ≫ (fst G Gm ⊗ₘ σo) =
      σo ≫ lift (toUnit Wo ≫ (t ≫ fst G Gm)) (𝟙 Wo) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  calc _ = (lift (toUnit Y ≫ t) (𝟙 Y)).left ≫
        ((ModObj.smul (M := G ⊗ Gm) (X := Y)).left ≫ σo.left) := by
        rw [Over.comp_left, Category.assoc]
    _ = (lift (toUnit Y ≫ t) (𝟙 Y)).left ≫
        ((fst G Gm ⊗ₘ σo) ≫ ModObj.smul (M := G) (X := Wo)).left := by
        rw [hequiv]
    _ = (lift (toUnit Y ≫ t) (𝟙 Y) ≫ (fst G Gm ⊗ₘ σo) ≫
        ModObj.smul (M := G) (X := Wo)).left := by
        simp only [Over.comp_left]
    _ = (σo ≫ lift (toUnit Wo ≫ (t ≫ fst G Gm)) (𝟙 Wo) ≫
        ModObj.smul (M := G) (X := Wo)).left := by
        rw [← Category.assoc, key, Category.assoc]
    _ = _ := by simp only [Over.comp_left]

/-! ### The inductive step -/


end SimpleStabilizerHelpers

end Helpers_lem_tzn1_cb_simple_stabilizers
