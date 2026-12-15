module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.TorifiedSlice.CompareTorifiedModelAux
public import MMP.AlgebraicGeometry.Normalization.BlowupActionLiftAux

/-!
Helpers of card `lem_tzn1_qt_slice_torified_toroidal_roof`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_slice_torified_toroidal_roof` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_slice_torified_toroidal_roof

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory

  AlgebraicGeometry



/-- The action map of a smooth group object is smooth (it is the shear followed by the
projection). -/
lemma roof_smooth_smul {S : Scheme.{u}} (H X : Over S) [GrpObj H] [Smooth H.hom]
    [ModObj H X] : Smooth (ModObj.smul (M := H) (X := X)).left := by
  haveI : Smooth (snd H X).left :=
    Helpers_lem_tzn1_qt_normalized_blowup_action.smooth_snd_left_aux H X
  haveI := Helpers_lem_tzn1_qt_normalized_blowup_action.isIso_lift_fst_smul_aux H X
  have h : (ModObj.smul (M := H) (X := X)) =
      CartesianMonoidalCategory.lift (fst H X) (ModObj.smul (M := H) (X := X)) ≫ snd H X := by
    simp
  rw [h, Over.comp_left]
  haveI : IsIso (CartesianMonoidalCategory.lift (fst H X)
    (ModObj.smul (M := H) (X := X))).left := inferInstance
  infer_instance





/-- The two fibre products of the roof are of finite type. -/
lemma roof_finiteType_pullback {k : Type u} [Field k] {A Y Z : Scheme.{u}}
    (hZ : Z ⟶ Spec (.of k)) (ξ : A ⟶ Z) (b : Y ⟶ Z) (hA : A ⟶ Spec (.of k))
    (hAe : hA = ξ ≫ hZ) [Etale ξ] [QuasiCompact ξ] [LocallyOfFiniteType (b ≫ hZ)]
    [QuasiCompact (b ≫ hZ)] :
    LocallyOfFiniteType (pullback.fst ξ b ≫ hA) ∧ QuasiCompact (pullback.fst ξ b ≫ hA) := by
  have e : pullback.fst ξ b ≫ hA = pullback.snd ξ b ≫ b ≫ hZ := by
    rw [hAe, ← Category.assoc, pullback.condition, Category.assoc]
  rw [e]
  exact ⟨inferInstance, inferInstance⟩

/-- The morphism `u : V ⟶ 𝔸^r` of a base chart. -/
noncomputable abbrev rA (k : Type u) [Field k] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) :
    V.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
  V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
    (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
      fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
      CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤))

/-- The morphism `𝔸_Q ⟶ 𝔸^r` induced by `θ`. -/
noncomputable abbrev rC (k : Type u) [Field k] {r : ℕ} {Q : Type u} [AddCommMonoid Q]
    (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q) : Spec (.of (AddMonoidAlgebra k Q)) ⟶
      Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
  Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))

/-- The model `M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m`. -/
noncomputable abbrev rM (k : Type u) [Field k] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) {Q : Type u} [AddCommMonoid Q]
    (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q) (m : ℕ) : Scheme.{u} :=
  𝔸(ULift.{u} (Fin m); pullback (rA k sB V u) (rC k θ))

/-- The projection `pr_V : M ⟶ V`. -/
noncomputable abbrev rPrV (k : Type u) [Field k] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) {Q : Type u} [AddCommMonoid Q]
    (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q) (m : ℕ) : rM k sB V u θ m ⟶ V.toScheme :=
  (𝔸(ULift.{u} (Fin m); pullback (rA k sB V u) (rC k θ)) ↘ pullback (rA k sB V u) (rC k θ)) ≫
    pullback.fst (rA k sB V u) (rC k θ)

/-- The projection `ϖ : M ⟶ 𝔸_Q`. -/
noncomputable abbrev rPrQ (k : Type u) [Field k] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) {Q : Type u} [AddCommMonoid Q]
    (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q) (m : ℕ) :
    rM k sB V u θ m ⟶ Spec (.of (AddMonoidAlgebra k Q)) :=
  (𝔸(ULift.{u} (Fin m); pullback (rA k sB V u) (rC k θ)) ↘ pullback (rA k sB V u) (rC k θ)) ≫
    pullback.snd (rA k sB V u) (rC k θ)

end Helpers_lem_tzn1_qt_slice_torified_toroidal_roof
