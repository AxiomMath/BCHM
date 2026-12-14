module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_qt_drop_units_model_generators`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_drop_units_model_generators` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_drop_units_model_generators

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct




lemma isoSpec_inv_appTop' (P : Scheme.{u}) [IsAffine P] :
    P.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(P, ⊤)).inv := by
  rw [← cancel_mono (Scheme.ΓSpecIso Γ(P, ⊤)).hom, Iso.inv_hom_id, ← Scheme.toSpecΓ_appTop,
    ← Scheme.Hom.comp_appTop]
  have : P.isoSpec.hom = P.toSpecΓ := rfl
  rw [← this, Iso.hom_inv_id]
  rfl

lemma exists_equiv_affineSpace (n : Type u) (P : Scheme.{u}) [IsAffine P] :
    ∃ e : Γ(𝔸(n; P), ⊤) ≃+* MvPolynomial n Γ(P, ⊤),
      (∀ f : Γ(P, ⊤), e ((𝔸(n; P) ↘ P).appTop f) = MvPolynomial.C f) ∧
      ∀ l : n, e (AffineSpace.coord P l) = MvPolynomial.X l := by
  let iso : Γ(𝔸(n; P), ⊤) ≅ CommRingCat.of (MvPolynomial n Γ(P, ⊤)) :=
    (Scheme.Γ.mapIso (AffineSpace.isoOfIsAffine n P).op).symm ≪≫
      Scheme.ΓSpecIso (.of (MvPolynomial n Γ(P, ⊤)))
  have hiso : ∀ x, iso.hom x = (Scheme.ΓSpecIso (.of (MvPolynomial n Γ(P, ⊤)))).hom
      ((AffineSpace.isoOfIsAffine n P).inv.appTop x) := fun x => rfl
  refine ⟨iso.commRingCatIsoToRingEquiv, ?_, ?_⟩
  · intro f
    show iso.hom _ = _
    have h1 := ConcreteCategory.congr_hom (congrArg (fun g => Scheme.Hom.appTop g)
      (AffineSpace.isoOfIsAffine_inv_over (n := n) P)) f
    simp only [Scheme.Hom.comp_appTop, isoSpec_inv_appTop'] at h1
    have h3 := ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom (MvPolynomial.C (σ := n) (R := Γ(P, ⊤))))) f
    rw [hiso]
    have h2 : (Scheme.Hom.appTop (AffineSpace.isoOfIsAffine n P).inv).hom
        ((Scheme.Hom.appTop (𝔸(n; P) ↘ P)).hom f) =
        (Scheme.Hom.appTop (Spec.map
          (CommRingCat.ofHom (MvPolynomial.C (σ := n) (R := Γ(P, ⊤)))))).hom
          ((Scheme.ΓSpecIso Γ(P, ⊤)).inv.hom f) := h1
    have h4 : (Scheme.Hom.appTop (Spec.map
          (CommRingCat.ofHom (MvPolynomial.C (σ := n) (R := Γ(P, ⊤)))))).hom
          ((Scheme.ΓSpecIso Γ(P, ⊤)).inv.hom f) =
        (Scheme.ΓSpecIso (.of (MvPolynomial n Γ(P, ⊤)))).inv.hom (MvPolynomial.C f) := h3.symm
    rw [h2, h4]
    simp
  · intro l
    show iso.hom _ = _
    rw [hiso, AffineSpace.isoOfIsAffine_inv_appTop_coord]
    simp

lemma appTop_inv_appTop_hom {P : Scheme.{u}} {T : CommRingCat.{u}} (ψ : P ≅ Spec T)
    (y : Γ(Spec T, ⊤)) : ψ.inv.appTop (ψ.hom.appTop y) = y := by
  have := congrArg Scheme.Hom.appTop ψ.inv_hom_id
  rw [Scheme.Hom.comp_appTop] at this
  have := ConcreteCategory.congr_hom this y
  simpa using this

lemma appTop_comp_spec {P : Scheme.{u}} {B T : CommRingCat.{u}} (ψ : P ≅ Spec T)
    (g : P ⟶ Spec B) (h : B ⟶ T) (hg : g = ψ.hom ≫ Spec.map h) (b : B) :
    (Scheme.ΓSpecIso T).hom (ψ.inv.appTop (g.appTop ((Scheme.ΓSpecIso B).inv b))) = h b := by
  subst hg
  have h3 := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality h) b
  rw [Scheme.Hom.comp_appTop]
  have h4 : (Scheme.Hom.appTop (Spec.map h)) ((Scheme.ΓSpecIso B).inv b) =
      (Scheme.ΓSpecIso T).inv (h b) := h3.symm
  rw [CommRingCat.comp_apply, h4, appTop_inv_appTop_hom]
  simp

lemma exists_equiv_pullback_spec {R : Type u} [CommRing R] (V : Scheme.{u}) [IsAffine V]
    [Algebra R Γ(V, ⊤)] (S : Type u) [CommRing S] [Algebra R S] :
    let a : V ⟶ Spec (.of R) :=
      V.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (algebraMap R Γ(V, ⊤)))
    let c : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R S))
    ∃ e : Γ(pullback a c, ⊤) ≃+* Γ(V, ⊤) ⊗[R] S,
      (∀ f, e ((pullback.fst a c).appTop f) = f ⊗ₜ 1) ∧
      ∀ s : S, e ((pullback.snd a c).appTop ((Scheme.ΓSpecIso (.of S)).inv s)) = 1 ⊗ₜ s := by
  intro a c
  let a' : Spec Γ(V, ⊤) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R Γ(V, ⊤)))
  let ψ0 : pullback a c ≅ pullback a' c :=
    asIso (pullback.map a c a' c V.toSpecΓ (𝟙 _) (𝟙 _) (by simp [a, a']) (by simp))
  have hmf : ψ0.hom ≫ pullback.fst a' c = pullback.fst a c ≫ V.toSpecΓ := by
    simp only [ψ0, asIso_hom]; exact pullback.lift_fst _ _ _
  have hms : ψ0.hom ≫ pullback.snd a' c = pullback.snd a c := by
    simp only [ψ0, asIso_hom]; simpa using pullback.lift_snd _ _ _
  let ψ : pullback a c ≅ Spec (.of (Γ(V, ⊤) ⊗[R] S)) :=
    ψ0 ≪≫ pullbackSpecIso R Γ(V, ⊤) S
  have hfst : pullback.fst a c ≫ V.toSpecΓ = ψ.hom ≫ Spec.map (CommRingCat.ofHom
      Algebra.TensorProduct.includeLeftRingHom) := by
    rw [← hmf]
    simp only [ψ, Iso.trans_hom, Category.assoc]
    rw [pullbackSpecIso_hom_fst]
  have hsnd : pullback.snd a c = ψ.hom ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : S →ₐ[R] Γ(V, ⊤) ⊗[R] S).toRingHom) := by
    rw [← hms]
    simp only [ψ, Iso.trans_hom, Category.assoc]
    exact congrArg (ψ0.hom ≫ ·) (pullbackSpecIso_hom_snd R Γ(V, ⊤) S).symm
  let iso : Γ(pullback a c, ⊤) ≅ CommRingCat.of (Γ(V, ⊤) ⊗[R] S) :=
    (Scheme.Γ.mapIso ψ.op).symm ≪≫ Scheme.ΓSpecIso (.of (Γ(V, ⊤) ⊗[R] S))
  have hiso : ∀ x, iso.hom x = (Scheme.ΓSpecIso (.of (Γ(V, ⊤) ⊗[R] S))).hom
      (ψ.inv.appTop x) := fun x => rfl
  refine ⟨iso.commRingCatIsoToRingEquiv, ?_, ?_⟩
  · intro f
    show iso.hom _ = _
    rw [hiso]
    have := appTop_comp_spec ψ (pullback.fst a c ≫ V.toSpecΓ)
      (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) hfst f
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Scheme.toSpecΓ_appTop] at this
    simpa using this
  · intro s
    show iso.hom _ = _
    rw [hiso]
    exact appTop_comp_spec ψ (pullback.snd a c)
      (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : S →ₐ[R] Γ(V, ⊤) ⊗[R] S).toRingHom)
      hsnd s

lemma closure_eq_top_of_gen {k Q n R A M : Type*} [CommRing k] [AddCommMonoid Q]
    [CommRing R] [CommRing A] [Algebra R A] [Algebra R (AddMonoidAlgebra k Q)] [CommRing M]
    (eM : M ≃+* MvPolynomial n (A ⊗[R] AddMonoidAlgebra k Q)) (G : Set M)
    (hA : ∀ a : A, eM.symm (MvPolynomial.C (a ⊗ₜ 1)) ∈ Subring.closure G)
    (hq : ∀ q : Q, eM.symm (MvPolynomial.C (1 ⊗ₜ AddMonoidAlgebra.of' k Q q)) ∈ Subring.closure G)
    (hk : ∀ c : k, eM.symm (MvPolynomial.C (1 ⊗ₜ AddMonoidAlgebra.single (0 : Q) c)) ∈
      Subring.closure G)
    (hX : ∀ l : n, eM.symm (MvPolynomial.X l) ∈ Subring.closure G) :
    Subring.closure G = ⊤ := by
  rw [eq_top_iff]
  intro x _
  suffices h : ∀ y, eM.symm y ∈ Subring.closure G by simpa using h (eM x)
  intro y
  induction y using MvPolynomial.induction_on with
  | C t =>
    induction t using TensorProduct.induction_on with
    | zero => simp [Subring.zero_mem]
    | tmul a s =>
      induction s using AddMonoidAlgebra.induction_linear with
      | zero => simp [Subring.zero_mem]
      | add s s' hs hs' =>
        rw [TensorProduct.tmul_add, map_add, map_add]
        exact add_mem hs hs'
      | single q c =>
        have : (a ⊗ₜ[R] (AddMonoidAlgebra.single q c : AddMonoidAlgebra k Q)) =
            (a ⊗ₜ 1) * ((1 : A) ⊗ₜ AddMonoidAlgebra.single (0 : Q) c) *
              ((1 : A) ⊗ₜ AddMonoidAlgebra.of' k Q q) := by
          simp [Algebra.TensorProduct.tmul_mul_tmul, AddMonoidAlgebra.of',
            AddMonoidAlgebra.single_mul_single]
        rw [this, map_mul, map_mul, map_mul, map_mul]
        exact mul_mem (mul_mem (hA a) (hk c)) (hq q)
    | add t t' ht ht' =>
      rw [map_add, map_add]
      exact add_mem ht ht'
  | add p q hp hq' => rw [map_add]; exact add_mem hp hq'
  | mul_X p l hp =>
    rw [map_mul]
    exact mul_mem hp (hX l)

end Helpers_lem_tzn1_qt_drop_units_model_generators
