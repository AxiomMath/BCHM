module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_qt_model_torific_monomial_ideal`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_model_torific_monomial_ideal` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_model_torific_monomial_ideal

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Pointwise TensorProduct
open MonoidalCategory CartesianMonoidalCategory




section helpers



end helpers

/-- Global sections of a pullback of spectra are sums of products of pullbacks of sections. -/
theorem mem_closure_pullback_specMap (R S T : Type u) [CommRing R] [CommRing S]
    [CommRing T] [Algebra R S] [Algebra R T]
    (x : Γ(pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))
      (Spec.map (CommRingCat.ofHom (algebraMap R T))), ⊤)) :
    x ∈ AddSubgroup.closure {y | ∃ (s : S) (t : T),
      y = (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap R S)))
          (Spec.map (CommRingCat.ofHom (algebraMap R T)))).appTop
          ((Scheme.ΓSpecIso (.of S)).inv s) *
        (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R S)))
          (Spec.map (CommRingCat.ofHom (algebraMap R T)))).appTop
          ((Scheme.ΓSpecIso (.of T)).inv t)} := by
  have hx : x = (pullbackSpecIso R S T).hom.appTop ((pullbackSpecIso R S T).inv.appTop x) := by
    have := ConcreteCategory.congr_hom
      (show (pullbackSpecIso R S T).inv.appTop ≫ (pullbackSpecIso R S T).hom.appTop = 𝟙 _ by
        rw [← Scheme.Hom.comp_appTop]; simp) x
    exact this.symm
  have key : ∀ y : S ⊗[R] T,
      (pullbackSpecIso R S T).hom.appTop ((Scheme.ΓSpecIso (.of (S ⊗[R] T))).inv y) ∈
      AddSubgroup.closure {y | ∃ (s : S) (t : T),
      y = (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap R S)))
          (Spec.map (CommRingCat.ofHom (algebraMap R T)))).appTop
          ((Scheme.ΓSpecIso (.of S)).inv s) *
        (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R S)))
          (Spec.map (CommRingCat.ofHom (algebraMap R T)))).appTop
          ((Scheme.ΓSpecIso (.of T)).inv t)} := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]; exact zero_mem _
    | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
    | tmul s t =>
      refine AddSubgroup.subset_closure ⟨s, t, ?_⟩
      have h1 : (Scheme.ΓSpecIso (.of (S ⊗[R] T))).inv (s ⊗ₜ[R] t) =
          (Scheme.ΓSpecIso (.of (S ⊗[R] T))).inv
            (Algebra.TensorProduct.includeLeftRingHom s) *
          (Scheme.ΓSpecIso (.of (S ⊗[R] T))).inv
            (Algebra.TensorProduct.includeRight t) := by
        rw [← map_mul]; congr 1
        simp [Algebra.TensorProduct.includeLeftRingHom]
      have e1 : (Scheme.ΓSpecIso (.of (S ⊗[R] T))).inv
            (Algebra.TensorProduct.includeLeftRingHom s) =
          (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom)).appTop
            ((Scheme.ΓSpecIso (.of S)).inv s) :=
        ConcreteCategory.congr_hom
          (Scheme.ΓSpecIso_inv_naturality
            (CommRingCat.ofHom
              (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := S) (B := T)))) s
      have e2 : (Scheme.ΓSpecIso (.of (S ⊗[R] T))).inv
            (Algebra.TensorProduct.includeRight t) =
          (Spec.map (CommRingCat.ofHom
            (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := T)).toRingHom)).appTop
            ((Scheme.ΓSpecIso (.of T)).inv t) :=
        ConcreteCategory.congr_hom
          (Scheme.ΓSpecIso_inv_naturality
            (CommRingCat.ofHom
              (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := T)).toRingHom)) t
      rw [h1, map_mul, e1, e2]
      have hf := ConcreteCategory.congr_hom (congrArg Scheme.Hom.appTop
        (pullbackSpecIso_hom_fst R S T)) ((Scheme.ΓSpecIso (.of S)).inv s)
      have hs := ConcreteCategory.congr_hom (congrArg Scheme.Hom.appTop
        (pullbackSpecIso_hom_snd R S T)) ((Scheme.ΓSpecIso (.of T)).inv t)
      simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at hf hs
      exact congrArg₂ (· * ·) hf hs
  rw [hx]
  have := key ((Scheme.ΓSpecIso (.of (S ⊗[R] T))).hom ((pullbackSpecIso R S T).inv.appTop x))
  have h2 : (Scheme.ΓSpecIso (.of (S ⊗[R] T))).inv
      ((Scheme.ΓSpecIso (.of (S ⊗[R] T))).hom ((pullbackSpecIso R S T).inv.appTop x)) =
      (pullbackSpecIso R S T).inv.appTop x :=
    ConcreteCategory.congr_hom (Iso.hom_inv_id (Scheme.ΓSpecIso (.of (S ⊗[R] T)))) _
  rw [h2] at this
  exact this

/-- Global sections of a pullback of an affine scheme and a spectrum over a spectrum are sums of
products of pullbacks of sections. -/
theorem mem_closure_pullback_toSpecΓ {Y : Scheme.{u}} [IsAffine Y] {R T : CommRingCat.{u}}
    (φ : R ⟶ Γ(Y, ⊤)) (ψ : R ⟶ T)
    (x : Γ(pullback (Y.toSpecΓ ≫ Spec.map φ) (Spec.map ψ), ⊤)) :
    x ∈ AddSubgroup.closure {z | ∃ (f : Γ(Y, ⊤)) (t : T),
      z = (pullback.fst (Y.toSpecΓ ≫ Spec.map φ) (Spec.map ψ)).appTop f *
        (pullback.snd (Y.toSpecΓ ≫ Spec.map φ) (Spec.map ψ)).appTop
          ((Scheme.ΓSpecIso T).inv t)} := by
  letI : Algebra R Γ(Y, ⊤) := φ.hom.toAlgebra
  letI : Algebra R T := ψ.hom.toAlgebra
  let w : pullback (Y.toSpecΓ ≫ Spec.map φ) (Spec.map ψ) ⟶
      pullback (Spec.map (CommRingCat.ofHom (algebraMap R Γ(Y, ⊤))))
        (Spec.map (CommRingCat.ofHom (algebraMap R T))) :=
    pullback.lift (pullback.fst _ _ ≫ Y.toSpecΓ) (pullback.snd _ _) (by
      have := pullback.condition (f := Y.toSpecΓ ≫ Spec.map φ) (g := Spec.map ψ)
      rw [Category.assoc]
      exact this)
  let w' : pullback (Spec.map (CommRingCat.ofHom (algebraMap R Γ(Y, ⊤))))
        (Spec.map (CommRingCat.ofHom (algebraMap R T))) ⟶
      pullback (Y.toSpecΓ ≫ Spec.map φ) (Spec.map ψ) :=
    pullback.lift (pullback.fst _ _ ≫ inv Y.toSpecΓ) (pullback.snd _ _) (by
      have := pullback.condition (f := Spec.map (CommRingCat.ofHom (algebraMap R Γ(Y, ⊤))))
        (g := Spec.map (CommRingCat.ofHom (algebraMap R T)))
      simp only [Category.assoc, IsIso.inv_hom_id_assoc]
      exact this)
  have hww : w ≫ w' = 𝟙 _ := by
    apply pullback.hom_ext <;> simp [w, w']
  have hww' : w' ≫ w = 𝟙 _ := by
    apply pullback.hom_ext <;> simp [w, w']
  haveI : IsIso w := ⟨w', hww, hww'⟩
  haveI : IsIso w.appTop := by
    have := Scheme.Γ.map_isIso w.op
    exact this
  obtain ⟨x', rfl⟩ := (ConcreteCategory.bijective_of_isIso w.appTop).2 x
  have hx' := mem_closure_pullback_specMap R Γ(Y, ⊤) T x'
  have hfst : w ≫ pullback.fst _ _ = pullback.fst _ _ ≫ Y.toSpecΓ := pullback.lift_fst _ _ _
  have hsnd : w ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  induction hx' using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨s, t, rfl⟩ := hz
    refine AddSubgroup.subset_closure
      ⟨Y.toSpecΓ.appTop ((Scheme.ΓSpecIso (.of Γ(Y, ⊤))).inv s), t, ?_⟩
    rw [map_mul]
    have h1 := ConcreteCategory.congr_hom (congrArg Scheme.Hom.appTop hfst)
      ((Scheme.ΓSpecIso (.of Γ(Y, ⊤))).inv s)
    have h2 := ConcreteCategory.congr_hom (congrArg Scheme.Hom.appTop hsnd)
      ((Scheme.ΓSpecIso (.of T)).inv t)
    simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at h1 h2
    exact congrArg₂ (· * ·) h1 h2
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx

/-- Global sections of the model `V ×_{𝔸^r} 𝔸_P` are sums of products of a section of `V` with a
monomial. -/
theorem mem_closure_fst_mul_mono {Y : Scheme.{u}} [IsAffine Y] {k : Type u} [Field k]
    {ι P : Type u} [AddCommMonoid P] (θ : (ι →₀ ℕ) →+ P)
    (φ : CommRingCat.of (AddMonoidAlgebra k (ι →₀ ℕ)) ⟶ Γ(Y, ⊤))
    (x : Γ(pullback (Y.toSpecΓ ≫ Spec.map φ)
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))), ⊤)) :
    x ∈ AddSubgroup.closure {z | ∃ (f : Γ(Y, ⊤)) (p : P),
      z = (pullback.fst (Y.toSpecΓ ≫ Spec.map φ)
          (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))).appTop f *
        (pullback.snd (Y.toSpecΓ ≫ Spec.map φ)
          (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))).appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k P))).inv (AddMonoidAlgebra.of' k P p))} := by
  have key : ∀ (f : Γ(Y, ⊤)) (t : AddMonoidAlgebra k P),
      (pullback.fst (Y.toSpecΓ ≫ Spec.map φ)
          (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))).appTop f *
        (pullback.snd (Y.toSpecΓ ≫ Spec.map φ)
          (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))).appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k P))).inv t) ∈
      AddSubgroup.closure {z | ∃ (f : Γ(Y, ⊤)) (p : P),
      z = (pullback.fst (Y.toSpecΓ ≫ Spec.map φ)
          (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))).appTop f *
        (pullback.snd (Y.toSpecΓ ≫ Spec.map φ)
          (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))).appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k P))).inv (AddMonoidAlgebra.of' k P p))} := by
    intro f t
    induction t using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero, map_zero, mul_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add, map_add, mul_add]; exact add_mem hx hy
    | single p c =>
      refine AddSubgroup.subset_closure ?_
      have hs : (AddMonoidAlgebra.single p c : AddMonoidAlgebra k P) =
          AddMonoidAlgebra.mapDomainRingHom k θ (AddMonoidAlgebra.single 0 c) *
            AddMonoidAlgebra.of' k P p := by
        simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single]
      have hn := ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_inv_naturality
          (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))
        (AddMonoidAlgebra.single 0 c)
      have hc := ConcreteCategory.congr_hom (congrArg Scheme.Hom.appTop
        (pullback.condition (f := Y.toSpecΓ ≫ Spec.map φ)
          (g := Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))))
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (ι →₀ ℕ)))).inv (AddMonoidAlgebra.single 0 c))
      simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at hc
      refine ⟨f * (Y.toSpecΓ ≫ Spec.map φ).appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (ι →₀ ℕ)))).inv
          (AddMonoidAlgebra.single 0 c)), p, ?_⟩
      have hmid : (pullback.snd (Y.toSpecΓ ≫ Spec.map φ)
          (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))).appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k P))).inv
            (AddMonoidAlgebra.mapDomainRingHom k θ (AddMonoidAlgebra.single 0 c))) =
          (pullback.fst (Y.toSpecΓ ≫ Spec.map φ)
          (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))).appTop
          ((Y.toSpecΓ ≫ Spec.map φ).appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (ι →₀ ℕ)))).inv
          (AddMonoidAlgebra.single 0 c))) := by
        have hn' : (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k P))).inv
            (AddMonoidAlgebra.mapDomainRingHom k θ (AddMonoidAlgebra.single 0 c)) =
            (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))).appTop
              ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (ι →₀ ℕ)))).inv
                (AddMonoidAlgebra.single 0 c)) := hn
        rw [hn']
        exact hc.symm
      rw [hs]
      simp only [map_mul]
      rw [hmid]
      ring
  have hx := mem_closure_pullback_toSpecΓ φ
    (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)) x
  induction hx using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨f, t, rfl⟩ := hz
    exact key f t
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | neg x _ hx => exact neg_mem hx

end Helpers_lem_tzn1_qt_model_torific_monomial_ideal
