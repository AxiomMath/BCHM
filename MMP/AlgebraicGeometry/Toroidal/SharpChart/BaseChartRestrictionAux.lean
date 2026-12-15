module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Snc.SncChartExistsAux

/-!
Helpers of card `lem_tzn1_or_sharp_chart_base_chart`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_or_sharp_chart_base_chart` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_or_sharp_chart_base_chart

universe u

open CategoryTheory AlgebraicGeometry
open MvPolynomial




section Aux


theorem aux_smooth_rename_inr (R : Type u) [CommRing R] (T m : Type u) [Finite T] :
    (rename (R := R) (Sum.inr : m → T ⊕ m)).toRingHom.Smooth := by
  let A := MvPolynomial m R
  let e := sumAlgEquiv R T m
  have h : (rename (R := R) (Sum.inr : m → T ⊕ m)).toRingHom =
      e.symm.toRingEquiv.toRingHom.comp (algebraMap A (MvPolynomial T A)) := by
    refine RingHom.ext fun q ↦ ?_
    have h2 := DFunLike.congr_fun
      (congrArg AlgHom.toRingHom (sumAlgEquiv_comp_rename_inr (R := R) (S₁ := T) (S₂ := m))) q
    change e (rename Sum.inr q) = C q at h2
    change rename Sum.inr q = e.symm (C q)
    rw [← h2, AlgEquiv.symm_apply_apply]
  rw [h]
  have : Algebra.Smooth A (MvPolynomial T A) := ⟨inferInstance, inferInstance⟩
  exact RingHom.Smooth.comp (RingHom.smooth_algebraMap.mpr this)
    (RingHom.Smooth.of_bijective e.symm.bijective)

theorem aux_smooth_rename {R : Type u} [CommRing R] {m n : Type u} [Finite n] (i : m → n)
    (hi : Function.Injective i) : (rename (R := R) i).toRingHom.Smooth := by
  classical
  let E : n ≃ (↥(Set.range i)ᶜ) ⊕ m :=
    ((Equiv.sumCompl (· ∈ Set.range i)).symm.trans (Equiv.sumComm _ _)).trans
      (Equiv.sumCongr (Equiv.refl _) (Equiv.ofInjective i hi).symm)
  have hE : ∀ j, E.symm (Sum.inr j) = i j := fun j => by simp [E, Equiv.ofInjective]
  have : (rename (R := R) i).toRingHom =
      (renameEquiv R E.symm).toRingEquiv.toRingHom.comp (rename (R := R) Sum.inr).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun q ↦ ?_)
    · change rename i (C r) = renameEquiv R E.symm (rename Sum.inr (C r))
      simp
    · change rename i (X q) = renameEquiv R E.symm (rename Sum.inr (X q))
      simp [hE]
  rw [this]
  exact RingHom.Smooth.comp (aux_smooth_rename_inr R _ m)
    (RingHom.Smooth.of_bijective (renameEquiv R E.symm).bijective)

theorem aux_bijective_eval₂Hom_coord (n : Type u) (S : Scheme.{u}) [IsAffine S] :
    Function.Bijective
      (eval₂Hom ((𝔸(n; S) ↘ S).appTop).hom (AffineSpace.coord (n := n) S)) := by
  have : IsIso (AffineSpace.isoOfIsAffine n S).hom.appTop :=
    inferInstanceAs (IsIso ((AffineSpace.isoOfIsAffine n S).hom.app ⊤))
  have h1 := ConcreteCategory.bijective_of_isIso (AffineSpace.isoOfIsAffine n S).hom.appTop
  have h2 := ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso
    (CommRingCat.of (MvPolynomial n Γ(S, ⊤)))).inv
  have := h1.comp h2
  rw [AffineSpace.isoOfIsAffine_hom_appTop] at this
  convert this using 1
  ext q
  simp only [Function.comp_apply, CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom]
  rw [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply]

/-- The coordinate projection `𝔸(n; S) ⟶ 𝔸(m; S)` along an injection `m → n`, `n` finite, is
smooth over an affine base `S`. -/
theorem aux_smooth_reindex {m n : Type u} [Finite n] (i : m → n)
    (hi : Function.Injective i) (S : Scheme.{u}) [IsAffine S] :
    Smooth (AffineSpace.reindex i S) := by
  suffices H : Smooth (AffineSpace.reindex i S ≫ (AffineSpace.isoOfIsAffine m S).hom) by
    have : Smooth ((AffineSpace.reindex i S ≫ (AffineSpace.isoOfIsAffine m S).hom) ≫
      (AffineSpace.isoOfIsAffine m S).inv) := inferInstance
    simpa using this
  rw [HasRingHomProperty.iff_of_isAffine (P := @Smooth), Scheme.Hom.comp_appTop,
    AffineSpace.isoOfIsAffine_hom_appTop]
  have heq : ((AffineSpace.reindex i S).appTop.hom).comp
      (eval₂Hom ((𝔸(m; S) ↘ S).appTop).hom (AffineSpace.coord S)) =
      (eval₂Hom ((𝔸(n; S) ↘ S).appTop).hom (AffineSpace.coord S)).comp
        (rename (R := Γ(S, ⊤)) i).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun j ↦ ?_)
    · simp only [RingHom.comp_apply, eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        rename_C]
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, AffineSpace.reindex_over]
    · simp
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom]
  rw [← RingHom.comp_assoc, heq]
  exact RingHom.Smooth.comp (RingHom.Smooth.of_bijective (ConcreteCategory.bijective_of_isIso _))
    (RingHom.Smooth.comp (aux_smooth_rename i hi)
      (RingHom.Smooth.of_bijective (aux_bijective_eval₂Hom_coord n S)))

end Aux



theorem aux_mem_zeroLocus_prod_ulift {Y : Scheme.{u}} {m : ℕ}
    (z : ULift.{u} (Fin m) → Γ(Y, ⊤)) (p : Y) :
    p ∈ Y.zeroLocus {∏ i, z i} ↔ ¬ ∀ i : Fin m, p ∈ Y.basicOpen (z ⟨i⟩) := by
  have : ∏ i, z i = ∏ i : Fin m, z ⟨i⟩ :=
    Fintype.prod_equiv Equiv.ulift _ _ (fun _ => rfl)
  rw [this, Scheme.mem_zeroLocus_iff]
  simp only [Set.mem_singleton_iff, forall_eq]
  rw [Helpers_lem_tsr_snc_chart_exists.mem_basicOpen_prod]

end Helpers_lem_tzn1_or_sharp_chart_base_chart
