module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.BaseChart
public import MMP.AlgebraicGeometry.Singularities.Snc.SncChartExistsAux
import all MMP.AlgebraicGeometry.Toroidal.SncBase.BaseChartExists

/-!
# Restricting a base chart to its vanishing coordinates

Let `(V, u_1, …, u_r)` be a base chart of `(B, D_B)` at `b` (`IsBaseChart`). Let
`I = {i : u_i(b) = 0}` and `J = {i : u_i(b) ≠ 0}`. On the open subset
`V_b = V ∖ ⋃_{j ∈ J} V(u_j)` the functions `u_j`, `j ∈ J`, are units. So `D_B ∩ V_b` is cut out by
`∏_{i ∈ I} u_i`, and the morphism `(u_i)_{i ∈ I} : V_b → 𝔸^I` is smooth, being the composite of
`u|_{V_b} : V_b → 𝔸^I × 𝔾_m^J` with a projection. Hence `V_b`, with the restrictions of the `u_i`
for `i ∈ I`, is a base chart of `(B, D_B)` at `b`.

## Main results

* `IsBaseChart.restrict_vanishing`: restricting a base chart at `b` to the open set where
  the coordinates not vanishing at `b` are invertible, and keeping only the coordinates that
  vanish at `b`, gives a base chart at `b`.

## Implementation notes

* `u_i(b) = 0` is written `b ∉ B.basicOpen (u i)`. The open `V_b` is
  `V ⊓ ⨅_{b ∈ D(u_j)} D(u_j)`.
* `IsBaseChart` takes its coordinates indexed by `Fin r'`. The vanishing coordinates are therefore
  indexed through an arbitrary equivalence `e : Fin r' ≃ {i // u_i(b) = 0}`, and
  `IsBaseChart.restrict_vanishing` holds for every such `e`.
* `IsBaseChart.restrict_vanishing` has no hypothesis that `(B, D_B)` is an SNC base.

## References

* D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*, Invent. Math. 139
  (2000), 241–273.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

section Aux

open MvPolynomial

private theorem aux_smooth_rename_inr (R : Type u) [CommRing R] (T m : Type u) [Finite T] :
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

private theorem aux_smooth_rename {R : Type u} [CommRing R] {m n : Type u} [Finite n] (i : m → n)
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

private theorem aux_bijective_eval₂Hom_coord (n : Type u) (S : Scheme.{u}) [IsAffine S] :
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
private theorem aux_smooth_reindex {m n : Type u} [Finite n] (i : m → n)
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

/-- Smoothness of the morphism `X ⟶ Spec k[σ]` given by sections `v` implies smoothness of the
corresponding morphism to affine space. -/
private theorem aux_smooth_homOfVector {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) {σ : Type u} (v : σ → Γ(X, ⊤))
    (h : Smooth (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom v)))) :
    Smooth (AffineSpace.homOfVector f v) := by
  rw [← toSpecΓ_comp_eval₂_comp_specIso_inv f v]
  infer_instance

/-- A point of `V` lies in the basic open of `V.topIso.inv f` iff it lies in that of `f`. -/
private theorem aux_mem_basicOpen_topIso_inv {B : Scheme.{u}} (V : B.Opens) (f : Γ(B, V))
    (x : V.toScheme) :
    x ∈ V.toScheme.basicOpen (V.topIso.inv.hom f) ↔ x.1 ∈ B.basicOpen f := by
  have := mem_zeroLocus_iff_of_mem V f x
  simp only [Scheme.mem_zeroLocus_iff, Set.mem_singleton_iff, forall_eq] at this
  exact (not_iff_not.mp this).symm

private theorem aux_mem_zeroLocus_prod_ulift {Y : Scheme.{u}} {m : ℕ}
    (z : ULift.{u} (Fin m) → Γ(Y, ⊤)) (p : Y) :
    p ∈ Y.zeroLocus {∏ i, z i} ↔ ¬ ∀ i : Fin m, p ∈ Y.basicOpen (z ⟨i⟩) := by
  have : ∏ i, z i = ∏ i : Fin m, z ⟨i⟩ :=
    Fintype.prod_equiv Equiv.ulift _ _ (fun _ => rfl)
  rw [this, Scheme.mem_zeroLocus_iff]
  simp only [Set.mem_singleton_iff, forall_eq]
  rw [Helpers_lem_tsr_snc_chart_exists.mem_basicOpen_prod]

/-- **Restricting a base chart to its vanishing coordinates.** If `(V, u_1, …, u_r)` is a base
chart of `(B, D)` at `b`, then `V_b = V ∖ ⋃_{u_j(b) ≠ 0} V(u_j)`, with the restrictions of the
`u_i` with `u_i(b) = 0` (indexed through any equivalence `e`), is a base chart of `(B, D)`
at `b`. -/
@[mmp "lem_tzn1_or_sharp_chart_base_chart"]
public theorem IsBaseChart.restrict_vanishing {k : Type u} [Field k] {B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {D : Mori.Divisor B} {b : B} {V : B.Opens} {r : ℕ}
    {u : Fin r → Γ(B, V)} (hV : IsBaseChart sB D b V u) {r' : ℕ}
    (e : Fin r' ≃ {i : Fin r // b ∉ B.basicOpen (u i)}) :
    IsBaseChart sB D b (V ⊓ ⨅ (j : Fin r) (_ : b ∈ B.basicOpen (u j)), B.basicOpen (u j))
      (fun i ↦ B.presheaf.map (homOfLE inf_le_left).op (u (e i).1)) := by
  classical
  set W : B.Opens := V ⊓ ⨅ (j : Fin r) (_ : b ∈ B.basicOpen (u j)), B.basicOpen (u j) with hWdef
  have hWV : W ≤ V := inf_le_left
  have hWb : ∀ j, b ∈ B.basicOpen (u j) → W ≤ B.basicOpen (u j) := fun j hj =>
    inf_le_right.trans ((iInf₂_le j hj : (⨅ (j : Fin r) (_ : b ∈ B.basicOpen (u j)),
      B.basicOpen (u j)) ≤ B.basicOpen (u j)))
  have hmemiInf : ∀ {ι : Type} [Finite ι] (s : ι → B.Opens) (x : B),
      x ∈ (⨅ i, s i) ↔ ∀ i, x ∈ s i := by
    intro ι _ s x
    rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_iInf]
    simp
  have hbW : b ∈ W := by
    refine ⟨hV.mem, ?_⟩
    rw [SetLike.mem_coe, hmemiInf]
    intro j
    by_cases h : b ∈ B.basicOpen (u j)
    · rw [iInf_pos h]; exact h
    · rw [iInf_neg h]; trivial
  have hVsm : Smooth (AffineSpace.homOfVector (V.ι ≫ sB)
      (fun i : ULift.{u} (Fin r) => V.topIso.inv.hom (u i.down))) :=
    aux_smooth_homOfVector _ _ hV.smooth
  let ι' : ULift.{u} (Fin r') → ULift.{u} (Fin r) := fun i => ⟨(e i.down).1⟩
  have hι' : Function.Injective ι' := fun a a' h => by
    have h1 : (e a.down).1 = (e a'.down).1 := congrArg ULift.down h
    exact ULift.ext <| e.injective (Subtype.ext h1)
  have hVsm' : Smooth (AffineSpace.homOfVector (V.ι ≫ sB)
      (fun a : ULift.{u} (Fin r') => V.topIso.inv.hom (u (e a.down).1))) := by
    have : AffineSpace.homOfVector (V.ι ≫ sB)
        (fun a : ULift.{u} (Fin r') => V.topIso.inv.hom (u (e a.down).1)) =
        AffineSpace.homOfVector (V.ι ≫ sB)
          (fun i : ULift.{u} (Fin r) => V.topIso.inv.hom (u i.down)) ≫
        AffineSpace.reindex ι' (Spec (.of k)) := by
      apply AffineSpace.hom_ext
      · rw [AffineSpace.homOfVector_over, Category.assoc, AffineSpace.reindex_over,
          AffineSpace.homOfVector_over]
      · intro i
        rw [AffineSpace.homOfVector_appTop_coord, Scheme.Hom.comp_appTop,
          CommRingCat.comp_apply, AffineSpace.reindex_appTop_coord,
          AffineSpace.homOfVector_appTop_coord]
    rw [this]
    haveI := aux_smooth_reindex ι' hι' (Spec (.of k))
    infer_instance
  have hWsm : Smooth (AffineSpace.homOfVector (W.ι ≫ sB)
      (fun a : ULift.{u} (Fin r') => W.topIso.inv.hom
        (B.presheaf.map (homOfLE hWV).op (u (e a.down).1)))) := by
    refine Helpers_lem_tsr_snc_chart_exists.smooth_homOfVector_restrict sB V W hWV ⊤
      (fun _ => trivial) (σ := ULift.{u} (Fin r')) (fun a => u (e a.down).1) ?_
    infer_instance
  have hWsm' := MMP.smooth_toSpecΓ_comp_eval₂ (W.ι ≫ sB) _ hWsm
  have hVsupp : V.ι.base ⁻¹' (D.supp : Set B) = V.toScheme.zeroLocus
      {∏ i : ULift.{u} (Fin r), V.topIso.inv.hom (u i.down)} := by
    have h1 := congrArg (fun J : V.toScheme.IdealSheafData => (J.support : Set V.toScheme))
      hV.comap_monoidToricBoundary
    simp only [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage] at h1
    have h3 := preimage_support_monoidToricBoundary (V.ι ≫ sB)
      (fun i : ULift.{u} (Fin r) => V.topIso.inv.hom (u i.down))
    have h4 : ((Mori.DivisorWithCoeffs.suppIdeal D).support : Set B) = D.supp := by
      rw [Mori.DivisorWithCoeffs.suppIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact (congrArg (fun s : Set B => V.ι.base ⁻¹' s) h4.symm).trans (h1.symm.trans h3)
  have hsupp : W.ι.base ⁻¹' (D.supp : Set B) = W.toScheme.zeroLocus
      {∏ i : ULift.{u} (Fin r'), W.topIso.inv.hom
        (B.presheaf.map (homOfLE hWV).op (u (e i.down).1))} := by
    ext y
    have hy1 : y.1 ∈ V := hWV y.2
    have hL : y ∈ W.ι.base ⁻¹' (D.supp : Set B) ↔
        ¬ ∀ i : Fin r, y.1 ∈ B.basicOpen (u i) := by
      have h2 : y ∈ W.ι.base ⁻¹' (D.supp : Set B) ↔
          (⟨y.1, hy1⟩ : V.toScheme) ∈ V.ι.base ⁻¹' (D.supp : Set B) := Iff.rfl
      refine (h2.trans ((Set.ext_iff.mp hVsupp ⟨y.1, hy1⟩).trans
        (aux_mem_zeroLocus_prod_ulift (fun i : ULift.{u} (Fin r) => V.topIso.inv.hom (u i.down))
          ⟨y.1, hy1⟩))).trans (not_congr (forall_congr' fun i => ?_))
      exact aux_mem_basicOpen_topIso_inv V (u i) ⟨y.1, hy1⟩
    have hR : ∀ i : Fin r', y ∈ W.toScheme.basicOpen (W.topIso.inv.hom
        (B.presheaf.map (homOfLE hWV).op (u (e i).1))) ↔ y.1 ∈ B.basicOpen (u (e i).1) :=
      fun i => by
        rw [aux_mem_basicOpen_topIso_inv W _ y, Scheme.basicOpen_res]
        exact ⟨fun h => h.2, fun h => ⟨y.2, h⟩⟩
    rw [hL, aux_mem_zeroLocus_prod_ulift]
    refine not_congr ⟨fun h i => (hR i).2 (h _), fun h i => ?_⟩
    by_cases hi : b ∈ B.basicOpen (u i)
    · exact hWb i hi y.2
    · simpa using (hR (e.symm ⟨i, hi⟩)).1 (h _)
  haveI : Smooth W.ι := inferInstance
  haveI := hWsm'
  exact ⟨hbW, hWsm', comap_monoidToricBoundary_eq_suppIdeal W.ι (W.ι ≫ sB) _ D hsupp⟩

end MMP
