module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.LinearSeries

/-!
Helpers of card `lem_tzn1_lg_equivariant_embedding_segre_permutation`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_lg_equivariant_embedding_segre_permutation` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_lg_equivariant_embedding_segre_permutation

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MMP.Intersection
attribute [local instance] MvPolynomial.gradedAlgebra


attribute [local instance] MvPolynomial.gradedAlgebra



theorem const_pullback {k σ : Type u} [Field k] {X : Scheme.{u}} (i : σ)
    (V : X.Opens) (h : X ⟶ ProjSpace k σ)
    (hi : (MvPolynomial.X i : MvPolynomial σ k) ∈ MvPolynomial.homogeneousSubmodule σ k 1)
    (H : V.toScheme ⟶ Spec (.of (HomogeneousLocalization.Away
      (MvPolynomial.homogeneousSubmodule σ k) (MvPolynomial.X i))))
    (hH : H ≫ Proj.awayι (MvPolynomial.homogeneousSubmodule σ k) (MvPolynomial.X i) hi
      one_pos = V.ι ≫ h) :
    CommRingCat.ofHom ((HomogeneousLocalization.fromZeroRingHom
      (MvPolynomial.homogeneousSubmodule σ k) (Submonoid.powers (MvPolynomial.X i))).comp
        (algebraMap k _)) ≫ ((Scheme.ΓSpecIso _).inv ≫ H.appTop) =
      (Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ h ≫ ProjSpace.toSpec k σ).appTop := by
  have e1 : V.ι ≫ h ≫ ProjSpace.toSpec k σ = H ≫ Spec.map (CommRingCat.ofHom
      ((HomogeneousLocalization.fromZeroRingHom (MvPolynomial.homogeneousSubmodule σ k)
        (Submonoid.powers (MvPolynomial.X i))).comp (algebraMap k _))) := by
    rw [← Category.assoc, ← hH, Category.assoc, ProjSpace.toSpec,
      ← Category.assoc (Proj.awayι _ _ _ _), Proj.awayι_toSpecZero]
    simp [← Spec.map_comp]
  rw [e1, Scheme.Hom.comp_appTop, ← Category.assoc, ← Category.assoc,
    Scheme.ΓSpecIso_inv_naturality]

theorem rho_resLE {k σ : Type u} [Field k] {X : Scheme.{u}} (i : σ)
    (V : X.Opens) (f : X ⟶ ProjSpace k σ)
    (hi : (MvPolynomial.X i : MvPolynomial σ k) ∈ MvPolynomial.homogeneousSubmodule σ k 1)
    (h₁ : V ≤ f ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule σ k) (MvPolynomial.X i)) :
    (Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away
      (MvPolynomial.homogeneousSubmodule σ k) (MvPolynomial.X i)))).inv ≫
        (f.resLE _ V h₁ ≫ (Proj.basicOpenIsoSpec (MvPolynomial.homogeneousSubmodule σ k)
          (MvPolynomial.X i) hi one_pos).hom).appTop =
      Proj.awayToSection _ (MvPolynomial.X i) ≫ f.appLE _ V h₁ ≫ V.topIso.inv := by
  rw [Scheme.Hom.comp_appTop, Proj.basicOpenIsoSpec_hom, Scheme.Hom.appTop, Scheme.Hom.appTop,
    Proj.basicOpenToSpec_app_top, Scheme.Hom.resLE_app_top]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

open Stacks.AlgebraicGeometry.PolyChart in
theorem ext_of_chart_aux {k σ : Type u} [Field k] {X : Scheme.{u}} (i : σ) (V : X.Opens)
    (A B : Γ(ProjSpace k σ, Proj.basicOpen (MvPolynomial.homogeneousSubmodule σ k)
      (MvPolynomial.X i)) ⟶ Γ(X, V))
    (hv : ∀ K : σ, A.hom
          ((Proj.awayToSection _ (MvPolynomial.X i)).hom
            (HomogeneousLocalization.Away.mk _ (X_mem_one k i) 1 (MvPolynomial.X K)
              (by simpa using MvPolynomial.isHomogeneous_X k K))) =
        B.hom
          ((Proj.awayToSection _ (MvPolynomial.X i)).hom
            (HomogeneousLocalization.Away.mk _ (X_mem_one k i) 1 (MvPolynomial.X K)
              (by simpa using MvPolynomial.isHomogeneous_X k K))))
    (F G : V.toScheme ⟶ Spec (.of (HomogeneousLocalization.Away
      (MvPolynomial.homogeneousSubmodule σ k) (MvPolynomial.X i))))
    (hF : (Scheme.ΓSpecIso _).inv ≫ F.appTop =
      Proj.awayToSection _ (MvPolynomial.X i) ≫ A ≫ V.topIso.inv)
    (hG : (Scheme.ΓSpecIso _).inv ≫ G.appTop =
      Proj.awayToSection _ (MvPolynomial.X i) ≫ B ≫ V.topIso.inv)
    (hc : CommRingCat.ofHom ((HomogeneousLocalization.fromZeroRingHom
      (MvPolynomial.homogeneousSubmodule σ k) (Submonoid.powers (MvPolynomial.X i))).comp
        (algebraMap k _)) ≫ ((Scheme.ΓSpecIso _).inv ≫ F.appTop) =
      CommRingCat.ofHom ((HomogeneousLocalization.fromZeroRingHom
      (MvPolynomial.homogeneousSubmodule σ k) (Submonoid.powers (MvPolynomial.X i))).comp
        (algebraMap k _)) ≫ ((Scheme.ΓSpecIso _).inv ≫ G.appTop)) :
    F = G := by
  classical
  apply ext_to_Spec
  change (Scheme.ΓSpecIso _).inv ≫ F.appTop = (Scheme.ΓSpecIso _).inv ≫ G.appTop
  have hsurj : Function.Surjective (toAway k i) := fun z => ⟨fromAway k i z, toAway_fromAway k i z⟩
  apply CommRingCat.hom_ext
  refine (RingHom.cancel_right hsurj).1 ?_
  apply MvPolynomial.ringHom_ext
  · intro a
    have hC : toAway k i (MvPolynomial.C a) = HomogeneousLocalization.fromZeroRingHom
        (MvPolynomial.homogeneousSubmodule σ k) (Submonoid.powers (MvPolynomial.X i))
        (algebraMap k _ a) := by
      simp only [toAway, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
      congr 1
    have := congrArg (fun m => m.hom a) hc
    simp only [RingHom.coe_comp, Function.comp_apply, hC]
    exact this
  · intro j
    have hX : toAway k i (MvPolynomial.X j) = HomogeneousLocalization.Away.mk _ (X_mem_one k i) 1
        (MvPolynomial.X j.1) (by simpa using MvPolynomial.isHomogeneous_X k j.1) := by
      simp [toAway, chartVar]
    have := congrArg (fun z => (V.topIso.inv).hom z) (hv j.1)
    simp only [RingHom.coe_comp, Function.comp_apply, hX]
    rw [hF, hG]
    exact this

open Stacks.AlgebraicGeometry.PolyChart in
/-- Two morphisms `f g : X ⟶ ℙ^σ_k` that map an open `V` into the chart `D₊(xᵢ)` agree on `V`
as soon as they agree after composing with `ℙ^σ_k ⟶ Spec k`, and on the coordinates `xₖ / xᵢ`. -/
theorem ext_of_chart {k σ : Type u} [Field k] {X : Scheme.{u}} (f g : X ⟶ ProjSpace k σ)
    (i : σ) (V : X.Opens)
    (h₁ : V ≤ f ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule σ k) (MvPolynomial.X i))
    (h₂ : V ≤ g ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule σ k) (MvPolynomial.X i))
    (hc : V.ι ≫ f ≫ ProjSpace.toSpec k σ = V.ι ≫ g ≫ ProjSpace.toSpec k σ)
    (hv : ∀ K : σ, (f.appLE _ V h₁).hom
          ((Proj.awayToSection _ (MvPolynomial.X i)).hom
            (HomogeneousLocalization.Away.mk _ (X_mem_one k i) 1 (MvPolynomial.X K)
              (by simpa using MvPolynomial.isHomogeneous_X k K))) =
        (g.appLE _ V h₂).hom
          ((Proj.awayToSection _ (MvPolynomial.X i)).hom
            (HomogeneousLocalization.Away.mk _ (X_mem_one k i) 1 (MvPolynomial.X K)
              (by simpa using MvPolynomial.isHomogeneous_X k K)))) :
    V.ι ≫ f = V.ι ≫ g := by
  classical
  have hi : (MvPolynomial.X i : MvPolynomial σ k) ∈
      MvPolynomial.homogeneousSubmodule σ k 1 := X_mem_one k i
  let e := Proj.basicOpenIsoSpec (MvPolynomial.homogeneousSubmodule σ k) (MvPolynomial.X i) hi
    one_pos
  let F : V.toScheme ⟶ Spec (.of (HomogeneousLocalization.Away
      (MvPolynomial.homogeneousSubmodule σ k) (MvPolynomial.X i))) :=
    f.resLE _ V h₁ ≫ e.hom
  let G : V.toScheme ⟶ Spec (.of (HomogeneousLocalization.Away
      (MvPolynomial.homogeneousSubmodule σ k) (MvPolynomial.X i))) :=
    g.resLE _ V h₂ ≫ e.hom
  have hF : F ≫ Proj.awayι (MvPolynomial.homogeneousSubmodule σ k) (MvPolynomial.X i) hi
      one_pos = V.ι ≫ f := by
    simp [F, ← Proj.basicOpenIsoSpec_inv_ι _ (MvPolynomial.X i) hi one_pos,
      Scheme.Hom.resLE_comp_ι, e]
  have hG : G ≫ Proj.awayι (MvPolynomial.homogeneousSubmodule σ k) (MvPolynomial.X i) hi
      one_pos = V.ι ≫ g := by
    simp [G, ← Proj.basicOpenIsoSpec_inv_ι _ (MvPolynomial.X i) hi one_pos,
      Scheme.Hom.resLE_comp_ι, e]
  suffices hFG : F = G by rw [← hF, ← hG, hFG]
  have cF := const_pullback i V f hi F hF
  have cG := const_pullback i V g hi G hG
  exact ext_of_chart_aux i V (f.appLE _ V h₁) (g.appLE _ V h₂) hv F G
    (rho_resLE i V f hi h₁) (rho_resLE i V g hi h₂) (by rw [cF, cG, hc])

theorem mem_iInf_opens {P S : Type*} [TopologicalSpace P] [Finite S]
    (O : S → TopologicalSpace.Opens P) (x : P) : x ∈ ⨅ γ, O γ ↔ ∀ γ, x ∈ O γ := by
  rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_iInf]
  simp

theorem mem_preimage_iff {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) (x : X) :
    x ∈ f ⁻¹ᵁ U ↔ f x ∈ U := Iff.rfl

open Stacks.AlgebraicGeometry.PolyChart in
/-- The basic opens `D₊(xᵢ)` cover `ℙ^σ_k`. -/
theorem exists_mem_basicOpen_X {k σ : Type u} [Field k] (y : ProjSpace k σ) :
    ∃ i : σ, y ∈ Proj.basicOpen (MvPolynomial.homogeneousSubmodule σ k) (MvPolynomial.X i) := by
  have h : ⨆ i : σ, Proj.basicOpen (MvPolynomial.homogeneousSubmodule σ k) (MvPolynomial.X i) =
      ⊤ := by
    refine Proj.iSup_basicOpen_eq_top' _ _ (fun i => ⟨1, X_mem_one k i⟩) ?_
    refine eq_top_iff.2 fun p _ => ?_
    clear * - p
    induction p using MvPolynomial.induction_on with
    | C a =>
      have hC : (MvPolynomial.C a : MvPolynomial σ k) ∈ MvPolynomial.homogeneousSubmodule σ k 0 :=
        (MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_C _ _)
      exact Subalgebra.algebraMap_mem _ (⟨_, hC⟩ : MvPolynomial.homogeneousSubmodule σ k 0)
    | add p q hp hq => exact add_mem hp hq
    | mul_X p i hp => exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)
  have hy : y ∈ (⊤ : (ProjSpace k σ).Opens) := trivial
  rw [← h] at hy
  simpa [TopologicalSpace.Opens.mem_iSup] using hy

/-- A graded endomorphism fixing the constants commutes with the structure map to `Spec k`. -/
theorem map_comp_toSpec {k σ : Type u} [Field k]
    (φ : MvPolynomial.homogeneousSubmodule σ k →+*ᵍ MvPolynomial.homogeneousSubmodule σ k)
    (hφ : HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule σ k) ≤
      HomogeneousIdeal.map φ (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule σ k)))
    (hφC : ∀ a : k, φ (MvPolynomial.C a) = MvPolynomial.C a) :
    Proj.map φ hφ ≫ ProjSpace.toSpec k σ = ProjSpace.toSpec k σ := by
  rw [ProjSpace.toSpec, ← Category.assoc, Proj.map_toSpecZero, Category.assoc, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  apply Subtype.ext
  exact hφC a

theorem appLE_comp_apply {A B C : Scheme.{u}} (t : A ⟶ B) (g : B ⟶ C) (g' : A ⟶ C)
    (hg : t ≫ g = g') (U : C.Opens) (V' : B.Opens) (V : A.Opens) (e₁ : V' ≤ g ⁻¹ᵁ U)
    (e₂ : V ≤ t ⁻¹ᵁ V') (e₃ : V ≤ g' ⁻¹ᵁ U) (a : Γ(C, U)) :
    (t.appLE V' V e₂).hom ((g.appLE U V' e₁).hom a) = (g'.appLE U V e₃).hom a := by
  subst hg
  exact congrArg (fun m => m.hom a) (Scheme.Hom.appLE_comp_appLE t g U V' V e₁ e₂)

theorem chart_congr {k σ : Type u} [Field k] {X : Scheme.{u}} (g : X ⟶ ProjSpace k σ)
    (V : X.Opens) (x y z w : MvPolynomial σ k) (hxy : x = y) (hzw : z = w)
    (hx : x ∈ MvPolynomial.homogeneousSubmodule σ k 1)
    (hy : y ∈ MvPolynomial.homogeneousSubmodule σ k 1)
    (hz : z ∈ MvPolynomial.homogeneousSubmodule σ k (1 • 1))
    (hw : w ∈ MvPolynomial.homogeneousSubmodule σ k (1 • 1))
    (e₁ : V ≤ g ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule σ k) x)
    (e₂ : V ≤ g ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule σ k) y) :
    (g.appLE _ V e₁).hom ((Proj.awayToSection _ x).hom
      (HomogeneousLocalization.Away.mk _ hx 1 z hz)) =
    (g.appLE _ V e₂).hom ((Proj.awayToSection _ y).hom
      (HomogeneousLocalization.Away.mk _ hy 1 w hw)) := by
  subst hxy hzw
  rfl

end Helpers_lem_tzn1_lg_equivariant_embedding_segre_permutation
