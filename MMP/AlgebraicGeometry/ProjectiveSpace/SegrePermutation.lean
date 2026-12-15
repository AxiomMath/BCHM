module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.LinearSeries

/-!
# Permuting the factors of the Segre morphism

Let `S` be a finite set and let `(ℙ^ι_k)^S` be the fibre product over `Spec k` of copies
`ℙ^ι_k = Proj k[xᵢ : i ∈ ι]` indexed by `S`, with projections `pr_γ`. Put `Λ = S → ι` and
`ℙ^Λ_k = Proj k[y_I : I ∈ Λ]`, and for `I ∈ Λ` let `U_I = ⋂_γ pr_γ⁻¹ D₊(x_{I γ})`. A Segre
morphism is a `k`-morphism `s : (ℙ^ι_k)^S ⟶ ℙ^Λ_k` with `s⁻¹ D₊(y_I) = U_I` and
`s^*(y_K / y_I) = ∏_γ pr_γ^*(x_{K γ} / x_{I γ})` on `U_I`.

For a permutation `τ` of `S`, let `τ_*` be the automorphism of `(ℙ^ι_k)^S` with
`pr_γ ∘ τ_* = pr_{τ γ}`, and `φ_τ` the graded `k`-algebra automorphism `y_I ↦ y_{I ∘ τ⁻¹}` of
`k[y_I]`. Then `s ∘ τ_* = Proj(φ_τ) ∘ s`: both morphisms pull `D₊(y_I)` back to `U_{I ∘ τ⁻¹}`,
and on it both pull `y_K / y_I` back to `s^*(y_{K ∘ τ⁻¹} / y_{I ∘ τ⁻¹})`.

## Main results

* `perm_comp_segre_eq_segre_comp_proj_map`: `τ_* ≫ s = s ≫ Proj.map φ_τ`.

## Implementation notes

* Włodarczyk works over `ℂ` with `ι = {0, …, M}` and `S` nonempty. Here `k` is any field, `ι`
  any type and `S` any finite type; for `S` empty the fibre product is `Spec k`.
* `(ℙ^ι_k)^S` is the wide pullback `widePullback (Spec k) (fun _ : S => ℙ^ι_k) (fun _ => toSpec)`,
  with `pr_γ = WidePullback.π _ γ`.
* The section `x_j / x_i` of `D₊(xᵢ)` is the image under `Proj.awayToSection` of the degree-zero
  fraction `HomogeneousLocalization.Away.mk _ _ 1 (X j) _`, and the pullbacks to `U_I` are
  `Scheme.Hom.appLE`.
* The Segre morphism and the permutation automorphism `τ_*` are taken to be morphisms over `k`;
  for `τ_*` this is part of its construction as a morphism of fibre products.
* The graded automorphism `φ_τ` is characterised by its values on constants and on variables,
  together with the condition that makes `Proj.map φ_τ` defined.

## References

* [J. Włodarczyk, *Cobordant blow-ups*], arXiv:2203.03090
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MMP.Intersection

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace MMP.Mori

private theorem const_pullback {k σ : Type u} [Field k] {X : Scheme.{u}} (i : σ)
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

private theorem rho_resLE {k σ : Type u} [Field k] {X : Scheme.{u}} (i : σ)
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
private theorem ext_of_chart_aux {k σ : Type u} [Field k] {X : Scheme.{u}} (i : σ) (V : X.Opens)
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
private theorem ext_of_chart {k σ : Type u} [Field k] {X : Scheme.{u}} (f g : X ⟶ ProjSpace k σ)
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

private theorem mem_iInf_opens {P S : Type*} [TopologicalSpace P] [Finite S]
    (O : S → TopologicalSpace.Opens P) (x : P) : x ∈ ⨅ γ, O γ ↔ ∀ γ, x ∈ O γ := by
  rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_iInf]
  simp

private theorem mem_preimage_iff {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) (x : X) :
    x ∈ f ⁻¹ᵁ U ↔ f x ∈ U := Iff.rfl

open Stacks.AlgebraicGeometry.PolyChart in
/-- The basic opens `D₊(xᵢ)` cover `ℙ^σ_k`. -/
private theorem exists_mem_basicOpen_X {k σ : Type u} [Field k] (y : ProjSpace k σ) :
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
private theorem map_comp_toSpec {k σ : Type u} [Field k]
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

private theorem appLE_comp_apply {A B C : Scheme.{u}} (t : A ⟶ B) (g : B ⟶ C) (g' : A ⟶ C)
    (hg : t ≫ g = g') (U : C.Opens) (V' : B.Opens) (V : A.Opens) (e₁ : V' ≤ g ⁻¹ᵁ U)
    (e₂ : V ≤ t ⁻¹ᵁ V') (e₃ : V ≤ g' ⁻¹ᵁ U) (a : Γ(C, U)) :
    (t.appLE V' V e₂).hom ((g.appLE U V' e₁).hom a) = (g'.appLE U V e₃).hom a := by
  subst hg
  exact congrArg (fun m => m.hom a) (Scheme.Hom.appLE_comp_appLE t g U V' V e₁ e₂)

private theorem chart_congr {k σ : Type u} [Field k] {X : Scheme.{u}} (g : X ⟶ ProjSpace k σ)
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

/-- **Permuting the factors of the Segre morphism.** Let `S` be a finite type, `(ℙ^ι_k)^S` the
fibre product over `k` of copies of `ℙ^ι_k = Proj k[xᵢ]` with projections `pr_γ`, and
`s : (ℙ^ι_k)^S ⟶ ℙ^{S → ι}_k` a `k`-morphism with `s⁻¹ D₊(y_I) = U_I := ⋂_γ pr_γ⁻¹ D₊(x_{I γ})`
and `s^*(y_K / y_I) = ∏_γ pr_γ^*(x_{K γ} / x_{I γ})` on `U_I`. For a permutation `τ` of `S`, let
`t` be the `k`-endomorphism of `(ℙ^ι_k)^S` with `t ≫ pr_γ = pr_{τ γ}`, and `φ` the graded
`k`-algebra endomorphism `y_I ↦ y_{I ∘ τ⁻¹}` of `k[y_I : I ∈ S → ι]`. Then
`t ≫ s = s ≫ Proj.map φ`. -/
@[mmp "lem_tzn1_lg_equivariant_embedding_segre_permutation"]
public theorem perm_comp_segre_eq_segre_comp_proj_map {k : Type u} [Field k] {S ι : Type u}
    [Fintype S]
    (s : widePullback (Spec (.of k)) (fun _ : S => ProjSpace k ι) (fun _ => ProjSpace.toSpec k ι) ⟶
      ProjSpace k (S → ι))
    (hs₀ : s ≫ ProjSpace.toSpec k (S → ι) = WidePullback.base _)
    (hsU : ∀ I : S → ι,
      s ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (S → ι) k) (MvPolynomial.X I) =
        ⨅ γ, WidePullback.π (fun _ : S => ProjSpace.toSpec k ι) γ ⁻¹ᵁ
          Proj.basicOpen (MvPolynomial.homogeneousSubmodule ι k) (MvPolynomial.X (I γ)))
    (hs : ∀ I K : S → ι,
      (s.appLE _ _ (hsU I).ge).hom
          ((Proj.awayToSection _ (MvPolynomial.X I)).hom
            (HomogeneousLocalization.Away.mk _ (Stacks.AlgebraicGeometry.PolyChart.X_mem_one k I)
              1 (MvPolynomial.X K) (by simpa using MvPolynomial.isHomogeneous_X k K))) =
        ∏ γ, ((WidePullback.π (fun _ : S => ProjSpace.toSpec k ι) γ).appLE _ _
            (iInf_le (fun γ => WidePullback.π (fun _ : S => ProjSpace.toSpec k ι) γ ⁻¹ᵁ
              Proj.basicOpen (MvPolynomial.homogeneousSubmodule ι k)
                (MvPolynomial.X (I γ))) γ)).hom
          ((Proj.awayToSection _ (MvPolynomial.X (I γ))).hom
            (HomogeneousLocalization.Away.mk _
              (Stacks.AlgebraicGeometry.PolyChart.X_mem_one k (I γ))
              1 (MvPolynomial.X (K γ)) (by simpa using MvPolynomial.isHomogeneous_X k (K γ)))))
    (τ : Equiv.Perm S)
    (t : widePullback (Spec (.of k)) (fun _ : S => ProjSpace k ι) (fun _ => ProjSpace.toSpec k ι) ⟶
      widePullback (Spec (.of k)) (fun _ : S => ProjSpace k ι) (fun _ => ProjSpace.toSpec k ι))
    (ht₀ : t ≫ WidePullback.base _ = WidePullback.base _)
    (ht : ∀ γ, t ≫ WidePullback.π _ γ = WidePullback.π _ (τ γ))
    (φ : MvPolynomial.homogeneousSubmodule (S → ι) k →+*ᵍ
      MvPolynomial.homogeneousSubmodule (S → ι) k)
    (hφ : HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (S → ι) k) ≤
      HomogeneousIdeal.map φ
        (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (S → ι) k)))
    (hφC : ∀ a : k, φ (MvPolynomial.C a) = MvPolynomial.C a)
    (hφX : ∀ I : S → ι, φ (MvPolynomial.X I) = MvPolynomial.X (I ∘ τ.symm)) :
    t ≫ s = s ≫ Proj.map φ hφ := by
  classical
  have hpre₁ : ∀ I : S → ι, (t ≫ s) ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (S → ι) k) (MvPolynomial.X I) =
      ⨅ γ, WidePullback.π (fun _ : S => ProjSpace.toSpec k ι) γ ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule ι k) (MvPolynomial.X ((I ∘ τ.symm) γ)) := by
    intro I
    refine SetLike.ext fun x => ?_
    rw [Scheme.Hom.comp_preimage, hsU I]
    rw [mem_preimage_iff, mem_iInf_opens, mem_iInf_opens]
    have key : ∀ γ, WidePullback.π (fun _ : S => ProjSpace.toSpec k ι) γ (t x) =
        WidePullback.π (fun _ : S => ProjSpace.toSpec k ι) (τ γ) x := fun γ => by
      rw [← Scheme.Hom.comp_apply, ht γ]
    simp only [mem_preimage_iff, key]
    constructor
    · intro h γ'
      simpa using h (τ.symm γ')
    · intro h γ
      simpa using h (τ γ)
  have hpre₂ : ∀ I : S → ι, (s ≫ Proj.map φ hφ) ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (S → ι) k) (MvPolynomial.X I) =
      ⨅ γ, WidePullback.π (fun _ : S => ProjSpace.toSpec k ι) γ ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule ι k) (MvPolynomial.X ((I ∘ τ.symm) γ)) := by
    intro I
    rw [Scheme.Hom.comp_preimage, Proj.map_preimage_basicOpen, hφX I, hsU (I ∘ τ.symm)]
  refine Scheme.hom_ext_of_forall _ _ fun x => ?_
  obtain ⟨I, hI⟩ := exists_mem_basicOpen_X ((t ≫ s) x)
  refine ⟨⨅ γ, WidePullback.π (fun _ : S => ProjSpace.toSpec k ι) γ ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule ι k) (MvPolynomial.X ((I ∘ τ.symm) γ)),
    by rw [← hpre₁ I]; exact hI, ?_⟩
  refine ext_of_chart (t ≫ s) (s ≫ Proj.map φ hφ) I _ (hpre₁ I).ge (hpre₂ I).ge ?_ ?_
  · simp only [Category.assoc, hs₀, ht₀, map_comp_toSpec φ hφ hφC]
  · intro K
    have hi : (MvPolynomial.X I : MvPolynomial (S → ι) k) ∈
        MvPolynomial.homogeneousSubmodule (S → ι) k 1 :=
      Stacks.AlgebraicGeometry.PolyChart.X_mem_one k I
    have e₂ : (⨅ γ, WidePullback.π (fun _ : S => ProjSpace.toSpec k ι) γ ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule ι k)
          (MvPolynomial.X ((I ∘ τ.symm) γ))) ≤
        t ⁻¹ᵁ (⨅ γ, WidePullback.π (fun _ : S => ProjSpace.toSpec k ι) γ ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule ι k) (MvPolynomial.X (I γ))) := by
      have := (hpre₁ I).ge
      rwa [Scheme.Hom.comp_preimage, hsU I] at this
    have eπ : ∀ γ, (⨅ γ, WidePullback.π (fun _ : S => ProjSpace.toSpec k ι) γ ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule ι k)
          (MvPolynomial.X ((I ∘ τ.symm) γ))) ≤
        WidePullback.π (fun _ : S => ProjSpace.toSpec k ι) (τ γ) ⁻¹ᵁ
          Proj.basicOpen (MvPolynomial.homogeneousSubmodule ι k) (MvPolynomial.X (I γ)) := by
      intro γ x hx
      rw [← ht γ]
      exact iInf_le (fun γ => WidePullback.π (fun _ : S => ProjSpace.toSpec k ι) γ ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule ι k) (MvPolynomial.X (I γ))) γ (e₂ hx)
    have e₁ : Proj.basicOpen (MvPolynomial.homogeneousSubmodule (S → ι) k)
          (φ (MvPolynomial.X I)) ≤
        Proj.map φ hφ ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (S → ι) k)
          (MvPolynomial.X I) :=
      (Proj.map_preimage_basicOpen φ hφ (MvPolynomial.X I)).ge
    have e₂' : (⨅ γ, WidePullback.π (fun _ : S => ProjSpace.toSpec k ι) γ ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule ι k)
          (MvPolynomial.X ((I ∘ τ.symm) γ))) ≤
        s ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (S → ι) k)
          (φ (MvPolynomial.X I)) := by
      rw [hφX I, hsU (I ∘ τ.symm)]
    have hmap : ((Proj.map φ hφ).appLE _ _ e₁).hom
        ((Proj.awayToSection _ (MvPolynomial.X I)).hom
          (HomogeneousLocalization.Away.mk _ hi 1 (MvPolynomial.X K)
            (by simpa using MvPolynomial.isHomogeneous_X k K))) =
        (Proj.awayToSection _ (φ (MvPolynomial.X I))).hom
          (HomogeneousLocalization.Away.map φ (MvPolynomial.X I)
            (HomogeneousLocalization.Away.mk _ hi 1 (MvPolynomial.X K)
              (by simpa using MvPolynomial.isHomogeneous_X k K))) :=
      congrArg (fun m => m.hom (HomogeneousLocalization.Away.mk _ hi 1 (MvPolynomial.X K)
            (by simpa using MvPolynomial.isHomogeneous_X k K)))
        (Proj.awayToSection_comp_appLE φ hφ hi)
    rw [← appLE_comp_apply t s (t ≫ s) rfl _ _ _ (hsU I).ge e₂ (hpre₁ I).ge, hs I K, map_prod,
      ← appLE_comp_apply s (Proj.map φ hφ) (s ≫ Proj.map φ hφ) rfl _ _ _ e₁ e₂' (hpre₂ I).ge,
      hmap, HomogeneousLocalization.Away.map_mk]
    refine Eq.trans ?_ (chart_congr s _ (φ (MvPolynomial.X I)) (MvPolynomial.X (I ∘ τ.symm))
      (φ (MvPolynomial.X K)) (MvPolynomial.X (K ∘ τ.symm)) (hφX I) (hφX K) _
      (Stacks.AlgebraicGeometry.PolyChart.X_mem_one k (I ∘ τ.symm)) _
      (by simpa using MvPolynomial.isHomogeneous_X k (K ∘ τ.symm)) e₂' (hsU (I ∘ τ.symm)).ge).symm
    rw [hs (I ∘ τ.symm) (K ∘ τ.symm)]
    refine (Finset.prod_congr rfl fun γ _ => ?_).trans (Equiv.prod_comp τ _)
    rw [appLE_comp_apply t (WidePullback.π (fun _ : S => ProjSpace.toSpec k ι) γ)
      (WidePullback.π (fun _ : S => ProjSpace.toSpec k ι) (τ γ)) (ht γ) _ _ _ _ _ (eπ γ)]
    exact chart_congr (WidePullback.π (fun _ : S => ProjSpace.toSpec k ι) (τ γ)) _
      (MvPolynomial.X (I γ)) (MvPolynomial.X ((I ∘ τ.symm) (τ γ))) (MvPolynomial.X (K γ))
      (MvPolynomial.X ((K ∘ τ.symm) (τ γ))) (by simp) (by simp) _ _ _ _ _ _

end MMP.Mori
