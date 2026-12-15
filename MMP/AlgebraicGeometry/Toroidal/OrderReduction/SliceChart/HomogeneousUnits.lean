module
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Defs

/-!
# Homogeneous units on stable subschemes of cobordant blow-ups

Let `k` be a field, `W` a `k`-scheme with structure morphism `p : W ⟶ Spec k`, `K ⊆ 𝒪_W` an ideal
sheaf and `d` a natural number. Let `σ : W' → W` be the cobordant blow-up of `W` along
`J = K^{1/d}` (`IsCobordantBlowup`): for the Rees algebra `A(J)` of `J`, it is the complement
in `Spec_W A(J)` of the vertex `V(A(J)_{>0} · A(J))`, with its action of `𝔾ₘ = Spec k[T, T⁻¹]`.
Let `λ = T` be the coordinate of `𝔾ₘ`. Let `Y` be a `k`-scheme with an action of `𝔾ₘ` and a
`𝔾ₘ`-equivariant morphism `ι : Y → W'`, for instance a `𝔾ₘ`-stable closed subscheme of `W'`. Then
`Y` is covered by `𝔾ₘ`-equivariant étale morphisms `ε_β : O_β → Y` such that each `O_β` carries a
unit `h_β` which is homogeneous of positive weight `e_β`: `act^* h_β = λ^{e_β} · pr^* h_β`, where
`act, pr : 𝔾ₘ × O_β → O_β` are the action and the second projection.

Write `A(J) = ⨁_{e ∈ ℤ} J_e s^{-e}`, where `J_e ⊆ 𝒪_W` is the degree-`e` ideal of `J` and `s` is
an indeterminate of degree `-1`. On `W'` the opens where a homogeneous element `g s^{-e}` of
positive degree `e` of `A(J)` is invertible are `𝔾ₘ`-stable, carry the unit `g s^{-e}` of weight
`e`, and cover `W'`, since `W'` is the complement of the vertex. Their base changes along `ι` are
the required `O_β`.

## Main results

* `IsCobordantBlowup.exists_etale_cover_homogeneous_units`: a `𝔾ₘ`-scheme over the cobordant
  blow-up is covered by equivariant étale maps from `𝔾ₘ`-schemes with homogeneous units of positive
  weight.

## Implementation notes

* A `𝔾ₘ`-stable closed subscheme `Y ⊆ W'` with its induced action is encoded as a `k`-scheme `Y`
  with an action of `𝔾ₘ` and a morphism `ι : Y → W'` which is equivariant,
  `(𝔾ₘ ◁ ι) ≫ act_{W'} = act_Y ≫ ι`, where `act_Y` and `act_{W'}` are the actions of `𝔾ₘ` on `Y`
  and `W'`. The statement is made for every such equivariant `ι`; that `ι` is a closed immersion is
  not used.
* [wlodarczyk2020] assumes that `J` is a centre on a scheme log smooth over a base. The cover is
  built from the homogeneous elements of positive degree of the Rees algebra, which cover the
  complement of the vertex for any `K` and `d`, so these hypotheses are not needed.
* Each `O_β` is a `k`-scheme through `ε_β ≫ ι ≫ σ ≫ p`, and its action is a
  `CategoryTheory.ModObj` structure for it; equivariance of `ε_β` is the equation
  `(𝔾ₘ ◁ ε_β) ≫ act_Y = act_{O_β} ≫ ε_β`. The coordinate `λ^e` on `𝔾ₘ × O_β` is the pullback along
  the first projection of `T e ∈ k[T, T⁻¹] = Γ(𝔾ₘ)` (`LaurentPolynomial.T`), as in
  `IsCobordantBlowup`.
* Joint surjectivity is stated on the underlying points.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal
  compactification*][wlodarczyk2020]
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- A module structure restricts along a monomorphism that the action preserves. -/
private abbrev modObjOfMono {C : Type*} [Category C] [MonoidalCategory C] {M X X' : C} [MonObj M]
    [ModObj M X] (f : X' ⟶ X) [Mono f] (s : M ⊗ X' ⟶ X')
    (hs : s ≫ f = (M ◁ f) ≫ ModObj.smul (M := M) (X := X)) : ModObj M X' where
  smul := s
  one_smul := by
    rw [← cancel_mono f]
    simp only [Category.assoc, hs]
    simp
    rw [← whisker_exchange_assoc]
    simp
  mul_smul := by
    rw [← cancel_mono f]
    have h2 : MonObj.mul ▷ X ≫ (ModObj.smul (M := M) (X := X)) =
        (α_ M M X).hom ≫ M ◁ (ModObj.smul (M := M) (X := X)) ≫
          (ModObj.smul (M := M) (X := X)) := ModObj.mul_smul (M := M) X
    simp only [Category.assoc, hs]
    simp
    rw [← whisker_exchange_assoc, h2, associator_naturality_right_assoc,
      ← whiskerLeft_comp_assoc, ← hs]
    simp
    rw [hs]

/-- The action of a monoid object restricts to an open subscheme of the module that is stable
under it. -/
private theorem exists_modObj_restrict {S : Scheme.{u}} {G Y₀ W₀ : Over S} [MonObj G]
    [ModObj G Y₀] [ModObj G W₀] (ι : Y₀ ⟶ W₀)
    (hι : (G ◁ ι) ≫ ModObj.smul (M := G) (X := W₀) = ModObj.smul (M := G) (X := Y₀) ≫ ι)
    (V : W₀.left.Opens)
    (hV : ∀ w : (G ⊗ W₀).left, ((ModObj.smul (M := G) (X := W₀)).left.base w ∈ V ↔
      (snd G W₀).left.base w ∈ V)) :
    ∃ act : ModObj G (Over.mk ((ι.left ⁻¹ᵁ V).ι ≫ Y₀.hom)),
      (G ◁ (Over.homMk (U := Over.mk ((ι.left ⁻¹ᵁ V).ι ≫ Y₀.hom)) (V := Y₀) (ι.left ⁻¹ᵁ V).ι)) ≫
          ModObj.smul (M := G) (X := Y₀) =
        act.smul ≫ Over.homMk (U := Over.mk ((ι.left ⁻¹ᵁ V).ι ≫ Y₀.hom)) (V := Y₀)
          (ι.left ⁻¹ᵁ V).ι := by
  set f : Over.mk ((ι.left ⁻¹ᵁ V).ι ≫ Y₀.hom) ⟶ Y₀ := Over.homMk (ι.left ⁻¹ᵁ V).ι
  haveI : Mono f := Over.mono_of_mono_left f
  have hrange : Set.range ((G ◁ f) ≫ ModObj.smul (M := G) (X := Y₀)).left.base ⊆
      Set.range (ι.left ⁻¹ᵁ V).ι.base := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    have h1' : ((G ◁ f) ≫ ModObj.smul (M := G) (X := Y₀)) ≫ ι =
        (G ◁ (f ≫ ι)) ≫ ModObj.smul (M := G) (X := W₀) := by
      rw [Category.assoc, ← hι, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
    have h1 := congrArg (·.left) h1'
    have h2 : (G ◁ (f ≫ ι)) ≫ snd G W₀ = snd G _ ≫ (f ≫ ι) := whiskerLeft_snd _ _
    have h3 := congrArg (·.left) h2
    have h4 := congrArg (fun φ => φ.base z) h1
    have h5 := congrArg (fun φ => φ.base z) h3
    simp only [Over.comp_left, Scheme.Hom.comp_base, TopCat.comp_app] at h4 h5
    show ι.left.base (((G ◁ f) ≫ ModObj.smul (M := G) (X := Y₀)).left.base z) ∈ V
    simp only [Over.comp_left, Scheme.Hom.comp_base, TopCat.comp_app]
    rw [h4, hV, h5]
    exact ((snd G (Over.mk ((ι.left ⁻¹ᵁ V).ι ≫ Y₀.hom))).left.base z).property
  have hfac := IsOpenImmersion.lift_fac (ι.left ⁻¹ᵁ V).ι
    ((G ◁ f) ≫ ModObj.smul (M := G) (X := Y₀)).left hrange
  have hw : IsOpenImmersion.lift (ι.left ⁻¹ᵁ V).ι
      ((G ◁ f) ≫ ModObj.smul (M := G) (X := Y₀)).left hrange ≫
        (Over.mk ((ι.left ⁻¹ᵁ V).ι ≫ Y₀.hom)).hom =
      (G ⊗ Over.mk ((ι.left ⁻¹ᵁ V).ι ≫ Y₀.hom)).hom := by
    have h6 := Over.w ((G ◁ f) ≫ ModObj.smul (M := G) (X := Y₀))
    have h7 := congrArg (· ≫ Y₀.hom) hfac
    simp only [Category.assoc] at h7
    exact h7.trans h6
  let s : G ⊗ Over.mk ((ι.left ⁻¹ᵁ V).ι ≫ Y₀.hom) ⟶ Over.mk ((ι.left ⁻¹ᵁ V).ι ≫ Y₀.hom) :=
    Over.homMk (IsOpenImmersion.lift (ι.left ⁻¹ᵁ V).ι
      ((G ◁ f) ≫ ModObj.smul (M := G) (X := Y₀)).left hrange) hw
  have hs : s ≫ f = (G ◁ f) ≫ ModObj.smul (M := G) (X := Y₀) :=
    Over.OverMorphism.ext hfac
  exact ⟨modObjOfMono f s hs, hs.symm⟩

private theorem appLE_top_eq' {Z O : Scheme.{u}} (g : Z ⟶ O) :
    g.appLE ⊤ ⊤ (fun _ _ => trivial) = g.appTop :=
  Scheme.Hom.appLE_eq_app g

private theorem appTop_appLE' {Z O W : Scheme.{u}} (g : Z ⟶ O) (f : O ⟶ W) (U : W.Opens)
    (e : ⊤ ≤ f ⁻¹ᵁ U) (e' : ⊤ ≤ (g ≫ f) ⁻¹ᵁ U) (x : Γ(W, U)) :
    g.appTop (f.appLE U ⊤ e x) = (g ≫ f).appLE U ⊤ e' x := by
  have h := Scheme.Hom.appLE_comp_appLE g f U ⊤ ⊤ e (fun _ _ => trivial)
  rw [appLE_top_eq'] at h
  exact congrArg (fun φ => φ.hom x) h.symm ▸ rfl

/-- The weight computation: pulling back a section with `a^* y = χ · pr^* y` along a family of
maps landing in the domain of `y`. -/
private theorem weight_aux {Z O W G' Gs : Scheme.{u}} (act q : Z ⟶ O) (fO : Z ⟶ Gs) (θ : O ⟶ W)
    (ψ : Z ⟶ G') (a pr : G' ⟶ W) (fG : G' ⟶ Gs)
    (h1 : act ≫ θ = ψ ≫ a) (h2 : q ≫ θ = ψ ≫ pr) (h3 : fO = ψ ≫ fG)
    (Ω₀ : W.Opens) (hθ : ⊤ ≤ θ ⁻¹ᵁ Ω₀) (y : Γ(W, Ω₀)) (c : Γ(Gs, ⊤))
    (hrel : (a.app Ω₀ y |_ (a ⁻¹ᵁ Ω₀ ⊓ pr ⁻¹ᵁ Ω₀)) =
      (fG.appTop c |_ (a ⁻¹ᵁ Ω₀ ⊓ pr ⁻¹ᵁ Ω₀)) * (pr.app Ω₀ y |_ (a ⁻¹ᵁ Ω₀ ⊓ pr ⁻¹ᵁ Ω₀))) :
    act.appTop (θ.appLE Ω₀ ⊤ hθ y) = fO.appTop c * q.appTop (θ.appLE Ω₀ ⊤ hθ y) := by
  have key : ∀ (f g : Z ⟶ W) (e : f = g) (U : W.Opens) (V : Z.Opens) (e1 : V ≤ f ⁻¹ᵁ U)
      (e2 : V ≤ g ⁻¹ᵁ U), f.appLE U V e1 = g.appLE U V e2 := by
    intro f g e; subst e; intros; rfl
  subst h3
  set Ω := a ⁻¹ᵁ Ω₀ ⊓ pr ⁻¹ᵁ Ω₀
  have hθ' : ∀ x, θ.base x ∈ Ω₀ := fun x => hθ (trivial : x ∈ (⊤ : O.Opens))
  have hψa : ∀ z, a.base (ψ.base z) ∈ Ω₀ := by
    intro z
    have := congrArg (fun φ => φ.base z) h1
    simp only [Scheme.Hom.comp_base, TopCat.comp_app] at this
    rw [← this]; exact hθ' _
  have hψpr : ∀ z, pr.base (ψ.base z) ∈ Ω₀ := by
    intro z
    have := congrArg (fun φ => φ.base z) h2
    simp only [Scheme.Hom.comp_base, TopCat.comp_app] at this
    rw [← this]; exact hθ' _
  have hψ : ⊤ ≤ ψ ⁻¹ᵁ Ω := fun z _ => ⟨hψa z, hψpr z⟩
  have e1 : act.appTop (θ.appLE Ω₀ ⊤ hθ y) =
      ψ.appLE Ω ⊤ hψ (a.appLE Ω₀ Ω inf_le_left y) := by
    have hh : ⊤ ≤ (act ≫ θ) ⁻¹ᵁ Ω₀ := fun z _ => hθ' _
    rw [appTop_appLE' act θ Ω₀ hθ hh y]
    rw [key _ (ψ ≫ a) h1 Ω₀ ⊤ hh (fun z _ => hψa z)]
    rw [← Scheme.Hom.appLE_comp_appLE ψ a Ω₀ Ω ⊤ inf_le_left hψ]
    rfl
  have e2 : q.appTop (θ.appLE Ω₀ ⊤ hθ y) =
      ψ.appLE Ω ⊤ hψ (pr.appLE Ω₀ Ω inf_le_right y) := by
    have hh : ⊤ ≤ (q ≫ θ) ⁻¹ᵁ Ω₀ := fun z _ => hθ' _
    rw [appTop_appLE' q θ Ω₀ hθ hh y]
    rw [key _ (ψ ≫ pr) h2 Ω₀ ⊤ hh (fun z _ => hψpr z)]
    rw [← Scheme.Hom.appLE_comp_appLE ψ pr Ω₀ Ω ⊤ inf_le_right hψ]
    rfl
  have e3 : (ψ ≫ fG).appTop c = ψ.appLE Ω ⊤ hψ (fG.appLE ⊤ Ω (fun _ _ => trivial) c) := by
    rw [← appLE_top_eq', ← Scheme.Hom.appLE_comp_appLE ψ fG ⊤ Ω ⊤ (fun _ _ => trivial) hψ]
    rfl
  rw [e1, e2, e3]
  have := hrel
  change a.appLE Ω₀ Ω inf_le_left y =
    fG.appLE ⊤ Ω (fun _ _ => trivial) c * pr.appLE Ω₀ Ω inf_le_right y at this
  rw [this, map_mul]

/-- The open set where a section `y` over `Ω₀` is invertible is stable when `a⁻¹ Ω₀ = pr⁻¹ Ω₀` and
`a^* y = χ · pr^* y` for a unit `χ`. -/
private theorem stab_aux {W G' : Scheme.{u}} (a pr : G' ⟶ W) (Ω₀ : W.Opens)
    (hΩ : a ⁻¹ᵁ Ω₀ = pr ⁻¹ᵁ Ω₀) (y : Γ(W, Ω₀)) (χ : Γ(G', ⊤)) (hχ : IsUnit χ)
    (hrel : (a.app Ω₀ y |_ (a ⁻¹ᵁ Ω₀ ⊓ pr ⁻¹ᵁ Ω₀)) =
      (χ |_ (a ⁻¹ᵁ Ω₀ ⊓ pr ⁻¹ᵁ Ω₀)) * (pr.app Ω₀ y |_ (a ⁻¹ᵁ Ω₀ ⊓ pr ⁻¹ᵁ Ω₀))) (w : G') :
    a.base w ∈ W.basicOpen y ↔ pr.base w ∈ W.basicOpen y := by
  have rres : ∀ {U V : G'.Opens} (f : Γ(G', U)) (h : V ≤ U),
      G'.basicOpen (f |_ V) = V ⊓ G'.basicOpen f := fun f h => Scheme.basicOpen_res _ _ _
  have hχ' : IsUnit (χ |_ (a ⁻¹ᵁ Ω₀ ⊓ pr ⁻¹ᵁ Ω₀)) := hχ.map _
  have hb := congrArg (G'.basicOpen) hrel
  rw [rres, Scheme.basicOpen_mul, Scheme.basicOpen_of_isUnit _ hχ', rres] at hb
  have h1 : w ∈ a ⁻¹ᵁ (W.basicOpen y) ↔ w ∈ G'.basicOpen (a.app Ω₀ y) := by
    rw [Scheme.preimage_basicOpen]
  have h2 : w ∈ pr ⁻¹ᵁ (W.basicOpen y) ↔ w ∈ G'.basicOpen (pr.app Ω₀ y) := by
    rw [Scheme.preimage_basicOpen]
  show w ∈ a ⁻¹ᵁ (W.basicOpen y) ↔ w ∈ pr ⁻¹ᵁ (W.basicOpen y)
  rw [h1, h2]
  have hbw := SetLike.ext_iff.mp hb w
  simp only [TopologicalSpace.Opens.mem_inf] at hbw
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hwa : w ∈ a ⁻¹ᵁ Ω₀ := Scheme.basicOpen_le _ _ h
    have hwp : w ∈ pr ⁻¹ᵁ Ω₀ := hΩ ▸ hwa
    exact (hbw.mp ⟨⟨hwa, hwp⟩, h⟩).2.2
  · have hwp : w ∈ pr ⁻¹ᵁ Ω₀ := Scheme.basicOpen_le _ _ h
    have hwa : w ∈ a ⁻¹ᵁ Ω₀ := hΩ ▸ hwp
    exact (hbw.mpr ⟨⟨hwa, hwp⟩, ⟨hwa, hwp⟩, h⟩).2

private theorem coeff_C_mul_T {R : Type*} [CommRing R] (k : ℤ) (r : R) :
    (C r * T k : R[T;T⁻¹]).coeff = Finsupp.single k r := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]

private theorem coeff_zero_of_mem_span {R : Type*} [CommRing R] (m : R[T;T⁻¹])
    (hm : m ∈ Submodule.span R (T '' Set.Iio (0 : ℤ))) (n : ℤ) (hn : 0 ≤ n) :
    m.coeff n = 0 := by
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    have := coeff_C_mul_T (R := R) k 1
    rw [map_one, one_mul] at this
    rw [this, Finsupp.single_apply, if_neg]
    have : k < 0 := hk
    omega
  | zero => simp
  | add x y _ _ hx hy => simp [AddMonoidAlgebra.coeff_add, hx, hy]
  | smul a x _ hx =>
    rw [AddMonoidAlgebra.coeff_smul]
    simp [hx]

private theorem sum_monomials {R : Type*} [CommRing R] (f : R[T;T⁻¹]) :
    f = ∑ n ∈ f.coeff.support, C (f.coeff n) * T n := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_single f]
  rw [Finsupp.sum]
  simp [LaurentPolynomial.single_eq_C_mul_T]

/-- If an element of the vertex ideal is not in a prime of the algebra generated by a
coefficientwise submodule `P`, then some monomial of negative degree of `P` is not in it. -/
private theorem vertex_aux {R : Type*} [CommRing R] (P : Submodule R R[T;T⁻¹])
    (hP : ∀ f ∈ P, ∀ n, C (f.coeff n) * T n ∈ P) (A : Subalgebra R R[T;T⁻¹])
    (hPA : (P : Set R[T;T⁻¹]) ⊆ A) (𝔭 : Ideal A) (v : A)
    (hv : (v : R[T;T⁻¹]) ∈ (P ⊓ Submodule.span R (T '' Set.Iio (0 : ℤ))) * P)
    (hv𝔭 : v ∉ 𝔭) :
    ∃ (n : ℤ) (g : R) (h : C g * T n ∈ P), n < 0 ∧ (⟨C g * T n, hPA h⟩ : A) ∉ 𝔭 := by
  by_contra H
  simp only [not_exists, not_and, not_not] at H
  apply hv𝔭
  have key : ∀ z ∈ (P ⊓ Submodule.span R (T '' Set.Iio (0 : ℤ))) * P,
      ∃ hz : z ∈ A, (⟨z, hz⟩ : A) ∈ 𝔭 := by
    intro z hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro m hm n hn
      have hm' : (⟨m, hPA hm.1⟩ : A) ∈ 𝔭 := by
        have hsum := sum_monomials m
        have : (⟨m, hPA hm.1⟩ : A) = ∑ k ∈ m.coeff.support,
            (⟨C (m.coeff k) * T k, hPA (hP m hm.1 k)⟩ : A) := by
          apply Subtype.ext
          rw [AddSubmonoidClass.coe_finset_sum]
          exact hsum
        rw [this]
        refine Ideal.sum_mem _ fun k hk => ?_
        have hk0 : k < 0 := by
          by_contra hk0
          have := coeff_zero_of_mem_span m hm.2 k (not_lt.mp hk0)
          simp [Finsupp.mem_support_iff] at hk
          exact hk this
        exact H k _ (hP m hm.1 k) hk0
      have hmn : m * n ∈ A := A.mul_mem (hPA hm.1) (hPA hn)
      refine ⟨hmn, ?_⟩
      have : (⟨m * n, hmn⟩ : A) = ⟨m, hPA hm.1⟩ * ⟨n, hPA hn⟩ := rfl
      rw [this]
      exact Ideal.mul_mem_right _ _ hm'
    · rintro x y ⟨hx, hx𝔭⟩ ⟨hy, hy𝔭⟩
      refine ⟨A.add_mem hx hy, ?_⟩
      have : (⟨x + y, A.add_mem hx hy⟩ : A) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [this]
      exact Ideal.add_mem _ hx𝔭 hy𝔭
  exact (key _ hv).elim fun _ h => h

private theorem rees_monomial_mem {X : Scheme.{u}} (K : X.IdealSheafData) (d : ℕ)
    (U : X.affineOpens) (f : Γ(X, U)[T;T⁻¹]) (hf : f ∈ weightedReesAlgebra K d U) (n : ℤ) :
    C (f.coeff n) * T n ∈ weightedReesAlgebra K d U := by
  intro e
  rw [coeff_C_mul_T, Finsupp.single_apply]
  split_ifs with h
  · subst h; exact hf e
  · exact Ideal.zero_mem _

private theorem unit_aux {O W : Scheme.{u}} (θ : O ⟶ W) (Ω₀ : W.Opens) (hθ : ⊤ ≤ θ ⁻¹ᵁ Ω₀)
    (y : Γ(W, Ω₀)) (hy : ∀ x, θ.base x ∈ W.basicOpen y) :
    IsUnit (θ.appLE Ω₀ ⊤ hθ y) := by
  have hy' : ⊤ ≤ θ ⁻¹ᵁ (W.basicOpen y) := fun x _ => hy x
  have h0 := Scheme.Hom.map_appLE θ hy' (homOfLE (Scheme.basicOpen_le W y)).op
  have hu : IsUnit (W.presheaf.map (homOfLE (Scheme.basicOpen_le W y)).op y) :=
    RingedSpace.isUnit_res_basicOpen _ y
  have h3 := hu.map (θ.appLE (W.basicOpen y) ⊤ hy').hom
  have h4 := congrArg (fun φ => φ.hom y) h0
  simp only [CommRingCat.comp_apply] at h4
  rwa [h4] at h3

private theorem mem_basicOpen_toScheme_ι {X : Scheme.{u}} (Ω : X.Opens) (z : Γ(Ω.toScheme, ⊤))
    (u : Ω.toScheme) (hu : u ∈ Ω.toScheme.basicOpen z) :
    Ω.ι.base u ∈ X.basicOpen (Ω.topIso.hom z) := by
  have h := Scheme.Opens.ι_image_basicOpen' Ω z
  have h2 : Ω.ι.base u ∈ Ω.ι ''ᵁ Ω.toScheme.basicOpen z := ⟨u, hu, rfl⟩
  rwa [h] at h2

/-- The subalgebra `A(J)(U)` of the Laurent polynomials generated by the Rees algebra. -/
private noncomputable abbrev reesSub {X : Scheme.{u}} (K : X.IdealSheafData) (d : ℕ)
    (U : X.affineOpens) :
    Subalgebra Γ(X, U) Γ(X, U)[T;T⁻¹] :=
  Algebra.adjoin Γ(X, U) (weightedReesAlgebra K d U : Set Γ(X, U)[T;T⁻¹])

/-- A point of the blow-up over `U` lies in the locus where some monomial of positive degree of the
Rees algebra is invertible. -/
private theorem exists_mem_basicOpen {W W' : Scheme.{u}} (K : W.IdealSheafData) (d : ℕ)
    (σ : W' ⟶ W) (U : W.affineOpens)
    (j : (σ ⁻¹ᵁ U).toScheme ⟶ Spec (.of (reesSub K d U)))
    [IsOpenImmersion j]
    (hrange : (j.opensRange : Set (Spec (.of (reesSub K d U)))) =
      ((Spec (.of (reesSub K d U))).zeroLocus (U := ⊤)
        ((Scheme.ΓSpecIso (.of (reesSub K d U))).inv ''
          {x | ↑x ∈ weightedReesVertexIdeal K d U}))ᶜ)
    (w : W') (hw : w ∈ σ ⁻¹ᵁ U) :
    ∃ (e : ℕ) (g : Γ(W, U)) (hmem : C g * T (-(e : ℤ)) ∈ weightedReesAlgebra K d U), 0 < e ∧
      w ∈ W'.basicOpen ((σ ⁻¹ᵁ U).topIso.hom (j.appTop ((Scheme.ΓSpecIso _).inv
        ⟨C g * T (-(e : ℤ)), Algebra.subset_adjoin hmem⟩))) := by
  let u : (σ ⁻¹ᵁ U).toScheme := ⟨w, hw⟩
  have hu : j.base u ∈ (j.opensRange : Set (Spec (.of (reesSub K d U)))) := ⟨u, rfl⟩
  rw [hrange] at hu
  simp only [Set.mem_compl_iff, SetLike.mem_coe, Scheme.mem_zeroLocus_iff, not_forall,
    not_not] at hu
  obtain ⟨f, ⟨v, hv, rfl⟩, hf⟩ := hu
  rw [basicOpen_eq_of_affine] at hf
  have hf : v ∉ (j.base u).asIdeal := (PrimeSpectrum.mem_basicOpen v (j.base u)).mp hf
  obtain ⟨n, g, hmem, hn, hnot⟩ := vertex_aux (weightedReesAlgebra K d U)
    (rees_monomial_mem K d U) (reesSub K d U) Algebra.subset_adjoin (j.base u).asIdeal v hv hf
  obtain ⟨e, rfl⟩ : ∃ e : ℕ, n = -(e : ℤ) := ⟨(-n).toNat, by omega⟩
  refine ⟨e, g, hmem, by omega, ?_⟩
  apply mem_basicOpen_toScheme_ι (σ ⁻¹ᵁ U) _ u
  have h1 : j.base u ∈ (Spec (.of (reesSub K d U))).basicOpen
      ((Scheme.ΓSpecIso (.of (reesSub K d U))).inv
        ⟨C g * T (-(e : ℤ)), Algebra.subset_adjoin hmem⟩) := by
    rw [basicOpen_eq_of_affine]
    exact (PrimeSpectrum.mem_basicOpen _ (j.base u)).mpr hnot
  have h2 := Scheme.preimage_basicOpen j ((Scheme.ΓSpecIso (.of (reesSub K d U))).inv
      ⟨C g * T (-(e : ℤ)), Algebra.subset_adjoin hmem⟩)
  have h3 : u ∈ (TopologicalSpace.Opens.map j.base).obj ((Spec (.of (reesSub K d U))).basicOpen
      ((Scheme.ΓSpecIso (.of (reesSub K d U))).inv
        ⟨C g * T (-(e : ℤ)), Algebra.subset_adjoin hmem⟩)) := h1
  rwa [h2] at h3

/-- The index type of the cover: an affine open `U` of `W` and a monomial `g s^{-e}` of positive
degree `e` of the Rees algebra over `U`. -/
private def HomIdx {X : Scheme.{u}} (K : X.IdealSheafData) (d : ℕ) : Type u :=
  {b : (Σ U : X.affineOpens, Σ _ : ℕ, Γ(X, U)) //
    0 < b.2.1 ∧ C b.2.2 * T (-(b.2.1 : ℤ)) ∈ weightedReesAlgebra K d b.1}

/-- **Homogeneous units on `𝔾ₘ`-schemes over a cobordant blow-up.** Let `σ : W' ⟶ W` with
exceptional coordinate `s` be the cobordant blow-up of `W` along `K^{1/d}`, with its action of
`𝔾ₘ = Spec k[T, T⁻¹]`, and let `ι : Y ⟶ W'` be a `𝔾ₘ`-equivariant morphism from a `k`-scheme `Y`
with an action of `𝔾ₘ` (e.g. a `𝔾ₘ`-stable closed subscheme). Then there are a family of
`k`-schemes `O β` with actions of `𝔾ₘ`, `𝔾ₘ`-equivariant étale morphisms `ε β : O β ⟶ Y`, integers
`e β ≥ 1` and units `h β` of `Γ(O β, ⊤)` with `act^* (h β) = λ^{e β} · pr^* (h β)` on
`𝔾ₘ × O β`, such that the `ε β` are jointly surjective. -/
@[mmp "lem_tzn1_al_slices_exist_homogeneous_units"]
public theorem IsCobordantBlowup.exists_etale_cover_homogeneous_units
    {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p : W ⟶ Spec (.of k)} {K : W.IdealSheafData} {d : ℕ} {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]
    (hσ : IsCobordantBlowup p K d σ s)
    {Y : Scheme.{u}} (ι : Y ⟶ W')
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (ι ≫ σ ≫ p))]
    (hι : (((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ◁
        Over.homMk (U := Over.mk (ι ≫ σ ≫ p)) (V := Over.mk (σ ≫ p)) ι) ≫
        ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (X := Over.mk (σ ≫ p)) =
      ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (X := Over.mk (ι ≫ σ ≫ p)) ≫
        Over.homMk (U := Over.mk (ι ≫ σ ≫ p)) (V := Over.mk (σ ≫ p)) ι) :
    ∃ (ℬ : Type u) (O : ℬ → Scheme.{u}) (ε : ∀ β, O β ⟶ Y)
      (act : ∀ β, ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Over.mk (ε β ≫ ι ≫ σ ≫ p)))
      (e : ℬ → ℕ) (h : ∀ β, (Γ(O β, ⊤))ˣ),
      (∀ β, Etale (ε β)) ∧
      (∀ β, (((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ◁
          Over.homMk (U := Over.mk (ε β ≫ ι ≫ σ ≫ p)) (V := Over.mk (ι ≫ σ ≫ p)) (ε β)) ≫
          ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
            (X := Over.mk (ι ≫ σ ≫ p)) =
        (act β).smul ≫
          Over.homMk (U := Over.mk (ε β ≫ ι ≫ σ ≫ p)) (V := Over.mk (ι ≫ σ ≫ p)) (ε β)) ∧
      (∀ β, 0 < e β) ∧
      (∀ β, (act β).smul.left.appTop (h β : Γ(O β, ⊤)) =
        (fst ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
            (Over.mk (ε β ≫ ι ≫ σ ≫ p))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (e β : ℤ))) *
        (snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
            (Over.mk (ε β ≫ ι ≫ σ ≫ p))).left.appTop (h β : Γ(O β, ⊤))) ∧
      ∀ y : Y, ∃ β, ∃ x : O β, (ε β).base x = y := by
  classical
  choose j hjo hrange hjσ hjs hjhom using hσ.exists_chart
  set G : Over (Spec (.of k)) := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) with hG
  let xb : ∀ b : HomIdx K d, Algebra.adjoin Γ(W, b.1.1)
      (weightedReesAlgebra K d b.1.1 : Set Γ(W, b.1.1)[T;T⁻¹]) :=
    fun b => ⟨C b.1.2.2 * T (-(b.1.2.1 : ℤ)), Algebra.subset_adjoin b.2.2⟩
  let y : ∀ b : HomIdx K d, Γ(W', σ ⁻¹ᵁ b.1.1) := fun b =>
    (σ ⁻¹ᵁ b.1.1).topIso.hom ((j b.1.1).appTop ((Scheme.ΓSpecIso _).inv (xb b)))
  let V : HomIdx K d → W'.Opens := fun b => W'.basicOpen (y b)
  have hΩ : ∀ U : W.affineOpens,
      (ModObj.smul (M := G) (X := Over.mk (σ ≫ p))).left ⁻¹ᵁ (σ ⁻¹ᵁ U) =
        (snd G (Over.mk (σ ≫ p))).left ⁻¹ᵁ (σ ⁻¹ᵁ U) := by
    intro U
    have := hσ.smul_comp
    show ((ModObj.smul (M := G) (X := Over.mk (σ ≫ p))).left ≫ σ) ⁻¹ᵁ U =
      ((snd G (Over.mk (σ ≫ p))).left ≫ σ) ⁻¹ᵁ U
    rw [this]
  have hχ : ∀ e : ℤ, IsUnit ((fst G (Over.mk (σ ≫ p))).left.appTop
      ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T e))) := fun e =>
    ((isUnit_T e).map (Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv.hom).map _
  have hstab : ∀ (b : HomIdx K d) (w : (G ⊗ Over.mk (σ ≫ p)).left),
      (ModObj.smul (M := G) (X := Over.mk (σ ≫ p))).left.base w ∈ V b ↔
        (snd G (Over.mk (σ ≫ p))).left.base w ∈ V b := fun b w =>
    stab_aux _ _ (σ ⁻¹ᵁ b.1.1) (hΩ b.1.1) (y b) _ (hχ _)
      (hjhom b.1.1 (b.1.2.1 : ℤ) b.1.2.2 (xb b) rfl) w
  have hB : ∀ b : HomIdx K d,
      ∃ (act : ModObj G (Over.mk ((ι ⁻¹ᵁ V b).ι ≫ ι ≫ σ ≫ p)))
        (h : (Γ((ι ⁻¹ᵁ V b).toScheme, ⊤))ˣ),
        ((G ◁ Over.homMk (U := Over.mk ((ι ⁻¹ᵁ V b).ι ≫ ι ≫ σ ≫ p)) (V := Over.mk (ι ≫ σ ≫ p))
            (ι ⁻¹ᵁ V b).ι) ≫
          ModObj.smul (M := G) (X := Over.mk (ι ≫ σ ≫ p)) =
        act.smul ≫ Over.homMk (U := Over.mk ((ι ⁻¹ᵁ V b).ι ≫ ι ≫ σ ≫ p))
          (V := Over.mk (ι ≫ σ ≫ p)) (ι ⁻¹ᵁ V b).ι) ∧
        act.smul.left.appTop (h : Γ((ι ⁻¹ᵁ V b).toScheme, ⊤)) =
          (fst G (Over.mk ((ι ⁻¹ᵁ V b).ι ≫ ι ≫ σ ≫ p))).left.appTop
            ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (b.1.2.1 : ℤ))) *
          (snd G (Over.mk ((ι ⁻¹ᵁ V b).ι ≫ ι ≫ σ ≫ p))).left.appTop
            (h : Γ((ι ⁻¹ᵁ V b).toScheme, ⊤)) := by
    intro b
    obtain ⟨act, hact⟩ := exists_modObj_restrict (G := G) (Y₀ := Over.mk (ι ≫ σ ≫ p))
      (W₀ := Over.mk (σ ≫ p)) (Over.homMk ι) hι (V b) (hstab b)
    have hθpts : ∀ x : (ι ⁻¹ᵁ V b).toScheme, ((ι ⁻¹ᵁ V b).ι ≫ ι).base x ∈ V b := fun x => x.2
    have hθ : ⊤ ≤ ((ι ⁻¹ᵁ V b).ι ≫ ι) ⁻¹ᵁ (σ ⁻¹ᵁ b.1.1) :=
      fun x _ => (Scheme.basicOpen_le W' (y b) : W'.basicOpen (y b) ≤ σ ⁻¹ᵁ b.1.1) (hθpts x)
    have hunit : IsUnit (((ι ⁻¹ᵁ V b).ι ≫ ι).appLE (σ ⁻¹ᵁ b.1.1) ⊤ hθ (y b)) :=
      unit_aux _ _ hθ (y b) hθpts
    refine ⟨act, hunit.unit, hact, ?_⟩
    let f : Over.mk ((ι ⁻¹ᵁ V b).ι ≫ ι ≫ σ ≫ p) ⟶ Over.mk (ι ≫ σ ≫ p) :=
      Over.homMk (ι ⁻¹ᵁ V b).ι
    let ι₀ : Over.mk (ι ≫ σ ≫ p) ⟶ Over.mk (σ ≫ p) := Over.homMk ι
    let g : Over.mk ((ι ⁻¹ᵁ V b).ι ≫ ι ≫ σ ≫ p) ⟶ Over.mk (σ ≫ p) := f ≫ ι₀
    have hι' : (G ◁ ι₀) ≫ ModObj.smul (M := G) (X := Over.mk (σ ≫ p)) =
        ModObj.smul (M := G) (X := Over.mk (ι ≫ σ ≫ p)) ≫ ι₀ := hι
    have hact' : (G ◁ f) ≫ ModObj.smul (M := G) (X := Over.mk (ι ≫ σ ≫ p)) =
        act.smul ≫ f := hact
    have E : act.smul ≫ g =
        (G ◁ g) ≫ ModObj.smul (M := G) (X := Over.mk (σ ≫ p)) := by
      refine ((Category.assoc _ _ _).symm.trans ?_)
      refine (congrArg (· ≫ ι₀) hact'.symm).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (fun φ => (G ◁ f) ≫ φ) hι'.symm).trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      exact congrArg (· ≫ ModObj.smul (M := G) (X := Over.mk (σ ≫ p)))
        (MonoidalCategory.whiskerLeft_comp G f ι₀).symm
    have h1 : act.smul.left ≫ g.left =
        (G ◁ g).left ≫ (ModObj.smul (M := G) (X := Over.mk (σ ≫ p))).left :=
      congrArg (fun φ => φ.left) E
    have h2 : (snd G (Over.mk ((ι ⁻¹ᵁ V b).ι ≫ ι ≫ σ ≫ p))).left ≫ g.left =
        (G ◁ g).left ≫ (snd G (Over.mk (σ ≫ p))).left :=
      (congrArg (fun φ => φ.left) (whiskerLeft_snd G g)).symm
    have h3 : (fst G (Over.mk ((ι ⁻¹ᵁ V b).ι ≫ ι ≫ σ ≫ p))).left =
        (G ◁ g).left ≫ (fst G (Over.mk (σ ≫ p))).left :=
      (congrArg (fun φ => φ.left) (whiskerLeft_fst G g)).symm
    exact weight_aux act.smul.left (snd G (Over.mk ((ι ⁻¹ᵁ V b).ι ≫ ι ≫ σ ≫ p))).left
      (fst G (Over.mk ((ι ⁻¹ᵁ V b).ι ≫ ι ≫ σ ≫ p))).left g.left (G ◁ g).left _ _ _ h1 h2 h3
      (σ ⁻¹ᵁ b.1.1) hθ (y b) _ (hjhom b.1.1 (b.1.2.1 : ℤ) b.1.2.2 (xb b) rfl)
  choose act h hE hW using hB
  refine ⟨HomIdx K d, fun b => (ι ⁻¹ᵁ V b).toScheme, fun b => (ι ⁻¹ᵁ V b).ι, act,
    fun b => b.1.2.1, h, fun b => inferInstance, hE, fun b => b.2.1, hW, ?_⟩
  intro y₀
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset
    (X := W) (U := ⊤) (x := σ.base (ι.base y₀)) trivial
  haveI := hjo ⟨U, hU⟩
  obtain ⟨e, g, hmem, he, hm⟩ := exists_mem_basicOpen K d σ ⟨U, hU⟩ (j ⟨U, hU⟩)
    (hrange ⟨U, hU⟩) (ι.base y₀) hx
  exact ⟨⟨⟨⟨U, hU⟩, e, g⟩, he, hmem⟩, ⟨y₀, hm⟩, rfl⟩

end MMP

end
