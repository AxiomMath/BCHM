module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.GoodQuotient.Defs
public import MMP.AlgebraicGeometry.GoodQuotient.Basis
public import MMP.AlgebraicGeometry.DiagonalizableAction.ActionGrading

/-!
# Good quotients restrict to closed invariant subschemes

For a good quotient `π : X → Y` of a scheme `X` by the diagonalizable group `T = Spec k[M]`
(`IsGoodQuotient`) and a closed subscheme `Z ⊆ X` whose ideal `𝓘_Z` is `T`-stable, so that the
action of `T` restricts to `Z`, write `Y_Z ⊆ Y` for the closed subscheme with ideal
`π_* 𝓘_Z ∩ 𝒪_Y`; on an affine open `V ⊆ Y` with `π⁻¹ V = Spec R` this is `𝓘_Z(π⁻¹ V) ∩ R_0`.
Then `π` restricts to a good quotient `π|_Z : Z → Y_Z`.

## Main results

* `IsGoodQuotient.toImage_comp`: for a `T`-equivariant closed immersion `i : Z → X` and a good
  quotient `π : X → Y`, the morphism from `Z` to the scheme-theoretic image of `π ∘ i` is a good
  quotient of `Z` by `T`.

## Implementation notes

* A closed subscheme `Z ⊆ X` with `T`-stable ideal is given as a closed immersion `i : Z → X` of
  `k`-schemes together with an action of `T` on `Z` for which `i` is equivariant
  (`CategoryTheory.IsModHom`). The ideal of `Z` is `T`-stable exactly when the action of `T` on
  `X` restricts to `Z`, and since `i` is a monomorphism the restricted action is unique.
* The subscheme `Y_Z` is the scheme-theoretic image `(i ≫ π).image` of `π ∘ i`
  (`AlgebraicGeometry.Scheme.Hom.image`), whose ideal sheaf is the kernel of
  `𝒪_Y → (π ∘ i)_* 𝒪_Z = π_* (𝒪_X / 𝓘_Z)`, namely `π_* 𝓘_Z ∩ 𝒪_Y`. Since `π ∘ i` is affine,
  on an affine `V ⊆ Y` this is the kernel of `𝒪_Y(V) ≅ R_0 → R / 𝓘_Z(π⁻¹ V)`, that is
  `𝓘_Z(π⁻¹ V) ∩ R_0`. The restriction `π|_Z` is the factorisation
  `AlgebraicGeometry.Scheme.Hom.toImage` of `π ∘ i` through its image.

## References

* [J. Włodarczyk, *Cobordant blow-ups*], arXiv:2203.03090
* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*],
  arXiv:1407.2629
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite

universe u

namespace MMP

-- The diagonalizable group `Spec k[M]`, as a monoid object over `Spec k`.
set_option quotPrecheck false in
local notation "Dg(" k ", " M ")" => (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))

section cond

/-- The condition defining the homogeneous sections of degree given by `c`: on
`a⁻¹ V ⊓ pr⁻¹ V` one has `a^* s = c * pr^* s`. -/
private def HomCond {P X : Scheme.{u}} (a pr : P ⟶ X) (c : Γ(P, ⊤)) (V : X.Opens)
    (s : Γ(X, V)) : Prop :=
  a.appLE V (a ⁻¹ᵁ V ⊓ pr ⁻¹ᵁ V) inf_le_left s =
    P.presheaf.map (homOfLE (le_top : a ⁻¹ᵁ V ⊓ pr ⁻¹ᵁ V ≤ ⊤)).op c *
      pr.appLE V (a ⁻¹ᵁ V ⊓ pr ⁻¹ᵁ V) inf_le_right s

private lemma mem_homogeneousSections_iff_homCond {k : Type u} [Field k] {M : Type u}
    [AddCommMonoid M] (χ : M) (X : Over (Spec (.of k)))
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X]
    (V : X.left.Opens) (s : Γ(X.left, V)) :
    s ∈ homogeneousSections χ X V ↔
      HomCond (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
          (X := X)).left
        (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X).left
        ((fst ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X).left.appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M χ)))
        V s := Iff.rfl

private lemma appLE_congr_hom {P X : Scheme.{u}} {f f' : P ⟶ X} (h : f = f') (U : X.Opens)
    (V : P.Opens) (e : V ≤ f ⁻¹ᵁ U) (e' : V ≤ f' ⁻¹ᵁ U) :
    f.appLE U V e = f'.appLE U V e' := by
  subst h
  rfl

section transfer

variable {P Q X Y : Scheme.{u}} {aX prX : P ⟶ X} {aY prY : Q ⟶ Y} (φ : Y ⟶ X) (g : Q ⟶ P)
  (ha : aY ≫ φ = g ≫ aX) (hp : prY ≫ φ = g ≫ prX) {V : X.Opens} {W : Y.Opens} (e : W ≤ φ ⁻¹ᵁ V)

include ha hp e

private lemma le_preimage_of_comm :
    aY ⁻¹ᵁ W ⊓ prY ⁻¹ᵁ W ≤ g ⁻¹ᵁ (aX ⁻¹ᵁ V ⊓ prX ⁻¹ᵁ V) := by
  intro q hq
  have h1 : aX (g q) = φ (aY q) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ha]
  have h2 : prX (g q) = φ (prY q) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hp]
  exact ⟨show aX (g q) ∈ V by rw [h1]; exact e hq.1, show prX (g q) ∈ V by rw [h2]; exact e hq.2⟩

private lemma appLE_lhs (s : Γ(X, V)) :
    g.appLE (aX ⁻¹ᵁ V ⊓ prX ⁻¹ᵁ V) (aY ⁻¹ᵁ W ⊓ prY ⁻¹ᵁ W)
        (le_preimage_of_comm φ g ha hp e) (aX.appLE V (aX ⁻¹ᵁ V ⊓ prX ⁻¹ᵁ V) inf_le_left s) =
      aY.appLE W (aY ⁻¹ᵁ W ⊓ prY ⁻¹ᵁ W) inf_le_left (φ.appLE V W e s) := by
  have h1 := Scheme.Hom.appLE_comp_appLE g aX V (aX ⁻¹ᵁ V ⊓ prX ⁻¹ᵁ V)
    (aY ⁻¹ᵁ W ⊓ prY ⁻¹ᵁ W) inf_le_left (le_preimage_of_comm φ g ha hp e)
  have h2 := Scheme.Hom.appLE_comp_appLE aY φ V W (aY ⁻¹ᵁ W ⊓ prY ⁻¹ᵁ W) e inf_le_left
  have h3 := appLE_congr_hom ha V (aY ⁻¹ᵁ W ⊓ prY ⁻¹ᵁ W)
    (fun x hx => e hx.1) (by rw [← ha]; exact fun x hx => e hx.1)
  exact ConcreteCategory.congr_hom (h1.trans (h3.symm.trans h2.symm)) s

private lemma appLE_rhs (s : Γ(X, V)) :
    g.appLE (aX ⁻¹ᵁ V ⊓ prX ⁻¹ᵁ V) (aY ⁻¹ᵁ W ⊓ prY ⁻¹ᵁ W)
        (le_preimage_of_comm φ g ha hp e) (prX.appLE V (aX ⁻¹ᵁ V ⊓ prX ⁻¹ᵁ V) inf_le_right s) =
      prY.appLE W (aY ⁻¹ᵁ W ⊓ prY ⁻¹ᵁ W) inf_le_right (φ.appLE V W e s) := by
  have h1 := Scheme.Hom.appLE_comp_appLE g prX V (aX ⁻¹ᵁ V ⊓ prX ⁻¹ᵁ V)
    (aY ⁻¹ᵁ W ⊓ prY ⁻¹ᵁ W) inf_le_right (le_preimage_of_comm φ g ha hp e)
  have h2 := Scheme.Hom.appLE_comp_appLE prY φ V W (aY ⁻¹ᵁ W ⊓ prY ⁻¹ᵁ W) e inf_le_right
  have h3 := appLE_congr_hom hp V (aY ⁻¹ᵁ W ⊓ prY ⁻¹ᵁ W)
    (fun x hx => e hx.2) (by rw [← hp]; exact fun x hx => e hx.2)
  exact ConcreteCategory.congr_hom (h1.trans (h3.symm.trans h2.symm)) s

private lemma appLE_const (c : Γ(P, ⊤)) :
    g.appLE (aX ⁻¹ᵁ V ⊓ prX ⁻¹ᵁ V) (aY ⁻¹ᵁ W ⊓ prY ⁻¹ᵁ W)
        (le_preimage_of_comm φ g ha hp e)
        (P.presheaf.map (homOfLE (le_top : aX ⁻¹ᵁ V ⊓ prX ⁻¹ᵁ V ≤ ⊤)).op c) =
      Q.presheaf.map (homOfLE (le_top : aY ⁻¹ᵁ W ⊓ prY ⁻¹ᵁ W ≤ ⊤)).op (g.appTop c) := by
  have h1 := Scheme.Hom.map_appLE g (U := aX ⁻¹ᵁ V ⊓ prX ⁻¹ᵁ V) (U' := ⊤)
    (V := aY ⁻¹ᵁ W ⊓ prY ⁻¹ᵁ W) (le_preimage_of_comm φ g ha hp e)
    (homOfLE (le_top : aX ⁻¹ᵁ V ⊓ prX ⁻¹ᵁ V ≤ ⊤)).op
  exact ConcreteCategory.congr_hom h1 c

private lemma homCond_map {cX : Γ(P, ⊤)} {cY : Γ(Q, ⊤)} (hc : g.appTop cX = cY)
    (s : Γ(X, V)) (h : HomCond aX prX cX V s) : HomCond aY prY cY W (φ.appLE V W e s) := by
  unfold HomCond at h ⊢
  have := congrArg (g.appLE (aX ⁻¹ᵁ V ⊓ prX ⁻¹ᵁ V) (aY ⁻¹ᵁ W ⊓ prY ⁻¹ᵁ W)
    (le_preimage_of_comm φ g ha hp e)) h
  rw [map_mul, appLE_lhs φ g ha hp e, appLE_const φ g ha hp e, appLE_rhs φ g ha hp e, hc]
    at this
  exact this

private lemma homCond_of_map {cX : Γ(P, ⊤)} {cY : Γ(Q, ⊤)} (hc : g.appTop cX = cY)
    (s : Γ(X, V))
    (hinj : Function.Injective (g.appLE (aX ⁻¹ᵁ V ⊓ prX ⁻¹ᵁ V)
      (aY ⁻¹ᵁ W ⊓ prY ⁻¹ᵁ W) (le_preimage_of_comm φ g ha hp e)))
    (h : HomCond aY prY cY W (φ.appLE V W e s)) : HomCond aX prX cX V s := by
  unfold HomCond at h ⊢
  apply hinj
  rw [map_mul, appLE_lhs φ g ha hp e, appLE_const φ g ha hp e, appLE_rhs φ g ha hp e, hc]
  exact h

end transfer

end cond

section modhom

variable {k : Type u} [Field k] {M : Type u} [AddCommMonoid M]
  {X Z : Over (Spec (.of k))}
  [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X]
  [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) Z]
  (φ : Z ⟶ X)
  [IsModHom ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) φ]

private lemma modHom_smul :
    (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (X := Z)).left ≫ φ.left =
    ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)) ◁ φ).left ≫
      (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
        (X := X)).left := by
  have := IsModHom.smul_hom (A := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
    (f := φ)
  exact congrArg Over.Hom.left this

private lemma modHom_snd :
    (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) Z).left ≫ φ.left =
    ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)) ◁ φ).left ≫
      (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X).left := by
  have := whiskerLeft_snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) φ
  exact (congrArg Over.Hom.left this).symm

private lemma modHom_fst :
    ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)) ◁ φ).left ≫
      (fst ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X).left =
    (fst ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) Z).left := by
  have := whiskerLeft_fst ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) φ
  exact congrArg Over.Hom.left this

private lemma modHom_appTop_fst (y : Γ(((Spec (.of (AddMonoidAlgebra k M))).asOver
      (Spec (.of k))).left, ⊤)) :
    ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)) ◁ φ).left.appTop
      ((fst ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X).left.appTop y) =
    (fst ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) Z).left.appTop y :=
  (ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop _ _) _).symm.trans
    (by rw [modHom_fst φ])

/-- Pullback of homogeneous sections along an equivariant morphism. -/
private lemma homogeneousSections_map (χ : M) {V : X.left.Opens} {W : Z.left.Opens}
    (e : W ≤ φ.left ⁻¹ᵁ V) (s : Γ(X.left, V))
    (hs : s ∈ homogeneousSections χ X V) :
    φ.left.appLE V W e s ∈ homogeneousSections χ Z W := by
  rw [mem_homogeneousSections_iff_homCond] at hs ⊢
  exact homCond_map φ.left _ (modHom_smul φ) (modHom_snd φ) e (modHom_appTop_fst φ _) s hs

end modhom

section restrict

open MonObj

variable {k : Type u} [Field k] {M : Type u} [AddCommMonoid M]
  {Q X : Over (Spec (.of k))} (j : Q ⟶ X) [IsOpenImmersion j.left] [ModObj (Dg(k, M)) X]

private lemma snd_comm_left :
    (Dg(k, M) ◁ j).left ≫ (snd (Dg(k, M)) X).left = (snd (Dg(k, M)) Q).left ≫ j.left := by
  have := whiskerLeft_snd (Dg(k, M)) j
  exact congrArg Over.Hom.left this

/-- A condition for an open `T`-stable subscheme: `T` maps points over the subscheme into it. -/
private def IsStableRange
    (j : Q ⟶ X) : Prop :=
  ∀ p : (Dg(k, M) ⊗ X).left, (snd (Dg(k, M)) X).left p ∈ Set.range j.left →
    (ModObj.smul (M := Dg(k, M)) (X := X)).left p ∈ Set.range j.left

private lemma range_smul_subset (hst : IsStableRange (k := k) (M := M) j) :
    Set.range ((Dg(k, M) ◁ j).left ≫ (ModObj.smul (M := Dg(k, M)) (X := X)).left) ⊆
      Set.range j.left := by
  rintro _ ⟨p, rfl⟩
  refine hst _ ?_
  have : (snd (Dg(k, M)) X).left ((Dg(k, M) ◁ j).left p) =
      j.left ((snd (Dg(k, M)) Q).left p) := by
    rw [← Scheme.Hom.comp_apply, snd_comm_left, Scheme.Hom.comp_apply]
  exact ⟨_, this.symm⟩

private noncomputable def restrictSmul (hst : IsStableRange (k := k) (M := M) j) :
    Dg(k, M) ⊗ Q ⟶ Q :=
  Over.homMk (IsOpenImmersion.lift j.left ((Dg(k, M) ◁ j).left ≫
    (ModObj.smul (M := Dg(k, M)) (X := X)).left) (range_smul_subset j hst)) (by
    have h1 := Over.w j
    have h2 : (ModObj.smul (M := Dg(k, M)) (X := X)).left ≫ X.hom = (Dg(k, M) ⊗ X).hom :=
      Over.w (ModObj.smul (M := Dg(k, M)) (X := X))
    have h3 := Over.w (Dg(k, M) ◁ j)
    have h4 := IsOpenImmersion.lift_fac j.left ((Dg(k, M) ◁ j).left ≫
      (ModObj.smul (M := Dg(k, M)) (X := X)).left) (range_smul_subset j hst)
    rw [← h1, ← Category.assoc, h4, Category.assoc, h2, h3])

private lemma restrictSmul_comp (hst : IsStableRange (k := k) (M := M) j) :
    restrictSmul j hst ≫ j =
      (Dg(k, M) ◁ j) ≫ (ModObj.smul (M := Dg(k, M)) (X := X) : Dg(k, M) ⊗ X ⟶ X) := by
  ext1
  exact IsOpenImmersion.lift_fac j.left _ (range_smul_subset j hst)

/-- The action of `T` on an open subscheme which is stable under `T`. -/
@[instance_reducible] private noncomputable def restrictAction
    (hst : IsStableRange (k := k) (M := M) j) : ModObj (Dg(k, M)) Q where
  smul := restrictSmul j hst
  one_smul := by
    haveI : Mono j.left := inferInstance
    haveI : Mono j := Over.mono_of_mono_left j
    rw [← cancel_mono j]
    show η[Dg(k, M)] ▷ Q ≫ restrictSmul j hst ≫ j = (λ_ Q).hom ≫ j
    calc η[Dg(k, M)] ▷ Q ≫ restrictSmul j hst ≫ j
        = η[Dg(k, M)] ▷ Q ≫ (Dg(k, M) ◁ j) ≫
            (ModObj.smul (M := Dg(k, M)) (X := X) : Dg(k, M) ⊗ X ⟶ X) := by
          rw [restrictSmul_comp]
      _ = (𝟙_ _ ◁ j ≫ η[Dg(k, M)] ▷ X) ≫
            (ModObj.smul (M := Dg(k, M)) (X := X) : Dg(k, M) ⊗ X ⟶ X) := by
          rw [whisker_exchange, Category.assoc]
      _ = 𝟙_ _ ◁ j ≫ (η[Dg(k, M)] ▷ X ≫
            (ModObj.smul (M := Dg(k, M)) (X := X) : Dg(k, M) ⊗ X ⟶ X)) := by
          simp
      _ = 𝟙_ _ ◁ j ≫ (λ_ X).hom := by rw [ModObj.one_smul_self (Dg(k, M)) X]
      _ = (λ_ Q).hom ≫ j := leftUnitor_naturality j
  mul_smul := by
    haveI : Mono j.left := inferInstance
    haveI : Mono j := Over.mono_of_mono_left j
    rw [← cancel_mono j]
    show μ[Dg(k, M)] ▷ Q ≫ restrictSmul j hst ≫ j =
      ((α_ (Dg(k, M)) (Dg(k, M)) Q).hom ≫ Dg(k, M) ◁ restrictSmul j hst ≫ restrictSmul j hst) ≫ j
    calc μ[Dg(k, M)] ▷ Q ≫ restrictSmul j hst ≫ j
        = μ[Dg(k, M)] ▷ Q ≫ (Dg(k, M) ◁ j) ≫
            (ModObj.smul (M := Dg(k, M)) (X := X) : Dg(k, M) ⊗ X ⟶ X) := by
          rw [restrictSmul_comp]
      _ = ((Dg(k, M) ⊗ Dg(k, M)) ◁ j ≫ μ[Dg(k, M)] ▷ X) ≫
            (ModObj.smul (M := Dg(k, M)) (X := X) : Dg(k, M) ⊗ X ⟶ X) := by
          rw [whisker_exchange, Category.assoc]
      _ = (Dg(k, M) ⊗ Dg(k, M)) ◁ j ≫ (μ[Dg(k, M)] ▷ X ≫
            (ModObj.smul (M := Dg(k, M)) (X := X) : Dg(k, M) ⊗ X ⟶ X)) := by simp
      _ = (Dg(k, M) ⊗ Dg(k, M)) ◁ j ≫ ((α_ (Dg(k, M)) (Dg(k, M)) X).hom ≫ Dg(k, M) ◁
            (ModObj.smul (M := Dg(k, M)) (X := X) : Dg(k, M) ⊗ X ⟶ X) ≫
            (ModObj.smul (M := Dg(k, M)) (X := X) : Dg(k, M) ⊗ X ⟶ X)) := by
          rw [ModObj.mul_smul_self (Dg(k, M)) X]
      _ = (α_ (Dg(k, M)) (Dg(k, M)) Q).hom ≫ Dg(k, M) ◁ (Dg(k, M) ◁ j) ≫ Dg(k, M) ◁
            (ModObj.smul (M := Dg(k, M)) (X := X) : Dg(k, M) ⊗ X ⟶ X) ≫
            (ModObj.smul (M := Dg(k, M)) (X := X) : Dg(k, M) ⊗ X ⟶ X) := by
          rw [← Category.assoc, associator_naturality_right]; simp
      _ = (α_ (Dg(k, M)) (Dg(k, M)) Q).hom ≫ Dg(k, M) ◁ ((Dg(k, M) ◁ j) ≫
            (ModObj.smul (M := Dg(k, M)) (X := X) : Dg(k, M) ⊗ X ⟶ X)) ≫
            (ModObj.smul (M := Dg(k, M)) (X := X) : Dg(k, M) ⊗ X ⟶ X) := by
          simp
      _ = ((α_ (Dg(k, M)) (Dg(k, M)) Q).hom ≫ Dg(k, M) ◁ restrictSmul j hst ≫
            restrictSmul j hst) ≫ j := by
          simp only [Category.assoc]
          rw [restrictSmul_comp, ← Category.assoc (Dg(k, M) ◁ restrictSmul j hst),
            ← whiskerLeft_comp, restrictSmul_comp]

/-- The inclusion of a `T`-stable open subscheme is equivariant. -/
private lemma restrictAction_isModHom (hst : IsStableRange (k := k) (M := M) j) :
    letI := restrictAction j hst
    IsModHom (Dg(k, M)) j :=
  letI := restrictAction j hst
  ⟨restrictSmul_comp j hst⟩

private lemma isPullback_whiskerLeft_left :
    IsPullback (Dg(k, M) ◁ j).left (snd Dg(k, M) Q).left (snd Dg(k, M) X).left j.left := by
  refine IsPullback.of_right (h₁₂ := (fst Dg(k, M) X).left) (v₁₃ := Dg(k, M).hom)
    (h₂₂ := X.hom) ?_ ?_ ?_
  · have h1 : (Dg(k, M) ◁ j).left ≫ (fst Dg(k, M) X).left = (fst Dg(k, M) Q).left :=
      congrArg Over.Hom.left (whiskerLeft_fst Dg(k, M) j)
    rw [h1, Over.w j, Over.fst_left, Over.snd_left]
    exact IsPullback.of_hasPullback _ _
  · exact congrArg Over.Hom.left (whiskerLeft_snd Dg(k, M) j)
  · rw [Over.fst_left, Over.snd_left]
    exact IsPullback.of_hasPullback _ _

private instance : IsOpenImmersion (Dg(k, M) ◁ j).left :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (isPullback_whiskerLeft_left (M := M) j).flip inferInstance

private lemma mem_range_whiskerLeft {p : (Dg(k, M) ⊗ X).left}
    (hp : (snd Dg(k, M) X).left p ∈ Set.range j.left) :
    p ∈ Set.range (Dg(k, M) ◁ j).left := by
  obtain ⟨q, hq⟩ := hp
  obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := j.left)
    (g := (snd Dg(k, M) X).left) q p hq
  have h := (isPullback_whiskerLeft_left (M := M) j).flip
  refine ⟨h.isoPullback.inv z, ?_⟩
  have h2 := h.isoPullback_hom_snd
  have e : h.isoPullback.hom (h.isoPullback.inv z) = z := by
    rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl
  calc (Dg(k, M) ◁ j).left (h.isoPullback.inv z)
      = (h.isoPullback.hom ≫ Limits.pullback.snd j.left (snd Dg(k, M) X).left)
          (h.isoPullback.inv z) := by rw [h2]
    _ = p := by
        rw [Scheme.Hom.comp_apply, e]
        exact hz

private lemma presheaf_map_injective_of_le {P : Scheme.{u}} {W W' : P.Opens} (h : W' ≤ W)
    (h' : W ≤ W') : Function.Injective (P.presheaf.map (homOfLE h).op) := by
  intro x y hxy
  have e : ∀ z, P.presheaf.map (homOfLE h').op (P.presheaf.map (homOfLE h).op z) = z := by
    intro z
    have : (homOfLE h).op ≫ (homOfLE h').op = 𝟙 _ := Subsingleton.elim _ _
    rw [← CommRingCat.comp_apply, ← Functor.map_comp, this]
    simp
  rw [← e x, ← e y, hxy]

/-- A section over an open `T`-stable subscheme `U` is homogeneous as soon as its restriction to
the subscheme (with the restricted action) is. -/
private lemma mem_homogeneousSections_of_appLE [ModObj Dg(k, M) Q] [IsModHom Dg(k, M) j]
    (χ : M) (U : X.left.Opens) (hU : U ≤ j.left.opensRange) (e : ⊤ ≤ j.left ⁻¹ᵁ U)
    (s : Γ(X.left, U)) (hs : j.left.appLE U ⊤ e s ∈ homogeneousSections χ Q ⊤) :
    s ∈ homogeneousSections χ X U := by
  rw [mem_homogeneousSections_iff_homCond] at hs ⊢
  refine homCond_of_map j.left (Dg(k, M) ◁ j).left (modHom_smul j) (modHom_snd j) e
    (modHom_appTop_fst j _) s ?_ hs
  have hle := le_preimage_of_comm j.left (Dg(k, M) ◁ j).left (modHom_smul j) (modHom_snd j) e
  have hrange : (ModObj.smul (M := Dg(k, M)) (X := X)).left ⁻¹ᵁ U ⊓
      (snd Dg(k, M) X).left ⁻¹ᵁ U ≤ (Dg(k, M) ◁ j).left.opensRange := by
    intro p hp
    exact mem_range_whiskerLeft j (hU hp.2)
  have hiso : IsIso ((Dg(k, M) ◁ j).left.app
      ((ModObj.smul (M := Dg(k, M)) (X := X)).left ⁻¹ᵁ U ⊓ (snd Dg(k, M) X).left ⁻¹ᵁ U)) :=
    Scheme.Hom.isIso_app (Dg(k, M) ◁ j).left _ hrange
  have hbij := ConcreteCategory.bijective_of_isIso ((Dg(k, M) ◁ j).left.app
      ((ModObj.smul (M := Dg(k, M)) (X := X)).left ⁻¹ᵁ U ⊓ (snd Dg(k, M) X).left ⁻¹ᵁ U))
  have hinj : Function.Injective ((Dg(k, M) ◁ j).left.appLE
      ((ModObj.smul (M := Dg(k, M)) (X := X)).left ⁻¹ᵁ U ⊓ (snd Dg(k, M) X).left ⁻¹ᵁ U)
      ((ModObj.smul (M := Dg(k, M)) (X := Q)).left ⁻¹ᵁ ⊤ ⊓ (snd Dg(k, M) Q).left ⁻¹ᵁ ⊤) hle) := by
    refine (presheaf_map_injective_of_le _ ?_).comp hbij.1
    exact fun _ _ => ⟨trivial, trivial⟩
  exact hinj

end restrict

section model

open MonObj

variable {k : Type u} [Field k] {M : Type u} [AddCommMonoid M]
  {X : Over (Spec (.of k))} [ModObj Dg(k, M) X] {U : X.left.Opens}

/-- The `k`-algebra structure on the ring of sections over an affine open of a `k`-scheme. -/
@[instance_reducible] private noncomputable def modelAlgebra (hU : IsAffineOpen U) :
    Algebra k Γ(X.left, U) :=
  (Spec.preimage (hU.fromSpec ≫ X.hom)).hom.toAlgebra

private lemma modelAlgebra_hom (hU : IsAffineOpen U) :
    letI := modelAlgebra hU
    ((Spec (.of Γ(X.left, U))).asOver (Spec (.of k))).hom = hU.fromSpec ≫ X.hom := by
  letI := modelAlgebra hU
  exact Spec.map_preimage (hU.fromSpec ≫ X.hom)

private lemma appLE_fromSpec (hU : IsAffineOpen U) (e : ⊤ ≤ hU.fromSpec ⁻¹ᵁ U) :
    hU.fromSpec.appLE U ⊤ e = (Scheme.ΓSpecIso Γ(X.left, U)).inv := by
  unfold Scheme.Hom.appLE
  rw [hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
  have : (eqToHom (show hU.fromSpec ⁻¹ᵁ U = (⊤ : (Spec Γ(X.left, U)).Opens) from
    (le_antisymm le_top e))).op ≫ (homOfLE e).op = 𝟙 _ := Subsingleton.elim _ _
  rw [this]
  simp

/-- The ring of sections over a `T`-stable affine open is the direct sum of its homogeneous
parts. -/
private lemma isInternal_homogeneousSections [DecidableEq M] (hU : IsAffineOpen U)
    (hst : ∀ p : (Dg(k, M) ⊗ X).left, (snd Dg(k, M) X).left p ∈ U →
      (ModObj.smul (M := Dg(k, M)) (X := X)).left p ∈ U) :
    DirectSum.IsInternal (fun χ : M => homogeneousSections χ X U) := by
  letI := modelAlgebra hU
  let Q : Over (Spec (.of k)) := (Spec (.of Γ(X.left, U))).asOver (Spec (.of k))
  let j : Q ⟶ X := Over.homMk hU.fromSpec (modelAlgebra_hom hU).symm
  haveI : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion hU.fromSpec)
  have hrange : Set.range j.left = U := hU.range_fromSpec
  have hst' : IsStableRange (k := k) (M := M) j := by
    intro p hp
    rw [hrange] at hp ⊢
    exact hst p hp
  letI := restrictAction j hst'
  haveI : IsModHom Dg(k, M) j := restrictAction_isModHom j hst'
  obtain ⟨-, hrng⟩ := homogeneousSections_injective_and_range_eq (k := k) (M := M) Γ(X.left, U)
  obtain ⟨𝒜, h𝒜, hi, -⟩ := (Set.ext_iff.1 hrng _).1 ⟨restrictAction j hst', rfl⟩
  have e : ⊤ ≤ j.left ⁻¹ᵁ U := fun q _ => by
    have : j.left q ∈ Set.range j.left := ⟨q, rfl⟩
    rwa [hrange] at this
  have hρ : ∀ r, j.left.appLE U ⊤ e r = (Scheme.ΓSpecIso Γ(X.left, U)).inv r := fun r =>
    ConcreteCategory.congr_hom (appLE_fromSpec hU e) r
  have hfam : (fun χ : M => homogeneousSections χ X U) = fun χ => (𝒜 χ).toAddSubgroup := by
    funext χ
    rw [h𝒜 χ]
    ext r
    constructor
    · intro hr
      refine ⟨j.left.appLE U ⊤ e r, homogeneousSections_map j χ e r hr, ?_⟩
      rw [hρ]
      exact ConcreteCategory.congr_hom (Iso.inv_hom_id (Scheme.ΓSpecIso Γ(X.left, U))) r
    · rintro ⟨x, hx, rfl⟩
      refine mem_homogeneousSections_of_appLE j χ U (fun x hx => ?_) e _ ?_
      · have h4 : x ∈ (U : Set X.left) := hx
        rw [← hrange] at h4
        exact h4
      rw [hρ]
      have : (Scheme.ΓSpecIso Γ(X.left, U)).inv ((Scheme.ΓSpecIso Γ(X.left, U)).hom x) = x :=
        ConcreteCategory.congr_hom (Iso.hom_inv_id (Scheme.ΓSpecIso Γ(X.left, U))) x
      exact Eq.subst (motive := fun y => y ∈ homogeneousSections χ Q ⊤) this.symm hx
  have h2 : DirectSum.IsInternal (fun χ => (𝒜 χ).toAddSubgroup) := hi
  rw [hfam]
  exact h2

private lemma decompose_map_aux {Ix M' N' S₁ S₂ : Type*} [DecidableEq Ix] [AddCommMonoid M']
    [AddCommMonoid N'] [SetLike S₁ M'] [AddSubmonoidClass S₁ M'] [SetLike S₂ N']
    [AddSubmonoidClass S₂ N']
    (ℳ : Ix → S₁) (𝒩 : Ix → S₂) [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]
    (f : M' →+ N')
    (hf : ∀ i x, x ∈ ℳ i → f x ∈ 𝒩 i) (x : M') (ψ : Ix) :
    (DirectSum.decompose 𝒩 (f x) ψ : N') = f (DirectSum.decompose ℳ x ψ) := by
  refine DirectSum.Decomposition.inductionOn ℳ
    (motive := fun x => (DirectSum.decompose 𝒩 (f x) ψ : N') = f (DirectSum.decompose ℳ x ψ))
    ?_ ?_ ?_ x
  · simp
  · intro i m
    by_cases h : i = ψ
    · subst h
      rw [DirectSum.decompose_of_mem_same ℳ m.2,
        DirectSum.decompose_of_mem_same 𝒩 (hf i _ m.2)]
    · rw [DirectSum.decompose_of_mem_ne ℳ m.2 h, DirectSum.decompose_of_mem_ne 𝒩 (hf i _ m.2) h,
        map_zero]
  · intro m m' hm hm'
    rw [map_add, DirectSum.decompose_add, DirectSum.decompose_add]
    simp only [DirectSum.add_apply, AddMemClass.coe_add, map_add]
    rw [hm, hm']

end model

section lift

open MonObj

variable {k : Type u} [Field k] {M : Type u} [AddCommMonoid M]
  {X Z : Over (Spec (.of k))} [ModObj Dg(k, M) X] [ModObj Dg(k, M) Z] (i : Z ⟶ X)
  [IsModHom Dg(k, M) i]

private lemma stable_comap {U : X.left.Opens}
    (hst : ∀ p : (Dg(k, M) ⊗ X).left, (snd Dg(k, M) X).left p ∈ U →
      (ModObj.smul (M := Dg(k, M)) (X := X)).left p ∈ U) :
    ∀ p : (Dg(k, M) ⊗ Z).left, (snd Dg(k, M) Z).left p ∈ i.left ⁻¹ᵁ U →
      (ModObj.smul (M := Dg(k, M)) (X := Z)).left p ∈ i.left ⁻¹ᵁ U := by
  intro p hp
  have h1 : i.left ((snd Dg(k, M) Z).left p) = (snd Dg(k, M) X).left ((Dg(k, M) ◁ i).left p) := by
    rw [← Scheme.Hom.comp_apply, modHom_snd i, Scheme.Hom.comp_apply]
  have h2 : i.left ((ModObj.smul (M := Dg(k, M)) (X := Z)).left p) =
      (ModObj.smul (M := Dg(k, M)) (X := X)).left ((Dg(k, M) ◁ i).left p) := by
    rw [← Scheme.Hom.comp_apply, modHom_smul i, Scheme.Hom.comp_apply]
  show i.left ((ModObj.smul (M := Dg(k, M)) (X := Z)).left p) ∈ U
  rw [h2]
  apply hst
  rw [← h1]
  exact hp

/-- Invariant sections of a closed `T`-stable subscheme over a `T`-stable affine open lift to
invariant sections. -/
private lemma exists_invariant_lift [DecidableEq M] [IsClosedImmersion i.left] {U : X.left.Opens}
    (hU : IsAffineOpen U)
    (hst : ∀ p : (Dg(k, M) ⊗ X).left, (snd Dg(k, M) X).left p ∈ U →
      (ModObj.smul (M := Dg(k, M)) (X := X)).left p ∈ U)
    (V' : Z.left.Opens) (hV' : V' = i.left ⁻¹ᵁ U)
    (s : Γ(Z.left, V')) (hs : s ∈ homogeneousSections (0 : M) Z V') :
    ∃ r ∈ homogeneousSections (0 : M) X U, i.left.appLE U V' hV'.le r = s := by
  subst hV'
  simp only [← Scheme.Hom.app_eq_appLE]
  have hUZ : IsAffineOpen (i.left ⁻¹ᵁ U) := hU.preimage i.left
  haveI DX := (isInternal_homogeneousSections hU hst).chooseDecomposition
  haveI DZ := (isInternal_homogeneousSections hUZ (stable_comap i hst)).chooseDecomposition
  obtain ⟨r, hr⟩ := Scheme.Hom.app_surjective i.left U hU s
  refine ⟨DirectSum.decompose (fun χ : M => homogeneousSections χ X U) r 0,
    (DirectSum.decompose (fun χ : M => homogeneousSections χ X U) r 0).2, ?_⟩
  have key := decompose_map_aux (fun χ : M => homogeneousSections χ X U)
    (fun χ : M => homogeneousSections χ Z (i.left ⁻¹ᵁ U))
    (i.left.app U).hom.toAddMonoidHom (fun χ x hx => by
      have := homogeneousSections_map i χ (le_refl (i.left ⁻¹ᵁ U)) x hx
      rwa [← Scheme.Hom.app_eq_appLE] at this) r 0
  have hrs : (i.left.app U).hom.toAddMonoidHom r = s := hr
  rw [hrs, DirectSum.decompose_of_mem_same _ hs] at key
  exact key.symm

end lift

section image

variable {Z Y : Scheme.{u}} (f : Z ⟶ Y)

private lemma toImage_app_imageι_app (W : Y.Opens)
    (e : f.toImage ⁻¹ᵁ f.imageι ⁻¹ᵁ W ≤ f ⁻¹ᵁ W) (t : Γ(Y, W)) :
    f.toImage.app (f.imageι ⁻¹ᵁ W) (f.imageι.app W t) = f.appLE W (f.toImage ⁻¹ᵁ f.imageι ⁻¹ᵁ W) e t := by
  have h1 := Scheme.Hom.appLE_comp_appLE f.toImage f.imageι W (f.imageι ⁻¹ᵁ W)
    (f.toImage ⁻¹ᵁ f.imageι ⁻¹ᵁ W) le_rfl le_rfl
  have h2 := appLE_congr_hom (Scheme.Hom.toImage_imageι f) W (f.toImage ⁻¹ᵁ f.imageι ⁻¹ᵁ W)
    (by rw [Scheme.Hom.comp_preimage]) e
  have h3 := ConcreteCategory.congr_hom (h1.trans h2) t
  rw [Scheme.Hom.app_eq_appLE f.imageι, Scheme.Hom.app_eq_appLE f.toImage]
  exact h3

private lemma injective_toImage_app [QuasiCompact f] (W : Y.Opens) (hW : IsAffineOpen W) :
    Function.Injective (f.toImage.app (f.imageι ⁻¹ᵁ W)) := by
  have hsurj : Function.Surjective (f.imageι.app W) := Scheme.Hom.app_surjective _ W hW
  have hle : f.toImage ⁻¹ᵁ f.imageι ⁻¹ᵁ W ≤ f ⁻¹ᵁ W := by
    rw [← Scheme.Hom.comp_preimage, Scheme.Hom.toImage_imageι]
  have hle' : f ⁻¹ᵁ W ≤ f.toImage ⁻¹ᵁ f.imageι ⁻¹ᵁ W := by
    rw [← Scheme.Hom.comp_preimage, Scheme.Hom.toImage_imageι]
  have hker1 : RingHom.ker (f.imageι.app W).hom = f.ker.ideal ⟨W, hW⟩ :=
    f.ker.ker_subschemeι_app ⟨W, hW⟩
  have hker2 : f.ker.ideal ⟨W, hW⟩ = RingHom.ker (f.app W).hom := f.ker_apply ⟨W, hW⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨t, rfl⟩ := hsurj x
  rw [toImage_app_imageι_app f W hle t] at hx
  have h4 : f.app W t = 0 := by
    have h5 : f.appLE W (f.toImage ⁻¹ᵁ f.imageι ⁻¹ᵁ W) hle t = 0 := hx
    have h6 : Z.presheaf.map (homOfLE hle).op (f.app W t) = 0 := h5
    refine presheaf_map_injective_of_le hle hle' ?_
    rw [h6, map_zero]
  have h7 : t ∈ RingHom.ker (f.imageι.app W).hom := by
    rw [hker1, hker2]
    exact h4
  exact h7

end image

private lemma invariant_aux {X P Y : Scheme.{u}} (a pr : P ⟶ X) (π : X ⟶ Y) (hπ : a ≫ π = pr ≫ π)
    (V : Y.Opens) (t : Γ(Y, V)) (c₀ : Γ(P, ⊤)) (hc : c₀ = 1) :
    P.presheaf.map (homOfLE
        (inf_le_left : a ⁻¹ᵁ (π ⁻¹ᵁ V) ⊓ pr ⁻¹ᵁ (π ⁻¹ᵁ V) ≤ a ⁻¹ᵁ (π ⁻¹ᵁ V))).op
        (a.app (π ⁻¹ᵁ V) (π.app V t)) =
      P.presheaf.map (homOfLE
          (le_top : a ⁻¹ᵁ (π ⁻¹ᵁ V) ⊓ pr ⁻¹ᵁ (π ⁻¹ᵁ V) ≤ ⊤)).op c₀ *
        P.presheaf.map (homOfLE
          (inf_le_right : a ⁻¹ᵁ (π ⁻¹ᵁ V) ⊓ pr ⁻¹ᵁ (π ⁻¹ᵁ V) ≤ pr ⁻¹ᵁ (π ⁻¹ᵁ V))).op
          (pr.app (π ⁻¹ᵁ V) (π.app V t)) := by
  subst hc
  rw [map_one, one_mul]
  have e : a.app (π ⁻¹ᵁ V) (π.app V t) =
      P.presheaf.map (eqToHom (show a ⁻¹ᵁ (π ⁻¹ᵁ V) = pr ⁻¹ᵁ (π ⁻¹ᵁ V) from
        congrArg (fun f : P ⟶ Y => f ⁻¹ᵁ V) hπ)).op (pr.app (π ⁻¹ᵁ V) (π.app V t)) :=
    ConcreteCategory.congr_hom (Scheme.Hom.congr_app hπ V) t
  rw [e, ← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

private lemma mem_homogeneousSections_zero_of_comp_eq {k : Type u} [Field k] {M : Type u}
    [AddCommMonoid M] (X : Over (Spec (.of k)))
    [ModObj Dg(k, M) X]
    {Y : Scheme.{u}} (π : X.left ⟶ Y)
    (hπ : (ModObj.smul (M := Dg(k, M)) (X := X)).left ≫ π = (snd Dg(k, M) X).left ≫ π)
    (V : Y.Opens) (t : Γ(Y, V)) :
    π.app V t ∈ homogeneousSections (0 : M) X (π ⁻¹ᵁ V) := by
  unfold homogeneousSections
  change _ = _
  refine invariant_aux _ _ π hπ V t _ ?_
  rw [AddMonoidAlgebra.of'_apply, ← AddMonoidAlgebra.one_def, map_one]
  exact map_one _

/-- Let `π : X → Y` be a good quotient of `X` by `T = Spec k[M]`, and let `i : Z → X` be a
closed immersion of `k`-schemes which is equivariant for an action of `T` on `Z` (i.e. `Z` is a
closed subscheme of `X` with `T`-stable ideal `𝓘_Z`). Then the restriction of `π` to `Z`, viewed
as a morphism to the scheme-theoretic image `Y_Z` of `π ∘ i` (the closed subscheme of `Y` with
ideal `π_* 𝓘_Z ∩ 𝒪_Y`), is a good quotient of `Z` by `T`. -/
@[mmp "lem_tzn1_qt_closed_quotient"]
public theorem IsGoodQuotient.toImage_comp {k : Type u} [Field k] {M : Type u}
    [AddCommMonoid M] {X Z : Over (Spec (.of k))}
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X]
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) Z]
    {Y : Scheme.{u}} {π : X.left ⟶ Y} (hπ : IsGoodQuotient M π) (i : Z ⟶ X)
    [IsClosedImmersion i.left]
    [IsModHom ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) i] :
    IsGoodQuotient M (i.left ≫ π).toImage := by
  classical
  obtain ⟨hπaff, hπinv, hπV⟩ := hπ
  haveI : IsAffineHom π := hπaff
  haveI : QuasiCompact (i.left ≫ π) := inferInstance
  have hinv : (ModObj.smul (M := Dg(k, M)) (X := Z)).left ≫ (i.left ≫ π).toImage =
      (snd Dg(k, M) Z).left ≫ (i.left ≫ π).toImage := by
    rw [← cancel_mono (i.left ≫ π).imageι, Category.assoc, Category.assoc,
      Scheme.Hom.toImage_imageι, ← Category.assoc _ i.left π, modHom_smul i, Category.assoc,
      hπinv, ← Category.assoc, ← Category.assoc, modHom_snd i, Category.assoc]
  refine isGoodQuotient_of_isBasis M _ hinv
    {V | ∃ W : Y.Opens, IsAffineOpen W ∧ V = (i.left ≫ π).imageι ⁻¹ᵁ W} ?_ ?_ ?_ ?_ ?_
  · rw [TopologicalSpace.Opens.isBasis_iff_nbhd]
    intro V' x hx
    obtain ⟨O, hO, hOV⟩ := (Scheme.Hom.isClosedEmbedding
      (i.left ≫ π).imageι).isInducing.isOpen_iff.1 V'.2
    have hxO : (i.left ≫ π).imageι x ∈ (⟨O, hO⟩ : Y.Opens) := by
      have : x ∈ (i.left ≫ π).imageι ⁻¹' O := by rw [hOV]; exact hx
      exact this
    obtain ⟨W, hW, hxW, hWO⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1
      (Scheme.isBasis_affineOpens Y) hxO
    refine ⟨_, ⟨W, hW, rfl⟩, hxW, ?_⟩
    intro y hy
    have : y ∈ (i.left ≫ π).imageι ⁻¹' O := hWO hy
    rw [hOV] at this
    exact this
  · rintro V ⟨W, hW, rfl⟩
    exact hW.preimage _
  · rintro V ⟨W, hW, rfl⟩
    have h1 := (hW.preimage π).preimage i.left
    have h2 : (i.left ≫ π).toImage ⁻¹ᵁ (i.left ≫ π).imageι ⁻¹ᵁ W = i.left ⁻¹ᵁ π ⁻¹ᵁ W := by
      rw [← Scheme.Hom.comp_preimage, Scheme.Hom.toImage_imageι, Scheme.Hom.comp_preimage]
    rw [h2]
    exact h1
  · rintro V ⟨W, hW, rfl⟩
    exact injective_toImage_app _ W hW
  · rintro V ⟨W, hW, rfl⟩
    have hO : (i.left ≫ π).toImage ⁻¹ᵁ (i.left ≫ π).imageι ⁻¹ᵁ W = i.left ⁻¹ᵁ π ⁻¹ᵁ W := by
      rw [← Scheme.Hom.comp_preimage, Scheme.Hom.toImage_imageι, Scheme.Hom.comp_preimage]
    have hle : (i.left ≫ π).toImage ⁻¹ᵁ (i.left ≫ π).imageι ⁻¹ᵁ W ≤ (i.left ≫ π) ⁻¹ᵁ W := by
      rw [← Scheme.Hom.comp_preimage, Scheme.Hom.toImage_imageι]
    ext s
    constructor
    · rintro ⟨t, rfl⟩
      exact mem_homogeneousSections_zero_of_comp_eq Z _ hinv _ t
    · intro hs
      have hU : IsAffineOpen (π ⁻¹ᵁ W) := hW.preimage π
      have hst : ∀ p : (Dg(k, M) ⊗ X).left, (snd Dg(k, M) X).left p ∈ π ⁻¹ᵁ W →
          (ModObj.smul (M := Dg(k, M)) (X := X)).left p ∈ π ⁻¹ᵁ W := by
        intro p hp
        show π ((ModObj.smul (M := Dg(k, M)) (X := X)).left p) ∈ W
        have : π ((ModObj.smul (M := Dg(k, M)) (X := X)).left p) = π ((snd Dg(k, M) X).left p) := by
          rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hπinv]
        rw [this]
        exact hp
      obtain ⟨r, hr, hrs⟩ := exists_invariant_lift i hU hst
        ((i.left ≫ π).toImage ⁻¹ᵁ (i.left ≫ π).imageι ⁻¹ᵁ W) hO s hs
      have hr' : r ∈ Set.range (π.app W) := by
        rw [(hπV W hW).2]
        exact hr
      obtain ⟨t, rfl⟩ := hr'
      refine ⟨(i.left ≫ π).imageι.app W t, ?_⟩
      rw [toImage_app_imageι_app _ W hle t, ← hrs]
      have h1 := Scheme.Hom.appLE_comp_appLE i.left π W (π ⁻¹ᵁ W)
        ((i.left ≫ π).toImage ⁻¹ᵁ (i.left ≫ π).imageι ⁻¹ᵁ W) le_rfl hO.le
      have h2 := ConcreteCategory.congr_hom h1 t
      rw [← Scheme.Hom.app_eq_appLE] at h2
      exact h2.symm

end MMP

end
