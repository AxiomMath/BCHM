module
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import MMP.Attr

/-!
# Equivariant open immersions along an equivariant isomorphism

Let a monoid object `G` of `Over S` act on `S`-schemes `M'₁`, `M'₂`, `N`, let `b_i : M'_i ⟶ M_i`
be morphisms to schemes `M_i` with projections `pr_V : M_i ⟶ V`, let `β : M₁ ⟶ M₂` commute with
the projections and let `β' : M'₁ ⟶ M'₂` be a `G`-equivariant isomorphism with
`b₂ ∘ β' = β ∘ b₁`. Let `D'_i` be closed subschemes of `M'_i` with `β'⁻¹(D'₂) = D'₁`, and let
`E` be a closed subscheme of `N`, which carries a morphism `pr_N : N ⟶ V`.

If `O₂ ⊆ M'₂` is a `G`-stable open with a `G`-equivariant open immersion `ι₂ : O₂ ⟶ N` such that
`pr_N ∘ ι₂ = pr_V ∘ b₂|_{O₂}` and `ι₂⁻¹(E) = D'₂ ∩ O₂`, then `O = β'⁻¹(O₂)` is a `G`-stable open
and `ι = ι₂ ∘ β'|_O : O ⟶ N` is a `G`-equivariant open immersion with
`pr_N ∘ ι = pr_V ∘ b₁|_O` and `ι⁻¹(E) = D'₁ ∩ O`.

## Main results

* `exists_isModHom_isOpenImmersion_preimage_of_isIso`: an equivariant open immersion from a
  `G`-stable open of `M'₂` into `N` transports along an equivariant isomorphism `β' : M'₁ ⟶ M'₂`.

## Implementation notes

* Everything lives in `Over S`: `G` is a monoid object, actions are `CategoryTheory.ModObj`
  structures and equivariance is `CategoryTheory.IsModHom`. Abramovich–Temkin take `G` a finite
  diagonalizable group over `ℂ`; the argument only uses that `β'` is an equivariant isomorphism.
* Closed subschemes are recorded by their ideal sheaves, preimages are
  `Scheme.IdealSheafData.comap`, and `D' ∩ O` is the preimage of `D'` along the inclusion of `O`.
* A `G`-stable open `O` is recorded by an action of `G` on `O` for which the inclusion `O ⟶ M'` is
  equivariant. The restriction `β'|_O : O ⟶ O₂` is `morphismRestrict`.

## References

* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*]
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry

universe u

namespace MMP

/-- Transport of a module structure along an isomorphism. -/
@[instance_reducible] private def modObjOfIso {C : Type*} [Category C] [MonoidalCategory C]
    {A X Y : C} [MonObj A] [ModObj A Y] (e : X ≅ Y) : ModObj A X where
  smul := A ◁ e.hom ≫ ModObj.smul (M := A) (X := Y) ≫ e.inv
  one_smul := by
    have h : (MonObj.one : 𝟙_ C ⟶ A) ▷ Y ≫ ModObj.smul (M := A) (X := Y) = (λ_ Y).hom :=
      ModObj.one_smul (M := A) (X := Y)
    change (MonObj.one : 𝟙_ C ⟶ A) ▷ X ≫
      (A ◁ e.hom ≫ ModObj.smul (M := A) (X := Y) ≫ e.inv) = (λ_ X).hom
    rw [← whisker_exchange_assoc, reassoc_of% h]
    simp
  mul_smul := by
    have h : (MonObj.mul : A ⊗ A ⟶ A) ▷ Y ≫ ModObj.smul (M := A) (X := Y) =
        (α_ A A Y).hom ≫ A ◁ ModObj.smul (M := A) (X := Y) ≫ ModObj.smul (M := A) (X := Y) :=
      ModObj.mul_smul (M := A) (X := Y)
    change (MonObj.mul : A ⊗ A ⟶ A) ▷ X ≫
      (A ◁ e.hom ≫ ModObj.smul (M := A) (X := Y) ≫ e.inv) = (α_ A A X).hom ≫
        A ◁ (A ◁ e.hom ≫ ModObj.smul (M := A) (X := Y) ≫ e.inv) ≫
          (A ◁ e.hom ≫ ModObj.smul (M := A) (X := Y) ≫ e.inv)
    rw [← whisker_exchange_assoc, reassoc_of% h]
    simp

private lemma isModHom_modObjOfIso_hom {C : Type*} [Category C] [MonoidalCategory C]
    {A X Y : C} [MonObj A] [ModObj A Y] (e : X ≅ Y) :
    letI := modObjOfIso (A := A) e
    IsModHom A e.hom := by
  letI := modObjOfIso (A := A) e
  refine ⟨?_⟩
  change (A ◁ e.hom ≫ ModObj.smul (M := A) (X := Y) ≫ e.inv) ≫ e.hom =
    A ◁ e.hom ≫ ModObj.smul (M := A) (X := Y)
  simp

/-- **Transport of an equivariant chart along an equivariant isomorphism.** Let a monoid object `G`
of `Over S` act on `M'₁`, `M'₂`, `N`, let `b_i : M'_i ⟶ M_i`, `β : M₁ ⟶ M₂` with
`pr_V ∘ β = pr_V`, and `β' : M'₁ ⟶ M'₂` an equivariant isomorphism with `b₂ ∘ β' = β ∘ b₁`, and
let `D'_i` be ideal sheaves on `M'_i` with `β'⁻¹ D'₂ = D'₁`. If `O₂ ∋ β'(x')` is a `G`-stable open
of `M'₂` and `ι₂ : O₂ ⟶ N` an equivariant open immersion with `pr_N ∘ ι₂ = pr_V ∘ b₂|_{O₂}` and
`ι₂⁻¹ E = D'₂|_{O₂}`, then `O = β'⁻¹(O₂)` is a `G`-stable open neighbourhood of `x'` and
`ι = ι₂ ∘ β'|_O` is an equivariant open immersion with `pr_N ∘ ι = pr_V ∘ b₁|_O` and
`ι⁻¹ E = D'₁|_O`. -/
@[mmp "lem_tzn1_qt_model_torific_conclusion_transport"]
public theorem exists_isModHom_isOpenImmersion_preimage_of_isIso {S : Scheme.{u}}
    (G : Over S) [MonObj G] {V M₁ M₂ : Scheme.{u}} (prV₁ : M₁ ⟶ V) (prV₂ : M₂ ⟶ V)
    (β : M₁ ⟶ M₂) (hβ : β ≫ prV₂ = prV₁)
    {M'₁ M'₂ : Over S} [ModObj G M'₁] [ModObj G M'₂] (b₁ : M'₁.left ⟶ M₁) (b₂ : M'₂.left ⟶ M₂)
    (β' : M'₁ ⟶ M'₂) [IsIso β'] (hβ'G : IsModHom G β') (hβ'b : β'.left ≫ b₂ = b₁ ≫ β)
    (D₁ : M'₁.left.IdealSheafData) (D₂ : M'₂.left.IdealSheafData) (hD : D₂.comap β'.left = D₁)
    {N : Over S} [ModObj G N] (prN : N.left ⟶ V) (E : N.left.IdealSheafData)
    (x' : M'₁.left) (O₂ : M'₂.left.Opens) (hx' : β'.left x' ∈ O₂)
    [ModObj G (Over.mk (O₂.ι ≫ M'₂.hom))]
    (hO₂ : IsModHom G (Over.homMk O₂.ι : Over.mk (O₂.ι ≫ M'₂.hom) ⟶ M'₂))
    (ι₂ : Over.mk (O₂.ι ≫ M'₂.hom) ⟶ N) (hι₂ : IsOpenImmersion ι₂.left)
    (hι₂G : IsModHom G ι₂) (hι₂pr : ι₂.left ≫ prN = O₂.ι ≫ b₂ ≫ prV₂)
    (hι₂E : E.comap ι₂.left = D₂.comap O₂.ι) :
    -- the open `O = β'⁻¹(O₂)`
    let O : M'₁.left.Opens := β'.left ⁻¹ᵁ O₂
    x' ∈ O ∧
    -- `O` is `G`-stable
    ∃ (_ : ModObj G (Over.mk (O.ι ≫ M'₁.hom))),
      IsModHom G (Over.homMk O.ι : Over.mk (O.ι ≫ M'₁.hom) ⟶ M'₁) ∧
    -- the equivariant open immersion `ι = ι₂ ∘ β'|_O : O ⟶ N`
    ∃ ι : Over.mk (O.ι ≫ M'₁.hom) ⟶ N,
      ι.left = (β'.left ∣_ O₂) ≫ ι₂.left ∧
      IsOpenImmersion ι.left ∧ IsModHom G ι ∧
      ι.left ≫ prN = O.ι ≫ b₁ ≫ prV₁ ∧
      E.comap ι.left = D₁.comap O.ι := by
  intro O
  have hres : (β'.left ∣_ O₂) ≫ O₂.ι = O.ι ≫ β'.left := morphismRestrict_ι β'.left O₂
  have hw : (β'.left ∣_ O₂) ≫ O₂.ι ≫ M'₂.hom = O.ι ≫ M'₁.hom := by
    rw [reassoc_of% hres, Over.w β']
  let e : Over.mk (O.ι ≫ M'₁.hom) ≅ Over.mk (O₂.ι ≫ M'₂.hom) :=
    Over.isoMk (asIso (β'.left ∣_ O₂)) hw
  have hcomm : e.hom ≫ Over.homMk O₂.ι = Over.homMk O.ι ≫ β' := by
    ext
    exact hres
  refine ⟨hx', modObjOfIso e, ?_, e.hom ≫ ι₂, rfl, ?_, ?_, ?_, ?_⟩
  · letI := modObjOfIso (A := G) e
    haveI : IsModHom G e.hom := isModHom_modObjOfIso_hom e
    let P : Over.mk (O₂.ι ≫ M'₂.hom) ⟶ M'₂ := Over.homMk O₂.ι
    haveI : IsModHom G (e.hom ≫ P) := inferInstance
    refine ⟨?_⟩
    rw [← cancel_mono β']
    have h1 : ModObj.smul (M := G) (X := Over.mk (O.ι ≫ M'₁.hom)) ≫ e.hom ≫ P =
        G ◁ (e.hom ≫ P) ≫ ModObj.smul (M := G) (X := M'₂) :=
      IsModHom.smul_hom (A := G) (f := e.hom ≫ P)
    have h2 : ModObj.smul (M := G) (X := M'₁) ≫ β' =
        G ◁ β' ≫ ModObj.smul (M := G) (X := M'₂) := IsModHom.smul_hom (A := G) (f := β')
    have h3 : MonoidalLeftActionStruct.actionHomRight G
        (Over.homMk O.ι : Over.mk (O.ι ≫ M'₁.hom) ⟶ M'₁) =
        G ◁ (Over.homMk O.ι : Over.mk (O.ι ≫ M'₁.hom) ⟶ M'₁) := rfl
    rw [h3, Category.assoc, Category.assoc, ← hcomm, h1, h2,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ← hcomm]
  · change IsOpenImmersion ((β'.left ∣_ O₂) ≫ ι₂.left)
    infer_instance
  · letI := modObjOfIso (A := G) e
    haveI : IsModHom G e.hom := isModHom_modObjOfIso_hom e
    infer_instance
  · change (β'.left ∣_ O₂) ≫ ι₂.left ≫ prN = _
    rw [hι₂pr, reassoc_of% hres, reassoc_of% hβ'b, hβ]
  · change E.comap ((β'.left ∣_ O₂) ≫ ι₂.left) = _
    rw [Scheme.IdealSheafData.comap_comp, hι₂E, ← Scheme.IdealSheafData.comap_comp, hres,
      Scheme.IdealSheafData.comap_comp, hD]

end MMP
