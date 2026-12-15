module
public import Mathlib
public import MMP.Attr

/-!
# Stability under a product of actions

Let $S$ be a scheme, let $G$ and $H$ be monoid objects of `Over S`, and let $G \times H$ act on
an $S$-scheme $X$. Restricting the action along the monoid morphisms $g \mapsto (g, 1)$ and
$h \mapsto (1, h)$ gives actions of $G$ and of $H$ on $X$. For a monoid object $M$ of `Over S`, an
ideal sheaf $L$ of $X$ is stable under an action $a : M \times X \to X$ if $a^{-1} L = p^{-1} L$ as
ideal sheaves of $M \times X$, where $p : M \times X \to X$ is the projection. We show that if $L$
is stable under the restricted actions of $G$ and of $H$, then it is stable under the action of
$G \times H$: since $(g, h) = (g, 1) \cdot (1, h)$, the action of $G \times H$ factors through the
actions of $H$ and of $G$ in turn, and the preimages of $L$ can be computed in two steps.

## Main results

* `comap_smul_eq_comap_snd_of_scalarRestriction`: an ideal sheaf stable under the restricted
  actions of `G` and of `H` is stable under the action of `G ⊗ H`.

## Implementation notes

* The result is stated for arbitrary monoid objects of `Over S`, such as split tori over a field,
  since only the monoid structure is used.
* The restricted actions are `Mod.scalarRestriction` along `lift (𝟙 G) (toUnit G ≫ η[H])` and
  `lift (toUnit H ≫ η[G]) (𝟙 H)`. Stability under an action of $M$ is the equation
  `L.comap (ModObj.smul).left = L.comap (snd M X).left` of ideal sheaves of `M ⊗ X`.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry

universe u

namespace MMP

private lemma prod_mul_aux {S : Scheme.{u}} {G H : Over S} [MonObj G] [MonObj H] :
    (lift (𝟙 G) (toUnit G ≫ η[H]) ⊗ₘ lift (toUnit H ≫ η[G]) (𝟙 H)) ≫ μ[G ⊗ H] =
      𝟙 (G ⊗ H) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [MonObj.tensorObj.mul_def]
    exact (fst_def _ _).symm
  · simp [MonObj.tensorObj.mul_def]
    exact (snd_def _ _).symm

private lemma assoc_aux {C : Type*} [Category C] [MonoidalCategory C] {G H M X : C}
    (a : G ⟶ M) (b : H ⟶ M) :
    (α_ G H X).hom ≫ G ◁ (b ▷ X) ≫ a ▷ (M ⊗ X) ≫ (α_ M M X).inv = (a ⊗ₘ b) ▷ X := by
  rw [MonoidalCategory.tensorHom_def, comp_whiskerRight]
  rw [whisker_exchange_assoc]
  rw [← associator_naturality_left_assoc, ← associator_naturality_middle_assoc]
  simp

private lemma smul_factor {S : Scheme.{u}} {G H X : Over S}
    [MonObj G] [MonObj H] [ModObj (G ⊗ H) X] :
    (ModObj.smul (M := G ⊗ H) (X := X)) = (α_ G H X).hom ≫
      (G ◁ ((lift (toUnit H ≫ η[G]) (𝟙 H) ▷ X) ≫ ModObj.smul (M := G ⊗ H) (X := X))) ≫
      (lift (𝟙 G) (toUnit G ≫ η[H]) ▷ X) ≫ ModObj.smul (M := G ⊗ H) (X := X) := by
  have h : μ[G ⊗ H] ▷ X ≫ ModObj.smul (M := G ⊗ H) (X := X) =
      (α_ (G ⊗ H) (G ⊗ H) X).hom ≫ (G ⊗ H) ◁ ModObj.smul (M := G ⊗ H) (X := X) ≫
        ModObj.smul (M := G ⊗ H) (X := X) :=
    ModObj.mul_smul (M := G ⊗ H) X
  have h2 : ((lift (𝟙 G) (toUnit G ≫ η[H]) ⊗ₘ lift (toUnit H ≫ η[G]) (𝟙 H)) ≫ μ[G ⊗ H]) ▷ X ≫
      (ModObj.smul (M := G ⊗ H) (X := X)) = ModObj.smul (M := G ⊗ H) (X := X) := by
    rw [prod_mul_aux]; simp
  have h3 : (G ⊗ H) ◁ ModObj.smul (M := G ⊗ H) (X := X) ≫ ModObj.smul (M := G ⊗ H) (X := X) =
      (α_ (G ⊗ H) (G ⊗ H) X).inv ≫ μ[G ⊗ H] ▷ X ≫ ModObj.smul (M := G ⊗ H) (X := X) := by
    rw [h]; simp
  rw [MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [whisker_exchange_assoc, h3, reassoc_of% (assoc_aux (X := X) _ _),
    ← comp_whiskerRight_assoc, h2]

/-- **Stability under a product of actions.** Let `G ⊗ H` act on `X` in `Over S`. If the ideal
sheaf `L` of `X` is stable under the restricted actions of `G = G × {1}` and of `H = {1} × H`,
then it is stable under the action of `G ⊗ H`: `act⁻¹ L = pr⁻¹ L`. -/
@[mmp "lem_tzn1_al_equivariant_concatenation_product_stable"]
public theorem comap_smul_eq_comap_snd_of_scalarRestriction {S : Scheme.{u}} {G H X : Over S}
    [MonObj G] [MonObj H] [ModObj (G ⊗ H) X] (L : X.left.IdealSheafData)
    (hG : L.comap (Mod.scalarRestriction (lift (𝟙 G) (toUnit G ≫ η[H])) X).smul.left =
      L.comap (snd G X).left)
    (hH : L.comap (Mod.scalarRestriction (lift (toUnit H ≫ η[G]) (𝟙 H)) X).smul.left =
      L.comap (snd H X).left) :
    L.comap (ModObj.smul (M := G ⊗ H) (X := X)).left = L.comap (snd (G ⊗ H) X).left := by
  have hG' : L.comap (lift (𝟙 G) (toUnit G ≫ η[H]) ▷ X ≫
      ModObj.smul (M := G ⊗ H) (X := X)).left = L.comap (snd G X).left := hG
  have hH' : L.comap (lift (toUnit H ≫ η[G]) (𝟙 H) ▷ X ≫
      ModObj.smul (M := G ⊗ H) (X := X)).left = L.comap (snd H X).left := hH
  rw [smul_factor, ← Category.assoc, Over.comp_left, Scheme.IdealSheafData.comap_comp,
    hG', ← Scheme.IdealSheafData.comap_comp, ← Over.comp_left, Category.assoc, whiskerLeft_snd,
    ← Category.assoc, Over.comp_left, Scheme.IdealSheafData.comap_comp, hH',
    ← Scheme.IdealSheafData.comap_comp, ← Over.comp_left, Category.assoc,
    associator_hom_snd_snd]

end MMP

end
