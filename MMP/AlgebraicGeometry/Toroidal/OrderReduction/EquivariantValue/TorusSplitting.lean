module
public import Mathlib.CategoryTheory.Monoidal.Grp
public import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Action.TorusAction

/-!
# Splitting off a torus along an equivariant map

Let a torus `T` act on a scheme `X` and let `π : X → T` be `T`-equivariant for the translation
action of `T` on itself, `π (t • x) = t * π x`. Let `X₁ = π⁻¹(1)` be the fibre over the unit. Then
the action map `T × X₁ → X`, `(t, x) ↦ t • x`, is an isomorphism; it is equivariant for translation
on the first factor, `s • (t • x) = (s * t) • x`, and it identifies `π` with the projection
`T × X₁ → T`. On points with values in a test object the inverse is
`x ↦ (π x, (π x)⁻¹ • x)`.

## Main results

* `isIso_whiskerLeft_comp_smul_of_isPullback`: for a group object `G` of a cartesian monoidal
  category acting on `X`, a morphism `π : X ⟶ G` equivariant for translation and a pullback square
  exhibiting `i : X₁ ⟶ X` as the fibre of `π` over `η : 𝟙_ ⟶ G`, the morphism
  `G ◁ i ≫ γ : G ⊗ X₁ ⟶ X` is an isomorphism, intertwines translation on `G ⊗ X₁` with the action
  on `X`, and composed with `π` is the projection `fst G X₁`.

## Implementation notes

* The statement is made for a group object `G` (`CategoryTheory.GrpObj`) of an arbitrary
  cartesian monoidal category acting on `X` through `CategoryTheory.ModObj`. The case of a split
  torus acting on a `k`-scheme is the category `Over (Spec k)`, in which the product `T × X` is
  the fibre product over `Spec k` and the actions of `IsLogAction` are instances. The argument
  uses only the group structure, through generalized points.
* The fibre `π⁻¹(1)` is any pullback of `π` along the unit `η : 𝟙_ ⟶ G`, given by a
  `CategoryTheory.IsPullback` square; for schemes it is the scheme-theoretic fibre.
* Translation of `G` on `G ⊗ X₁` along the first factor is
  `(α_ G G X₁).inv ≫ μ ▷ X₁`, and equivariance of the action map is the equation between the two
  composites `G ⊗ (G ⊗ X₁) ⟶ X`.

## References

* D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*, Invent. Math. 139
  (2000), 241–273.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

namespace MMP

section Aux

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] {G : C} [GrpObj G] {X : C}
  [ModObj G X]

private lemma smul_smul_aux {A : C} (a c : A ⟶ G) (b : A ⟶ X) :
    lift a (lift c b ≫ γ[G, X]) ≫ γ[G, X] = lift (lift a c ≫ μ[G]) b ≫ γ[G, X] := by
  have h := ModObj.mul_smul (M := G) X
  have h' : μ[G] ▷ X ≫ γ[G, X] = (α_ G G X).hom ≫ G ◁ γ[G, X] ≫ γ[G, X] := h
  have : lift (lift a c ≫ μ[G]) b = lift (lift a c) b ≫ μ[G] ▷ X := by simp
  rw [this, Category.assoc, h']
  have e : lift (lift a c) b ≫ (α_ G G X).hom = lift a (lift c b) := by
    ext <;> simp
  rw [← Category.assoc, ← Category.assoc, e, Category.assoc]
  simp [← Category.assoc]

private lemma one_smul_aux {A : C} (b : A ⟶ X) :
    lift (toUnit A ≫ η[G]) b ≫ γ[G, X] = b := by
  have h : η[G] ▷ X ≫ γ[G, X] = (λ_ X).hom := ModObj.one_smul (M := G) X
  have : lift (toUnit A ≫ η[G]) b = b ≫ (λ_ X).inv ≫ η[G] ▷ X := by
    ext <;> simp
  rw [this]; simp [h]

private lemma lift_inv_mul_aux {A : C} (a : A ⟶ G) :
    lift (a ≫ ι[G]) a ≫ μ[G] = toUnit A ≫ η[G] := by
  calc lift (a ≫ ι[G]) a ≫ μ[G] = a ≫ lift ι[G] (𝟙 G) ≫ μ[G] := by simp
    _ = _ := by rw [GrpObj.left_inv]; simp

private lemma lift_mul_inv_aux {A : C} (a : A ⟶ G) :
    lift a (a ≫ ι[G]) ≫ μ[G] = toUnit A ≫ η[G] := by
  calc lift a (a ≫ ι[G]) ≫ μ[G] = a ≫ lift (𝟙 G) ι[G] ≫ μ[G] := by simp
    _ = _ := by rw [GrpObj.right_inv]; simp

end Aux

/-- Let a group object `G` act on `X`, let `p : X ⟶ G` be equivariant for translation,
`γ ≫ p = G ◁ p ≫ μ`, and let `i : X₁ ⟶ X` be the fibre of `p` over the unit `η : 𝟙_ ⟶ G`. Then the
action map `G ⊗ X₁ ⟶ X`, `(t, x) ↦ t • x`, is an isomorphism, it identifies `p` with the
projection `G ⊗ X₁ ⟶ G`, and it is equivariant for translation on the first factor of
`G ⊗ X₁`. -/
@[mmp "lem_tzn1_al_equivariant_splitting"]
public theorem isIso_whiskerLeft_comp_smul_of_isPullback {C : Type*} [Category C]
    [CartesianMonoidalCategory C] (G : C) [GrpObj G] (X : C) [ModObj G X] (p : X ⟶ G)
    (hp : γ[G, X] ≫ p = G ◁ p ≫ μ[G]) {X₁ : C} (i : X₁ ⟶ X)
    (hi : IsPullback i (toUnit X₁) p η[G]) :
    IsIso (G ◁ i ≫ γ[G, X]) ∧ (G ◁ i ≫ γ[G, X]) ≫ p = fst G X₁ ∧
      G ◁ (G ◁ i ≫ γ[G, X]) ≫ γ[G, X] =
        (α_ G G X₁).inv ≫ μ[G] ▷ X₁ ≫ G ◁ i ≫ γ[G, X] := by
  have h2 : (G ◁ i ≫ γ[G, X]) ≫ p = fst G X₁ := by
    rw [Category.assoc, hp, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hi.w]
    simp [whiskerLeft_toUnit_comp_rightUnitor_hom]
  refine ⟨?_, h2, ?_⟩
  · have hk : (lift (p ≫ ι[G]) (𝟙 X) ≫ γ[G, X]) ≫ p = toUnit X ≫ η[G] := by
      rw [Category.assoc, hp, ← Category.assoc, lift_whiskerLeft]
      simpa using lift_inv_mul_aux p
    let q := hi.lift (lift (p ≫ ι[G]) (𝟙 X) ≫ γ[G, X]) (toUnit X) hk
    have hq : q ≫ i = lift (p ≫ ι[G]) (𝟙 X) ≫ γ[G, X] := hi.lift_fst _ _ _
    refine ⟨⟨lift p q, ?_, ?_⟩⟩
    · ext
      · simp [h2]
      · apply hi.hom_ext
        · have e : lift (fst G X₁) (snd G X₁ ≫ i) = G ◁ i := by ext <;> simp
          calc (((G ◁ i ≫ γ[G, X]) ≫ lift p q) ≫ snd G X₁) ≫ i
              = (G ◁ i ≫ γ[G, X]) ≫ (lift p q ≫ snd G X₁) ≫ i := by simp only [Category.assoc]
            _ = (G ◁ i ≫ γ[G, X]) ≫ q ≫ i := by rw [lift_snd]
            _ = (G ◁ i ≫ γ[G, X]) ≫ lift (p ≫ ι[G]) (𝟙 X) ≫ γ[G, X] := by rw [hq]
            _ = lift ((G ◁ i ≫ γ[G, X]) ≫ p ≫ ι[G]) (G ◁ i ≫ γ[G, X]) ≫ γ[G, X] := by
                rw [← Category.assoc, comp_lift]; simp
            _ = lift (fst G X₁ ≫ ι[G]) (lift (fst G X₁) (snd G X₁ ≫ i) ≫ γ[G, X]) ≫ γ[G, X] := by
                rw [← Category.assoc (G ◁ i ≫ γ[G, X]) p, h2, e]
            _ = lift (lift (fst G X₁ ≫ ι[G]) (fst G X₁) ≫ μ[G]) (snd G X₁ ≫ i) ≫ γ[G, X] :=
                smul_smul_aux _ _ _
            _ = (𝟙 (G ⊗ X₁) ≫ snd G X₁) ≫ i := by
                rw [lift_inv_mul_aux, one_smul_aux]; simp
        · exact Subsingleton.elim _ _
    · rw [← Category.assoc, lift_whiskerLeft, hq, smul_smul_aux, lift_mul_inv_aux, one_smul_aux]
  · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
      show G ◁ γ[G, X] ≫ γ[G, X] = (α_ G G X).inv ≫ μ[G] ▷ X ≫ γ[G, X] by
        have h := ModObj.mul_smul (M := G) X
        have h' : μ[G] ▷ X ≫ γ[G, X] = (α_ G G X).hom ≫ G ◁ γ[G, X] ≫ γ[G, X] := h
        rw [h']; simp]
    rw [MonoidalCategory.associator_inv_naturality_right_assoc, whisker_exchange_assoc]

end MMP
