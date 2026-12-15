module
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import MMP.Attr

/-!
# Torus decompositions are stable under product with a torus

Let `T`, `T'`, `E` and `G` be split tori, and let `κ : T' → T` and `δ : E → T` be homomorphisms
such that the morphism `T' × E → T`, `(t, u) ↦ κ(t) δ(u)`, is an isomorphism. Give `T × G` the
componentwise multiplication and write `1` for the unit of `G`. Then the morphisms

* `(T' × G) × E → T × G`, `((t, μ), u) ↦ (κ(t), μ) · (δ(u), 1)`, and
* `T' × (E × G) → T × G`, `(t, (u, μ)) ↦ (κ(t), 1) · (δ(u), μ)`

are isomorphisms.

## Main results

* `isIso_tensorHom_mul_tensorObj_of_isIso`: if `(t, u) ↦ κ(t) δ(u)` is an isomorphism
  `T' × E → T`, then `((t, μ), u) ↦ (κ(t), μ) · (δ(u), 1)` and
  `(t, (u, μ)) ↦ (κ(t), 1) · (δ(u), μ)` are isomorphisms onto `T × G`.

## Implementation notes

* `isIso_tensorHom_mul_tensorObj_of_isIso` is stated for monoid objects `T` and `G` of a braided
  cartesian monoidal category, with arbitrary objects `T'` and `E` and arbitrary morphisms `κ` and
  `δ`; split tori over a field `k` with homomorphisms `κ`, `δ` are the case of the category
  `Over (Spec k)`. Its proof uses only that multiplication in `T ⊗ G` is componentwise and that `1`
  is the unit of `G`.
* For morphisms `κ₁ : A ⟶ T ⊗ G` and `δ₁ : B ⟶ T ⊗ G`, the morphism `(a, c) ↦ κ₁(a) δ₁(c)` is
  `(κ₁ ⊗ₘ δ₁) ≫ μ[T ⊗ G]`, the monoid structure on `T ⊗ G` being Mathlib's tensor product of
  monoid objects. The map `u ↦ (δ(u), 1)` is `lift δ (toUnit E ≫ η[G])`, and `t ↦ (κ(t), 1)` is
  `lift κ (toUnit T' ≫ η[G])`.
* `isIso_tensorHom_mul_tensorObj_of_isIso` asserts that `(T' × G) × E → T × G` and
  `T' × (E × G) → T × G` are isomorphisms as the two components of a single conjunction.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*,
  arXiv:2007.13846]
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

namespace MMP

private theorem mul_comp_fst {C : Type*} [Category C]
    [CartesianMonoidalCategory C] [BraidedCategory C] {T G : C} [MonObj T] [MonObj G] :
    μ[T ⊗ G] ≫ fst T G = (fst T G ⊗ₘ fst T G) ≫ μ[T] := by
  rw [MonObj.tensorObj.mul_def, Category.assoc, tensorHom_fst, ← Category.assoc,
    tensorμ_fst]

private theorem mul_comp_snd {C : Type*} [Category C]
    [CartesianMonoidalCategory C] [BraidedCategory C] {T G : C} [MonObj T] [MonObj G] :
    μ[T ⊗ G] ≫ snd T G = (snd T G ⊗ₘ snd T G) ≫ μ[G] := by
  rw [MonObj.tensorObj.mul_def, Category.assoc, tensorHom_snd, ← Category.assoc,
    tensorμ_snd]

private theorem assocBraid_comp_fst {C : Type*} [Category C]
    [CartesianMonoidalCategory C] [BraidedCategory C] (T' G E : C) :
    ((α_ T' G E).hom ≫ (T' ◁ (β_ G E).hom) ≫ (α_ T' E G).inv) ≫ fst (T' ⊗ E) G =
      fst T' G ▷ E := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

private theorem assocBraid_comp_snd {C : Type*} [Category C]
    [CartesianMonoidalCategory C] [BraidedCategory C] (T' G E : C) :
    ((α_ T' G E).hom ≫ (T' ◁ (β_ G E).hom) ≫ (α_ T' E G).inv) ≫ snd (T' ⊗ E) G =
      fst (T' ⊗ G) E ≫ snd T' G := by
  simp

private theorem case_one_eq {C : Type*} [Category C]
    [CartesianMonoidalCategory C] [BraidedCategory C] {T T' E G : C} [MonObj T] [MonObj G]
    (κ : T' ⟶ T) (δ : E ⟶ T) :
    (((κ ⊗ₘ 𝟙 G) ⊗ₘ lift δ (toUnit E ≫ η[G])) ≫ μ[T ⊗ G]) =
    (((α_ T' G E).hom ≫ (T' ◁ (β_ G E).hom) ≫ (α_ T' E G).inv) ≫
      (((κ ⊗ₘ δ) ≫ μ[T]) ⊗ₘ 𝟙 G)) := by
  apply CartesianMonoidalCategory.hom_ext
  · have e1 : ((κ ⊗ₘ 𝟙 G) ⊗ₘ lift δ (toUnit E ≫ η[G])) ≫ (fst T G ⊗ₘ fst T G) =
        (fst T' G ≫ κ) ⊗ₘ δ := by
      rw [tensorHom_comp_tensorHom]; simp
    have e2 : fst T' G ▷ E ≫ (κ ⊗ₘ δ) = (fst T' G ≫ κ) ⊗ₘ δ := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom]; simp
    rw [Category.assoc, mul_comp_fst, ← Category.assoc _ (fst T G ⊗ₘ fst T G), e1,
      Category.assoc, tensorHom_fst, ← Category.assoc ((α_ T' G E).hom ≫ _),
      assocBraid_comp_fst, ← Category.assoc, e2]
  · have e1 : ((κ ⊗ₘ 𝟙 G) ⊗ₘ lift δ (toUnit E ≫ η[G])) ≫ (snd T G ⊗ₘ snd T G) =
        (snd T' G) ⊗ₘ (toUnit E ≫ η[G]) := by
      rw [tensorHom_comp_tensorHom]; simp
    have e3 : snd T' G ⊗ₘ (toUnit E ≫ η[G]) = (snd T' G ⊗ₘ toUnit E) ≫ G ◁ η[G] := by
      simp [MonoidalCategory.tensorHom_def]
    rw [Category.assoc, mul_comp_snd, ← Category.assoc _ (snd T G ⊗ₘ snd T G), e1, e3,
      Category.assoc, MonObj.mul_one, Category.assoc, tensorHom_snd,
      ← Category.assoc ((α_ T' G E).hom ≫ _), assocBraid_comp_snd]
    simp [rightUnitor_hom]

private theorem case_two_eq {C : Type*} [Category C]
    [CartesianMonoidalCategory C] [BraidedCategory C] {T T' E G : C} [MonObj T] [MonObj G]
    (κ : T' ⟶ T) (δ : E ⟶ T) :
    ((lift κ (toUnit T' ≫ η[G]) ⊗ₘ (δ ⊗ₘ 𝟙 G)) ≫ μ[T ⊗ G]) =
    ((α_ T' E G).inv ≫ (((κ ⊗ₘ δ) ≫ μ[T]) ⊗ₘ 𝟙 G)) := by
  apply CartesianMonoidalCategory.hom_ext
  · have e1 : (lift κ (toUnit T' ≫ η[G]) ⊗ₘ (δ ⊗ₘ 𝟙 G)) ≫ (fst T G ⊗ₘ fst T G) =
        κ ⊗ₘ (fst E G ≫ δ) := by
      rw [tensorHom_comp_tensorHom]; simp
    have e2 : (α_ T' E G).inv ≫ fst (T' ⊗ E) G = T' ◁ fst E G := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    have e3 : T' ◁ fst E G ≫ (κ ⊗ₘ δ) = κ ⊗ₘ (fst E G ≫ δ) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom]; simp
    rw [Category.assoc, mul_comp_fst, ← Category.assoc _ (fst T G ⊗ₘ fst T G), e1,
      Category.assoc, tensorHom_fst, ← Category.assoc ((α_ T' E G).inv), e2,
      ← Category.assoc, e3]
  · have e1 : (lift κ (toUnit T' ≫ η[G]) ⊗ₘ (δ ⊗ₘ 𝟙 G)) ≫ (snd T G ⊗ₘ snd T G) =
        (toUnit T' ≫ η[G]) ⊗ₘ snd E G := by
      rw [tensorHom_comp_tensorHom]; simp
    have e3 : (toUnit T' ≫ η[G]) ⊗ₘ snd E G = (toUnit T' ⊗ₘ snd E G) ≫ (η[G] ▷ G) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom]; simp
    rw [Category.assoc, mul_comp_snd, ← Category.assoc _ (snd T G ⊗ₘ snd T G), e1, e3,
      Category.assoc, MonObj.one_mul]
    simp [leftUnitor_hom]

/-- **Torus decompositions are stable under product with a torus.** If
`(t, u) ↦ κ(t) δ(u)` is an isomorphism `T' ⊗ E ≅ T`, then (i) `((t, μ), u) ↦ (κ(t), μ) · (δ(u), 1)`
is an isomorphism `(T' ⊗ G) ⊗ E ≅ T ⊗ G`, and (ii) `(t, (u, μ)) ↦ (κ(t), 1) · (δ(u), μ)` is an
isomorphism `T' ⊗ (E ⊗ G) ≅ T ⊗ G`. -/
@[mmp "lem_tzn1_al_full_pullback_torus_split"]
public theorem isIso_tensorHom_mul_tensorObj_of_isIso {C : Type*} [Category C]
    [CartesianMonoidalCategory C] [BraidedCategory C] {T T' E G : C} [MonObj T] [MonObj G]
    (κ : T' ⟶ T) (δ : E ⟶ T) (h : IsIso ((κ ⊗ₘ δ) ≫ μ[T])) :
    IsIso (((κ ⊗ₘ 𝟙 G) ⊗ₘ lift δ (toUnit E ≫ η[G])) ≫ μ[T ⊗ G]) ∧
      IsIso ((lift κ (toUnit T' ≫ η[G]) ⊗ₘ (δ ⊗ₘ 𝟙 G)) ≫ μ[T ⊗ G]) := by
  refine ⟨?_, ?_⟩
  · rw [case_one_eq]
    infer_instance
  · rw [case_two_eq]
    infer_instance

end MMP
