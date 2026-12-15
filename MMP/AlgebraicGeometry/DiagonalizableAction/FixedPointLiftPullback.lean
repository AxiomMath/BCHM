module
public import Mathlib
public import MMP.Attr

/-!
# Fixed points lift to fibre products

Let `H = Spec k[N]` be the diagonalizable group of a finite abelian group `N` (a finite subgroup
of the torus), let `φ : X ⟶ Z` and `c : Y ⟶ Z` be morphisms of `k`-schemes, and let `H` act on
`X`, `Y` and `P = X ×_Z Y` so that both projections `P ⟶ X` and `P ⟶ Y` are `H`-equivariant.
If `x`, `y` are `k`-points of `X`, `Y` with `φ ∘ x = c ∘ y` which are both fixed by a `k`-point
`h` of `H`, then the `k`-point `p = (x, y)` of `P` is fixed by `h` as well: its two components
`p_X ∘ σ_h ∘ p = σ_h ∘ x = x` and `p_Y ∘ σ_h ∘ p = σ_h ∘ y = y` agree with those of `p`.

## Main results

* `pullback_lift_comp_smul_eq_self`: the `k`-point `(x, y)` of `X ×_Z Y` is fixed by every
  `k`-point of `H` fixing both `x` and `y`.

## Implementation notes

* `H` is `Spec k[N]` viewed over `Spec k`, actions are `CategoryTheory.ModObj` structures,
  equivariance is `CategoryTheory.IsModHom`, and a `k`-point `h` of `H` acts on `X` by
  `σ_h = lift (toUnit X ≫ h) (𝟙 X) ≫ ModObj.smul`.
* The fibre product is taken in `Over (Spec k)`; the point `(x, y)` is `pullback.lift x y`.
* The source works over `ℂ` with `H` finite. Neither the field nor the finiteness of `N` plays a
  role in the argument, so `k` is any field and `N` any abelian group.

## References

* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*],
  arXiv:1407.2629
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry

universe u

namespace MMP

/-- **Fixed points lift to fibre products.** Let `H = Spec k[N]` act on `k`-schemes `X`, `Y` and
on the fibre product `X ×_Z Y` of `φ : X ⟶ Z` and `c : Y ⟶ Z`, with both projections
`H`-equivariant. If `k`-points `x` of `X` and `y` of `Y` with `x ≫ φ = y ≫ c` are fixed by the
action `σ_h` of a `k`-point `h` of `H`, then so is the `k`-point `pullback.lift x y` of
`X ×_Z Y`. -/
@[mmp "lem_tzn1_qt_slice_torified_toroidal_fixed_lift"]
public theorem pullback_lift_comp_smul_eq_self {k : Type u} [Field k] {N : Type u}
    [AddCommGroup N] {X Y Z : Over (Spec (.of k))} (φ : X ⟶ Z) (c : Y ⟶ Z)
    [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) X]
    [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) Y]
    [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) (pullback φ c)]
    (hfst : IsModHom ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
      (pullback.fst φ c))
    (hsnd : IsModHom ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
      (pullback.snd φ c))
    (h : 𝟙_ (Over (Spec (.of k))) ⟶ (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) (y : 𝟙_ (Over (Spec (.of k))) ⟶ Y)
    (hxy : x ≫ φ = y ≫ c)
    (hx : x ≫ lift (toUnit X ≫ h) (𝟙 X) ≫
        ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) (X := X) = x)
    (hy : y ≫ lift (toUnit Y ≫ h) (𝟙 Y) ≫
        ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) (X := Y) = y) :
    pullback.lift x y hxy ≫ lift (toUnit (pullback φ c) ≫ h) (𝟙 (pullback φ c)) ≫
        ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
          (X := pullback φ c) =
      pullback.lift x y hxy := by
  have key : ∀ {A B : Over (Spec (.of k))} (g : A ⟶ B),
      lift (toUnit A ≫ h) (𝟙 A) ≫
        MonoidalLeftActionStruct.actionHomRight
          ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) g =
        g ≫ lift (toUnit B ≫ h) (𝟙 B) := by
    intro A B g
    apply CartesianMonoidalCategory.hom_ext <;> simp [MonoidalLeftActionStruct.actionHomRight]
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, hfst.smul_hom, ← Category.assoc (lift _ _),
      key, Category.assoc, ← Category.assoc (pullback.lift x y hxy), pullback.lift_fst, hx]
  · rw [Category.assoc, Category.assoc, hsnd.smul_hom, ← Category.assoc (lift _ _),
      key, Category.assoc, ← Category.assoc (pullback.lift x y hxy), pullback.lift_snd, hy]

end MMP
