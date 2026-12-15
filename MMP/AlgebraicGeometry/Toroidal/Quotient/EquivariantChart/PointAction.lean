module
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import MMP.Attr

/-!
# The points of a group object act by automorphisms

Let `G` be a group object in a cartesian monoidal category `C` acting on an object `X` through
a `CategoryTheory.ModObj` structure, with action morphism `ModObj.smul : G ⊗ X ⟶ X`. For a
point `h : 𝟙_ C ⟶ G` let `σ_h : X ⟶ X` be the composite of `X ≅ 𝟙_ C ⊗ X ⟶ G ⊗ X`, given by
`h` on the first factor, with `ModObj.smul`. Then `h ↦ σ_h` is a group homomorphism from the
points of `G` to the automorphisms of `X`: the unit axiom `ModObj.one_smul` gives `σ_1 = 𝟙 X`,
the associativity axiom `ModObj.mul_smul` gives `σ_{gh} = σ_g ∘ σ_h`, and hence each `σ_h` is
invertible with inverse `σ_{h⁻¹}`.

## Main results

* `ModObj.exists_monoidHom_aut`: the points of a group object `G` act on any `G`-object `X`
  through a group homomorphism `(𝟙_ C ⟶ G) →* Aut X` sending `h` to `σ_h`.

## Implementation notes

* [AK00] states this for a finite diagonalizable group `H` over `ℂ` acting on a `ℂ`-scheme `X`,
  with the group of `ℂ`-automorphisms of `X` as target. Only the group-object axioms are used,
  so the statement here is for a group object `G` in any cartesian monoidal category `C`. The
  case of [AK00] is `C = Over (Spec ℂ)`, with `G` the affine group scheme `H` over `Spec ℂ`
  (group structure `AlgebraicGeometry.instGrpObjSpecAsOverSpec`) and `X` viewed over `Spec ℂ`.
  Then `Aut X` is the group of `ℂ`-automorphisms of `X`, and the points `𝟙_ C ⟶ G`, with the
  group structure `CategoryTheory.Hom.group`, are the `ℂ`-points of `H`, i.e. its elements.
* The morphism `X ≅ 𝟙_ C ⊗ X ⟶ G ⊗ X` is `lift (toUnit X ≫ h) (𝟙 X)`; in terms of the action
  of points on points (`CategoryTheory.Hom.smul_def`), `σ_h = (toUnit X ≫ h) • 𝟙 X`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*, Invent. Math. 139
  (2000), 241–273][AK00]
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace MMP

/-- **The points of a group object act by automorphisms.** If a group object `G` of a
cartesian monoidal category acts on `X`, then sending a point `h : 𝟙_ C ⟶ G` to the composite
`σ_h : X ⟶ G ⊗ X ⟶ X` of `lift (toUnit X ≫ h) (𝟙 X)` with the action is a group homomorphism
from the points of `G` to `Aut X`. -/
@[mmp "lem_tzn1_qt_equivariant_neighbourhood_point_action"]
public theorem ModObj.exists_monoidHom_aut {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (G : C) [GrpObj G] (X : C) [ModObj G X] :
    ∃ φ : (𝟙_ C ⟶ G) →* Aut X, ∀ h : 𝟙_ C ⟶ G,
      (φ h).asIso.hom = lift (toUnit X ≫ h) (𝟙 X) ≫ ModObj.smul (M := G) (X := X) := by
  classical
  set σ : (𝟙_ C ⟶ G) → (X ⟶ X) := fun h => lift (toUnit X ≫ h) (𝟙 X) ≫ ModObj.smul (M := G) (X := X)
    with hσ
  have hσ' : ∀ h, σ h = (toUnit X ≫ h) • (𝟙 X) := fun h => by
    rw [Hom.smul_def]
  have h1 : σ 1 = 𝟙 X := by
    rw [hσ']
    have : toUnit X ≫ (1 : 𝟙_ C ⟶ G) = 1 := by
      simp [MonObj.comp_one]
    rw [this, one_smul]
  have hmul : ∀ g h, σ (g * h) = σ h ≫ σ g := by
    intro g h
    rw [hσ', MonObj.comp_mul, mul_smul, ← hσ' h, Hom.smul_def]
    have : σ h ≫ toUnit X = toUnit X := toUnit_unique _ _
    simp only [hσ, Category.assoc, comp_lift, ← Category.assoc, this]
    simp
  refine ⟨
    { toFun := fun h => Aut.of ⟨σ h, σ h⁻¹, ?_, ?_⟩
      map_one' := ?_
      map_mul' := ?_ }, fun h => rfl⟩
  · rw [← hmul, inv_mul_cancel, h1]
  · rw [← hmul, mul_inv_cancel, h1]
  · ext
    simp [h1]
  · intro g h
    ext
    simp [hmul]

end MMP
