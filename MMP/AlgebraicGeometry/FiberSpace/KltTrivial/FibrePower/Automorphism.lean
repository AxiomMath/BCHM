module
public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import MMP.Attr

/-!
# Fibre powers of a semistable root model

Let `k` be a field, `b ≥ 1`, and `μ_b(k)` the group of `b`-th roots of unity of `k`. A semistable
root model (`Flips.IsSemistableRootModel`) includes a morphism of `k`-varieties `h : V → T` and,
for each `g ∈ μ_b(k)`, an automorphism `σ_g` of `V` with `h ∘ σ_g = h`. For `s ≥ 1`, the `s`-th
fibre power of `V` over `T` is `V^{(s)} = V ×_T ⋯ ×_T V` (`s` factors), with projections
`p_1, …, p_s` and structure morphism `h^{(s)} : V^{(s)} → T`. For `g = (g_1, …, g_s) ∈ μ_b(k)^s`,
the automorphism of `V^{(s)}` induced by `g` is `ĝ^{(s)} = σ_{g_1} ×_T ⋯ ×_T σ_{g_s}`, the unique
morphism with `p_i ∘ ĝ^{(s)} = σ_{g_i} ∘ p_i` for every `i`. The open subset `V^{(s)}_∘ ⊆ V^{(s)}`
is `p_1⁻¹(V^sm) ∩ ⋯ ∩ p_s⁻¹(V^sm)`, where `V^sm ⊆ V` is the open locus where `h` is smooth.

## Main definitions

* `Flips.widePullbackAut`: automorphisms `e_j` of the factors `Y_j` of a wide pullback `∏_B Y_j`,
  each compatible with the map `Y_j → B`, induce the automorphism `e_1 ×_B ⋯ ×_B e_s` of the wide
  pullback.

## Implementation notes

The fibre power is Mathlib's wide pullback over `Fin s`, so only the product automorphism needs a
definition. Fix a semistable root model `hM : Flips.IsSemistableRootModel …` whose arguments
include `gV : rootsOfUnity b k → (V ≅ V)`, the automorphisms `g ↦ σ_g`, and `h : V ⟶ T`. Then:
* `V^{(s)} = Limits.widePullback T (fun _ : Fin s => V) (fun _ => h)`;
* `p_i = Limits.WidePullback.π (fun _ : Fin s => h) i` and
  `h^{(s)} = Limits.WidePullback.base (fun _ : Fin s => h)`;
* for `g : Fin s → rootsOfUnity b k`,
  `ĝ^{(s)} = Flips.widePullbackAut (fun _ => h) (fun i => gV (g i)) w`, where
  `w = fun i => hM.gV_comp_h (g i)`, with `Flips.IsSemistableRootModel.gV_comp_h` the
  compatibility `σ_g ≫ h = h`;
* `V^{(s)}_∘ = ⨅ i, Limits.WidePullback.π (fun _ : Fin s => h) i ⁻¹ᵁ h.smoothLocus`, with
  `AlgebraicGeometry.Scheme.Hom.smoothLocus` (which needs `h` locally of finite presentation,
  true for a morphism of varieties).

For `s = 1` the wide pullback over `Fin 1` is canonically isomorphic to `V`, rather than equal to
it. The definition `Flips.widePullbackAut` is stated for an arbitrary index type and in an
arbitrary category in which the wide pullback exists.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace MMP.Flips

universe w v u

variable {J : Type w} {C : Type u} [Category.{v} C] {B : C} {Y : J → C}

/-- Automorphisms `e j` of the factors `Y j` of a wide pullback over `B`, each compatible with
the structure morphism `f j : Y j ⟶ B` (`(e j).hom ≫ f j = f j`), induce the automorphism
`∏_B e j` of `widePullback B Y f`, satisfying `hom ≫ π j = π j ≫ (e j).hom` and commuting with the
structure morphism to `B`. -/
@[mmp "def_msp_fibre_power"]
public noncomputable def widePullbackAut (f : ∀ j, Y j ⟶ B) [HasWidePullback B Y f]
    (e : ∀ j, Y j ≅ Y j) (w : ∀ j, (e j).hom ≫ f j = f j) :
    widePullback B Y f ≅ widePullback B Y f where
  hom := WidePullback.lift (WidePullback.base f) (fun j => WidePullback.π f j ≫ (e j).hom)
    (fun j => by simp [w])
  inv := WidePullback.lift (WidePullback.base f) (fun j => WidePullback.π f j ≫ (e j).inv)
    (fun j => by
      rw [Category.assoc, (Iso.inv_comp_eq _).mpr (w j).symm, WidePullback.π_arrow])
  hom_inv_id := WidePullback.hom_ext f _ _ (fun j => by simp) (by simp)
  inv_hom_id := WidePullback.hom_ext f _ _ (fun j => by simp) (by simp)

variable (f : ∀ j, Y j ⟶ B) [HasWidePullback B Y f] (e : ∀ j, Y j ≅ Y j)
  (w : ∀ j, (e j).hom ≫ f j = f j)

/-- The product automorphism intertwines the `j`-th projection with `(e j).hom`. -/
@[reassoc (attr := simp)]
theorem widePullbackAut_hom_π (j : J) :
    (widePullbackAut f e w).hom ≫ WidePullback.π f j = WidePullback.π f j ≫ (e j).hom := by
  simp [widePullbackAut]

/-- The product automorphism commutes with the structure morphism to the base. -/
@[reassoc (attr := simp)]
theorem widePullbackAut_hom_base :
    (widePullbackAut f e w).hom ≫ WidePullback.base f = WidePullback.base f := by
  simp [widePullbackAut]

/-- The inverse of the product automorphism intertwines the `j`-th projection with `(e j).inv`. -/
@[reassoc (attr := simp)]
theorem widePullbackAut_inv_π (j : J) :
    (widePullbackAut f e w).inv ≫ WidePullback.π f j = WidePullback.π f j ≫ (e j).inv := by
  simp [widePullbackAut]

/-- The inverse of the product automorphism commutes with the structure morphism to the base. -/
@[reassoc (attr := simp)]
theorem widePullbackAut_inv_base :
    (widePullbackAut f e w).inv ≫ WidePullback.base f = WidePullback.base f := by
  simp [widePullbackAut]

end MMP.Flips

end
