module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Intersection.OneCycles
public import MMP.AlgebraicGeometry.Chow.CycleClassDegree

/-!
# Symmetry of the cohomological intersection number

For a proper scheme `X` over a field `k`, a closed subscheme `Z ⊆ X` of dimension at most `d`
and invertible sheaves `L₁, …, L_d` on `X`, the intersection number
`(L₁ ⋯ L_d · Z) = ∑_{I ⊆ {1, …, d}} (-1)^{|I|} χ(Z, 𝒪_Z(-∑_{j ∈ I} L_j))`
is symmetric: reordering the `L_j` by a permutation `σ` does not change it.

## Main results

* `Mori.sheafIntersectionNumber_comp_perm`:
  `(L_{σ(1)} ⋯ L_{σ(d)} · Z) = (L₁ ⋯ L_d · Z)` for every permutation `σ` of `{1, …, d}`.

## References

* J. Kollár, S. Mori, *Birational geometry of algebraic varieties*, 1.33–1.34
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

/-- **Symmetry of the intersection number.** For every permutation `σ` of `{1, …, d}`,
`(L_{σ(1)} ⋯ L_{σ(d)} · Z) = (L₁ ⋯ L_d · Z)`. -/
@[mmp "lem_mmp_foundation_cohomological_intersection_symmetric"]
public theorem sheafIntersectionNumber_comp_perm (k : Type u) [Field k] {X Z : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] (i : Z ⟶ X) [IsClosedImmersion i] (d : ℕ)
    (hd : topologicalKrullDim Z ≤ d) (L : Fin d → X.Modules)
    [∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L j)]
    (σ : Equiv.Perm (Fin d)) :
    sheafIntersectionNumber k f i d hd (fun j => L (σ j)) =
      sheafIntersectionNumber k f i d hd L := by
  rw [Snapper.sheafIntersectionNumber_eq_intersectionNumber,
    Snapper.sheafIntersectionNumber_eq_intersectionNumber]
  exact AlgebraicGeometry.intersectionNumber_comp_perm k f i d hd L σ

end MMP.Mori
