module
public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import MMP.Attr
public import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal

/-!
# Normality descends along flat morphisms of finite presentation

A flat morphism of schemes $g : W \to S$, locally of finite presentation, is an open map, so its
image $g(W)$ is an open subset of $S$. If $W$ is normal, then the open subscheme of $S$ supported
on $g(W)$ is normal: for a point $w \in W$ with image $x = g(w)$, the map of stalks
$\mathcal{O}_{S,x} \to \mathcal{O}_{W,w}$ is a flat local homomorphism, hence faithfully flat, and
a ring admitting a faithfully flat map to a normal domain is a normal domain.

## Main results

* `exists_isNormal_opens_eq_range_of_flat`: the image of a flat morphism of finite presentation
  from a normal scheme is an open subscheme which is normal.

## Implementation notes

`exists_isNormal_opens_eq_range_of_flat` assumes `[Flat g] [LocallyOfFinitePresentation g]`, so it
applies to every étale morphism `g`, from which both instances are inferred, and it assumes no
Noetherian hypothesis on `S`. The open subscheme supported on $g(W)$ is encoded as an open
`U : S.Opens` with `(U : Set S) = Set.range g`.

## References

* [Stacks Project, Tag 01UA](https://stacks.math.columbia.edu/tag/01UA)
* [Stacks Project, Tag 00HR](https://stacks.math.columbia.edu/tag/00HR)
* [Stacks Project, Tag 033G](https://stacks.math.columbia.edu/tag/033G)
* [Stacks Project, Tag 033H](https://stacks.math.columbia.edu/tag/033H)
-/

universe u

open AlgebraicGeometry CategoryTheory

namespace MMP

/-- The image of a flat morphism, locally of finite presentation (e.g. an étale morphism), from
a normal scheme is open, and the open subscheme it supports is normal. -/
@[mmp "lem_tsr_lib_normal_descent"]
public theorem exists_isNormal_opens_eq_range_of_flat {W S : Scheme.{u}} (g : W ⟶ S) [Flat g]
    [LocallyOfFinitePresentation g] [IsNormal W] :
    ∃ U : S.Opens, (U : Set S) = Set.range g ∧ IsNormal U := by
  have hopen : IsOpen (Set.range g) := g.isOpenMap.isOpen_range
  let U : S.Opens := ⟨Set.range g, hopen⟩
  have hU : (U : Set S) = Set.range g := rfl
  refine ⟨U, hU, ?_⟩
  have h : (⊤ : W.Opens) ≤ g ⁻¹ᵁ U := by
    intro x _
    show g x ∈ (U : Set S)
    rw [hU]; exact ⟨x, rfl⟩
  let l : W ⟶ U := W.topIso.inv ≫ g.resLE U ⊤ h
  have hl : l ≫ U.ι = g := by
    rw [Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.toIso_inv_ι,
      Category.id_comp]
  refine isNormal_of_forall_exists_flat fun x => ⟨W, l, inferInstance, inferInstance, ?_⟩
  obtain ⟨y, hy⟩ : U.ι x ∈ Set.range g := by
    have : U.ι x ∈ (U : Set S) := x.2
    rwa [hU] at this
  refine ⟨y, U.ι.isEmbedding.injective ?_⟩
  rwa [← Scheme.Hom.comp_apply, hl]

end MMP
