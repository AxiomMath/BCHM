module
public import MMP.AlgebraicGeometry.Morphisms.ClosedPointsFiniteTypeField
public import MMP.AlgebraicGeometry.Morphisms.Etale.StalkMap
public import MMP.AlgebraicGeometry.Dimension.VarietyDimensionFormula

/-!
# Étale morphisms of varieties are dominant and preserve dimension

An étale morphism `g : W ⟶ X` of integral schemes, with `X` locally of finite type over a field
`k`, is dominant, and `dim W = dim X`. Dominance holds because the image `g(W)` is a nonempty open
subset of the irreducible space `X`. For the dimensions, if `w` is a closed point of `W`, then
`g(w)` is a closed point of `X`, the local rings `𝒪_{W,w}` and `𝒪_{X,g(w)}` have the same Krull
dimension, and by `dimension_formula_of_isGenericPoint` the Krull dimension of `𝒪_{W,w}` is `dim W`
and the Krull dimension of `𝒪_{X,g(w)}` is `dim X`.

## Main results

* `isDominant_and_topologicalKrullDim_eq_of_etale`: an étale morphism `g : W ⟶ X` of integral
  schemes with `X` locally of finite type over a field is dominant, and `dim W = dim X`.

## Implementation notes

Dimensions are `topologicalKrullDim`. The scheme `X` comes with a structure morphism
`sX : X ⟶ Spec k` that is locally of finite type; no structure morphism is assumed on `W`, which
is locally of finite type over `k` through `g ≫ sX` since `g` is étale. Only integrality of `W`
and `X` and local finite type of `sX` are used, not separatedness or quasi-compactness.

## References

* [Stacks Project, Tag 01UA](https://stacks.math.columbia.edu/tag/01UA)
* [Stacks Project, Tag 0A21](https://stacks.math.columbia.edu/tag/0A21)
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace MMP

/-- **Étale morphisms of varieties are dominant and preserve dimension.** An étale morphism
`g : W ⟶ X` of integral schemes, with `X` locally of finite type over a field `k`, is dominant,
and `W` and `X` have the same dimension. -/
@[mmp "lem_tsr_etale_dominant_same_dimension"]
public theorem isDominant_and_topologicalKrullDim_eq_of_etale {k : Type u} [Field k]
    {W X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType sX]
    [IsIntegral W] (g : W ⟶ X) [Etale g] :
    IsDominant g ∧ topologicalKrullDim W = topologicalKrullDim X := by
  refine ⟨⟨g.isOpenMap.isOpen_range.dense (Set.range_nonempty g)⟩, ?_⟩
  have hX : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  haveI : LocallyOfFiniteType (g ≫ sX) := inferInstance
  obtain ⟨w, -, hw⟩ := (closedPoints_of_locallyOfFiniteType_field k).2.1 (g ≫ sX)
    (Set.univ : Set W) isClosed_univ Set.univ_nonempty
  have hgw : IsClosed ({g w} : Set X) :=
    (closedPoints_of_locallyOfFiniteType_field k).2.2 (g ≫ sX) sX g rfl w hw
  have h1 := (dimension_formula_of_isGenericPoint (g ≫ sX)
    (W := TopologicalSpace.IrreducibleCloseds.closureSingleton (genericPoint W))
    (η := genericPoint W) rfl).2.2.1 w hw
  have h2 := (dimension_formula_of_isGenericPoint sX
    (W := TopologicalSpace.IrreducibleCloseds.closureSingleton (genericPoint X))
    (η := genericPoint X) rfl).2.2.1 (g w) hgw
  have h3 := (Etale.stalkMap_structure g w).2.2.2.2.2
  rw [← h1, ← h2, h3]

end MMP
