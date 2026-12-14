module

public import MMP.Attr
public import StacksFrontier.AlgebraicGeometry.HQuasiProjectiveDimensionOne.Basic

/-!
# Proper schemes of dimension at most one over a field are projective

Let $k$ be a field and $X$ a scheme proper over $k$ whose underlying space has Krull dimension at
most one. Then $X$ is projective over $k$: there are a natural number $n$ and a closed immersion of
$X$ into $\mathbb{P}^n_k$ over $\operatorname{Spec} k$.

## Main results

* `isProjectiveMorphism_of_isProper_of_dim_le_one`: a proper scheme of dimension at most one over a
  field is projective over it.

## Implementation notes

Projectivity means that the structure morphism factors as a closed immersion into projective
$n$-space over $\operatorname{Spec} k$ followed by the projection. The dimension is the topological
Krull dimension of $X$. No reducedness, irreducibility or connectedness of $X$ is assumed.

## References

* [Stacks Project, Tag 0A26](https://stacks.math.columbia.edu/tag/0A26)
-/

open AlgebraicGeometry

namespace MMP

/-- A scheme $X$ proper over a field $k$ with $\dim X \le 1$ is projective over $k$: its structure
morphism is a closed immersion into some $\mathbb{P}^n_k$ followed by the projection. -/
@[mmp "lem_bcv_stacks_proper_curve_projective"]
public theorem isProjectiveMorphism_of_isProper_of_dim_le_one {k : Type*} [Field k]
    {X : Scheme} (f : X ⟶ Spec (.of k)) [IsProper f] (hdim : topologicalKrullDim X ≤ 1) :
    IsProjectiveMorphism f :=
  Stacks.HQuasiProjectiveDimensionOne.isProjectiveMorphism_of_isProper_of_topologicalKrullDim_le_one
    f hdim

end MMP
