module
public import MMP.AlgebraicGeometry.Divisor.Canonical.TopFormGenerator

/-!
# The dimension of a variety is the transcendence degree of its function field

Let $X$ be an integral scheme locally of finite type over a field $k$. Then the Krull dimension
of the underlying space of $X$ equals the transcendence degree over $k$ of the function field
$k(X)$, the residue field at the generic point of $X$.

## Main results

* `topologicalKrullDim_eq_trdeg_functionField`: $\dim X = \operatorname{trdeg}_k k(X)$.

## Implementation notes

The function field is a $k$-algebra through the structure morphism $X \to \operatorname{Spec} k$.
The transcendence degree is a cardinal, sent to `ℕ∞` by `Cardinal.toENat`; the dimension is
`topologicalKrullDim`, valued in `WithBot ℕ∞`.

## References

* [Stacks, Tag 0A21](https://stacks.math.columbia.edu/tag/0A21)
-/
open AlgebraicGeometry

universe u

namespace MMP.Mori

/-- For an integral scheme $X$ locally of finite type over a field $k$, the Krull dimension of
$X$ equals the transcendence degree over $k$ of its function field:
$\dim X = \operatorname{trdeg}_k k(X)$. -/
@[mmp "lem_mmp_foundation_variety_dimension_trdeg"]
public theorem topologicalKrullDim_eq_trdeg_functionField {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType sX] :
    letI := functionFieldAlgebra sX
    topologicalKrullDim X = (Cardinal.toENat (Algebra.trdeg k X.functionField) : WithBot ℕ∞) :=
  (toENat_trdeg_functionField (sX := sX)).symm

end MMP.Mori
