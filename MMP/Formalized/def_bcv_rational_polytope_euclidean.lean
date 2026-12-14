module
public import MMP.Formalized.def_bcv_rational_polyhedron_euclidean

/-!
# Rational polytopes in $\mathbb{R}^r$

For a natural number $r$, a subset $P \subseteq \mathbb{R}^r$ is a *rational polytope* if it is a
rational polyhedron (`IsRationalPolyhedron`) and it is bounded.

## Main definitions

* `IsRationalPolytope`: the predicate that $P \subseteq \mathbb{R}^r$ is a rational polytope.

## Implementation notes

The space $\mathbb{R}^r$ is `Fin r → ℝ`, and boundedness is `Bornology.IsBounded` for its
sup-norm bornology. All norms on $\mathbb{R}^r$ are equivalent, so boundedness does not depend on
the choice of norm. The empty set is a rational polytope.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Definition 3.7.1
-/

namespace MMP

/-- A subset $P \subseteq \mathbb{R}^r$ is a *rational polytope* if it is a rational polyhedron and
bounded. -/
@[mmp "def_bcv_rational_polytope_euclidean"]
public abbrev IsRationalPolytope {r : ℕ} (P : Set (Fin r → ℝ)) : Prop :=
  IsRationalPolyhedron P ∧ Bornology.IsBounded P

end MMP
