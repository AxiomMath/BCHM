module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Snc.SncPair
public import MMP.AlgebraicGeometry.Toroidal.Chart.Defs

/-!
# Toroidal morphisms

A morphism of schemes $f \colon X \to B$, where $B$ is a scheme over a field $k$ with a divisor
$D_B$ and $D_X$ is a divisor on $X$, is *toroidal with respect to $(D_X, D_B)$* if every closed
point of $X$ has a toroidal chart of $f$ with respect to $(D_X, D_B)$ (`ToroidalChart`).

## Main definitions

* `IsToroidal`: a morphism $f \colon X \to B$ is toroidal with respect to $(D_X, D_B)$.

## Implementation notes

* `ToroidalChart` is data, so `IsToroidal` asserts that the type of toroidal charts of $f$ at each
  closed point of $X$ is nonempty.
* The definition of a toroidal morphism by Abramovich and Karu also requires that $(B, D_B)$ is an
  snc pair (`IsSNCPair`), that $X$ is a normal variety, that $D_X$ is reduced, and that
  $f^{-1}(\operatorname{Supp} D_B) \subseteq \operatorname{Supp} D_X$. Neither `IsToroidal` nor
  `ToroidalChart` imposes these conditions.

## References

* D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*, Invent. Math. 139
  (2000)
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

open MMP.Mori

/-- A morphism $f \colon X \to B$ is *toroidal with respect to $(D_X, D_B)$* if every closed point
of $X$ has a toroidal chart of $f$ with respect to $(D_X, D_B)$. -/
@[expose, mmp "def_tsr_toroidal_morphism"]
public def IsToroidal {k : Type u} [Field k] {X B : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    (DB : Divisor B) (f : X ⟶ B) (DX : Divisor X) : Prop :=
  ∀ x ∈ closedPoints X, Nonempty (ToroidalChart sB DB f DX x)

end MMP
