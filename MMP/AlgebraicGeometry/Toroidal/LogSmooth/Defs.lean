module
public import MMP.AlgebraicGeometry.Toroidal.ToroidalChart

/-!
# Log smooth schemes over a base with a divisor

For a scheme $B$ over a field $k$ with a divisor $D_B$, a *log smooth $B$-scheme* is a triple
$(W, D_W, f)$ consisting of a scheme $W$, a reduced closed subscheme $D_W ⊆ W$ (the *boundary*)
and a morphism $f : W → B$, such that every point of $W$ admits a toroidal chart
(`ToroidalChartOverBase`).

## Main definitions

* `IsLogSmoothOver`: the triple $(W, D_W, f)$ is a log smooth $B$-scheme.

## Implementation notes

* The closed subscheme $D_W$ is recorded by its ideal sheaf `DW : W.IdealSheafData`, and
  "reduced" means that the closed subscheme `DW.subscheme` is reduced.
* Being log smooth is a property of the triple, so it is a `Prop`: every point $w$ has *some*
  toroidal chart, i.e. `ToroidalChartOverBase sB DB f DW w` is nonempty.
* The condition that $(B, D_B)$ is an SNC base (`IsSNCBase`) is not part of the definition.
* The base field is an arbitrary field $k$, rather than $ℂ$.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- $(W, D_W, f)$ is a *log smooth $B$-scheme* over the base $(B, D_B)$: the boundary $D_W$ is a
reduced closed subscheme of $W$ and every point of $W$ has a toroidal chart. -/
@[mmp "def_tzn1_log_smooth_scheme"]
public structure IsLogSmoothOver {k : Type u} [Field k] {B W : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B) (DW : W.IdealSheafData) :
    Prop where
  /-- The boundary $D_W$ is a reduced closed subscheme. -/
  isReduced : IsReduced DW.subscheme
  /-- Every point of $W$ has a toroidal chart. -/
  nonempty_toroidalChartOverBase (w : W) : Nonempty (ToroidalChartOverBase sB DB f DW w)

end MMP
