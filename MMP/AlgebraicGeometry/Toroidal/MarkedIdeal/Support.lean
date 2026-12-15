module
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Defs
public import MMP.AlgebraicGeometry.Toroidal.LogOrder.RelativeLogOrder

/-!
# The support of a marked ideal

Let $f : W \to B$ be a morphism of schemes and $D_W$ an ideal sheaf on $W$. A marked ideal on $W$
(`MarkedIdeal`) is a pair $(\mathcal{I}, a)$ of an ideal sheaf $\mathcal{I}$ on $W$ and a natural
number $a$. Its *support* is the set of points $w \in W$ at which the logarithmic order of
$\mathcal{I}$ at $w$ relative to $f$ and $D_W$ (`logOrder`) is at least $a$.

## Main definitions

* `MarkedIdeal.logSupport`: the support of a marked ideal $(\mathcal{I}, a)$ on $W$, relative to
  $f$ and $D_W$.

## Implementation notes

* The support is defined as a plain subset of $W$, with no closedness built in.
* The inequality between $a$ and the logarithmic order is taken in `ℕ∞`, so points of infinite
  logarithmic order always lie in the support.
* The name `logSupport` distinguishes it from `Resolution.MarkedIdeal.cosupport`, which uses the
  ordinary order of $\mathcal{I}$ in place of its logarithmic order relative to $f$ and $D_W$.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185], §3.7
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

namespace MarkedIdeal

/-- The *support* of a marked ideal $(\mathcal{I}, a)$ on a scheme $W$ over $B$ via `f` with
boundary ideal `DW`: the set of points of $W$ at which the logarithmic order of $\mathcal{I}$
relative to `f` and `DW` is at least $a$. -/
@[mmp "def_tzn1_mk_support"]
public def logSupport {W B : Scheme.{u}} (f : W ⟶ B) (DW : W.IdealSheafData)
    (a : MarkedIdeal W) : Set W :=
  {w | (a.m : ℕ∞) ≤ logOrder f DW a.I w}

/-- A point `w` lies in the support of a marked ideal `a` iff the marking of `a` is at most the
logarithmic order of its ideal sheaf at `w` relative to `f` and `DW`. -/
public theorem mem_logSupport_iff {W B : Scheme.{u}} {f : W ⟶ B} {DW : W.IdealSheafData}
    {a : MarkedIdeal W} {w : W} :
    w ∈ a.logSupport f DW ↔ (a.m : ℕ∞) ≤ logOrder f DW a.I w :=
  Iff.rfl

end MarkedIdeal

end MMP

end
