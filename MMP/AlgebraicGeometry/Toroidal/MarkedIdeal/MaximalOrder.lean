module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Defs
public import MMP.AlgebraicGeometry.Toroidal.LogOrder.RelativeLogOrder

/-!
# Marked ideals of maximal logarithmic order

Let `(W, D_W, f)` be a log smooth `B`-scheme and `(ℐ, a)` a marked ideal on `W`
(`MarkedIdeal`). The marked ideal *has maximal order* if `logord_{ℐ/B}(w) ≤ a` for every point
`w ∈ W`, i.e. the marking `a` bounds the relative logarithmic order of `ℐ` over `B`
(`logOrder`) everywhere on `W`.

## Main definitions

* `MarkedIdeal.HasMaximalLogOrder`: the marked ideal `(ℐ, a)` on the `B`-scheme `f : W ⟶ B`
  with boundary `D_W` has maximal order.

## Implementation notes

* The comparison `logord_{ℐ/B}(w) ≤ a` takes place in `ℕ∞`, so a marked ideal of maximal order
  has finite logarithmic order at every point.
* The definition makes sense for any morphism `f` and any ideal sheaf `D_W`; log smoothness of
  `(W, D_W, f)` is a hypothesis of the results about it, as for `logOrder`.
* The order used is the relative logarithmic order `logord_{ℐ/B}`, not the ordinary order of
  `ℐ`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185], §3.7
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

namespace MarkedIdeal

/-- A marked ideal `(ℐ, a)` on a `B`-scheme `f : W ⟶ B` with boundary ideal `D_W` *has maximal
order* if the relative logarithmic order `logord_{ℐ/B}(w)` is at most the marking `a` at every
point `w ∈ W`. -/
@[mmp "def_tzn1_mk_maximal_order"]
public def HasMaximalLogOrder {W B : Scheme.{u}} (f : W ⟶ B) (DW : W.IdealSheafData)
    (a : MarkedIdeal W) : Prop :=
  ∀ w : W, logOrder f DW a.I w ≤ (a.m : ℕ∞)

end MarkedIdeal

end MMP

end
