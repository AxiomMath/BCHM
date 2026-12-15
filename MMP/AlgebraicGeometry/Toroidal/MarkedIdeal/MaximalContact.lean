module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.DerivativeIdeal
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Defs
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.Defs

/-!
# Maximal contact for marked ideals on a log smooth scheme

Let `(W, D_W, f)` be a log smooth `B`-scheme over an SNC base `(B, D_B)` and `(ℐ, a)` a marked
ideal on `W` (`MarkedIdeal`) with `a ≥ 1`. A *maximal contact* for `(ℐ, a)` is a `B`-submanifold
`H ⊆ W` of codimension `1` (`IsSubmanifoldOverBase`) whose ideal sheaf satisfies
`𝓘_H ⊆ 𝒟^{(≤ a - 1)}_{W/B}(ℐ)`, the derivative ideal of `ℐ` of order `a - 1`
(`logDerivativeIdeal`).

## Main definitions

* `MarkedIdeal.IsMaximalContact`: the closed subscheme of `W` cut out by an ideal sheaf `H` is a
  maximal contact for a marked ideal on `W`.

## Implementation notes

* The submanifold `H` is given by its ideal sheaf `H : W.IdealSheafData`, and the inclusion
  `𝓘_H ⊆ 𝒟^{(≤ a - 1)}_{W/B}(ℐ)` is the order `≤` of `W.IdealSheafData`.
* The empty subscheme (`H = ⊤`) is a `B`-submanifold of every codimension, so it is a maximal
  contact exactly when `𝒟^{(≤ a - 1)}_{W/B}(ℐ)` is the unit ideal.
* The condition `a ≥ 1` is not part of the definition; for `a = 0` the truncated difference
  `a - 1` is `0` and the condition reads `𝓘_H ⊆ ℐ`.
* The definition does not require `(W, D_W, f)` to be log smooth or `(B, D_B)` to be SNC.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185], §3.7
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §6.1
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

namespace MarkedIdeal

/-- The closed subscheme `H` of a `B`-scheme `f : W ⟶ B` with boundary `D_W` (given by its ideal
sheaf) is a *maximal contact* for the marked ideal `a = (ℐ, a)`: it is a `B`-submanifold of
codimension `1` and its ideal sheaf is contained in the derivative ideal
`𝒟^{(≤ a - 1)}_{W/B}(ℐ)`. -/
@[mmp "def_tzn1_mk_maximal_contact"]
public def IsMaximalContact {k : Type u} [Field k] {B W : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B) (DW : W.IdealSheafData)
    (a : MarkedIdeal W) (H : W.IdealSheafData) : Prop :=
  IsSubmanifoldOverBase sB DB f DW H 1 ∧ H ≤ logDerivativeIdeal f DW (a.m - 1) a.I

end MarkedIdeal

end MMP

end
