module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Defs
public import MMP.AlgebraicGeometry.Resolution.MarkedIdeal.Basic

/-!
# Marked ideals on a log smooth scheme

A *marked ideal* on a scheme `W` ([ATW19, §3.7], [ATW20, §5.1]) is a pair `(ℐ, a)` consisting of
an ideal sheaf `ℐ ⊆ 𝒪_W` and an integer `a ≥ 0`. The notion is defined for an arbitrary scheme,
and in particular for a log smooth scheme (`IsLogSmoothOver`).

## Main definitions

* `MarkedIdeal W`: marked ideals `(ℐ, a)` on a scheme `W`, with fields `I` and `m`.

## Implementation notes

* A marked ideal on a log smooth scheme is the same datum as a marked ideal on its underlying
  scheme, so `MarkedIdeal` is a reducible abbreviation of `Resolution.MarkedIdeal`.
* The ideal sheaf `ℐ` is an `AlgebraicGeometry.Scheme.IdealSheafData`, i.e. a quasi-coherent
  ideal sheaf. A log smooth scheme over an SNC base (`IsSNCBase`) is locally noetherian, so on such
  a scheme every quasi-coherent ideal sheaf is coherent.

## References

* [ATW19] D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal
  orbifolds*, arXiv:1709.03185
* [ATW20] D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and
  principalization of ideals*, arXiv:2003.03659
-/

@[expose] public section

open AlgebraicGeometry

universe u

namespace MMP

/-- A *marked ideal* `(ℐ, a)` on a scheme `W`: an ideal sheaf `ℐ ⊆ 𝒪_W` (the field `I`) and an
integer `a ≥ 0` (the marking, the field `m`). -/
@[mmp "def_tzn1_mk_marked_ideal"]
public abbrev MarkedIdeal (W : Scheme.{u}) : Type u :=
  Resolution.MarkedIdeal W

end MMP

end
