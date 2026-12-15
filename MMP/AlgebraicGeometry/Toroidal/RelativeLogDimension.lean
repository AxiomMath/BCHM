module
public import MMP.AlgebraicGeometry.Toroidal.ToroidalChart

/-!
# The relative logarithmic dimension of a toroidal chart

Fix a field `k`, schemes `B` and `W`, a morphism `sB : B ⟶ Spec k`, a divisor `DB` on `B`, a
morphism `f : W ⟶ B`, an ideal sheaf `DW` on `W` and a point `w` of `W`, and let
`c : ToroidalChartOverBase sB DB f DW w` be a toroidal chart of `f` at `w`. It consists of, among
other data, a number `c.r` of base functions, a toric monoid `c.Q`, a monoid homomorphism `c.θ`
from the free commutative monoid on `c.r` generators to `c.Q`, and a number `c.m` of extra
coordinates. Write `Qᵍᵖ` for the group completion of `c.Q`. The *relative logarithmic dimension* of
`c` is `c.m + rank Qᵍᵖ - c.r`: the number of extra coordinates plus the rank of the quotient of
`Qᵍᵖ` by the image of the group completion of `c.θ`.

## Main definitions

* `ToroidalChartOverBase.relativeLogDimension`: the relative logarithmic dimension
  `c.m + rank Qᵍᵖ - c.r` of a toroidal chart `c`.

## Implementation notes

* The group completion `Qᵍᵖ` is `Algebra.GrothendieckAddGroup c.Q` and its rank is
  `Module.finrank ℤ (Algebra.GrothendieckAddGroup c.Q)`.
* The value is a natural number and the subtraction is truncated subtraction on `ℕ`. Since the
  group completion of `c.θ` is injective (`ToroidalChartOverBase.injective_gp`) and `Qᵍᵖ` is a
  finitely generated free abelian group, one has `c.r ≤ rank Qᵍᵖ`, so the truncation never occurs.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW_relative]
-/

open AlgebraicGeometry

universe u

namespace MMP

/-- The *relative logarithmic dimension* `c.m + rank Qᵍᵖ - c.r` of a toroidal chart `c`, where
`Qᵍᵖ` is the group completion of the monoid `c.Q`. -/
@[mmp "def_tzn1_relative_log_dimension"]
public noncomputable abbrev ToroidalChartOverBase.relativeLogDimension {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {w : W} (c : ToroidalChartOverBase sB DB f DW w) : ℕ :=
  c.m + Module.finrank ℤ (Algebra.GrothendieckAddGroup c.Q) - c.r

end MMP
