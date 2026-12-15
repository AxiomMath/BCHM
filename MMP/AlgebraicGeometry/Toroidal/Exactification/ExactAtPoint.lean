module
public import MMP.AlgebraicGeometry.Toroidal.Exactification.ExactSharpChart

/-!
# Exactness of a log smooth scheme at a point

Let `k` be a field, `B` a `k`-scheme with a divisor `DB`, `f : W ⟶ B` a morphism of schemes and
`DW` an ideal sheaf on `W`. The triple `(W, DW, f)` is *exact at* a point `w : W` if there is a
sharp chart `c` of `(W, DW, f)` at `w` (`SharpChartOverBase`) whose monoid homomorphism `c.θ` is
exact (`SharpChartOverBase.IsExact`).

## Main definitions

* `IsExactAt`: there is an exact sharp chart of `(W, DW, f)` at `w`.

## Implementation notes

* `IsExactAt` does not assume that `(B, DB)` is an SNC base or that `(W, DW, f)` is log smooth over
  `(B, DB)`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW_relative]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- `(W, DW, f)` over `(B, DB)` is *exact at* `w`: there is a sharp chart `c` at `w` whose
monoid homomorphism `c.θ` is exact. -/
@[expose, mmp "def_tzn1_or_exact_point"]
public def IsExactAt {k : Type u} [Field k] {B W : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B) (DW : W.IdealSheafData)
    (w : W) : Prop :=
  ∃ c : SharpChartOverBase sB DB f DW w, c.IsExact

end MMP
