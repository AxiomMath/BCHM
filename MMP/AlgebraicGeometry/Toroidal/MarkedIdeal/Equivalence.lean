module
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Domination

/-!
# Equivalence of marked ideals

Let `(W, D_W, f)` be a log smooth `B`-scheme and let `𝔞 = (ℐ, a)`, `𝔟 = (𝒥, b)` be marked ideals
on `W` (`MarkedIdeal`). The marked ideals are *equivalent*, written `𝔞 ≈ 𝔟`, if each dominates
the other: `𝔞 ≼ 𝔟` and `𝔟 ≼ 𝔞` (`MarkedIdeal.IsDominatedBy`).

## Main definitions

* `MarkedIdeal.IsEquivalent`: the relation `𝔞 ≈ 𝔟` between marked ideals on the `B`-scheme
  `(W, D_W, f)`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185], §5.1
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §5.2
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

namespace MarkedIdeal

/-- The marked ideals `𝔞 = (ℐ, a)` and `𝔟 = (𝒥, b)` on the `B`-scheme `(W, D_W, f)` are
*equivalent*, written `𝔞 ≈ 𝔟`, if `𝔞 ≼ 𝔟` and `𝔟 ≼ 𝔞`. -/
@[mmp "def_tzn1_mk_equivalence"]
public def IsEquivalent {k : Type u} [Field k] {B W : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B) (DW : W.IdealSheafData)
    (𝔞 𝔟 : MarkedIdeal W) : Prop :=
  IsDominatedBy sB DB f DW 𝔞 𝔟 ∧ IsDominatedBy sB DB f DW 𝔟 𝔞

end MarkedIdeal

end MMP

end
