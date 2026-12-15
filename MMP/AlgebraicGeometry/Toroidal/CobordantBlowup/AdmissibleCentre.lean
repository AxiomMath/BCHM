module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdeal

/-!
# Admissibility of a centre for an ideal

Let `X` be a scheme, `K ⊆ 𝒪_X` an ideal sheaf, `d` a natural number, `ℐ ⊆ 𝒪_X` an ideal sheaf and
`a ≥ 0` an integer. The pair `J = K^{1/d}` is *`a`-admissible for `ℐ`* if `ℐ ⊆ J_a`, where
`J_a = J_a(K, d)` is the ideal of sections of weight `a` of `K^{1/d}` (`weightedSectionIdeal`).

## Main definitions

* `IsAdmissibleFor`: the pair `J = K^{1/d}` is `a`-admissible for `ℐ`.

## Implementation notes

* Admissibility is applied to centres on log smooth schemes (`IsToroidalCentre`), but the condition
  `ℐ ⊆ J_a` only involves the ideal sheaves `ℐ` and `J_a(K, d)`, so it is defined for an arbitrary
  ideal sheaf `K` and natural number `d` on an arbitrary scheme; the centre hypothesis is not part
  of the definition.
* Inclusion of ideal sheaves is the order `≤` on `AlgebraicGeometry.Scheme.IdealSheafData`.
* The weight `a : ℕ` is cast to `ℤ`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §4.2
-/

@[expose] public section

open AlgebraicGeometry

universe u

namespace MMP

/-- The pair `J = K^{1/d}` is *`a`-admissible for the ideal sheaf `ℐ`* if `ℐ ⊆ J_a`, the ideal of
sections of weight `a` of `K^{1/d}`. -/
@[mmp "def_tzn1_cb_admissible"]
public abbrev IsAdmissibleFor {X : Scheme.{u}} (K : X.IdealSheafData) (d : ℕ)
    (ℐ : X.IdealSheafData) (a : ℕ) : Prop :=
  ℐ ≤ weightedSectionIdeal K d a

end MMP

end
