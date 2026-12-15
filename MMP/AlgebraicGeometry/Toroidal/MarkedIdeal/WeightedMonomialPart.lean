module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Defs
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.Saturation

/-!
# The weighted monomial part of a marked ideal

Let `(W, D_W, f)` be a log smooth `B`-scheme, `B` lying over a field `k`, and let `(ℐ, a)` be a
marked ideal on `W` with `a ≥ 1`. The *weighted monomial part* of `(ℐ, a)` is the marked ideal
`𝒲(ℐ, a) = (ℳ(ℐ), a)`, where `ℳ(ℐ)` is the monomial saturation of `ℐ` (`monomialSaturation`):
the marking is kept and the ideal is replaced by its monomial saturation.

## Main definitions

* `MarkedIdeal.weightedMonomialPart`: the weighted monomial part `𝒲(𝔞)` of a marked ideal `𝔞`.

## Implementation notes

* The condition `a ≥ 1` is not needed to form the pair; it is a hypothesis of the results about
  it. Likewise log smoothness of `(W, D_W, f)` is not part of the definition.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185], §4.4
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §1
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

namespace MarkedIdeal

/-- The *weighted monomial part* `𝒲(ℐ, a) = (ℳ(ℐ), a)` of a marked ideal `𝔞 = (ℐ, a)` on a
`B`-scheme `(W, D_W, f)`, `B` lying over a field `k`: the monomial saturation of `ℐ`, with the
same marking `a`. -/
@[mmp "def_tzn1_mk_weighted_monomial_part"]
public noncomputable def weightedMonomialPart {k : Type u} [Field k] {B W : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (f : W ⟶ B) (DW : W.IdealSheafData) (𝔞 : MarkedIdeal W) :
    MarkedIdeal W :=
  ⟨monomialSaturation sB f DW 𝔞.I, 𝔞.m⟩

/-- The ideal of the weighted monomial part is the monomial saturation of the ideal. -/
@[simp] public theorem weightedMonomialPart_I {k : Type u} [Field k] {B W : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (f : W ⟶ B) (DW : W.IdealSheafData) (𝔞 : MarkedIdeal W) :
    (weightedMonomialPart sB f DW 𝔞).I = monomialSaturation sB f DW 𝔞.I := rfl

/-- The weighted monomial part keeps the marking. -/
@[simp] public theorem weightedMonomialPart_m {k : Type u} [Field k] {B W : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (f : W ⟶ B) (DW : W.IdealSheafData) (𝔞 : MarkedIdeal W) :
    (weightedMonomialPart sB f DW 𝔞).m = 𝔞.m := rfl

end MarkedIdeal

end MMP

end
