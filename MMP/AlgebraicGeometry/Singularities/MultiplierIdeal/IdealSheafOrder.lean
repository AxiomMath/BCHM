module
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.OrderFunction
public import StacksFrontier.AlgebraicGeometry.Divisors.FittingIdeals.Basic

/-!
# The order of an ideal sheaf along a divisor over a variety

Let `X` be a variety over a field `k`, `E = (Y, φ, E)` a divisor over `X` and `𝔞 ⊆ 𝒪_X` an ideal
sheaf. Let `η_E` be the generic point of `E` and `ξ_E = φ(η_E)` the generic point of the centre
`c_X(E)` of `E`. The *order of `𝔞` along `E`* is
`ord_E(𝔞) = inf {ord_E(f) | f ∈ 𝔞_{ξ_E}}`,
the infimum of the order function `ord_E` over the stalk `𝔞_{ξ_E} ⊆ 𝒪_{X,ξ_E} ⊆ k(X)`.

## Main definitions

* `Mori.DivisorOver.ordIdealSheaf`: the order `ord_E(𝔞) ∈ ℤ ∪ {+∞}` of an ideal sheaf `𝔞`
  along a divisor `E` over `X`.

## Implementation notes

* The point `ξ_E` is `D.f D.E.genericPoint`, the generic point of the centre
  `Mori.DivisorOver.center` (`Mori.DivisorOver.isGenericPoint_center`), which is also the centre
  `Flips.SmoothProperDivisorOver.center` of a divisor over a smooth variety.
* A germ `f ∈ 𝒪_{X,ξ_E}` pulls back to a function regular at the generic point of `E`, so
  `ord_E(f) ≥ 0`. The set of orders is therefore nonempty (it contains `ord_E(0) = ⊤`) and bounded
  below by `0`, and its infimum is taken in the conditionally complete linear order `WithTop ℤ`,
  the codomain of `Mori.DivisorOver.orderFunction`. The value `-∞` allowed in [Lazarsfeld2004]
  never occurs. The zero ideal has order `⊤`, and the unit ideal has order `0`.
* The ideal sheaf is an `AlgebraicGeometry.Scheme.IdealSheafData`, a quasi-coherent ideal sheaf;
  on a locally Noetherian scheme it is coherent. Neither the smoothness of `X` and `Y` nor the
  properness of `φ` plays a role in the definition, so it is stated for every `Mori.DivisorOver`
  and applies to `Flips.SmoothProperDivisorOver` through its parent structures.

## References

* [R. Lazarsfeld, *Positivity in algebraic geometry II*][Lazarsfeld2004], Chapter 9
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.DivisorOver

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] {sX : X ⟶ Spec (.of k)}

/-- The order of an ideal sheaf `I` on `X` along a divisor `D` over `X`: the infimum of
`D.orderFunction g` over the germs `g` of the stalk of `I` at `D.f D.E.genericPoint`, the generic
point of the centre of `D`, viewed in the function field of `X`. -/
@[mmp "def_ami_order_ideal"]
public noncomputable def ordIdealSheaf (D : DivisorOver k sX) (I : X.IdealSheafData) : WithTop ℤ :=
  ⨅ g : IdealSheafData.stalk I (D.f D.E.genericPoint),
    D.orderFunction (algebraMap (X.presheaf.stalk (D.f D.E.genericPoint)) X.functionField g)

end MMP.Mori.DivisorOver

end
