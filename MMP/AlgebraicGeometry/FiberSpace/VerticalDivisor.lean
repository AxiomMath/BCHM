module
public import MMP.AlgebraicGeometry.FiberSpace.HorizontalPrimeDivisor

/-!
# Vertical divisors

Let `g : Z ⟶ S` be a morphism of schemes. A prime divisor `Q` of `Z` is *vertical* over `S` if
its image `g(Q)` is not dense in `S`, that is, if it is not horizontal
(`Mori.PrimeDivisor.IsHorizontal`). A divisor `D = ∑ dᵢ Dᵢ` on `Z` is *vertical* over `S` if every
prime divisor `Dᵢ` with `dᵢ ≠ 0` is vertical over `S`.

## Main definitions

* `Mori.DivisorWithCoeffs.IsVertical`: every prime divisor in the support of `D` is vertical over
  `S`.

## Implementation notes

Density of `g(Q)` makes sense for any morphism of schemes, and verticality of `D` depends only on
which coefficients of `D` vanish. So `Mori.DivisorWithCoeffs.IsVertical` is stated for an arbitrary
morphism of schemes `g` and for divisors with coefficients in any type `R` with a zero;
`ℚ`-divisors are the case `R = ℚ`, since `Mori.QDivisor Z` is `Mori.DivisorWithCoeffs ℚ Z`. The
definition assumes neither that `g` is dominant nor that `Z` and `S` are normal varieties.
Verticality of a single prime divisor `Q` is `¬ Q.IsHorizontal g` and is not given a separate name.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.DivisorWithCoeffs

/-- A divisor `D` on `Z` is *vertical* over `S` with respect to `g : Z ⟶ S` if every prime divisor
`Q` with nonzero coefficient in `D` is vertical over `S`, that is, `g(Q)` is not dense in `S`. -/
@[expose, mmp "def_msp_vertical"]
public def IsVertical {R : Type*} [Zero R] {Z S : Scheme.{u}} (g : Z ⟶ S)
    (D : DivisorWithCoeffs R Z) : Prop :=
  ∀ Q ∈ D.support, ¬ Q.IsHorizontal g

end MMP.Mori.DivisorWithCoeffs
