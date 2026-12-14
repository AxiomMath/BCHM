module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.SmoothWeilCartier
public import MMP.AlgebraicGeometry.Intersection.OneCycles

/-!
# Degree of an `ℝ`-divisor against a hyperplane class

Let `X` be a smooth proper variety of dimension `n` over a field `k` and `H` a divisor on `X` (for
a closed immersion `ι : X ⟶ ℙᴺ_k` into a projective space of some dimension `N`, a hyperplane
class, `𝒪_X(H) ≅ ι^* 𝒪(1)`). On a smooth variety every divisor is Cartier, so for each prime
divisor `P` the intersection number `(P · H^{n-1})` of the Cartier divisors `P, H, …, H` on `X` is
defined. An `ℝ`-divisor `D = ∑ᵢ dᵢ Dᵢ`, with distinct prime divisors `Dᵢ`, has *degree*
`deg_H(D) = ∑ᵢ dᵢ (Dᵢ · H^{n-1})`, and `D ↦ deg_H(D)` is `ℝ`-linear.

## Main definitions

* `RDivisor.hyperplaneDegree`: the `ℝ`-linear form `D ↦ deg_H(D)` on the `ℝ`-divisors of `X`.

## Implementation notes

`deg_H(D)` depends only on `H`, not on a closed immersion `ι` nor on an isomorphism
`𝒪_X(H) ≅ ι^* 𝒪(1)`, so `hyperplaneDegree` takes neither as an argument: `H` is an arbitrary
divisor on `X`, which is Cartier because `X` is smooth
(`Divisor.cartier_weil_dictionary_of_isSmoothVariety`). Any field `k` is allowed, and `X` need only
be proper over `k`, since intersection numbers are defined for proper `k`-schemes; a projective
variety is proper.

`Divisor.intersectionNumberOn`, applied to the closed subscheme `𝟙 X` of `X` and a bound
`topologicalKrullDim X ≤ n`, gives the intersection number of `n` Cartier divisors on `X`. In
`hyperplaneDegree` the `n` divisors are `P` at index `0` and `H` at each index `1, …, n - 1`, so
for `n = dim X` the intersection number is `(P · H^{n-1})`. A variety of dimension `0` has no prime
divisors, so for `n = 0` the form `hyperplaneDegree` is zero.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KollarMori], 1.33–1.34
-/

@[expose] public noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RDivisor

/-- The *degree* `deg_H(D) = ∑ᵢ dᵢ (Dᵢ · H^{n-1})` of an `ℝ`-divisor `D = ∑ᵢ dᵢ Dᵢ` on a smooth
proper variety `X` of dimension `n` over `k` against a divisor `H` (a hyperplane class), as an
`ℝ`-linear form: a prime divisor `P` goes to the intersection number `(P · H^{n-1})` of the Cartier
divisors `P, H, …, H` on `X`. -/
@[mmp "def_nak_hyperplane_degree"]
public def hyperplaneDegree {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
    [IsSmoothVariety k sX] [IsProper sX] [IsLocallyNoetherian X] [IsNormal X] (n : ℕ)
    (hn : topologicalKrullDim X ≤ n) (H : Divisor X) : RDivisor X →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun P =>
    (Divisor.intersectionNumberOn k sX (𝟙 X) n hn
      (fun j => if (j : ℕ) = 0 then Finsupp.single P 1 else H)
      (fun _ => (Divisor.cartier_weil_dictionary_of_isSmoothVariety k sX).1 _) : ℝ)

end MMP.Mori.RDivisor

end
