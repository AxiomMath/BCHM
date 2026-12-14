module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Flip.Defs

/-!
# The relative Picard number `ρ(X/S)`

For a morphism `π : X ⟶ S` of schemes, `N¹(X/S)` is the real vector space of `ℝ`-Cartier divisors
on `X` modulo the numerically `π`-trivial ones. The *relative Picard number* is
`ρ(X/S) = dim_ℝ N¹(X/S) ∈ ℕ ∪ {∞}`.

## Main results

* `relativePicardNumber_eq_toENat_rank`: `relativePicardNumber sX π` is the real dimension, in
  `ℕ∞`, of `KCartierDivisor ℝ X ⧸ relativeNumericallyTrivialDivisors sX π`.

## Implementation notes

The relative Picard number `relativePicardNumber` is the `ℕ∞`-valued rank
`(Module.rank ℝ N¹(X/S)).toENat` of `RelativeNumericalDivisorClasses`, with the value `⊤` in the
infinite-dimensional case. [KollarFlips] takes `π` proper and `X` normal; here `π` is an arbitrary
morphism of schemes and `sX : X ⟶ Spec k` an arbitrary structure morphism.

## References

* [J. Kollár et al., *Flips and abundance for algebraic threefolds*][KollarFlips], 6.1–6.5
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-- The relative Picard number `ρ(X/S) = dim_ℝ N¹(X/S) ∈ ℕ ∪ {∞}`: the real dimension, as an
element of `ℕ∞`, of the space of `ℝ`-Cartier divisors on `X` modulo the numerically `π`-trivial
ones. -/
@[mmp "not_fa6_relative_picard_number"]
public theorem relativePicardNumber_eq_toENat_rank {k : Type u} [Field k] {X S : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (π : X ⟶ S) :
    relativePicardNumber sX π =
      (Module.rank ℝ (KCartierDivisor ℝ X ⧸ relativeNumericallyTrivialDivisors sX π)).toENat :=
  rfl

end MMP.Flips
