module
public import MMP.AlgebraicGeometry.Morphisms.Birational.Transform

/-!
# The closure of a divisor under an open immersion

Let `j : X ⟶ X̄` be an open immersion and `Δ = ∑ dᵢ Dᵢ` a divisor on `X`, with pairwise distinct
prime divisors `Dᵢ` and coefficients in `R` (for `R = ℝ`, an `ℝ`-divisor). The *closure* of `Δ`
in `X̄` is the divisor `Δ̄ = ∑ dᵢ \overline{j(Dᵢ)}`, where `\overline{j(Dᵢ)}` is the closure of
`j(Dᵢ)` in `X̄`, a prime divisor of `X̄`.

## Main definitions

* `DivisorWithCoeffs.closure`: the closure `Δ̄` of a divisor `Δ` on `X` under an open immersion
  `j : X ⟶ X̄`, as an additive map.

## Implementation notes

The closure is the birational transform `j_* Δ` of `Δ` under `j` (`RationalMap.transformDivisor`),
which is the push-forward of divisors along a morphism. For an open immersion `j` into a separated
scheme, every representative of the rational map defined by `j` agrees with `j` on its domain, so
the birational transform of a prime divisor `D` of `X` is the closure of `j(D)`; this closed
subset, with its reduced structure, is a prime divisor of `X̄`, with generic point `j(η_D)` and
codimension one because codimension is computed in the open subset `j(X)`. Hence no component of
`Δ` is dropped and the transform is `∑ dᵢ \overline{j(Dᵢ)}`. In [BCHM], `X` and `X̄` are normal
varieties; here the definition is given for every open immersion of schemes and every coefficient
monoid `R`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.DivisorWithCoeffs

/-- The *closure* `Δ̄ = ∑ dᵢ \overline{j(Dᵢ)}` in `Y` of a divisor `Δ = ∑ dᵢ Dᵢ` on `X` under an
open immersion `j : X ⟶ Y`: the birational transform `j_* Δ` of `Δ` under `j`. -/
@[mmp "def_bqp_closure", nolint unusedArguments]
public abbrev closure {R : Type*} [AddCommMonoid R] {X Y : Scheme.{u}} (j : X ⟶ Y)
    [IsOpenImmersion j] : DivisorWithCoeffs R X →+ DivisorWithCoeffs R Y :=
  RationalMap.transformDivisor j.toRationalMap

end MMP.Mori.DivisorWithCoeffs
