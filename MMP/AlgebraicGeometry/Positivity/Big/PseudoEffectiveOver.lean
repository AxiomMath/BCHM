module

public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree

/-!
# `ℝ`-divisors pseudo-effective over a base

Let `π : X ⟶ U` be a projective morphism from a normal variety `X` to a variety `U`. An
`ℝ`-divisor `D` on `X` is *pseudo-effective over `U`* (*`π`-pseudo-effective*) if `D + ε A` is
big over `U` for every `ℝ`-Cartier divisor `A` on `X` which is ample over `U` and every real
`ε > 0`. For `U = Spec ℂ` one says that `D` is *pseudo-effective*.

## Main definitions

* `Mori.RDivisor.IsPseudoEffectiveOver`: the `ℝ`-divisor `D` is pseudo-effective over `U` along
  `π`.

## Implementation notes

Bigness over `U` is `Mori.RDivisor.IsBigOver` and ampleness over `U` of an `ℝ`-Cartier divisor is
`Flips.IsRelativelyAmple`, which presents `A` as a positive real combination of `π`-ample Cartier
divisors, so `A` is automatically `ℝ`-Cartier. The variety `X` is an irreducible, quasi-compact,
locally Noetherian normal scheme and `U` is an arbitrary scheme. Projectivity of `π`, a standing
assumption in [BCHM], is part of the predicate. Pseudo-effectivity (over `Spec ℂ`) is
`IsPseudoEffectiveOver` for the structure morphism of `X`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §3.1][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

namespace RDivisor

variable {X U : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] [IrreducibleSpace X]
  [CompactSpace X]

/-- An `ℝ`-divisor `D` on `X` is *pseudo-effective over `U`* along `π : X ⟶ U` if `π` is
projective and `D + ε A` is big over `U` for every `ℝ`-Cartier divisor `A` on `X` ample over `U`
and every real `ε > 0`. -/
@[expose, mmp "def_voc_relatively_pseff"]
public def IsPseudoEffectiveOver (π : X ⟶ U) (D : RDivisor X) : Prop :=
  IsGrothendieckProjective π ∧
    ∀ A : RDivisor X, MMP.Flips.IsRelativelyAmple π A → ∀ ε : ℝ, 0 < ε → IsBigOver π (D + ε • A)

end RDivisor

end MMP.Mori
