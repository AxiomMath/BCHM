module

public import MMP.AlgebraicGeometry.Divisor.LinearSystem.IntegralOver

/-!
# Mobile divisors over a base

Let `π : X ⟶ U` be a morphism from a normal variety `X` and `M` an integral divisor on `X`.
The divisor `M` is *mobile over `U`* if no prime divisor `P` of `X` lies in the fixed part of
the linear system `M.linearSystemOver π`: there is no `P` such that the coefficient `M' P` is at
least `1` for every member `M'` of `M.linearSystemOver π`.

## Main definitions

* `Mori.Divisor.IsMobileOver`: the predicate that `M` is mobile over `U`.

## Implementation notes

[BCHM] defines mobility for effective divisors `M ≥ 0` only. Here the predicate is stated for
every integral divisor and effectivity `0 ≤ M` is a separate hypothesis wherever it is used. The
setting is that of `Mori.Divisor.linearSystemOver`: `X` is a locally Noetherian, quasi-compact
normal scheme and `U` is an arbitrary scheme.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §3.5][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

namespace Divisor

variable {X U : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

/-- An integral divisor `M` on `X` is *mobile over `U`* (along `π : X ⟶ U`) if no prime divisor
`P` of `X` satisfies `1 ≤ M' P` for every member `M'` of the linear system
`M.linearSystemOver π`. -/
@[expose, mmp "def_bpr_mobile"]
public def IsMobileOver (π : X ⟶ U) (M : Divisor X) : Prop :=
  ¬ ∃ P : PrimeDivisor X, ∀ M' ∈ M.linearSystemOver π, 1 ≤ M' P

end Divisor

end MMP.Mori
