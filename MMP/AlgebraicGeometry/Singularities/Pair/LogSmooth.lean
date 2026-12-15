module

public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.Singularities.Snc.Basic

/-!
# Log smooth pairs

A log pair `(X, Δ)` is *log smooth* if `X` is smooth and the reduced divisor `∑ Dᵢ` whose
support is `Supp Δ` (the `Dᵢ` the prime divisors along which `Δ` has nonzero coefficient) is a
simple normal crossing divisor.

## Main definitions

* `IsLogSmooth`: the log pair `(X, Δ)` is log smooth.

## Implementation notes

The variety is a `k`-scheme `X` with structure morphism `sX : X ⟶ Spec k`, for an arbitrary field
`k`; [BCHM] works over `k = ℂ`. Smoothness of `X` is `Mori.IsSmoothScheme sX`, the reduced divisor
on `Supp Δ` is `Intersection.reducedDivisor Δ`, and snc divisors are `Flips.IsSNCDivisor`. Being a
log pair, `IsLogPair`, is a field of the structure.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
  [IsLocallyNoetherian X] [IsNormal X]

/-- A log pair `(X, Δ)` is *log smooth* if `X` is smooth over `k` and the reduced divisor with
support `Supp Δ` is a simple normal crossing divisor. -/
@[mmp "def_voc_log_smooth"]
public structure IsLogSmooth (Δ : RDivisor X) : Prop where
  /-- `(X, Δ)` is a log pair. -/
  isLogPair : IsLogPair sX Δ
  /-- `X` is smooth over `k`. -/
  isSmoothScheme : IsSmoothScheme sX
  /-- The reduced divisor with support `Supp Δ` is an snc divisor. -/
  isSNCDivisor : MMP.Flips.IsSNCDivisor sX (MMP.Intersection.reducedDivisor Δ)

end MMP.BCHM
