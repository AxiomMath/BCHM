module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.Automorphism
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.RelativeCanonicalDivisor
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.DivisorPullback

/-!
# The relative canonical divisor of a fibre power

Let `p : V ⟶ X` and `h : V ⟶ T` be dominant morphisms of integral schemes over a field `k`, let
`Ω` be a rational form on `X` and `ωT` a rational form on `T` whose divisor `divisorOfForm ωT` is
Cartier, let `s` be a natural number, and consider the relative canonical divisor
`relativeCanonicalDivisor` of `V` over `T`. The *relative canonical divisor of the `s`-th fibre
power* is the `ℚ`-divisor on the `s`-th fibre power `V ×_T ⋯ ×_T V`, the wide pullback
`CategoryTheory.Limits.widePullback T (fun _ : Fin s => V) (fun _ => h)`, obtained by pulling the
relative canonical divisor back along each of the `s` projections with `fibrePowerPullback` and
summing. For a divisor `E` on `V` and an index `i : Fin s`, `fibrePowerPullback h i E` is the
closure in the fibre power of the pull-back of the restriction of `E` to the smooth locus of `h`
along the `i`-th projection, restricted to the open subscheme of the fibre power on which every
projection lands in the smooth locus of `h`.

## Main definitions

* `fibrePowerRelativeCanonicalDivisor`: the sum over `i : Fin s` of the pull-backs
  `fibrePowerPullback h i` of the relative canonical divisor of `V` over `T`, a `ℚ`-divisor on the
  `s`-th fibre power of `h`.

## Implementation notes

In [Ambro2004] the construction is made for a semistable root model of a klt-trivial fibration;
`fibrePowerRelativeCanonicalDivisor` is stated for arbitrary dominant morphisms `p : V ⟶ X` and
`h : V ⟶ T` of integral schemes, with `h` locally of finite presentation so that its smooth locus,
and hence the pull-backs `fibrePowerPullback`, are defined. The integral divisor
`relativeCanonicalDivisor` is regarded as a `ℚ`-divisor by `Divisor.toQDivisor`.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsIntegral X]

/-- The *relative canonical divisor of the `s`-th fibre power* of `h`: the `ℚ`-divisor on the wide
pullback of `s` copies of `h : V ⟶ T` given by the sum over `i : Fin s` of
`fibrePowerPullback h i` applied to `relativeCanonicalDivisor sX Ω ωT hωT p h`, regarded as a
`ℚ`-divisor. -/
@[mmp "def_msp_power_canonical"]
public noncomputable def fibrePowerRelativeCanonicalDivisor {n nT : ℕ}
    (Ω : RationalPluriForms sX n 1)
    {T : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T]
    {sT : T ⟶ Spec (.of k)} [LocallyOfFiniteType sT] (ωT : RationalPluriForms sT nT 1)
    (hωT : (divisorOfForm ωT).IsCartier)
    {V : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    (p : V ⟶ X) [IsDominant p] [LocallyOfFiniteType (p ≫ sX)] (h : V ⟶ T) [IsDominant h]
    [LocallyOfFinitePresentation h] (s : ℕ) :
    QDivisor (widePullback T (fun _ : Fin s => V) (fun _ => h)) :=
  ∑ i : Fin s, fibrePowerPullback h i
    (Divisor.toQDivisor (relativeCanonicalDivisor sX Ω ωT hωT p h))

end MMP.Flips

end
