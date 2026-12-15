module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.Ample.QSemiampleOver
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Positivity.Ample.SemiampleRational
public import MMP.AlgebraicGeometry.MMP.BasepointFree.NefAdjointBigBoundarySemiample
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree

/-!
# The basepoint-free theorem for klt pairs with big rational boundary

Let `π : X ⟶ U` be a morphism of normal complex projective varieties and `(X, Δ)` a Kawamata log
terminal pair whose boundary `Δ` is a `ℚ`-divisor which is big over `U`. If `K_X + Δ` is nef over
`U`, then `K_X + Δ` is `ℚ`-semiample over `U`: some positive multiple `m(K_X + Δ)` is an integral
Cartier divisor which is `π`-free.

By `Flips.IsKawamataLogTerminal.isSemiampleOver_of_isBigOver`, `K_X + Δ` is semiample over `U` as
an `ℝ`-divisor, and by `Mori.QDivisor.isQSemiampleOver_of_isSemiampleOver` a `ℚ`-divisor which is
semiample over `U` is `ℚ`-semiample over `U`.

## Main results

* `Flips.IsKawamataLogTerminal.isQSemiampleOver`: if `(X, Δ)` is klt, `Δ` is a `ℚ`-divisor big over
  `U` and `K_X + Δ` is nef over `U`, then `K_X + Δ` is `ℚ`-semiample over `U`.

## Implementation notes

* The varieties are over `ℂ`, in universe `0`, with structure morphisms `sX`, `sU`; a morphism of
  projective varieties is a morphism `π` with `π ≫ sU = sX`. The normality of `X` is part of the
  klt condition, that of `U` is the instance `[IsNormal U]`.
* The canonical divisor `K` of dimension `n` is an explicit datum of the klt pair, and the klt,
  bigness and nefness conditions are read on the `ℝ`-divisor associated with `Δ`.
* Theorem 3.9.1 of [BCHM] also assumes that `K_X + Δ` is `ℚ`-Cartier. This is not a hypothesis
  here: it is part of the conclusion, since a positive multiple of `K_X + Δ` is Cartier.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, Theorem 3.9.1][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-- **Basepoint-free theorem, rational big boundaries.** Let `π : X ⟶ U` be a morphism of normal
complex projective varieties and `(X, Δ)` a klt pair with canonical divisor `K`, where `Δ` is a
`ℚ`-divisor big over `U`. If `K + Δ` is nef over `U`, then `K + Δ` is `ℚ`-semiample over `U`. -/
@[mmp "thm_bcv_base_rational"]
public theorem IsKawamataLogTerminal.isQSemiampleOver
    {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] [IsNormal U]
    (hX : Mori.IsProjectiveVariety ℂ sX) (hU : Mori.IsProjectiveVariety ℂ sU)
    {π : X ⟶ U} (hπ : π ≫ sU = sX) {n : ℕ} {K : Divisor X} {Δ : QDivisor X}
    (hΔ : IsKawamataLogTerminal sX n K (QDivisor.toRDivisor Δ))
    (hbig : (QDivisor.toRDivisor Δ).IsBigOver π)
    (hnef : IsRelativelyNef ℂ sX π (Divisor.toRDivisor K + QDivisor.toRDivisor Δ)) :
    (Divisor.toQDivisor K + Δ).IsQSemiampleOver π := by
  have h := IsKawamataLogTerminal.isSemiampleOver_of_isBigOver hX hU hπ hΔ hbig hnef
  apply QDivisor.isQSemiampleOver_of_isSemiampleOver hU.toIsVariety π
  convert h using 1
  simp [map_add]
  exact QDivisor.toRDivisor_toQDivisor K

end MMP.Flips
