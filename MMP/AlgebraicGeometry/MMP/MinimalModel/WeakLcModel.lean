module
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.MMP.Contraction.NonPositiveContraction
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree

/-!
# Weak log canonical models

For a log canonical log pair `(X, Δ)` with `X` projective over a scheme `U`, a *weak log
canonical model* of `K_X + Δ` over `U` is a birational contraction `φ : X ⤏ Y` over `U` onto a
normal quasi-projective variety `Y`, projective over `U`, such that `φ` is `(K_X + Δ)`-non-positive
and `K_Y + φ_* Δ` is nef over `U`.

## Main definitions

* `BCHM.RationalMap.IsWeakLogCanonicalModel`: `φ : X ⤏ Y` is a weak log canonical model of
  `K_X + Δ` over `U`.

## Implementation notes

The varieties are `k`-schemes with structure morphisms `sX : X ⟶ Spec k` and `sY : Y ⟶ Spec k`,
for an arbitrary field `k`; [BCHM] works over `ℂ`. The canonical divisor `K` of `X`, of dimension
`n`, is an explicit argument.

Being log canonical is `Flips.IsLogCanonical`; it contains that `(X, Δ)` is a log pair
(`BCHM.IsLogPair`). The birational contraction over `U`, including the projectivity of `π : X ⟶ U`
and `π_Y : Y ⟶ U`, is part of `BCHM.RationalMap.IsNonPositive`. The normality of `Y` is the
instance `IsNormal Y`, under which non-positivity is stated.

The divisor `K_Y + φ_* Δ` is written `φ_* (K_X + Δ)`, the birational transform
`Mori.RationalMap.transformDivisor` of `K_X + Δ`. The transform is additive, and since `φ` is a
birational contraction it identifies the prime divisors of `Y` with the prime divisors of `X` not
contracted by `φ`, with the same local rings; so `φ_* K_X` is a canonical divisor `K_Y` of `Y` and
`φ_* (K_X + Δ) = K_Y + φ_* Δ`. Relative nefness is `Flips.IsRelativelyNef`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Definition 3.6.7
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

/-- A rational map `φ : X ⤏ Y` is a *weak log canonical model* of `K_X + Δ` over `U` (with
`π : X ⟶ U`, `π_Y : Y ⟶ U`), for a log canonical pair `(X, Δ)` with canonical divisor `K` of `X`
of dimension `n`, if `Y` is a normal quasi-projective variety, `φ` is a `(K + Δ)`-non-positive
birational contraction over `U` (so `π_Y` is projective) and `K_Y + φ_* Δ = φ_* (K + Δ)` is nef
over `U`. -/
@[mmp "def_voc_weak_lc_model"]
public structure IsWeakLogCanonicalModel {k : Type u} [Field k] {X Y U : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)) [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] [IsLocallyNoetherian Y] [IsNormal Y]
    (π : X ⟶ U) (πY : Y ⟶ U) (n : ℕ) (K : Divisor X) (Δ : RDivisor X) (φ : X.RationalMap Y) :
    Prop where
  /-- `(X, Δ)` is a log canonical pair with canonical divisor `K`. -/
  isLogCanonical : IsLogCanonical sX n K Δ
  /-- `Y` is a quasi-projective variety. -/
  isQuasiProjectiveVariety_target : Mori.IsQuasiProjectiveVariety k sY
  /-- `φ` is a `(K + Δ)`-non-positive birational contraction over `U`. -/
  isNonPositive : IsNonPositive sX sY π πY φ (Divisor.toRDivisor K + Δ)
  /-- `K_Y + φ_* Δ = φ_* (K + Δ)` is nef over `U`. -/
  isRelativelyNef : haveI : QuasiCompact sY :=
      isQuasiProjectiveVariety_target.toIsVariety.toQuasiCompact
    IsRelativelyNef k sY πY (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ))

end MMP.BCHM.RationalMap

end
