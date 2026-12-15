module
public import MMP.AlgebraicGeometry.Singularities.Pair.LogSmooth
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakLcModel
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program

/-!
# Restriction settings

Let `U` be a normal projective variety. A *restriction setting* over `U` consists of projective
morphisms `π : X ⟶ U` and `π_Y : Y ⟶ U`, with `X` a smooth variety and `Y` a `ℚ`-factorial
normal variety, an `ℝ`-divisor `Δ` on `X` such that `(X, Δ)` is log smooth and `⌊Δ⌋` is a prime
divisor, and a weak log canonical model `φ : X ⤏ Y` of `K_X + Δ` over `U` with `φ_* ⌊Δ⌋ ≠ 0`.

## Main definitions

* `BCHM.IsRestrictionSetting`: `(π, π_Y, Δ, φ)` is a restriction setting over `U`.

## Implementation notes

The varieties are `k`-schemes with structure morphisms `sX`, `sY`, `sU` to `Spec k`, for an
arbitrary field `k` rather than `ℂ` as in [BCHM]. All of them are varieties over `k` through `U`:
`π ≫ sU = sX` and `π_Y ≫ sU = sY`. As in `BCHM.RationalMap.IsWeakLogCanonicalModel`, the canonical
divisor `K` of `X`, of dimension `n`, is an explicit argument.

Smoothness of `X` is part of `BCHM.IsLogSmooth`, and being a variety is part of the log pair
condition it contains. The projectivity of `π_Y` is part of the weak log canonical model condition;
the projectivity of `π` is a field. `ℚ`-factoriality is `Fourfold.IsQFactorial`, which contains
normality.

That `⌊Δ⌋` is a prime divisor says `⌊Δ⌋ = S` for some prime divisor `S`, regarded as the divisor
`Finsupp.single S 1`. The push-forward `φ_* ⌊Δ⌋` is the birational transform
`Mori.RationalMap.transformDivisor`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §§4–5
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori

/-- `(π, π_Y, Δ, φ)` is a *restriction setting* over the normal projective variety `U`:
`π : X ⟶ U` and `π_Y : Y ⟶ U` are projective, `X` is smooth, `Y` is `ℚ`-factorial, `(X, Δ)` is
log smooth with `⌊Δ⌋` a prime divisor, and `φ : X ⤏ Y` is a weak log canonical model of
`K + Δ` over `U` (for the canonical divisor `K` of `X`, of dimension `n`) with
`φ_* ⌊Δ⌋ ≠ 0`. -/
@[mmp "def_bsl_restriction_setting"]
public structure IsRestrictionSetting {k : Type u} [Field k] {X Y U : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)) (sU : U ⟶ Spec (.of k)) [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsLocallyNoetherian Y] [IsNormal Y] (π : X ⟶ U) (πY : Y ⟶ U) (n : ℕ) (K : Divisor X)
    (Δ : RDivisor X) (φ : X.RationalMap Y) : Prop where
  /-- `U` is a projective variety. -/
  isProjectiveVariety_base : Mori.IsProjectiveVariety k sU
  /-- `U` is a normal variety. -/
  isNormalVariety_base : Mori.IsNormalVariety k sU
  /-- `X` lies over `U`. -/
  comp_eq : π ≫ sU = sX
  /-- `Y` lies over `U`. -/
  comp_eq_target : πY ≫ sU = sY
  /-- `π` is projective. -/
  isGrothendieckProjective : IsGrothendieckProjective π
  /-- `Y` is `ℚ`-factorial. -/
  isQFactorial_target : Fourfold.IsQFactorial sY
  /-- `(X, Δ)` is log smooth; in particular `X` is a smooth variety. -/
  isLogSmooth : IsLogSmooth sX Δ
  /-- `⌊Δ⌋` is a prime divisor. -/
  exists_roundDown_eq_single :
    ∃ S : Mori.PrimeDivisor X, DivisorWithCoeffs.roundDown Δ = Finsupp.single S 1
  /-- `φ` is a weak log canonical model of `K + Δ` over `U`. -/
  isWeakLogCanonicalModel : RationalMap.IsWeakLogCanonicalModel sX sY π πY n K Δ φ
  /-- `φ_* ⌊Δ⌋ ≠ 0`. -/
  transformDivisor_roundDown_ne_zero :
    Mori.RationalMap.transformDivisor φ (DivisorWithCoeffs.roundDown Δ) ≠ 0

end MMP.BCHM
