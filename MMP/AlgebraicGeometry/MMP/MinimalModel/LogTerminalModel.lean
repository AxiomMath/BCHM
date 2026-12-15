module
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.Singularities.Pair.DivisoriallyLogTerminal
public import MMP.AlgebraicGeometry.MMP.Contraction.NegativeContraction
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program

/-!
# Log terminal models

Let `(X, Δ)` be a log canonical log pair, with `X` projective over `U`. A *log terminal model* of
`K_X + Δ` over `U` is a birational contraction `φ : X ⤏ Y` over `U` onto a `ℚ`-factorial normal
quasi-projective variety `Y`, projective over `U`, such that `φ` is `(K_X + Δ)`-negative,
`(Y, φ_* Δ)` is a divisorially log terminal pair and `K_Y + φ_* Δ` is nef over `U`.

## Main definitions

* `BCHM.RationalMap.IsLogTerminalModel`: `φ : X ⤏ Y` is a log terminal model of `K_X + Δ` over
  `U`.

## Implementation notes

The varieties are `k`-schemes with structure morphisms `sX : X ⟶ Spec k` and `sY : Y ⟶ Spec k`, for
an arbitrary field `k` rather than `ℂ`. The canonical divisor `K` of `X`, of dimension `n`, is an
explicit argument, as in `Flips.IsLogCanonical`, which contains that `(X, Δ)` is a log pair
(`BCHM.IsLogPair`).

The birational contraction over `U`, including the projectivity of `π : X ⟶ U` and `π_Y : Y ⟶ U`,
is part of `BCHM.RationalMap.IsNegative`. The normality of `Y` is the instance `IsNormal Y`, and
`ℚ`-factoriality is `Fourfold.IsQFactorial`. The remaining instances on `Y` needed to speak of a
dlt pair on `Y` (integrality, quasi-compactness, finite type over `k`) are read off the
quasi-projectivity of `Y`, so they are not hypotheses of the definition.

The divisor `K_Y + φ_* Δ` is written `φ_* (K_X + Δ)`, the birational transform
`Mori.RationalMap.transformDivisor` of `K_X + Δ`; since `φ` is a birational contraction, `φ_* K_X`
is a canonical divisor of `Y` and `φ_* (K_X + Δ) = K_Y + φ_* Δ`. Relative nefness is
`Flips.IsRelativelyNef`, and dlt is `BCHM.IsDivisoriallyLogTerminal`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of log
  general type*][BCHM], Definition 3.6.7
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

/-- A rational map `φ : X ⤏ Y` is a *log terminal model* of `K_X + Δ` over `U` (with
`π : X ⟶ U`, `π_Y : Y ⟶ U`), for a log canonical pair `(X, Δ)` with canonical divisor `K` of `X`
of dimension `n`, if `Y` is a `ℚ`-factorial normal quasi-projective variety, `φ` is a
`(K + Δ)`-negative birational contraction over `U` (so `π_Y` is projective), `(Y, φ_* Δ)` is a
dlt pair and `K_Y + φ_* Δ = φ_* (K + Δ)` is nef over `U`. -/
@[mmp "def_voc_log_terminal_model"]
public structure IsLogTerminalModel {k : Type u} [Field k] {X Y U : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)) [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] [IsLocallyNoetherian Y] [IsNormal Y]
    (π : X ⟶ U) (πY : Y ⟶ U) (n : ℕ) (K : Divisor X) (Δ : RDivisor X) (φ : X.RationalMap Y) :
    Prop where
  /-- `(X, Δ)` is a log canonical pair with canonical divisor `K`. -/
  isLogCanonical : IsLogCanonical sX n K Δ
  /-- `Y` is a quasi-projective variety. -/
  isQuasiProjectiveVariety_target : Mori.IsQuasiProjectiveVariety k sY
  /-- `Y` is `ℚ`-factorial. -/
  isQFactorial_target : Fourfold.IsQFactorial sY
  /-- `φ` is a `(K + Δ)`-negative birational contraction over `U`. -/
  isNegative : IsNegative sX sY π πY φ (Divisor.toRDivisor K + Δ)
  /-- `(Y, φ_* Δ)` is a dlt pair. -/
  isDivisoriallyLogTerminal :
    haveI := isQuasiProjectiveVariety_target.toIsVariety
    haveI := QuasiCompact.compactSpace_of_compactSpace sY
    IsDivisoriallyLogTerminal sY (Mori.RationalMap.transformDivisor φ Δ)
  /-- `K_Y + φ_* Δ = φ_* (K + Δ)` is nef over `U`. -/
  isRelativelyNef :
    haveI
      : QuasiCompact sY := isQuasiProjectiveVariety_target.toIsVariety.toQuasiCompact
    IsRelativelyNef k sY πY (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ))

end MMP.BCHM.RationalMap

end
