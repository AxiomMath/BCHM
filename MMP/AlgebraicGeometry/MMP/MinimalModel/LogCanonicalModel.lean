module
public import MMP.AlgebraicGeometry.MMP.MinimalModel.AmpleModel
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.Singularities.PairClasses

/-!
# Log canonical models

Let `(X, Δ)` be a log canonical log pair. A *log canonical model* of `K_X + Δ` over `U` is a
birational contraction `φ : X ⤏ Y` over `U` onto a normal quasi-projective variety `Y`,
projective over `U`, such that `φ`, together with some `ℝ`-Cartier divisor `H` on `Y`, is an ample
model of `K_X + Δ` over `U`.

## Main definitions

* `BCHM.RationalMap.IsLogCanonicalModel`: `φ : X ⤏ Y` is a log canonical model of `K_X + Δ` over
  `U`.

## Implementation notes

The varieties are `k`-schemes with structure morphisms `sX : X ⟶ Spec k` and `sY : Y ⟶ Spec k`,
for an arbitrary field `k`, rather than complex varieties. The canonical divisor `K` of `X`, of
dimension `n`, is an explicit argument of `Flips.IsLogCanonical`. The condition
`Flips.IsLogCanonical sX n K Δ` includes that `X` is a normal variety, `Δ` is a boundary and
`K + Δ` is `ℝ`-Cartier, so `(X, Δ)` is a log pair in the sense of `BCHM.IsLogPair`.

The birational contraction over `U`, including the projectivity of `π : X ⟶ U` and `π_Y : Y ⟶ U`,
is `BCHM.RationalMap.IsBirationalContractionOver`. The normality of `Y` is the instance
`IsNormal Y` together with the field `isNormalVariety` of `BCHM.RationalMap.IsAmpleModel`. The
divisor `H` is existentially quantified; its being `ℝ`-Cartier and ample over `U` is part of
`BCHM.RationalMap.IsAmpleModel`. The compactness of `Y`, a hypothesis of
`BCHM.RationalMap.IsAmpleModel`, follows from `Y` being a quasi-projective variety.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Definition 3.6.7
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

/-- A rational map `φ : X ⤏ Y` is a *log canonical model* of `K_X + Δ` over `U` (with
`π : X ⟶ U`, `π_Y : Y ⟶ U`), for a log canonical pair `(X, Δ)` with canonical divisor `K` of `X`
of dimension `n`, if `Y` is a normal quasi-projective variety, `φ` is a birational contraction over
`U` (so `π_Y` is projective) and `φ`, together with some `ℝ`-divisor `H` on `Y`, is an ample model
of `K + Δ` over `U`. -/
@[mmp "def_voc_log_canonical_model"]
public structure IsLogCanonicalModel {k : Type u} [Field k] {X Y U : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)) [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] [IsLocallyNoetherian Y] [IsNormal Y]
    (π : X ⟶ U) (πY : Y ⟶ U) (n : ℕ) (K : Divisor X) (Δ : RDivisor X) (φ : X.RationalMap Y) :
    Prop where
  /-- `(X, Δ)` is a log canonical pair with canonical divisor `K`. -/
  isLogCanonical : IsLogCanonical sX n K Δ
  /-- `Y` is a quasi-projective variety. -/
  isQuasiProjectiveVariety_target : Mori.IsQuasiProjectiveVariety k sY
  /-- `φ` is a birational contraction over `U`. -/
  isBirationalContractionOver : IsBirationalContractionOver π πY φ
  /-- `φ`, together with some `ℝ`-divisor `H` on `Y`, is an ample model of `K + Δ` over `U`. -/
  exists_isAmpleModel :
    haveI : QuasiCompact sY := isQuasiProjectiveVariety_target.toIsVariety.toQuasiCompact
    haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
    ∃ H : RDivisor Y, IsAmpleModel sX sY π πY φ (Divisor.toRDivisor K + Δ) H

end MMP.BCHM.RationalMap

end
