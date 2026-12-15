module
public import MMP.AlgebraicGeometry.MMP.Contraction.NonPositiveContraction
public import MMP.AlgebraicGeometry.Positivity.Ample.SemiampleOver

/-!
# Semiample models

Let `k` be a field, `π : X ⟶ U` a projective morphism of normal varieties over `k` and `D` an
`ℝ`-Cartier divisor on `X`. A *semiample model* of `D` over `U` is a birational contraction
`φ : X ⤏ Y` over `U` onto a normal variety `Y` over `k` with a projective morphism `πY : Y ⟶ U`,
such that `φ` is `D`-non-positive and the push-forward $φ_* D$ is semiample over `U`.

## Main definitions

* `BCHM.RationalMap.IsSemiampleModel`: `φ : X ⤏ Y` is a semiample model of `D` over `U`.

## Implementation notes

The push-forward $φ_* D$ is `Mori.RationalMap.transformDivisor φ D`. The conditions that `φ` is a
birational contraction over `U`, that `π` and `πY` are projective, and that `D` and $φ_* D$ are
`ℝ`-Cartier (expressed through pull-backs to a common resolution of `φ`) are part of
`BCHM.RationalMap.IsNonPositive`, and are not separate fields of
`BCHM.RationalMap.IsSemiampleModel`.

The normality and quasi-compactness of `Y` are the instance arguments `[IsNormal Y]` and
`[CompactSpace Y]`, which `BCHM.RationalMap.IsNonPositive` and `Mori.RDivisor.IsSemiampleOver`
require. The field `BCHM.RationalMap.IsSemiampleModel.isNormalVariety` records that `Y` is a normal
variety over `k`, which implies that `Y` is normal and quasi-compact.

Birkar, Cascini, Hacon and McKernan assume that the varieties `X` and `U` are quasi-projective;
`BCHM.RationalMap.IsSemiampleModel` does not assume quasi-projectivity of `X` or `U`.

## References

* C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of log
  general type*, J. Amer. Math. Soc. 23 (2010), Definition 3.6.5.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori

variable {k : Type u} [Field k] {X Y U : Scheme.{u}}
  [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y]

/-- For `π : X ⟶ U` and `πY : Y ⟶ U`, the rational map `φ : X ⤏ Y` is a *semiample model* of the
`ℝ`-divisor `D` over `U` if `Y` is a normal variety over `k`, `φ` is a `D`-non-positive
birational contraction over `U` (so in particular `πY` is projective), and $φ_* D$ is semiample
over `U`. -/
@[mmp "def_voc_semiample_model"]
public structure IsSemiampleModel (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)) (π : X ⟶ U)
    (πY : Y ⟶ U) (φ : X.RationalMap Y) (D : RDivisor X) : Prop where
  /-- `Y` is a normal variety over `k`. -/
  isNormalVariety : IsNormalVariety k sY
  /-- `φ` is a `D`-non-positive birational contraction over `U`. -/
  isNonPositive : IsNonPositive sX sY π πY φ D
  /-- The push-forward $φ_* D$ is semiample over `U`. -/
  isSemiampleOver : RDivisor.IsSemiampleOver πY (Mori.RationalMap.transformDivisor φ D)

end MMP.BCHM.RationalMap
