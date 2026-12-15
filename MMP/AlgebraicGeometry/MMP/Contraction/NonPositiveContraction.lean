module
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.Morphisms.Birational.CommonResolution

/-!
# `D`-non-positive birational contractions

Let `φ : X ⤏ Y` be a birational contraction over `U` and `D` an `ℝ`-Cartier divisor on `X` whose
push-forward `D' = φ_* D` is `ℝ`-Cartier. Then `φ` is *`D`-non-positive* if there are a common
resolution `(W, p, q)` of `φ` and pull-backs `p^* D`, `q^* D'` such that `E = p^* D - q^* D'` is
effective and every prime divisor of `W` with nonzero coefficient in `E` is exceptional over `Y`
(for `q`).

## Main definitions

* `RationalMap.IsNonPositive`: the birational contraction `φ : X ⤏ Y` over `U` is
  `D`-non-positive.

## Implementation notes

The hypotheses that `D` and `φ_* D` are `ℝ`-Cartier are not separate fields: each is part of the
datum of a pull-back `Flips.IsRCartierPullback`, which contains a presentation of the divisor as a
real combination of Cartier divisors.

The resolution `W` is a normal variety (`Mori.IsCommonResolution`), hence locally noetherian and
normal; these two facts, which the pull-back of `ℝ`-Cartier divisors to `W` is stated under, are
quantified together with `W`.

A prime divisor `G` of `W` is exceptional over `Y` when the divisor `(W, q, G)` over `Y` is
exceptional, `Flips.IsExceptionalPrimeDivisor`.

## References

* C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of log
  general type*, J. Amer. Math. Soc. 23 (2010), §3.6
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

variable {k : Type u} [Field k] {X Y U : Scheme.{u}}
  [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y]

/-- A birational contraction `φ : X ⤏ Y` over `U` (with `π : X ⟶ U`, `π_Y : Y ⟶ U`) of varieties
over `k` is *`D`-non-positive*, for an `ℝ`-divisor `D` on `X`, if there are a common resolution
`p : W ⟶ X`, `q : W ⟶ Y` of `φ`, a pull-back `p^* D` of `D` and a pull-back `q^* D'` of
`D' = φ_* D` such that `E = p^* D - q^* D' ≥ 0` and every prime divisor of `W` with nonzero
coefficient in `E` is exceptional over `Y`. -/
@[mmp "def_voc_non_positive"]
public structure IsNonPositive (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)) (π : X ⟶ U)
    (πY : Y ⟶ U) (φ : X.RationalMap Y) (D : RDivisor X) : Prop where
  /-- `φ` is a birational contraction over `U`. -/
  isBirationalContractionOver : IsBirationalContractionOver π πY φ
  /-- There are a common resolution `(W, p, q)` of `φ` and pull-backs `p^* D`, `q^* (φ_* D)`
  whose difference is effective with every component exceptional over `Y`. -/
  exists_commonResolution :
    ∃ (W : Scheme.{u}) (p : W ⟶ X) (q : W ⟶ Y), IsCommonResolution sX sY φ p q ∧
      ∃ (_ : IsLocallyNoetherian W) (_ : IsNormal W) (pD qD' : RDivisor W),
        IsRCartierPullback p D pD ∧
        IsRCartierPullback q (Mori.RationalMap.transformDivisor φ D) qD' ∧
        0 ≤ pD - qD' ∧
        ∀ G : Mori.PrimeDivisor W, (pD - qD').coeff G ≠ 0 → IsExceptionalPrimeDivisor sY q G

end MMP.BCHM.RationalMap
