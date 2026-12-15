module
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.Morphisms.Birational.CommonResolution

/-!
# `D`-negative birational contractions

Let `φ : X ⤏ Y` be a birational contraction over `U` and `D` an `ℝ`-Cartier divisor on `X` whose
push-forward `D' = φ_* D` is `ℝ`-Cartier. The map `φ` is *`D`-negative* if there are a common
resolution `(W, p, q)` of `φ` and pull-backs `p^* D`, `q^* D'` such that `E = p^* D - q^* D'` is
effective, every prime divisor of `W` with nonzero coefficient in `E` is exceptional over `Y`
(for `q`), and every prime divisor `G` of `W` whose push-forward `p_* G` is a `φ`-exceptional
prime divisor of `X` has nonzero coefficient in `E`. Equivalently, the support of `p_* E` contains
every `φ`-exceptional prime divisor of `X`.

## Main definitions

* `BCHM.RationalMap.IsNegative`: the birational contraction `φ : X ⤏ Y` over `U` is
  `D`-negative.

## Implementation notes

The defining condition is that of `BCHM.RationalMap.IsNonPositive` together with a clause on its
witnesses `(W, p, q)`, `p^* D` and `q^* D'`; the existential is therefore stated in full rather
than in terms of `BCHM.RationalMap.IsNonPositive`.

The push-forward `p_* G` of a prime divisor `G` of `W` is the birational transform
`Mori.RationalMap.transformPrimeDivisor` along `p`; "`p_* G` is the prime divisor `P`" is
`transformPrimeDivisor p.toRationalMap G = some P`, which excludes the `p`-exceptional `G`. A prime
divisor `P` of `X` is `φ`-exceptional when `Mori.RationalMap.IsExceptional φ P`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Definition 3.6.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

variable {k : Type u} [Field k] {X Y U : Scheme.{u}}
  [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y]

/-- A birational contraction `φ : X ⤏ Y` over `U` (with `π : X ⟶ U`, `π_Y : Y ⟶ U`) of varieties
over `k` is *`D`-negative*, for an `ℝ`-divisor `D` on `X`, if there are a common resolution
`p : W ⟶ X`, `q : W ⟶ Y` of `φ`, a pull-back `p^* D` of `D` and a pull-back `q^* D'` of
`D' = φ_* D` such that `E = p^* D - q^* D' ≥ 0`, every prime divisor of `W` with nonzero
coefficient in `E` is exceptional over `Y`, and every prime divisor `G` of `W` such that `p_* G`
is a `φ`-exceptional prime divisor of `X` has nonzero coefficient in `E`. -/
@[mmp "def_voc_negative"]
public structure IsNegative (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)) (π : X ⟶ U)
    (πY : Y ⟶ U) (φ : X.RationalMap Y) (D : RDivisor X) : Prop where
  /-- `φ` is a birational contraction over `U`. -/
  isBirationalContractionOver : IsBirationalContractionOver π πY φ
  /-- There are a common resolution `(W, p, q)` of `φ` and pull-backs `p^* D`, `q^* (φ_* D)`
  whose difference `E` is effective with every component exceptional over `Y`, and such that
  every prime divisor of `W` pushing forward to a `φ`-exceptional prime divisor of `X` is a
  component of `E`. -/
  exists_commonResolution :
    ∃ (W : Scheme.{u}) (p : W ⟶ X) (q : W ⟶ Y), IsCommonResolution sX sY φ p q ∧
      ∃ (_ : IsLocallyNoetherian W) (_ : IsNormal W) (pD qD' : RDivisor W),
        IsRCartierPullback p D pD ∧
        IsRCartierPullback q (Mori.RationalMap.transformDivisor φ D) qD' ∧
        0 ≤ pD - qD' ∧
        (∀ G : Mori.PrimeDivisor W, (pD - qD').coeff G ≠ 0 → IsExceptionalPrimeDivisor sY q G) ∧
        ∀ (G : Mori.PrimeDivisor W) (P : Mori.PrimeDivisor X),
          Mori.RationalMap.transformPrimeDivisor p.toRationalMap G = some P →
            Mori.RationalMap.IsExceptional φ P → (pD - qD').coeff G ≠ 0

end MMP.BCHM.RationalMap
