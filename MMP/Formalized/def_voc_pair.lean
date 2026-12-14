module

public import MMP.AlgebraicGeometry.Divisor.Canonical.Basic
public import MMP.AlgebraicGeometry.MMP.Basic

/-!
# Log pairs

A *log pair* `(X, Δ)` is a normal variety `X` together with an effective `ℝ`-divisor `Δ ≥ 0` on
`X` for which `K_X + Δ` is `ℝ`-Cartier, where `K_X` is a canonical divisor of `X`.

## Main definitions

* `BCHM.IsLogPair`: `(X, Δ)` is a log pair.

## Implementation notes

The variety is a `k`-scheme `X` with structure morphism `sX : X ⟶ Spec k`, for an arbitrary field
`k`, rather than a complex variety.

A canonical divisor is `Mori.Divisor.IsCanonicalDivisor`, `ℝ`-Cartier divisors are the real
combinations of Cartier divisors `Flips.IsCartierCombination`, and effectivity is
`Mori.DivisorWithCoeffs.IsEffective`. Instead of fixing one canonical divisor `K_X`, a log pair
asks for the existence of a canonical divisor `K` with `K + Δ` `ℝ`-Cartier. Over `ℂ` any two
canonical divisors are linearly equivalent and being `ℝ`-Cartier is invariant under adding a
principal divisor, so whether `K_X + Δ` is `ℝ`-Cartier does not depend on the choice of `K_X`.

A log pair `(X, Δ)` is *projective* (resp. *`ℚ`-factorial*) when `X` is projective (resp.
`ℚ`-factorial). There is no separate predicate for either notion: a projective (resp.
`ℚ`-factorial) log pair is `IsLogPair sX Δ` together with the hypothesis that `X` is projective
(resp. `ℚ`-factorial).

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

/-- The pair `(X, Δ)` is a *log pair*: `X` is a normal variety over `k` and `Δ ≥ 0` is an
effective `ℝ`-divisor on `X` such that `K + Δ` is `ℝ`-Cartier for some canonical divisor `K` of
`X`. -/
@[mmp "def_voc_pair"]
public structure IsLogPair (Δ : RDivisor X) : Prop where
  /-- `X` is a normal variety over `k`. -/
  isNormalVariety : IsNormalVariety k sX
  /-- The boundary `Δ` is effective. -/
  isEffective : Δ.IsEffective
  /-- Some canonical divisor `K_X` of `X` has `K_X + Δ` `ℝ`-Cartier. -/
  exists_isCanonicalDivisor :
    ∃ (n : ℕ) (K : Divisor X), K.IsCanonicalDivisor sX n ∧
      MMP.Flips.IsCartierCombination (Divisor.toRDivisor K + Δ)

end MMP.BCHM
