module
public import MMP.AlgebraicGeometry.FiberSpace.VerticalDivisor
public import MMP.AlgebraicGeometry.Divisor.Principal

/-!
# Normalized klt-trivial fibrations

Let `f : X ⟶ Y` be a morphism of normal varieties and `B` a `ℚ`-divisor on `X`. A klt-trivial
fibration `f : (X, B) → Y` (`Flips.IsKltTrivialFibration`) comes with data `(r, φ, D)`: an integer
`r ≥ 1`, a nonzero rational function `φ` on `X` and a `ℚ`-divisor `D` on `Y` with
`K_X + B + (1/r) div_X(φ) = f^*D`, where `K_X` is a canonical divisor of `X`, `div_X(φ)` is the
principal divisor of `φ` and `f^*D` is the pullback of `D`. Data `(r, φ, D)` of a klt-trivial
fibration is *normalized* if there is no integer `m` with `0 < m < r` and no nonzero rational
function `γ` on `X` such that the `ℚ`-divisor `(m/r) div_X(φ) + div_X(γ)` is vertical over `Y`
(`Mori.DivisorWithCoeffs.IsVertical`).

## Main definitions

* `Flips.IsNormalizedData`: an integer `r` and a unit `φ` of `K(X)` are normalized for a morphism
  `f : X ⟶ Y`.

## Implementation notes

Whether data `(r, φ, D)` is normalized depends only on `f`, `r` and `φ`, not on `B`, `D` or `K_X`,
so `Flips.IsNormalizedData` is a predicate on `(f, r, φ)`; a klt-trivial fibration with normalized
data `(r, φ, D)` is the conjunction of `Flips.IsKltTrivialFibration` and `Flips.IsNormalizedData`.
In `Flips.IsNormalizedData`, rational functions on `X` are units of the ring of rational functions
`K(X)`, which `Mori.principalDivisor` takes as arguments; for integral `X`, `K(X)` is the function
field `k(X)`. Since only principal divisors on `X` occur, `Flips.IsNormalizedData` is defined for
any morphism `f : X ⟶ Y` from a quasi-compact, locally Noetherian, normal scheme `X`, not only for
complex varieties. For `r = 0` or `r = 1`, `Flips.IsNormalizedData f r φ` holds vacuously.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-- For a morphism `f : X ⟶ Y`, an integer `r` and a unit `φ` of the rational functions of `X`,
the pair `(r, φ)` is *normalized* for `f` if there is no integer `m` with `0 < m < r` and no
unit `γ` of the rational functions of `X` such that the `ℚ`-divisor
`(m/r) div_X(φ) + div_X(γ)` is vertical over `Y`. -/
@[mmp "def_msp_normalized_data"]
public def IsNormalizedData {X Y : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] (f : X ⟶ Y) (r : ℕ) (φ : (RationalFunctions X)ˣ) : Prop :=
  ∀ m : ℕ, 0 < m → m < r → ∀ γ : (RationalFunctions X)ˣ,
    ¬ DivisorWithCoeffs.IsVertical f
      (((m : ℚ) / r) • Divisor.toQDivisor (principalDivisor φ) +
        Divisor.toQDivisor (principalDivisor γ))

end MMP.Flips
