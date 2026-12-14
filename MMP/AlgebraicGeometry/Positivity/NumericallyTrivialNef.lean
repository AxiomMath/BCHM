module

public import MMP.AlgebraicGeometry.Intersection.RCartierPresentation

/-!
# Numerically trivial divisors are relatively nef

Let `X` be a normal locally noetherian scheme over a field `k` and `g : X ⟶ Y` a morphism. An
`ℝ`-Cartier divisor `D` with `D ≡_g 0` is `g`-nef: for a presentation `D = ∑ⱼ rⱼ Lⱼ` by Cartier
divisors and a proper curve `C` contracted by `g`, every value of `D · C` equals the value
`0 · C = 0` computed by the empty presentation of `0`, so it is nonnegative.

## Main results

* `MMP.Flips.IsNumericallyTrivialOver.isRelativelyNef`: a numerically `g`-trivial `ℝ`-Cartier
  divisor is `g`-nef.

## References

* [J. Kollár et al., *Flips and abundance for algebraic threefolds*][KollarFlips], 2.15, 2.16.3
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [QuasiCompact sX]
  [IsLocallyNoetherian X] [IsNormal X]

/-- A numerically `g`-trivial `ℝ`-Cartier divisor is `g`-nef. -/
theorem IsNumericallyTrivialOver.isRelativelyNef {g : X ⟶ Y} {D : RDivisor X}
    (h : IsNumericallyTrivialOver k sX g D) : IsRelativelyNef k sX g D := by
  obtain ⟨m, r, L, hL, hD⟩ := h.1
  exact ⟨m, r, L, hL, by simpa only [toRDivisor_eq_mapCoeffs] using hD,
    fun C hC x hx => (h.2.2 C hC _ _ _ _ _ _ _ _ hx (isRIntersectionNumber_zero C)).ge⟩

end MMP.Flips
