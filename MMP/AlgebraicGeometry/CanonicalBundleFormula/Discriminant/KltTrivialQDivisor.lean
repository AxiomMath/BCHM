module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Discriminant.Defs
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.KltTrivialFibration
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Discriminant.QDivisor
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.KltTrivialSubLcGeneric

/-!
# The discriminant of a klt-trivial fibration is a `ℚ`-divisor

Let `k` be a field of characteristic zero, let `X` and `Y` be normal integral `k`-schemes, let
`B` be a `ℚ`-divisor on `X`, let `Ω` be a top-degree rational form on `X` with canonical divisor
`K_X = div_X(Ω)`, and let `f : (X, B) → Y` be a klt-trivial fibration (`IsKltTrivialFibration`).
For a prime divisor `P` of `Y`, let `λ_P` be the log canonical threshold of `f^* P` with respect
to `(X, B)` over the generic point of `P`. Then the discriminant `B_Y = ∑_P (1 - λ_P) P` of `f`
(`discriminant`) is a `ℚ`-divisor: all its coefficients are rational, and only finitely many of
them are non-zero.

## Main results

* `IsKltTrivialFibration.exists_qDivisor_discriminant_eq`: the discriminant of a klt-trivial
  fibration is the coefficient function of a `ℚ`-divisor on `Y`.

## Implementation notes

* The discriminant (`discriminant`) is a function on the prime divisors of `Y`; being a
  `ℚ`-divisor means that it is the coefficient function of some `D' : QDivisor Y`, which encodes
  both rationality and finiteness of the support.
* The discriminant is taken with respect to `K_X = div_X(Ω)` and the boundary `B` regarded as an
  `ℝ`-divisor, as in `IsKltTrivialFibration`.
* [FujinoMori2000] works over `ℂ`; here `k` is any field of characteristic zero, which is what
  the existence of log resolutions requires.

## References

* [O. Fujino, S. Mori, *A canonical bundle formula*][FujinoMori2000], §4
* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-- **The discriminant of a klt-trivial fibration is a `ℚ`-divisor.** Let `f : (X, B) → Y` be a
klt-trivial fibration over a field `k` of characteristic zero, with top form `Ω` of dimension `n`,
index `r`, rational function `φ` and `ℚ`-divisor `D` on `Y` as in `IsKltTrivialFibration`. Then the
discriminant `B_Y` of `f : (X, B) → Y`, taken with respect to `K_X = div_X(Ω)`, is a `ℚ`-divisor:
there is `D' : QDivisor Y` with `coeff_P(B_Y) = coeff_P(D')` for every prime divisor `P` of `Y`. -/
@[mmp "lem_cbf_klt_trivial_discriminant_q_divisor"]
public theorem IsKltTrivialFibration.exists_qDivisor_discriminant_eq {k : Type u} [Field k]
    [CharZero k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] {Y : Scheme.{u}}
    {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] {f : X ⟶ Y}
    [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : QDivisor X} {r : ℕ}
    {φ : (RationalFunctions X)ˣ} {D : QDivisor Y}
    (h : IsKltTrivialFibration sX sY f n Ω B r φ D) :
    ∃ D' : QDivisor Y, ∀ P : Mori.PrimeDivisor Y,
      discriminant sX f n (divisorOfForm Ω) (QDivisor.toRDivisor B) P = (D'.coeff P : ℝ) := by
  have hsub := h.isSubLcOverGenericPoint
  obtain ⟨hc, -, hYv, hΩ, -, hQC, -⟩ := h
  haveI : AlgebraicGeometry.IsVariety k sY := hYv.1
  haveI : IsProper f := hc.isProper
  haveI : Surjective f := Scheme.Hom.surjective_of_isIso_app f hc.isIso_app
  exact IsSubLcOverGenericPoint.exists_qDivisor_discriminant_eq f hc.comp_eq Ω hΩ B hQC hsub

end MMP.Flips
