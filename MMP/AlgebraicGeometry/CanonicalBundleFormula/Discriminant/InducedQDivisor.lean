module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Discriminant.Defs
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibration
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.KltTrivialFibration
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibrationContraction
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.KltTrivialBaseChange
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Discriminant.KltTrivialQDivisor

/-!
# The discriminant of an induced klt-trivial fibration is a `ℚ`-divisor

Let `f : (X, B) → Y` be a klt-trivial fibration of normal varieties over a field `k` of
characteristic zero, with form `Ω` and data `(r, φ, D)`, and let `α : Y' ⟶ Y` be a proper,
dominant, generically finite `k`-morphism from a normal variety `Y'`. Let `f' : (X', B') → Y'`,
with `ν_X : X' ⟶ X` and data `(ν_X^* φ, α^* D)`, be the fibration induced by `α`. Then the
discriminant `B_{Y'}` of `f' : (X', B') → Y'`, computed with `K_{X'} = div_{X'}(ν_X^* Ω)`, is a
`ℚ`-divisor on `Y'`.

Indeed the induced fibration is again klt-trivial
(`Flips.IsKltTrivialFibration.of_isInducedFibration`), and the discriminant of a klt-trivial
fibration is a `ℚ`-divisor (`Flips.IsKltTrivialFibration.exists_qDivisor_discriminant_eq`).

## Main results

* `Flips.IsKltTrivialFibration.exists_qDivisor_discriminant_eq_of_isInducedFibration`: the
  discriminant of the fibration induced by `α` is a `ℚ`-divisor `D''` on `Y'`, i.e.
  `coeff_P(B_{Y'}) = coeff_P(D'')` for every prime divisor `P` of `Y'`.

## Implementation notes

* The discriminant `Flips.discriminant` is a function on the prime divisors of `Y'`; being a
  `ℚ`-divisor means that it is the coefficient function of some `D'' : QDivisor Y'`, which
  encodes both rationality and finiteness of the support.
* The boundary `B'` of the induced fibration is `ν_X^*(K_X + B) - K_{X'}` with `B` a
  `ℚ`-divisor; it is taken as a `ℚ`-divisor, regarded as an `ℝ`-divisor through
  `Mori.QDivisor.toRDivisor` in `Flips.IsInducedFibration` and in the discriminant.
* `Y'` is a normal variety over `k` through `sY'`, and `α` is a `k`-morphism (`α ≫ sY = sY'`).
  Generic finiteness of `α` is the finiteness of `k(Y')` over `k(Y)` through `α^*`.
* [Ambro2004] works over `ℂ`; here `k` is any field of characteristic zero.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MMP.Flips.IsKltTrivialFibration

open MMP.Mori

/-- **The discriminant of an induced fibration is a `ℚ`-divisor.** Let `f : (X, B) → Y` be a
klt-trivial fibration over a field of characteristic zero, with form `Ω` and data `(r, φ, D)`,
and `α : Y' ⟶ Y` a proper, dominant, generically finite `k`-morphism from a normal variety. If
`f' : (X', B') → Y'`, with `ν_X : X' ⟶ X` and data `(φ', D')`, is the fibration induced by `α`,
then the discriminant `B_{Y'}` of `f' : (X', B') → Y'`, with `K_{X'} = div_{X'}(ν_X^* Ω)`, is a
`ℚ`-divisor: there is `D'' : QDivisor Y'` with `coeff_P(B_{Y'}) = coeff_P(D'')` for every prime
divisor `P` of `Y'`. -/
@[mmp "lem_cbf_induced_discriminant_q_divisor"]
public theorem exists_qDivisor_discriminant_eq_of_isInducedFibration {k : Type u} [Field k]
    [CharZero k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : X ⟶ Y} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : QDivisor X}
    {r : ℕ} {φ : (RationalFunctions X)ˣ} {D : QDivisor Y}
    (h : IsKltTrivialFibration sX sY f n Ω B r φ D)
    {Y' : Scheme.{u}} [IsIntegral Y'] [IsLocallyNoetherian Y'] [IsNormal Y']
    {sY' : Y' ⟶ Spec (.of k)} (hY' : IsNormalVariety k sY') {α : Y' ⟶ Y}
    (hαs : α ≫ sY = sY') [IsProper α] [IsDominant α]
    (hα : letI := functionFieldMapAlgebra α
      Module.Finite Y.functionField Y'.functionField)
    {X' : Scheme.{u}} [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X']
    {νX : X' ⟶ X} [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)] {f' : X' ⟶ Y'}
    {B' : QDivisor X'} {φ' : (RationalFunctions X')ˣ} {D' : QDivisor Y'}
    (hind : IsInducedFibration sX f α n Ω (QDivisor.toRDivisor B) φ D νX f'
      (QDivisor.toRDivisor B') φ' D') :
    ∃ D'' : QDivisor Y', ∀ P : Mori.PrimeDivisor Y',
      discriminant (νX ≫ sX) f' n (divisorOfForm (pullbackRationalPluriForms sX νX Ω))
        (QDivisor.toRDivisor B') P = (D''.coeff P : ℝ) := by
  have hcontr : IsContraction k sY' (f' ≫ sY') f' := hind.isContraction h.1 hY'.1
  haveI : IsProper f' := hcontr.isProper
  haveI : Surjective f' := Scheme.Hom.surjective_of_isIso_app f' hcontr.isIso_app
  haveI : IsDominant f' := inferInstance
  exact (h.of_isInducedFibration hY' hαs hα hind).exists_qDivisor_discriminant_eq

end MMP.Flips.IsKltTrivialFibration
