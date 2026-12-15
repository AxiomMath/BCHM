module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Discriminant.Defs
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibration
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.KltTrivialFibration
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.ModuliPart
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Discriminant.InducedQDivisor

/-!
# The moduli part of an induced klt-trivial fibration is a `ℚ`-divisor

Let `f : (X, B) → Y` be a klt-trivial fibration of normal varieties over a field `k` of
characteristic zero, with form `Ω` and data `(r, φ, D)`, and let `α : Y' ⟶ Y` be a proper,
dominant, generically finite `k`-morphism from a normal variety `Y'`. Let `f' : (X', B') → Y'`,
with `ν_X : X' ⟶ X` and data `(ν_X^* φ, α^* D)`, be the fibration induced by `α`, and `B_{Y'}` its
discriminant, computed with `K_{X'} = div_{X'}(ν_X^* Ω)`. Then for every divisor `K_{Y'}` on `Y'`,
in particular for every canonical divisor, the moduli part `M_{Y'} = α^* D - K_{Y'} - B_{Y'}` is a
`ℚ`-divisor on `Y'`.

Indeed `B_{Y'}` is a `ℚ`-divisor, `α^* D` is a `ℚ`-divisor and `K_{Y'}` is an integral divisor.

## Main results

* `IsKltTrivialFibration.exists_qDivisor_moduliPart_eq_of_isInducedFibration`: the moduli part
  of the fibration induced by `α` is a `ℚ`-divisor `M` on `Y'`, i.e.
  `coeff_P(M_{Y'}) = coeff_P(M)` for every prime divisor `P` of `Y'`.

## Implementation notes

* The moduli part `moduliPart` is a function on the prime divisors of `Y'`; being a `ℚ`-divisor
  means that it is the coefficient function of some `M : QDivisor Y'`, which encodes both
  rationality and finiteness of the support.
* [Ambro2004] takes `K_{Y'}` to be a canonical divisor of `Y'`. The conclusion holds for every
  integral divisor `K_{Y'}`, so no hypothesis is imposed on it.
* The boundary `B'` of the induced fibration is taken as a `ℚ`-divisor, regarded as an `ℝ`-divisor
  through `QDivisor.toRDivisor`, and `D'` is the `ℚ`-divisor `α^* D` that `IsInducedFibration`
  provides.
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

/-- **The moduli part of an induced fibration is a `ℚ`-divisor.** Let `f : (X, B) → Y` be a
klt-trivial fibration over a field of characteristic zero, with form `Ω` and data `(r, φ, D)`,
and `α : Y' ⟶ Y` a proper, dominant, generically finite `k`-morphism from a normal variety. If
`f' : (X', B') → Y'`, with `ν_X : X' ⟶ X` and data `(φ', D')`, is the fibration induced by `α`,
then for every divisor `K_{Y'}` on `Y'` (in particular a canonical divisor) the moduli part
`M_{Y'} = D' - K_{Y'} - B_{Y'}` of `f' : (X', B') → Y'`, with `K_{X'} = div_{X'}(ν_X^* Ω)`, is a
`ℚ`-divisor: there is `M : QDivisor Y'` with `coeff_P(M_{Y'}) = coeff_P(M)` for every prime
divisor `P` of `Y'`. -/
@[mmp "lem_msp_induced_q_divisors"]
public theorem exists_qDivisor_moduliPart_eq_of_isInducedFibration {k : Type u} [Field k]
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
      (QDivisor.toRDivisor B') φ' D')
    (KY' : Divisor Y') :
    ∃ M : QDivisor Y', ∀ P : Mori.PrimeDivisor Y',
      moduliPart (νX ≫ sX) f' n (divisorOfForm (pullbackRationalPluriForms sX νX Ω))
        (QDivisor.toRDivisor B') D' KY' P = (M.coeff P : ℝ) := by
  obtain ⟨D'', hD''⟩ := h.exists_qDivisor_discriminant_eq_of_isInducedFibration hY' hαs hα hind
  refine ⟨D' - Divisor.toQDivisor KY' - D'', fun P => ?_⟩
  have h1 : moduliPart (νX ≫ sX) f' n (divisorOfForm (pullbackRationalPluriForms sX νX Ω))
        (QDivisor.toRDivisor B') D' KY' P =
      (QDivisor.toRDivisor D') P - (Divisor.toRDivisor KY') P -
        discriminant (νX ≫ sX) f' n (divisorOfForm (pullbackRationalPluriForms sX νX Ω))
          (QDivisor.toRDivisor B') P := rfl
  rw [h1, hD'' P]
  have h2 : (QDivisor.toRDivisor D') P = (D'.coeff P : ℝ) := QDivisor.coeff_toRDivisor D' P
  have h3 : (Divisor.toRDivisor KY') P = ((KY'.coeff P : ℤ) : ℝ) :=
    Divisor.coeff_toRDivisor KY' P
  rw [h2, h3, DivisorWithCoeffs.coeff_sub, DivisorWithCoeffs.coeff_sub,
    Divisor.coeff_toQDivisor]
  push_cast
  ring

end MMP.Flips.IsKltTrivialFibration
