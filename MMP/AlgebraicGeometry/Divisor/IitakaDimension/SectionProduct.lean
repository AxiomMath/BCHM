module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.DivisorialSheaf
public import MMP.AlgebraicGeometry.Divisor.Arithmetic

/-!
# Products of sections of round-downs of multiples of a divisor

Let `X` be a locally Noetherian normal scheme and `D` a divisor on `X` with coefficients in an
ordered ring with a floor (for instance `ℝ` or `ℚ`). For integers `m, m' ≥ 0`, the product of a
section of `𝒪_X(⌊mD⌋)` and a section of `𝒪_X(⌊m'D⌋)` is a section of `𝒪_X(⌊(m + m')D⌋)`:
valuations along prime divisors add under products, and
`⌊m d_E⌋ + ⌊m' d_E⌋ ≤ ⌊(m + m') d_E⌋` for every coefficient `d_E` of `D`.

## Main results

* `Mori.DivisorWithCoeffs.mul_mem_divisorialSubmodule_roundDown_nsmul`: if
  `φ ∈ 𝒪_X(⌊mD⌋)(U)` and `ψ ∈ 𝒪_X(⌊m'D⌋)(U)`, then `φ ψ ∈ 𝒪_X(⌊(m + m')D⌋)(U)`.

## Implementation notes

Fujino and Mori state this for global sections `H⁰(X, 𝒪_X(⌊mD⌋))` of an `ℝ`-divisor on a proper
normal variety; the argument is local, so it is stated over an arbitrary open `U`, for any locally
Noetherian normal scheme and any coefficient ring with a floor. Sections are elements of the
rational functions `𝒦_X(U)`, and the multiples `m • D` are `ℕ`-multiples.

## References

* [O. Fujino, S. Mori, *A canonical bundle formula*][FujinoMori2000], §5
-/

open AlgebraicGeometry Opposite

universe u v

namespace MMP.Mori.DivisorWithCoeffs

variable {R : Type v} [Ring R] [LinearOrder R] [IsOrderedRing R] [FloorRing R]
  {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]

/-- The product of a section of `𝒪_X(⌊mD⌋)` and a section of `𝒪_X(⌊m'D⌋)` is a section of
`𝒪_X(⌊(m + m')D⌋)`. -/
@[mmp "lem_iit_section_product"]
public theorem mul_mem_divisorialSubmodule_roundDown_nsmul (D : DivisorWithCoeffs R X)
    (m m' : ℕ) {U : X.Opens} {φ ψ : (rationalFunctionsPresheaf X).obj (op U)}
    (hφ : φ ∈ (m • D).roundDown.divisorialSubmodule U)
    (hψ : ψ ∈ (m' • D).roundDown.divisorialSubmodule U) :
    φ * ψ ∈ ((m + m') • D).roundDown.divisorialSubmodule U := by
  intro E hE
  refine ((hφ E hE).mul (hψ E hE)).mono ?_
  simp only [coeff_roundDown, coeff_smul, add_smul, coeff_add]
  have := Int.le_floor_add (m • D.coeff E) (m' • D.coeff E)
  omega

end MMP.Mori.DivisorWithCoeffs
