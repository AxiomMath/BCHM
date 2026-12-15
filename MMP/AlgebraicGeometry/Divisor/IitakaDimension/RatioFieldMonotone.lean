module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.Big.IitakaDimension
public import MMP.AlgebraicGeometry.Divisor.IitakaDimension.SectionsNonzeroAdd

/-!
# Monotonicity of the ratio fields of an `ℝ`-divisor

Let `X` be a normal integral scheme over a field `k` and `D` an `ℝ`-divisor on `X`. For `m ≥ 0`
let `k(D; m) ⊆ k(X)` be the subfield generated over `k` by the quotients `φ / ψ` of global
sections `φ, ψ ∈ H⁰(X, 𝒪_X(⌊mD⌋))` with `ψ ≠ 0`. For all `m, m' ≥ 0` with
`H⁰(X, 𝒪_X(⌊m'D⌋)) ≠ 0`, the inclusion `k(D; m) ⊆ k(D; m + m')` holds.

## Main results

* `RDivisor.adjoin_sectionRatios_le_add_nsmul`: `k(D; m) ≤ k(D; m + m')` whenever
  `H⁰(X, 𝒪_X(⌊m'D⌋)) ≠ 0`.

## Implementation notes

In Lean, `k(D; m)` is the `IntermediateField.adjoin` over `k` of the set of quotients `φ / ψ`.
Lazarsfeld [Lazarsfeld2004] assumes `m, m' ≥ 1` and `H⁰(X, 𝒪_X(⌊mD⌋)) ≠ 0`; neither hypothesis
is needed. When `H⁰(X, 𝒪_X(⌊mD⌋)) = 0` the generating set is empty and `k(D; m) = k` lies in
every intermediate field, and multiplying numerator and denominator by a non-zero section of
`𝒪_X(⌊m'D⌋)` works for all `m, m' ≥ 0`.

## References

* [R. Lazarsfeld, *Positivity in algebraic geometry I*][Lazarsfeld2004], §2.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RDivisor

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [IsLocallyNoetherian X] [IsNormal X] [IsIntegral X]

private theorem exists_mul_section (D : RDivisor X) (m m' : ℕ)
    (φ : (DivisorWithCoeffs.roundDown (m • D)).divisorialSubmodule ⊤)
    (g : (DivisorWithCoeffs.roundDown (m' • D)).divisorialSubmodule ⊤) :
    ∃ p : (DivisorWithCoeffs.roundDown ((m + m') • D)).divisorialSubmodule ⊤,
      rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions p) =
        rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions φ) *
          rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions g) := by
  refine ⟨⟨φ.1 * g.1, DivisorWithCoeffs.mul_mem_divisorialSubmodule_roundDown_nsmul D m m'
    φ.2 g.2⟩, ?_⟩
  rw [← map_mul]
  congr 1

/-- **Monotonicity of the ratio fields.** If `H⁰(X, 𝒪_X(⌊m'D⌋)) ≠ 0`, then the ratio field
`k(D; m)`, generated over `k` by the quotients of global sections of `𝒪_X(⌊mD⌋)`, is contained in
the ratio field `k(D; m + m')`. -/
@[mmp "lem_iit_ratio_field_monotone"]
public theorem adjoin_sectionRatios_le_add_nsmul (D : RDivisor X) (m : ℕ) {m' : ℕ}
    (h' : (DivisorWithCoeffs.roundDown (m' • D)).divisorialSubmodule ⊤ ≠ ⊥) :
    letI := functionFieldAlgebra f
    IntermediateField.adjoin k
        {x : X.functionField | ∃ φ ψ : (DivisorWithCoeffs.roundDown (m • D)).divisorialSubmodule ⊤,
          ψ ≠ 0 ∧ x = rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions φ) /
            rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions ψ)} ≤
      IntermediateField.adjoin k
        {x : X.functionField |
          ∃ φ ψ : (DivisorWithCoeffs.roundDown ((m + m') • D)).divisorialSubmodule ⊤,
          ψ ≠ 0 ∧ x = rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions φ) /
            rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions ψ)} := by
  letI := functionFieldAlgebra f
  obtain ⟨g, hg, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h'
  let g' : (DivisorWithCoeffs.roundDown (m' • D)).divisorialSubmodule ⊤ := ⟨g, hg⟩
  have hg' : g' ≠ 0 := fun h0 => hg0 (congrArg Subtype.val h0)
  have key : ∀ s : (DivisorWithCoeffs.roundDown (m • D)).divisorialSubmodule ⊤, s ≠ 0 →
      rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions s) ≠ 0 :=
    fun s hs => (map_ne_zero_iff _ (rationalFunctionsEquivFunctionField X).injective).mpr
      (Divisor.sectionToRationalFunctions_ne_zero hs)
  have key' : rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions g') ≠ 0 :=
    (map_ne_zero_iff _ (rationalFunctionsEquivFunctionField X).injective).mpr
      (Divisor.sectionToRationalFunctions_ne_zero hg')
  rw [IntermediateField.adjoin_le_iff]
  rintro x ⟨φ, ψ, hψ, rfl⟩
  obtain ⟨p, hp⟩ := exists_mul_section D m m' φ g'
  obtain ⟨q, hq⟩ := exists_mul_section D m m' ψ g'
  refine IntermediateField.subset_adjoin k _ ⟨p, q, ?_, ?_⟩
  · rintro rfl
    have : rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions
        (0 : (DivisorWithCoeffs.roundDown ((m + m') • D)).divisorialSubmodule ⊤)) = 0 := by
      have : Divisor.sectionToRationalFunctions
          (0 : (DivisorWithCoeffs.roundDown ((m + m') • D)).divisorialSubmodule ⊤) = 0 :=
        map_zero (rationalFunctionsPresheafTopEquiv X)
      rw [this, map_zero]
    rw [hq] at this
    exact mul_ne_zero (key ψ hψ) key' this
  · rw [hp, hq, mul_div_mul_right _ _ key']

end MMP.Mori.RDivisor
