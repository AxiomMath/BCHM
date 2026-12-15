module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.Big.IitakaDimension
public import MMP.AlgebraicGeometry.Divisor.IitakaDimension.SectionsNonzeroAdd
public import MMP.AlgebraicGeometry.Divisor.IitakaDimension.RatioFieldMonotone
public import MMP.FieldTheory.Transcendental.AlgebraicOfTrdegEq
public import MMP.FieldTheory.Transcendental.TrdegTower

/-!
# Ratio fields are algebraic over a ratio field of maximal transcendence degree

Let `X` be a normal integral scheme over a field `k` and `D` an `ℝ`-divisor on `X`. For `m ≥ 1`
with `H⁰(X, 𝒪_X(⌊mD⌋)) ≠ 0` let `k(D; m) ⊆ k(X)` be the subfield generated over `k` by the
quotients `φ / ψ` of global sections of `𝒪_X(⌊mD⌋)` with `ψ ≠ 0`. Suppose the Iitaka dimension
`κ(X, D)` is a natural number `l` and that `m₀ ≥ 1` is a degree with `H⁰(X, 𝒪_X(⌊m₀D⌋)) ≠ 0` and
`trdeg_k k(D; m₀) = l`. Then every ratio field `k(D; m)`, `m ≥ 1`, `H⁰(X, 𝒪_X(⌊mD⌋)) ≠ 0`, is
algebraic over `k(D; m₀)`: both fields lie in `k(D; m + m₀)`, whose transcendence degree is at
least `l` (it contains `k(D; m₀)`) and at most `κ(X, D) = l`, so it is algebraic over `k(D; m₀)`.
The conclusion persists for the degrees `m = 0` and `m₀ = 0`, since `k(D; 0)` lies in every
`k(D; m')` with `H⁰(X, 𝒪_X(⌊m'D⌋)) ≠ 0`.

## Main results

* `RDivisor.isAlgebraic_of_trdeg_eq_iitakaDimension`: every element of `k(D; m)` is algebraic
  over `k(D; m₀)`.

## Implementation notes

[Lazarsfeld2004] works on a proper normal variety over `ℂ`, where `κ(X, D) ≥ 0` is automatically a
natural number at most `dim X`. Here the base is any field `k`, `X` any normal integral locally
Noetherian scheme over `k`, and the finiteness of `κ(X, D)` is assumed instead, by asking that it
equal a natural number `l`; this is all that properness is used for. The degrees `m` and `m₀`
range over all natural numbers, the positivity conditions `m ≥ 1` and `m₀ ≥ 1` being unnecessary.
Algebraicity of the subfield `k(D; m)` over the subfield `k(D; m₀)` of `k(X)` is stated
elementwise.

## References

* [R. Lazarsfeld, *Positivity in algebraic geometry I*][Lazarsfeld2004], §2.1
-/

open CategoryTheory AlgebraicGeometry

universe u v w

namespace MMP.Mori.RDivisor

private theorem alg_self {k : Type v} {L : Type w} [Field k] [Field L] [Algebra k L]
    (K : IntermediateField k L) : ∀ x ∈ K, IsAlgebraic K x :=
  fun x hx => isAlgebraic_algebraMap (R := K) (⟨x, hx⟩ : K)

private theorem core {k : Type v} {L : Type v} [Field k] [Field L] [Algebra k L]
    {K0 K1 K2 : IntermediateField k L} (h0 : K0 ≤ K2) (h1 : K1 ≤ K2) {l : ℕ∞} (hl : l ≠ ⊤)
    (htr : (Algebra.trdeg k K0).toENat = l) (hbound : (Algebra.trdeg k K2).toENat ≤ l) :
    ∀ x ∈ K1, IsAlgebraic K0 x := by
  letI : Algebra K0 K2 := (IntermediateField.inclusion h0).toRingHom.toAlgebra
  haveI : IsScalarTower k K0 K2 :=
    IsScalarTower.of_algebraMap_eq fun r => Subtype.ext rfl
  haveI : IsScalarTower K0 K2 L := IsScalarTower.of_algebraMap_eq fun r => rfl
  have hmono : Algebra.trdeg k K0 ≤ Algebra.trdeg k K2 :=
    MMP.trdeg_le_trdeg_of_isScalarTower k K0 K2
  have hfin : Algebra.trdeg k K2 < Cardinal.aleph0 := by
    rw [← Cardinal.toENat_lt_top]
    exact lt_of_le_of_lt hbound (lt_top_iff_ne_top.mpr hl)
  have hfin0 : Algebra.trdeg k K0 < Cardinal.aleph0 := lt_of_le_of_lt hmono hfin
  have heq : Algebra.trdeg k K0 = Algebra.trdeg k K2 := by
    refine le_antisymm hmono ?_
    rw [← Cardinal.toENat_le_iff_of_lt_aleph0 hfin0, htr]
    exact hbound
  haveI : Algebra.IsAlgebraic K0 K2 := MMP.isAlgebraic_of_trdeg_eq k K0 K2 hfin heq
  intro x hx
  exact (isAlgebraic_algebraMap_iff (R := K0) (S := K2) (A := L)
    (a := ⟨x, h1 hx⟩) Subtype.val_injective).mpr (Algebra.IsAlgebraic.isAlgebraic _)

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [IsLocallyNoetherian X] [IsNormal X] [IsIntegral X]

/-- **Ratio fields are algebraic over a maximal one.** If the Iitaka dimension `κ(X, D)` is a
natural number `l` and `m₀` is a degree with `H⁰(X, 𝒪_X(⌊m₀D⌋)) ≠ 0` whose ratio field
`k(D; m₀)` has transcendence degree `l` over `k`, then for every `m` with
`H⁰(X, 𝒪_X(⌊mD⌋)) ≠ 0` every element of the ratio field `k(D; m)` is algebraic over `k(D; m₀)`. -/
@[mmp "lem_iit_ratio_field_algebraic"]
public theorem isAlgebraic_of_trdeg_eq_iitakaDimension (D : RDivisor X) (l : ℕ)
    (hκ : iitakaDimension f D = ((l : ℕ∞) : WithBot ℕ∞)) {m₀ m : ℕ}
    (h₀ : (DivisorWithCoeffs.roundDown (m₀ • D)).divisorialSubmodule ⊤ ≠ ⊥)
    (h : (DivisorWithCoeffs.roundDown (m • D)).divisorialSubmodule ⊤ ≠ ⊥)
    (htr : letI := functionFieldAlgebra f
      (Algebra.trdeg k (IntermediateField.adjoin k
        {x : X.functionField | ∃ φ ψ : (DivisorWithCoeffs.roundDown (m₀ • D)).divisorialSubmodule ⊤,
          ψ ≠ 0 ∧ x = rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions φ) /
            rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions ψ)})).toENat =
        (l : ℕ∞)) :
    letI := functionFieldAlgebra f
    ∀ x ∈ IntermediateField.adjoin k
        {x : X.functionField | ∃ φ ψ : (DivisorWithCoeffs.roundDown (m • D)).divisorialSubmodule ⊤,
          ψ ≠ 0 ∧ x = rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions φ) /
            rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions ψ)},
      IsAlgebraic (IntermediateField.adjoin k
        {x : X.functionField | ∃ φ ψ : (DivisorWithCoeffs.roundDown (m₀ • D)).divisorialSubmodule ⊤,
          ψ ≠ 0 ∧ x = rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions φ) /
            rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions ψ)}) x := by
  letI := functionFieldAlgebra f
  have hne : (DivisorWithCoeffs.roundDown ((m + m₀) • D)).divisorialSubmodule ⊤ ≠ ⊥ :=
    DivisorWithCoeffs.divisorialSubmodule_roundDown_add_nsmul_ne_bot D m m₀ h h₀
  have h1 := adjoin_sectionRatios_le_add_nsmul f D m h₀
  have h0 := adjoin_sectionRatios_le_add_nsmul f D m₀ h
  rw [add_comm m₀ m] at h0
  rcases Nat.eq_zero_or_pos (m + m₀) with hm | hm
  · obtain ⟨rfl, rfl⟩ : m = 0 ∧ m₀ = 0 := by omega
    exact alg_self _
  refine core h0 h1 (l := (l : ℕ∞)) (ENat.coe_ne_top l) htr ?_
  have : (((Algebra.trdeg k (IntermediateField.adjoin k
        {x : X.functionField |
          ∃ φ ψ : (DivisorWithCoeffs.roundDown ((m + m₀) • D)).divisorialSubmodule ⊤,
          ψ ≠ 0 ∧ x = rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions φ) /
            rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions ψ)})).toENat :
        ℕ∞) : WithBot ℕ∞) ≤ iitakaDimension f D :=
    le_iSup_of_le (m + m₀) (le_iSup_of_le hm (le_iSup_of_le hne le_rfl))
  rw [hκ] at this
  exact WithBot.coe_le_coe.mp this

end MMP.Mori.RDivisor
