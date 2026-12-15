module

public import MMP.AlgebraicGeometry.Divisor.DivisorialSheaf
public import MMP.AlgebraicGeometry.Divisor.Arithmetic

/-!
# The section ring of a divisor with real coefficients

Let `X` be a locally Noetherian normal scheme (for instance a proper normal variety) and `D` a
divisor on `X` with coefficients in `ℝ` (or `ℚ`, or any ordered ring with a floor). The
*section ring* of `D` is the graded subalgebra
`R(X, D) = ⨁_{m ≥ 0} H⁰(X, 𝒪_X(⌊mD⌋)) tᵐ` of `K(X)[t]`, where
`H⁰(X, 𝒪_X(⌊mD⌋)) = 𝒪_X(⌊mD⌋)(X) ⊆ K(X)`. It is closed under multiplication because
`⌊mD⌋ + ⌊nD⌋ ≤ ⌊(m + n)D⌋` and products of sections of `𝒪_X(A)` and `𝒪_X(B)` are sections of
`𝒪_X(A + B)`.

## Main definitions

* `Mori.DivisorWithCoeffs.sectionRing`: the section ring `R(X, D)`, as a
  `Γ(X, 𝒪_X)`-subalgebra of `K(X)[t]`.
* `Mori.DivisorWithCoeffs.mem_sectionRing_iff`: membership in `R(X, D)` is coefficientwise.

## Implementation notes

* The ring of rational functions `K(X)` is taken as the global sections `𝒦_X(X)` of the sheaf
  of rational functions, in which `Mori.Divisor.divisorialSubmodule` places the sections of
  `𝒪_X(⌊mD⌋)`; it is `Mori.RationalFunctions X` through `Mori.rationalFunctionsPresheafTopEquiv`.
* An element of `R(X, D)` is a polynomial `∑ σ_m tᵐ` whose coefficient `σ_m` lies in
  `H⁰(X, 𝒪_X(⌊mD⌋))` for every `m`; the grading is by the degree in `t`.
* The scalars are the regular functions `Γ(X, 𝒪_X)`, acting on `K(X)` through `𝒪_X ⟶ 𝒦_X` and
  landing in degree zero. For a proper normal variety `X` over `ℂ` these are the constants
  `ℂ`, and the `ℂ`-algebra structure on `R(X, D)` is the restriction of scalars along
  `Mori.scalarsToGlobalSections`.

## References

* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KollarMori]
-/

noncomputable section

open AlgebraicGeometry Opposite

universe u v

namespace MMP.Mori.DivisorWithCoeffs

variable {R : Type v} [Ring R] [LinearOrder R] [IsOrderedRing R] [FloorRing R]
  {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]

/-- The *section ring* `R(X, D) = ⨁_{m ≥ 0} H⁰(X, 𝒪_X(⌊mD⌋)) tᵐ` of a divisor `D` with real
(or rational) coefficients on a locally Noetherian normal scheme `X`: the polynomials in
`K(X)[t]`, with `K(X) = 𝒦_X(X)`, whose coefficient of `tᵐ` is a global section of
`𝒪_X(⌊mD⌋)` for every `m`, as a `Γ(X, 𝒪_X)`-subalgebra. -/
@[expose, mmp "def_voc_section_ring"]
public def sectionRing (D : DivisorWithCoeffs R X) :
    Subalgebra Γ(X, ⊤) (Polynomial ((rationalFunctionsPresheaf X).obj (op ⊤))) where
  carrier := {p | ∀ m : ℕ, p.coeff m ∈ (m • D).roundDown.divisorialSubmodule ⊤}
  add_mem' {p q} hp hq m := by
    rw [Polynomial.coeff_add]
    exact Submodule.add_mem _ (hp m) (hq m)
  mul_mem' {p q} hp hq m := by
    rw [Polynomial.coeff_mul]
    refine Submodule.sum_mem _ fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    subst hx
    intro E hE
    refine ((hp x.1 E hE).mul (hq x.2 E hE)).mono ?_
    simp only [coeff_roundDown, coeff_smul, add_smul, coeff_add]
    have := Int.le_floor_add (x.1 • D.coeff E) (x.2 • D.coeff E)
    omega
  algebraMap_mem' r m := by
    rw [Polynomial.algebraMap_apply, Polynomial.coeff_C]
    split_ifs with h
    · subst h
      rw [zero_smul]
      exact Divisor.isDivisorialSection_algebraMap (fun E => by
        change (0 : Divisor X).coeff E ≤ (roundDown (0 : DivisorWithCoeffs R X)).coeff E
        rw [coeff_roundDown, coeff_zero, coeff_zero, Int.floor_zero]) r
    · exact Submodule.zero_mem _

/-- A polynomial lies in the section ring of `D` iff its coefficient of `tᵐ` is a global section of
`𝒪_X(⌊mD⌋)` for every `m`. -/
@[simp]
public theorem mem_sectionRing_iff {D : DivisorWithCoeffs R X}
    {p : Polynomial ((rationalFunctionsPresheaf X).obj (op ⊤))} :
    p ∈ sectionRing D ↔ ∀ m : ℕ, p.coeff m ∈ (m • D).roundDown.divisorialSubmodule ⊤ :=
  Iff.rfl

end MMP.Mori.DivisorWithCoeffs

end
