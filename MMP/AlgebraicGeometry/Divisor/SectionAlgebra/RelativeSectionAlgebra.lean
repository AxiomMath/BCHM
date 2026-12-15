module

public import MMP.AlgebraicGeometry.Divisor.DivisorialSheaf
public import MMP.AlgebraicGeometry.Divisor.Arithmetic

/-!
# The section algebra of a divisor over a base

Let `π : X ⟶ U` be a morphism from a locally Noetherian normal scheme `X` and `D` a divisor on `X`
with coefficients in an ordered ring with a floor, such as `ℝ` or `ℚ`. Write `𝒦_X` for the sheaf of
rational functions on `X`. The *section algebra* of `D` over `U` is
`R(π, D) = ⨁_{m ≥ 0} π_* 𝒪_X(⌊mD⌋)`. Its sections over an open `V ⊆ U` are the polynomials
`∑ f_m tᵐ ∈ 𝒦_X(π⁻¹V)[t]` with `f_m ∈ 𝒪_X(⌊mD⌋)(π⁻¹V)` for every `m ≥ 0`. They are closed under
multiplication because `⌊mD⌋ + ⌊nD⌋ ≤ ⌊(m + n)D⌋` and products of sections of `𝒪_X(A)` and
`𝒪_X(B)` are sections of `𝒪_X(A + B)`.

## Main definitions

* `DivisorWithCoeffs.sectionAlgebra`: the sections `R(π, D)(V)` over an open `V ⊆ U`, as a
  `Γ(X, π⁻¹V)`-subalgebra of `𝒦_X(π⁻¹V)[t]`.

## Implementation notes

* `Divisor.divisorialSubmodule` places the sections of `𝒪_X(⌊mD⌋)` over `π⁻¹V` in `𝒦_X(π⁻¹V)`.
  For an integral `X` and nonempty `π⁻¹V`, `𝒦_X(π⁻¹V)` is the function field `K(X)`; for empty
  `π⁻¹V` both `𝒦_X(π⁻¹V)` and `R(π, D)(V)` are zero.
* `sectionAlgebra π D V` is an algebra over the regular functions `Γ(X, π⁻¹V)`, which act on
  `𝒦_X(π⁻¹V)` through `𝒪_X ⟶ 𝒦_X` and lie in degree zero.
* In [BCHM], `π` is projective and `X` and `U` are varieties. `sectionAlgebra` assumes neither that
  `π` is projective nor that `X` and `U` are varieties.
* Over `V = U`, where `π⁻¹U = X`, the algebra `R(π, D)(U)` is the section ring
  `⨁_{m ≥ 0} H⁰(X, 𝒪_X(⌊mD⌋))` of `D`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Theorem 1.2(3)
-/

noncomputable section

open AlgebraicGeometry Opposite

universe u v

namespace MMP.Mori.DivisorWithCoeffs

variable {R : Type v} [Ring R] [LinearOrder R] [IsOrderedRing R] [FloorRing R]
  {X U : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]

/-- The sections over an open `V ⊆ U` of the *section algebra* `R(π, D) = ⨁_{m ≥ 0} π_* 𝒪_X(⌊mD⌋)`
of a divisor `D` with coefficients in `R` along `π : X ⟶ U`: the polynomials in `𝒦_X(π⁻¹V)[t]`
whose coefficient of `tᵐ` is a section of `𝒪_X(⌊mD⌋)` over `π⁻¹V` for every `m`, as a
`Γ(X, π⁻¹V)`-subalgebra. -/
@[expose, mmp "def_voc_section_algebra"]
public def sectionAlgebra (π : X ⟶ U) (D : DivisorWithCoeffs R X) (V : U.Opens) :
    Subalgebra Γ(X, π ⁻¹ᵁ V) (Polynomial ((rationalFunctionsPresheaf X).obj (op (π ⁻¹ᵁ V)))) where
  carrier := {p | ∀ m : ℕ, p.coeff m ∈ (m • D).roundDown.divisorialSubmodule (π ⁻¹ᵁ V)}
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

/-- A polynomial lies in the section algebra over `V` iff, for every `m`, its coefficient of `tᵐ`
is a section of `𝒪_X(⌊mD⌋)` over `π⁻¹V`. -/
@[simp]
public theorem mem_sectionAlgebra_iff {π : X ⟶ U} {D : DivisorWithCoeffs R X} {V : U.Opens}
    {p : Polynomial ((rationalFunctionsPresheaf X).obj (op (π ⁻¹ᵁ V)))} :
    p ∈ sectionAlgebra π D V ↔
      ∀ m : ℕ, p.coeff m ∈ (m • D).roundDown.divisorialSubmodule (π ⁻¹ᵁ V) :=
  Iff.rfl

end MMP.Mori.DivisorWithCoeffs

end
