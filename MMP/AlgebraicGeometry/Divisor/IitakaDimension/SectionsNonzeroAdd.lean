module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.LinearSystem
public import MMP.AlgebraicGeometry.Divisor.IitakaDimension.SectionProduct

/-!
# Non-zero section spaces of round-downs of multiples add

Let `X` be a normal integral scheme and `D` a divisor on `X` with coefficients in an ordered
floor ring `R` (an `ℝ`- or `ℚ`-divisor). If `H⁰(X, 𝒪_X(⌊mD⌋)) ≠ 0` and
`H⁰(X, 𝒪_X(⌊m'D⌋)) ≠ 0` for integers `m, m' ≥ 0`, then `H⁰(X, 𝒪_X(⌊(m + m')D⌋)) ≠ 0`: the
product of two non-zero sections is non-zero, as the function field of `X` is a field, and it is
a section of `𝒪_X(⌊(m + m')D⌋)` because `⌊m d⌋ + ⌊m' d⌋ ≤ ⌊(m + m') d⌋` for each coefficient
`d` of `D`.

## Main results

* `DivisorWithCoeffs.divisorialSubmodule_roundDown_add_nsmul_ne_bot`: for every open `U ⊆ X`,
  the set of `m : ℕ` with `𝒪_X(⌊mD⌋)(U) ≠ 0` is closed under addition.

## Implementation notes

The statement is made for the sections over an arbitrary open `U`, and for coefficients in an
arbitrary ordered floor ring `R`. The module `𝒪_X(⌊mD⌋)(U)` is `Divisor.divisorialSubmodule` of
`DivisorWithCoeffs.roundDown (m • D)` at `U`, and `𝒪_X(⌊mD⌋)(U) ≠ 0` says that this submodule is
not `⊥`. The space of global sections `H⁰(X, 𝒪_X(⌊mD⌋))` is the case `U = ⊤`.

## References

* [R. Lazarsfeld, *Positivity in algebraic geometry I*][Lazarsfeld2004], §2.1
* [O. Fujino, S. Mori, *A canonical bundle formula*][FujinoMori2000], §5
-/

open CategoryTheory AlgebraicGeometry

universe u v

namespace MMP.Mori.DivisorWithCoeffs

variable {R : Type v} [Ring R] [LinearOrder R] [IsOrderedRing R] [FloorRing R]
  {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] [IsIntegral X]

/-- If `𝒪_X(⌊mD⌋)(U)` and `𝒪_X(⌊m'D⌋)(U)` are non-zero, then so is `𝒪_X(⌊(m + m')D⌋)(U)`. -/
@[mmp "lem_iit_sections_nonzero_add"]
public theorem divisorialSubmodule_roundDown_add_nsmul_ne_bot (D : DivisorWithCoeffs R X)
    (m m' : ℕ) {U : X.Opens} (h : (m • D).roundDown.divisorialSubmodule U ≠ ⊥)
    (h' : (m' • D).roundDown.divisorialSubmodule U ≠ ⊥) :
    ((m + m') • D).roundDown.divisorialSubmodule U ≠ ⊥ := by
  obtain ⟨φ, hφ, hφ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨ψ, hψ, hψ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h'
  refine Submodule.ne_bot_iff _ |>.mpr ⟨φ * ψ,
    mul_mem_divisorialSubmodule_roundDown_nsmul D m m' hφ hψ, ?_⟩
  intro h0
  obtain ⟨Z, hZ⟩ : ∃ Z, φ Z ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    exact hφ0 (funext hc)
  obtain ⟨Z', hZ'⟩ : ∃ Z, ψ Z ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    exact hψ0 (funext hc)
  have hsub : Subsingleton (irreducibleComponents X) := by
    refine ⟨fun a b => Subtype.ext ?_⟩
    have ha : a.1 ∈ ({Set.univ} : Set (Set X)) := by
      rw [← irreducibleComponents_eq_singleton]; exact a.2
    have hb : b.1 ∈ ({Set.univ} : Set (Set X)) := by
      rw [← irreducibleComponents_eq_singleton]; exact b.2
    exact (Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm
  have hZZ : Z = Z' := Subtype.ext (Subsingleton.elim _ _)
  subst hZZ
  have hd : IsDomain (X.presheaf.stalk (componentGenericPoint X Z.1)) := inferInstance
  have := congrFun h0 Z
  exact mul_ne_zero hZ hZ' this

end MMP.Mori.DivisorWithCoeffs
