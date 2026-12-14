module

public import MMP.AlgebraicGeometry.MMP.Basic
public import MMP.AlgebraicGeometry.Singularities.Basic

/-!
# Boundaries under restriction and change of canonical divisor

Two facts used when a boundary `Δ` of a pair is compared with a smaller boundary `Δ'`.

Restricting divisors to an open subscheme `U ⊆ X` keeps the coefficients of the prime divisors
meeting `U`, so it is monotone for the pointwise order on divisors: `Δ' ≤ Δ` gives
`Δ'|_U ≤ Δ|_U`, and an effective divisor restricts to an effective divisor.

Whether `K + Δ` is `ℝ`-Cartier does not depend on the choice of the divisor `K` in its linear
equivalence class: if `K₀ ∼ K'`, then `K' - K₀` is principal, hence Cartier, and
`K' + Δ = (K₀ + Δ) + (K' - K₀)`. In particular it does not depend on the choice of a canonical
divisor, whenever any two canonical divisors are linearly equivalent.

## Main results

* `MMP.Mori.DivisorWithCoeffs.restrictOpen_mono`: `D' ≤ D` implies `D'|_U ≤ D|_U`.
* `MMP.Mori.DivisorWithCoeffs.restrictOpen_nonneg`: `0 ≤ D` implies `0 ≤ D|_U`.
* `MMP.Mori.Divisor.LinearlyEquivalent.isCartierCombination_toRDivisor_add`,
  `MMP.Mori.Divisor.LinearlyEquivalent.isCartierCombination_toRDivisor_add_iff`: for
  `K₀ ∼ K'`, `K₀ + D` is `ℝ`-Cartier if and only if `K' + D` is.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori

namespace DivisorWithCoeffs

variable {R : Type*} [Zero R] [LE R] {X : Scheme.{u}}

/-- Restriction to an open subscheme is monotone for the pointwise order on divisors. -/
theorem restrictOpen_mono (U : X.Opens) {D D' : DivisorWithCoeffs R X} (h : D' ≤ D) :
    D'.restrictOpen U ≤ D.restrictOpen U :=
  fun W => h (OpenWeilRestriction.primeDivisorMap U.ι W)

/-- The restriction of an effective divisor to an open subscheme is effective. -/
theorem restrictOpen_nonneg (U : X.Opens) {D : DivisorWithCoeffs R X} (h : 0 ≤ D) :
    0 ≤ D.restrictOpen U :=
  fun W => h (OpenWeilRestriction.primeDivisorMap U.ι W)

end DivisorWithCoeffs

namespace Divisor.LinearlyEquivalent

open MMP.Flips

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
  {K₀ K' : Divisor X} {D : RDivisor X}

/-- Replacing `K₀` by a linearly equivalent divisor `K'` preserves `ℝ`-Cartierness of `K₀ + D`:
`K' - K₀` is principal, hence Cartier, and `K' + D = (K₀ + D) + (K' - K₀)`. -/
theorem isCartierCombination_toRDivisor_add (hl : K₀.LinearlyEquivalent K')
    (h : IsCartierCombination (Divisor.toRDivisor K₀ + D)) :
    IsCartierCombination (Divisor.toRDivisor K' + D) := by
  obtain ⟨φ, hφ⟩ := hl.symm
  obtain ⟨m, r, L, hL, hD⟩ := h
  refine ⟨m + 1, Fin.cons 1 r, Fin.cons (K' - K₀) L,
    Fin.cases (hφ ▸ isCartier_principalDivisor φ) hL, ?_⟩
  rw [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_zero, one_smul]
  simp only [Fin.cons_succ, ← hD]
  ext E
  simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_mapCoeffs,
    Divisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_sub, Int.cast_sub]
  ring

/-- For linearly equivalent divisors `K₀ ∼ K'`, `K₀ + D` is `ℝ`-Cartier if and only if `K' + D`
is. -/
theorem isCartierCombination_toRDivisor_add_iff (hl : K₀.LinearlyEquivalent K') :
    IsCartierCombination (Divisor.toRDivisor K₀ + D) ↔
      IsCartierCombination (Divisor.toRDivisor K' + D) :=
  ⟨hl.isCartierCombination_toRDivisor_add, hl.symm.isCartierCombination_toRDivisor_add⟩

end Divisor.LinearlyEquivalent

end MMP.Mori
