module

public import MMP.AlgebraicGeometry.Divisor.ExceptionalNullDivisor
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties

/-!
# Closure properties of `ℝ`-Cartier divisors and intersection numbers of presentations

An `ℝ`-divisor on a normal locally noetherian scheme is `ℝ`-Cartier
(`MMP.Flips.IsCartierCombination`) when it is a finite real combination of Cartier divisors.
Such divisors, and more generally `K`-Cartier `K`-divisors for any coefficient ring `K`, are
closed under sums and scalar multiples, and every finite real combination of Cartier divisors is
`ℝ`-Cartier.

For a presentation `D = ∑ⱼ rⱼ Lⱼ` of an `ℝ`-Cartier divisor and a proper curve `C`, the
intersection number `D · C` of `MMP.Flips.IsRIntersectionNumber` is `∑ⱼ rⱼ deg_C 𝒪_X(Lⱼ)`, and
the empty presentation of `0` has `0 · C = 0`.

## Main results

* `MMP.Flips.isCartierCombination_sum_smul_toRDivisor`: `∑ᵢ cᵢ Lᵢ` is `ℝ`-Cartier when the `Lᵢ`
  are Cartier.
* `MMP.Flips.IsCartierCombination.add`, `MMP.Flips.IsCartierCombination.smul`: sums and scalar
  multiples of `K`-Cartier `K`-divisors are `K`-Cartier.
* `MMP.Flips.isRIntersectionNumber_zero`: the empty presentation computes `0 · C = 0`.
* `MMP.Flips.isRIntersectionNumber_sum_mul_degreeOn`: a presentation `D = ∑ⱼ rⱼ Lⱼ` computes
  `D · C = ∑ⱼ rⱼ deg_C 𝒪_X(Lⱼ)`.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

section Cartier

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]

/-- A finite real combination `∑ᵢ cᵢ Lᵢ` of Cartier divisors is `ℝ`-Cartier. -/
theorem isCartierCombination_sum_smul_toRDivisor {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (L : ι → Divisor X) (hL : ∀ i ∈ s, (L i).IsCartier) :
    IsCartierCombination (∑ i ∈ s, c i • Divisor.toRDivisor (L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨m, r, M, hM, hs⟩ := ih fun i hi => hL i (Finset.mem_insert_of_mem hi)
    refine ⟨m + 1, Fin.cons (c a) r, Fin.cons (L a) M,
      Fin.cases (by simpa using hL a (Finset.mem_insert_self a s)) (by simpa using hM), ?_⟩
    rw [Finset.sum_insert ha, hs, Fin.sum_univ_succ]
    simp [toRDivisor_eq_mapCoeffs]

variable {K : Type*} [Ring K]

/-- A sum of `K`-Cartier `K`-divisors is `K`-Cartier. -/
theorem IsCartierCombination.add {D₁ D₂ : DivisorWithCoeffs K X}
    (h₁ : IsCartierCombination D₁) (h₂ : IsCartierCombination D₂) :
    IsCartierCombination (D₁ + D₂) := by
  obtain ⟨m, r, L, hL, rfl⟩ := h₁
  obtain ⟨m', r', L', hL', rfl⟩ := h₂
  refine ⟨m + m', Fin.append r r', Fin.append L L',
    Fin.addCases (fun j => by simpa using hL j) (fun j => by simpa using hL' j), ?_⟩
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- A scalar multiple of a `K`-Cartier `K`-divisor is `K`-Cartier. -/
theorem IsCartierCombination.smul {D : DivisorWithCoeffs K X} (h : IsCartierCombination D)
    (c : K) : IsCartierCombination (c • D) := by
  obtain ⟨m, r, L, hL, rfl⟩ := h
  refine ⟨m, c • r, L, hL, ?_⟩
  simp only [Finset.smul_sum, Pi.smul_apply, smul_smul, smul_eq_mul]

end Cartier

section Numerical

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [QuasiCompact sX]
  [IsLocallyNoetherian X] [IsNormal X]

/-- The empty presentation of `0` computes `0 · C = 0`. -/
theorem isRIntersectionNumber_zero (C : ProperCurve sX) :
    IsRIntersectionNumber k sX 0 (Fin.elim0 : Fin 0 → ℝ) (Fin.elim0 : Fin 0 → Divisor X) C 0 :=
  ⟨fun j => j.elim0, Fin.elim0, by simp, fun j => j.elim0, by simp⟩

/-- For a presentation `D = ∑ⱼ rⱼ Lⱼ` by Cartier divisors `Lⱼ`, the number
`∑ⱼ rⱼ deg_C 𝒪_X(Lⱼ)` is the intersection number `D · C`. -/
theorem isRIntersectionNumber_sum_mul_degreeOn (D : RDivisor X) {m : ℕ} (r : Fin m → ℝ)
    (L : Fin m → Divisor X) (hL : ∀ j, (L j).IsCartier)
    (hD : D = ∑ j, r j • Divisor.toRDivisor (L j)) (C : ProperCurve sX) :
    IsRIntersectionNumber k sX D r L C
      (∑ j, r j * ((L j).degreeOn k sX C.ι C.dim_le (hL j) : ℝ)) := by
  choose d hd using fun j => exists_isCartierIntersectionNumber (k := k) C (L j) (hL j)
  exact ⟨hL, d, hD, hd, Finset.sum_congr rfl fun j _ => by rw [(hd j).eq_degreeOn]⟩

end Numerical

end MMP.Flips
