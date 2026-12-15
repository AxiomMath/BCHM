module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.Defs
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.RealHomogeneous
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.Subadditive
public import MMP.AlgebraicGeometry.MMP.ExceptionalCodimensionCartier
public import MMP.AlgebraicGeometry.Divisor.SmoothWeilCartier

/-!
# Convexity of the asymptotic order

Let `X` be a smooth projective variety over `ℂ` and `E` a divisor over `X`. On big
`ℝ`-divisors the asymptotic order `o_E` is convex: for big `ℝ`-divisors `D_1, …, D_r` and reals
`λ_1, …, λ_r ≥ 0` with `∑ λ_j = 1`,
`o_E(∑ λ_j D_j) ≤ ∑ λ_j o_E(D_j)`.
This follows from subadditivity of `o_E` (`Mori.DivisorOver.asymptoticOrder_add_le`) and its
homogeneity under positive real scalars on big divisors
(`Mori.DivisorOver.asymptoticOrder_smul_of_isBigOver`).

## Main results

* `Mori.DivisorOver.asymptoticOrder_sum_smul_le`: convexity of `o_E` on big `ℝ`-divisors.

## Implementation notes

In `Mori.DivisorOver.asymptoticOrder_sum_smul_le` the family `D_1, …, D_r` is indexed by a finite
set `s` of an arbitrary index type; `r ≥ 1` is implied by `∑ λ_j = 1`. Varieties are over `ℂ`, so
`X` lives in `Scheme.{0}`, and smoothness is `AlgebraicGeometry.IsSmoothVariety` of the structure
morphism `sX : X ⟶ Spec ℂ`. Bigness is `Mori.RDivisor.IsBigOver` along `sX`, which contains the
projectivity of `sX`. The asymptotic order takes values in `[0, +∞]`, so the weights `λ_j` act on
it through `ENNReal.ofReal`; a weight `λ_j = 0` contributes `0` to the right-hand side, as
`0 * ⊤ = 0`.

## References

* [N. Nakayama, *Zariski-decomposition and abundance*][Nakayama2004], III.1
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.DivisorOver

/-- Every `ℝ`-divisor on a smooth variety is an `ℝ`-Cartier combination. -/
private theorem cc_all {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [IsNormal X] (D : RDivisor X) :
    MMP.Flips.IsCartierCombination D :=
  Helpers_lem_bsl_snc_terminal.isCartierCombination_of_forall_isCartier
    ((Divisor.cartier_weil_dictionary_of_isSmoothVariety ℂ sX).1) D

private theorem sum_smul_le_aux {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    (E : DivisorOver ℂ sX) {ι : Type*} [DecidableEq ι] (s : Finset ι) {D : ι → RDivisor X}
    (hD : ∀ j ∈ s, (D j).IsBigOver sX) {w : ι → ℝ} (hw₀ : ∀ j ∈ s, 0 ≤ w j)
    (hpos : ∃ j ∈ s, 0 < w j) :
    E.asymptoticOrder (∑ j ∈ s, w j • D j) ≤
      ∑ j ∈ s, ENNReal.ofReal (w j) * E.asymptoticOrder (D j) := by
  induction s using Finset.induction_on with
  | empty => simp at hpos
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hDa := hD a (Finset.mem_insert_self _ _)
    have hD' : ∀ j ∈ s, (D j).IsBigOver sX := fun j hj => hD j (Finset.mem_insert_of_mem hj)
    have hw' : ∀ j ∈ s, 0 ≤ w j := fun j hj => hw₀ j (Finset.mem_insert_of_mem hj)
    rcases (hw₀ a (Finset.mem_insert_self _ _)).eq_or_lt with h | h
    · have hp : ∃ j ∈ s, 0 < w j := by
        obtain ⟨j, hj, hjp⟩ := hpos
        rcases Finset.mem_insert.1 hj with rfl | hj
        · rw [← h] at hjp
          exact absurd hjp (lt_irrefl _)
        · exact ⟨j, hj, hjp⟩
      have := ih hD' hw' hp
      rw [← h]; simpa using this
    · by_cases hp : ∃ j ∈ s, 0 < w j
      · calc _ ≤ E.asymptoticOrder (w a • D a) + E.asymptoticOrder (∑ j ∈ s, w j • D j) :=
              asymptoticOrder_add_le E (cc_all (sX := sX) _) (cc_all (sX := sX) _)
          _ ≤ _ := by
              rw [asymptoticOrder_smul_of_isBigOver E hDa h]
              gcongr
              exact ih hD' hw' hp
      · have hp' : ∀ j ∈ s, w j ≤ 0 := fun j hj => not_lt.1 fun hj' => hp ⟨j, hj, hj'⟩
        have h0 : ∑ j ∈ s, w j • D j = 0 :=
          Finset.sum_eq_zero fun j hj => by
            rw [le_antisymm (hp' j hj) (hw' j hj), zero_smul]
        rw [h0, add_zero, asymptoticOrder_smul_of_isBigOver E hDa h]
        exact le_self_add

/-- **Convexity of the asymptotic order.** Let `X` be a smooth projective variety over `ℂ`, `E`
a divisor over `X`, `D_j` (`j ∈ s`) big `ℝ`-divisors on `X` and `λ_j ≥ 0` reals with
`∑_{j ∈ s} λ_j = 1`. Then `o_E(∑_j λ_j D_j) ≤ ∑_j λ_j o_E(D_j)`. -/
@[mmp "lem_nak_order_convex"]
public theorem asymptoticOrder_sum_smul_le {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    (E : DivisorOver ℂ sX) {ι : Type*} (s : Finset ι) {D : ι → RDivisor X}
    (hD : ∀ j ∈ s, (D j).IsBigOver sX) {w : ι → ℝ} (hw₀ : ∀ j ∈ s, 0 ≤ w j)
    (hw₁ : ∑ j ∈ s, w j = 1) :
    E.asymptoticOrder (∑ j ∈ s, w j • D j) ≤
      ∑ j ∈ s, ENNReal.ofReal (w j) * E.asymptoticOrder (D j) := by
  classical
  have hpos : ∃ j ∈ s, 0 < w j := by
    by_contra hcon
    have : ∑ j ∈ s, w j = 0 := Finset.sum_eq_zero fun j hj =>
      le_antisymm (not_lt.1 fun h => hcon ⟨j, hj, h⟩) (hw₀ j hj)
    rw [this] at hw₁
    exact zero_ne_one hw₁
  exact sum_smul_le_aux E s hD hw₀ hpos

end MMP.Mori.DivisorOver

end
