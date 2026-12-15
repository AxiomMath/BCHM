module
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.KltOpen
public import MMP.AlgebraicGeometry.Divisor.QFactorialRCartier
public import MMP.AlgebraicGeometry.Singularities.KltSmallerBoundary

/-!
# Kawamata log terminality is open among boundaries with a given finite support

Let `X` be a `ℚ`-factorial normal variety over a field of characteristic zero, `(X, Δ)` a klt pair
and `S` a finite set of prime divisors of `X`. Then there is `r > 0` such that `(X, Δ')` is klt
for every effective `ℝ`-divisor `Δ'` supported on `S` whose coefficients differ from those of `Δ`
by less than `r`. Indeed, `D = ∑_{P ∈ S} P` is effective and `ℝ`-Cartier since `X` is
`ℚ`-factorial, so `(X, Δ + t₀ D)` is klt for some `t₀ > 0`; every such `Δ'` with `r = t₀`
satisfies `0 ≤ Δ' ≤ Δ + t₀ D`, and `K_X + Δ'` is `ℝ`-Cartier, so `(X, Δ')` is klt by lowering
the boundary.

## Main results

* `Flips.IsKawamataLogTerminal.exists_pos_forall_isKawamataLogTerminal_of_abs_sub_lt`:
  klt is preserved under small perturbations of the boundary supported on a fixed finite set of
  prime divisors.

## Implementation notes

The distance `‖Δ' - Δ‖` is the maximum of the absolute values of the coefficients of `Δ' - Δ`;
since `Δ' - Δ` has finite support, `‖Δ' - Δ‖ < r` is stated as `|Δ' P - Δ P| < r` for every
prime divisor `P`. The klt property is computed with a fixed canonical divisor `K` of `X`, the
same for `Δ` and for `Δ'`. A klt pair in the sense of `Flips.IsKawamataLogTerminal` already has
its boundary coefficients in `[0, 1]` and `K + Δ` `ℝ`-Cartier, so it is a log pair
(`BCHM.IsLogPair`). No hypothesis that `S` contains every component of `Δ` is needed, since
`0 ≤ Δ' ≤ Δ + r ∑_{P ∈ S} P` holds for every effective `Δ` once `Δ'` is supported on `S`. The
base field `k` is any field of characteristic zero, not only `ℂ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Flips

open MMP.Mori

/-- **klt is open among boundaries with a given finite support.** Let `X` be a `ℚ`-factorial
normal variety over a field of characteristic zero, `(X, Δ)` a klt pair computed with a canonical
divisor `K`, and `S` a finite set of prime divisors of `X`. Then there is `r > 0` such that
`(X, Δ')` is klt for every `Δ' ≥ 0` supported on `S` with `|coeff_P Δ' - coeff_P Δ| < r` for
every prime divisor `P`. -/
@[mmp "lem_bfm_klt_neighbourhood"]
public theorem IsKawamataLogTerminal.exists_pos_forall_isKawamataLogTerminal_of_abs_sub_lt
    {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    (hX : MMP.Fourfold.IsQFactorial sX) {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
    (hklt : IsKawamataLogTerminal sX n K Δ) (S : Finset (Mori.PrimeDivisor X)) :
    ∃ r : ℝ, 0 < r ∧ ∀ Δ' : RDivisor X, 0 ≤ Δ' → Δ'.support ⊆ S →
      (∀ P, |Δ' P - Δ P| < r) → IsKawamataLogTerminal sX n K Δ' := by
  classical
  let D : RDivisor X := ∑ P ∈ S, Finsupp.single P (1 : ℝ)
  have hD : ∀ P, D P = if P ∈ S then 1 else 0 := by
    intro P
    simp only [D, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
  have hD0 : ∀ P, 0 ≤ D P := fun P => by rw [hD]; split_ifs <;> norm_num
  have hDe : D.IsEffective :=
    DivisorWithCoeffs.isEffective_iff_nonneg.2 fun P => by
      simpa [DivisorWithCoeffs.coeff_apply] using hD0 P
  have hDC : IsCartierCombination D := hX.isCartierCombination D
  obtain ⟨t₀, ht₀, ht⟩ :=
    IsKawamataLogTerminal.exists_pos_forall_isKawamataLogTerminal_add_smul hklt hDe hDC
  have hkl := ht t₀ ⟨ht₀.le, le_rfl⟩
  refine ⟨t₀, ht₀, fun Δ' h0 hsupp hlt => ?_⟩
  have hΔ0 : ∀ P, 0 ≤ Δ P := fun P => (hklt.1.isBoundary P).1
  have hle : Δ' ≤ Δ + t₀ • D := by
    intro P
    by_cases hP : P ∈ S
    · have := hlt P
      have h1 := (abs_lt.1 this).2
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hD P, if_pos hP]
      linarith
    · have : Δ' P = 0 := by
        by_contra hne
        exact hP (hsupp (Finsupp.mem_support_iff.2 hne))
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hD P, if_neg hP, this]
      have := hΔ0 P
      linarith
  exact IsKawamataLogTerminal.of_le hkl h0 hle (hX.isCartierCombination _)

end MMP.Flips
