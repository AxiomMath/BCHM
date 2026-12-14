module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Polynomials evaluated at characters of a monoid algebra

Let `b : ι → M` be a family in an additive commutative monoid and `k` a commutative semiring.
Sending the variable `X i` to the character `χ^{b i}` of the monoid algebra `k[M]` defines a
`k`-algebra map `k[X_i : i ∈ ι] → k[M]`. It is the map of monoid algebras induced by the exponent
map `ℕ^(ι) → M`, `d ↦ ∑ i, d i • b i`: a monomial `c X^d` goes to `c χ^{∑ i, d i • b i}`. In
particular the map is injective when `b` is linearly independent over `ℕ`, for instance when `b`
is a basis of a lattice `M`.

This is the algebra behind the coordinate rings of smooth affine toric varieties: for a basis `b`
of `M` and `s ⊆ ι`, the image of a polynomial ring in `k[M]` becomes, after inverting the
character `χ^{∑ i ∉ s, b i}`, the algebra of the monoid of combinations `∑ i, a i • b i` with
`a i ≥ 0` for `i ∈ s`; `Finsupp.exists_linearCombination_nat_eq_add_nsmul_sum_compl` is the step
that clears denominators.

## Main results

* `MvPolynomial.aeval_of'_monomial`: `c X^d ↦ c χ^{∑ i, d i • b i}`.
* `MvPolynomial.aeval_of'_prod_X`: `∏ i ∈ s, X i ↦ χ^{∑ i ∈ s, b i}`.
* `MvPolynomial.aeval_of'_injective`: the evaluation is injective for a family linearly
  independent over `ℕ`.
* `Finsupp.exists_linearCombination_nat_eq_add_nsmul_sum_compl`: an integral combination of `b`,
  nonnegative on `s`, plus a large multiple of `∑ i ∉ s, b i` is a natural combination of `b`.

## Implementation notes

The exponent map `ℕ^(ι) → M` is `Finsupp.linearCombination ℕ b`, and linear independence of `b`
over `ℕ` is by definition its injectivity. A basis `b` of a `ℤ`-module `M` is linearly independent
over `ℕ` by `b.linearIndependent.restrict_scalars' ℕ`.
-/

public section

namespace MvPolynomial

variable {k M ι : Type*} [CommSemiring k] [AddCommMonoid M]

/-- Evaluation at the characters `χ^{b i}` is the map of monoid algebras induced by the exponent
map `d ↦ ∑ i, d i • b i`. -/
private theorem aeval_of'_eq_mapDomain (b : ι → M) (p : MvPolynomial ι k) :
    aeval (fun i ↦ AddMonoidAlgebra.of' k M (b i)) p =
      AddMonoidAlgebra.mapDomain (Finsupp.linearCombination ℕ b) p := by
  have : aeval (R := k) (fun i ↦ AddMonoidAlgebra.of' k M (b i)) =
      AddMonoidAlgebra.mapDomainAlgHom k k (Finsupp.linearCombination ℕ b).toAddMonoidHom :=
    algHom_ext fun i ↦ by
      rw [aeval_X, AddMonoidAlgebra.mapDomainAlgHom_apply]
      exact (AddMonoidAlgebra.mapDomain_single.trans (by simp)).symm
  exact AlgHom.congr_fun this p

/-- Evaluated at the characters `χ^{b i}`, the monomial `c X^d` is `c χ^{∑ i, d i • b i}`. -/
theorem aeval_of'_monomial (b : ι → M) (d : ι →₀ ℕ) (c : k) :
    aeval (fun i ↦ AddMonoidAlgebra.of' k M (b i)) (monomial d c) =
      AddMonoidAlgebra.single (Finsupp.linearCombination ℕ b d) c := by
  rw [aeval_of'_eq_mapDomain]
  exact AddMonoidAlgebra.mapDomain_single

/-- Evaluated at the characters `χ^{b i}`, the product `∏ i ∈ s, X i` is `χ^{∑ i ∈ s, b i}`. -/
theorem aeval_of'_prod_X (b : ι → M) (s : Finset ι) :
    aeval (fun i ↦ AddMonoidAlgebra.of' k M (b i)) (∏ i ∈ s, X i : MvPolynomial ι k) =
      AddMonoidAlgebra.single (∑ i ∈ s, b i) 1 := by
  simp [AddMonoidAlgebra.prod_single]

/-- Evaluation at the characters `χ^{b i}` is injective when `b` is linearly independent over `ℕ`,
since then the exponent map `d ↦ ∑ i, d i • b i` is injective. -/
theorem aeval_of'_injective {b : ι → M} (hb : LinearIndependent ℕ b) :
    Function.Injective (aeval (R := k) fun i ↦ AddMonoidAlgebra.of' k M (b i)) := by
  intro p q h
  rw [aeval_of'_eq_mapDomain, aeval_of'_eq_mapDomain] at h
  exact AddMonoidAlgebra.mapDomain_injective hb h

end MvPolynomial

/-- An integral combination `∑ i, a i • b i` of a finite family with `a i ≥ 0` for `i ∈ s`, plus a
large enough multiple of `∑ i ∉ s, b i`, is a natural combination of `b`. -/
theorem Finsupp.exists_linearCombination_nat_eq_add_nsmul_sum_compl {M ι : Type*}
    [AddCommGroup M] [Fintype ι] [DecidableEq ι] (b : ι → M) (s : Finset ι) (a : ι → ℤ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∃ (n : ℕ) (d : ι →₀ ℕ),
      Finsupp.linearCombination ℕ b d = ∑ i, a i • b i + n • ∑ i ∈ sᶜ, b i := by
  set n := ∑ j, (a j).natAbs
  have hd : ∀ i, 0 ≤ a i + if i ∈ s then 0 else (n : ℤ) := by
    intro i
    split_ifs with hi
    · simpa using ha i hi
    · have : (a i).natAbs ≤ n := Finset.single_le_sum (f := fun j ↦ (a j).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
  refine ⟨n, Finsupp.equivFunOnFinite.symm fun i ↦ (a i + if i ∈ s then 0 else (n : ℤ)).toNat, ?_⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
  trans ∑ i, (a i + if i ∈ s then 0 else (n : ℤ)) • b i
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.coe_equivFunOnFinite_symm, ← natCast_zsmul, Int.toNat_of_nonneg (hd i)]
  · simp [add_smul, Finset.sum_add_distrib, ite_smul, Finset.sum_ite, Finset.smul_sum,
      Finset.filter_not, Finset.compl_eq_univ_sdiff, smul_sub]

end
