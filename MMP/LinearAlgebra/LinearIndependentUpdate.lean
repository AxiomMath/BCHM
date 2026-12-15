module
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import MMP.Attr

/-!
# Linear independence after replacing one vector

Let `R` be a commutative ring without zero divisors, `M` an `R`-module, `ι` a finite type,
`w : ι → M` a linearly independent family, `b : ι → R` a family of coefficients, and
`v = ∑ i, b i • w i`. If `i₀ : ι` satisfies `b i₀ ≠ 0`, then `Function.update w i₀ v`, the
family `w` with `w i₀` replaced by `v`, is linearly independent.

## Main results

* `linearIndependent_update_of_sum_smul`: if `w` is linearly independent,
  `v = ∑ i, b i • w i` and `b i₀ ≠ 0`, then `Function.update w i₀ v` is linearly independent.
-/

namespace MMP.Toric

/-- If `w` is linearly independent, `v = ∑ i, b i • w i` and `b i₀ ≠ 0`, then the family obtained
from `w` by replacing `w i₀` with `v` is linearly independent. -/
@[mmp "lem_tsr_res_multiplicity_drop_independent"]
public theorem linearIndependent_update_of_sum_smul {R M ι : Type*} [CommRing R] [NoZeroDivisors R]
    [AddCommGroup M] [Module R M] [Fintype ι] [DecidableEq ι] {w : ι → M}
    (hw : LinearIndependent R w) {b : ι → R} {v : M} (hv : v = ∑ i, b i • w i) {i₀ : ι}
    (hb : b i₀ ≠ 0) : LinearIndependent R (Function.update w i₀ v) := by
  refine hw.update i₀ v ⟨1, one_mem _, Finsupp.equivFunOnFinite.symm b, ?_, ?_⟩
  · simpa using mem_nonZeroDivisors_of_ne_zero hb
  · rw [one_smul, hv, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp

end MMP.Toric
