module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.SmallAffineMovingDivisors
public import MMP.AlgebraicGeometry.Singularities.BoundaryPerturbation

/-!
Finite sums of single coefficients and parametrized ranges, used to show that the `ℝ`-Cartier locus
of an adjoint family is rational.
-/

@[expose] public section

namespace MMP.RCartierLocusRational

universe u

open CategoryTheory AlgebraicGeometry MMP.Flips




section Euclid

variable {ι : Type*}

lemma range_param_eq_mk' {κ : Type*} [Fintype κ] {M : Type*} [AddCommGroup M]
    [Module ℝ M] (a : M) (v : κ → M) :
    (Set.range fun t : κ → ℝ => a + ∑ i, t i • v i) =
      (AffineSubspace.mk' a (Submodule.span ℝ (Set.range v)) : Set M) := by
  ext x
  simp only [Set.mem_range, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
    Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, by simp⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, by rw [hc]; simp⟩





end Euclid



section Coefficients

variable {X : Scheme.{u}}

lemma sum_single_apply_of_mem {α R : Type*} [AddCommMonoid R] (S : Finset α) (c : S → R)
    {P : α} (h : P ∈ S) : (∑ i : S, Finsupp.single i.1 (c i) : α →₀ R) P = c ⟨P, h⟩ := by
  classical
  rw [Finsupp.finset_sum_apply, Finset.sum_eq_single ⟨P, h⟩]
  · simp
  · intro b _ hb
    have : P ≠ b.1 := fun h' => hb (Subtype.ext h'.symm)
    simp [Finsupp.single_apply, this.symm]
  · simp

lemma sum_single_apply_of_not_mem {α R : Type*} [AddCommMonoid R] (S : Finset α)
    (c : S → R) {P : α} (h : P ∉ S) : (∑ i : S, Finsupp.single i.1 (c i) : α →₀ R) P = 0 := by
  classical
  rw [Finsupp.finset_sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have : i.1 ≠ P := fun h' => h (h' ▸ i.2)
  simp [Finsupp.single_apply, this]






end Coefficients

end MMP.RCartierLocusRational
