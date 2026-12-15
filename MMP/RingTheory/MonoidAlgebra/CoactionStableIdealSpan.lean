module
public import MMP.RingTheory.MonoidAlgebra.SupportedSubalgebra
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# Torus-stable ideals of a monoid algebra are monomial

Let `k` be a field, `M` an additive commutative monoid and `S ⊆ M` a submonoid. An ideal
`J ⊆ k[S]` is stable under the coaction `μ_S^# : k[S] → k[M] ⊗_k k[S]`, `χ^s ↦ χ^s ⊗ χ^s`,
when `μ_S^#(J) ⊆ k[M] ⊗_k J`. Such an ideal is spanned over `k` by the monomials `χ^s`,
`s ∈ S`, that it contains: if `f = ∑ a_s χ^s ∈ J`, then applying the coefficient functional
at `s` to the left factor of `μ_S^#(f) = ∑ a_s χ^s ⊗ χ^s ∈ k[M] ⊗ J` shows `a_s χ^s ∈ J`.

## Main results

* `restrictScalars_eq_span_monomials_of_comul_mem`: a coaction-stable ideal of `k[S]` is the
  `k`-span of the monomials it contains.

## Implementation notes

The coaction `μ_S^#` of `coaction` is the comultiplication
`Bialgebra.comulAlgHom k k[M] : k[M] → k[M] ⊗_k k[M]` restricted to `k[S]` and corestricted
along the injective map `k[M] ⊗_k k[S] → k[M] ⊗_k k[M]`. Since `k[M]` is a free `k`-module,
`k[M] ⊗_k J → k[M] ⊗_k k[S] → k[M] ⊗_k k[M]` are injective, so the condition
`μ_S^#(J) ⊆ k[M] ⊗_k J` is stated inside `k[M] ⊗_k k[M]`: the comultiplication of every
element of `J` lies in the range of `k[M] ⊗_k J → k[M] ⊗_k k[M]`.

The hypothesis that `k` is a field is needed: over `ℤ` the ideal `J = 2 ℤ[S]` is
coaction-stable but contains no monomial, and over a general commutative ring such an ideal is
only spanned by the homogeneous elements `a χ^s` it contains.

## References

* D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*, §1.3
-/

open TensorProduct

@[expose] public section

namespace MMP

universe u v

/-- The coefficient functional at `s` on the monoid algebra `k[M]`. -/
private noncomputable def coeffLin (k : Type u) [Field k] {M : Type v} [AddCommMonoid M] (s : M) :
    AddMonoidAlgebra k M →ₗ[k] k where
  toFun x := x.coeff s
  map_add' x y := by simp [AddMonoidAlgebra.coeff_add]
  map_smul' c x := by simp [AddMonoidAlgebra.coeff_smul]

private theorem coeffLin_apply (k : Type u) [Field k] {M : Type v} [AddCommMonoid M] (s : M)
    (x : AddMonoidAlgebra k M) : coeffLin k s x = x.coeff s := rfl

/-- Apply the coefficient functional at `s` to the left factor of `k[M] ⊗ N`. -/
private noncomputable def extractL (k : Type u) [Field k] {M : Type v} [AddCommMonoid M] (s : M)
    (N : Type*) [AddCommMonoid N] [Module k N] : AddMonoidAlgebra k M ⊗[k] N →ₗ[k] N :=
  (TensorProduct.lid k N).toLinearMap ∘ₗ LinearMap.rTensor N (coeffLin k s)

private theorem extractL_tmul (k : Type u) [Field k] {M : Type v} [AddCommMonoid M] (s : M)
    {N : Type*} [AddCommMonoid N] [Module k N] (a : AddMonoidAlgebra k M) (n : N) :
    extractL k s N (a ⊗ₜ[k] n) = a.coeff s • n := by
  simp [extractL, coeffLin_apply]

private theorem extractL_lTensor (k : Type u) [Field k] {M : Type v} [AddCommMonoid M] (s : M)
    {N N' : Type*} [AddCommMonoid N] [Module k N] [AddCommMonoid N'] [Module k N']
    (f : N →ₗ[k] N') (t : AddMonoidAlgebra k M ⊗[k] N) :
    extractL k s N' (LinearMap.lTensor (AddMonoidAlgebra k M) f t) = f (extractL k s N t) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | tmul a n => simp only [LinearMap.lTensor_tmul, extractL_tmul, map_smul]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

private theorem comul_single_eq (k : Type u) [Field k] {M : Type v} [AddCommMonoid M]
    (s : M) (c : k) :
    CoalgebraStruct.comul (AddMonoidAlgebra.single s c : AddMonoidAlgebra k M) =
      (AddMonoidAlgebra.single s 1 : AddMonoidAlgebra k M) ⊗ₜ[k]
        (AddMonoidAlgebra.single s c : AddMonoidAlgebra k M) := by
  rw [AddMonoidAlgebra.comul_single]
  simp [CommSemiring.comul_apply]

private theorem extractL_comul (k : Type u) [Field k] {M : Type v} [AddCommMonoid M]
    (s : M) (y : AddMonoidAlgebra k M) :
    extractL k s (AddMonoidAlgebra k M) (CoalgebraStruct.comul y) =
      AddMonoidAlgebra.single s (y.coeff s) := by
  classical
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, AddMonoidAlgebra.coeff_add]
    simp [AddMonoidAlgebra.single_add]
  | single m r =>
    rw [comul_single_eq, extractL_tmul, AddMonoidAlgebra.coeff_single]
    by_cases h : m = s
    · subst h; simp
    · simp [Finsupp.single_apply, h]

private theorem exists_mem_single_coeff (k : Type u) [Field k] {M : Type v} [AddCommMonoid M]
    (S : AddSubmonoid M) (J : Ideal (supportedSubalgebra k S))
    (hJ : ∀ x ∈ J, Bialgebra.comulAlgHom k (AddMonoidAlgebra k M) (x : AddMonoidAlgebra k M) ∈
      LinearMap.range (LinearMap.lTensor (AddMonoidAlgebra k M)
        ((supportedSubalgebra k S).val.toLinearMap ∘ₗ (J.restrictScalars k).subtype)))
    (x : supportedSubalgebra k S) (hx : x ∈ J) (s : M) :
    ∃ j ∈ J, (j : AddMonoidAlgebra k M) =
      AddMonoidAlgebra.single s ((x : AddMonoidAlgebra k M).coeff s) := by
  obtain ⟨t, ht⟩ := hJ x hx
  have h1 := extractL_lTensor k s ((supportedSubalgebra k S).val.toLinearMap ∘ₗ
    (J.restrictScalars k).subtype) t
  rw [ht, Bialgebra.comulAlgHom_apply, extractL_comul] at h1
  exact ⟨(extractL k s (J.restrictScalars k) t).1, (extractL k s (J.restrictScalars k) t).2,
    h1.symm⟩

/-- Let `S ⊆ M` be a submonoid and `J ⊆ k[S]` an ideal stable under the coaction, i.e. with
`μ_S^#(J) ⊆ k[M] ⊗_k J`. Then `J` is spanned over `k` by the monomials `χ^s`, `s ∈ S`, that it
contains. -/
@[mmp "lem_tsr_res2_graded_ideal_span"]
public theorem restrictScalars_eq_span_monomials_of_comul_mem (k : Type u) [Field k]
    {M : Type v} [AddCommMonoid M] (S : AddSubmonoid M) (J : Ideal (supportedSubalgebra k S))
    (hJ : ∀ x ∈ J, Bialgebra.comulAlgHom k (AddMonoidAlgebra k M) (x : AddMonoidAlgebra k M) ∈
      LinearMap.range (LinearMap.lTensor (AddMonoidAlgebra k M)
        ((supportedSubalgebra k S).val.toLinearMap ∘ₗ (J.restrictScalars k).subtype))) :
    J.restrictScalars k = Submodule.span k
      {x : supportedSubalgebra k S | x ∈ J ∧
        ∃ s ∈ S, (x : AddMonoidAlgebra k M) = AddMonoidAlgebra.single s 1} := by
  classical
  apply le_antisymm
  · intro x hx
    have hx' : x ∈ J := hx
    choose j hjJ hjv using fun s => exists_mem_single_coeff k S J hJ x hx' s
    have hsupp : ↑(x : AddMonoidAlgebra k M).coeff.support ⊆ (S : Set M) :=
      AddMonoidAlgebra.mem_supported.1 x.2
    have hx_eq : x = ∑ s ∈ (x : AddMonoidAlgebra k M).coeff.support, j s := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finset_sum]
      simp only [hjv]
      conv_lhs => rw [← AddMonoidAlgebra.sum_single (x : AddMonoidAlgebra k M)]
      rfl
    rw [hx_eq]
    refine Submodule.sum_mem _ fun s hs => ?_
    have hc : (x : AddMonoidAlgebra k M).coeff s ≠ 0 := Finsupp.mem_support_iff.1 hs
    set c := (x : AddMonoidAlgebra k M).coeff s with hcdef
    have hm : c⁻¹ • j s ∈ J := by
      have : c⁻¹ • j s ∈ J.restrictScalars k := Submodule.smul_mem _ _ (hjJ s)
      exact this
    have hmv : ((c⁻¹ • j s : supportedSubalgebra k S) : AddMonoidAlgebra k M) =
        AddMonoidAlgebra.single s 1 := by
      rw [Subalgebra.coe_smul, hjv, AddMonoidAlgebra.smul_single, smul_eq_mul,
        inv_mul_cancel₀ hc]
    have : j s = c • (c⁻¹ • j s) := by rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
    rw [this]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨hm, s, hsupp hs, hmv⟩)
  · refine Submodule.span_le.2 ?_
    rintro y ⟨hy, -⟩
    exact hy

end MMP

end
