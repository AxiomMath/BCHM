module

public import MMP.AlgebraicGeometry.Singularities.Basic

/-!
# Smooth varieties, rational top forms and small perturbations

This file collects four elementary facts used in constructing unbounded data.

* A variety over a field `k` that is smooth at every point (`MMP.Mori.IsSmoothScheme`) is a
  smooth variety in the sense of `AlgebraicGeometry.IsSmoothVariety`.
* Every nonzero rational `1`-canonical form `τ ∈ (Ω^n_{k(X)})^{⊗1}` is the image of a nonzero
  rational top form `ω ∈ Ω^n_{k(X)}`.
* If `f : ℕ → α` has unbounded range, it takes values above any bound at positive indices.
* If `θ` is a finitely supported real function with all values `< c`, then so is `θ + ε • a`
  for every finitely supported `a` and every sufficiently small `ε > 0`.

## Main results

* `MMP.Mori.IsSmoothScheme.isSmoothVariety`: a variety smooth at every point is smooth.
* `MMP.Mori.RationalTopForms.exists_ne_zero_toPluriForms_eq`: rational `1`-canonical forms are
  rational top forms.
* `exists_one_le_lt_of_not_bddAbove_range`: unbounded sequences are large at positive indices.
* `Finsupp.exists_pos_forall_add_smul_apply_lt`: strict upper bounds survive small perturbations.
-/

public section

open CategoryTheory AlgebraicGeometry Filter Topology

universe u

/-- A sequence with unbounded range exceeds any given value at some positive index. -/
theorem exists_one_le_lt_of_not_bddAbove_range {α : Type*} [LinearOrder α] {f : ℕ → α}
    (hf : ¬ BddAbove (Set.range f)) (c : α) : ∃ m, 1 ≤ m ∧ c < f m := by
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := not_bddAbove_iff.1 hf (max c (f 0))
  obtain ⟨hc, h0⟩ := max_lt_iff.1 hm
  exact ⟨m, Nat.one_le_iff_ne_zero.2 (by rintro rfl; exact h0.false), hc⟩

/-- If all values of a finitely supported real function `θ` are `< c`, then so are those of
`θ + ε • a` for every finitely supported `a` and every small enough `ε > 0`: each of the finitely
many conditions with `a i ≠ 0` holds near `ε = 0`, and the others hold for every `ε`. -/
theorem Finsupp.exists_pos_forall_add_smul_apply_lt {ι : Type*} {c : ℝ} (θ a : ι →₀ ℝ)
    (hθ : ∀ i, θ i < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ i, (θ + ε • a) i < c := by
  have h : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i ∈ a.support, θ i + ε * a i < c :=
    (eventually_all_finset _).2 fun i _ =>
      (continuous_const.add (continuous_id.mul continuous_const)).continuousAt.eventually_lt
        continuousAt_const (by simpa using hθ i)
  obtain ⟨r, hr, hP⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨r / 2, half_pos hr, fun ε hε hεr i => ?_⟩
  by_cases hi : i ∈ a.support
  · simpa using hP (by rw [Real.dist_0_eq_abs, abs_of_pos hε]; linarith) i hi
  · simp [Finsupp.notMem_support_iff.1 hi, hθ i]

namespace MMP.Mori

/-- A variety over a field that is smooth at every point is a smooth variety. -/
theorem IsSmoothScheme.isSmoothVariety {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsVariety k sX] (hsm : IsSmoothScheme sX) :
    IsSmoothVariety k sX :=
  have : LocallyOfFinitePresentation sX :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 inferInstance
  have := (isSmoothScheme_iff sX).1 hsm
  IsSmoothVariety.mk

/-- Every nonzero rational `1`-canonical form `τ ∈ (Ω^n_{k(X)})^{⊗1}` is
`RationalTopForms.toPluriForms` of a nonzero rational top form: the tensor power `⨂^1 V` is
`V` itself. -/
theorem RationalTopForms.exists_ne_zero_toPluriForms_eq {k : Type u} [Field k] {X : Scheme.{u}}
    [IsIntegral X] {sX : X ⟶ Spec (.of k)} {n : ℕ} {τ : RationalPluriForms sX n 1}
    (hτ : τ ≠ 0) : ∃ ω : RationalTopForms sX n, ω ≠ 0 ∧ ω.toPluriForms sX = τ := by
  letI := functionFieldAlgebra sX
  have hω : RationalTopForms.toPluriForms sX (PiTensorProduct.subsingletonEquiv
      (R := X.functionField) (s := fun _ : Fin 1 => ⋀[X.functionField]^n Ω[X.functionField⁄k])
      0 τ : RationalTopForms sX n) = τ := by
    change PiTensorProduct.tprod X.functionField (fun _ : Fin 1 =>
      PiTensorProduct.subsingletonEquiv (R := X.functionField)
        (s := fun _ : Fin 1 => ⋀[X.functionField]^n Ω[X.functionField⁄k]) 0 τ) = τ
    rw [← PiTensorProduct.subsingletonEquiv_symm_apply' (i₀ := (0 : Fin 1))]
    exact LinearEquiv.symm_apply_apply _ _
  refine ⟨_, fun h0 => hτ ?_, hω⟩
  rw [← hω, h0]
  change PiTensorProduct.tprod X.functionField (fun _ : Fin 1 =>
    (0 : ⋀[X.functionField]^n Ω[X.functionField⁄k])) = 0
  exact MultilinearMap.map_coord_zero _ (0 : Fin 1) rfl

end MMP.Mori
