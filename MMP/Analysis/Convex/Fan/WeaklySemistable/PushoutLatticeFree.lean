module
public import Mathlib
public import MMP.Attr
public import MMP.Analysis.Convex.Fan.WeaklySemistable.PushoutLattice

/-!
# Freeness and rank of the pushout lattice

Let `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ` be a perfect pairing with `N` free of finite rank, let
`φ : N →ₗ[ℤ] (ι → ℤ)` be surjective, and let `h : Matrix ι κ ℤ`. Write `φ^* a` for the element of
`M` with `p (φ^* a) v = a ⬝ᵥ φ v` for all `v : N`, and `h(a) = a ᵥ* h`. The pushout lattice
`pushoutLattice p φ h`, the quotient of `M × (κ → ℤ)` by the relations `(φ^* a, -h(a))` for
`a : ι → ℤ`, is a free `ℤ`-module of finite rank `Module.finrank ℤ N - k + k'`, where
`k = Fintype.card ι` and `k' = Fintype.card κ`.

Choose a linear section `s : (ι → ℤ) →ₗ[ℤ] N` of `φ`, and let `s^* : M → ι → ℤ` send `m` to
`fun i ↦ p m (s (Pi.single i 1))`. Then `s^* (φ^* a) = a`, so `M` is the direct sum of the
kernel `M₀` of `s^*`, free of rank `Module.finrank ℤ N - k`, and the image of `φ^*`. The map
`(m, c) ↦ (m - φ^* (s^* m), c + h(s^* m))` from `M × (κ → ℤ)` onto `M₀ × (κ → ℤ)` has kernel
exactly the submodule of relations, so the pushout lattice is isomorphic to `M₀ × (κ → ℤ)`.

## Main results

* `pushoutLattice_free_finite_finrank`: if `φ` is surjective, `N` is free of finite rank and `p`
  is a perfect pairing, then `pushoutLattice p φ h` is a free `ℤ`-module of finite rank
  `Module.finrank ℤ N - k + k'`.

## Implementation notes

For a weakly semistable cone the map `φ` is surjective: for every coordinate `j` some ray of the
cone has primitive generator `v` with `φ v = Pi.single j 1`. This is the only property of such a
cone used, so the result is stated under the hypothesis `Function.Surjective φ`. No sign condition
on `h` is needed. Since `φ` is surjective, `k ≤ Module.finrank ℤ N`, so the natural-number
subtraction is the true difference.

## References

* D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*, Invent. Math. 139
  (2000), 241–273.
-/

open Matrix

public section

namespace MMP

/-- Let `φ : N →ₗ[ℤ] (ι → ℤ)` be surjective, with `N` free of finite rank and
`p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ` a perfect pairing, and let `h : Matrix ι κ ℤ`. Then the pushout lattice
`pushoutLattice p φ h` is a free `ℤ`-module of finite rank
`Module.finrank ℤ N - Fintype.card ι + Fintype.card κ`. -/
@[mmp "lem_tsr_ws_pushout_lattice"]
public theorem pushoutLattice_free_finite_finrank {M N ι κ : Type*} [AddCommGroup M]
    [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] [Fintype ι] [Fintype κ]
    {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} [p.IsPerfPair] {φ : N →ₗ[ℤ] (ι → ℤ)}
    (hφ : Function.Surjective φ) (h : Matrix ι κ ℤ) :
    Module.Free ℤ (pushoutLattice p φ h) ∧ Module.Finite ℤ (pushoutLattice p φ h) ∧
      Module.finrank ℤ (pushoutLattice p φ h) =
        Module.finrank ℤ N - Fintype.card ι + Fintype.card κ := by
  classical
  let e : M ≃ₗ[ℤ] (N →ₗ[ℤ] ℤ) :=
    LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)
  haveI : Module.Free ℤ M := Module.Free.of_equiv e.symm
  haveI : Module.Finite ℤ M := Module.Finite.equiv e.symm
  let ψ : (ι → ℤ) →ₗ[ℤ] M := Fintype.linearCombination ℤ
    (fun j => e.symm ((LinearMap.proj j : (ι → ℤ) →ₗ[ℤ] ℤ) ∘ₗ φ))
  have hψ : ∀ a v, p (ψ a) v = a ⬝ᵥ φ v := by
    intro a v
    have : p (ψ a) = ∑ j, a j • ((LinearMap.proj j : (ι → ℤ) →ₗ[ℤ] ℤ) ∘ₗ φ) := by
      change e (ψ a) = _
      simp [ψ, Fintype.linearCombination_apply, map_sum]
    rw [this]
    simp [dotProduct]
  obtain ⟨s, hs⟩ := Module.projective_lifting_property φ LinearMap.id hφ
  let τ : M →ₗ[ℤ] (ι → ℤ) := LinearMap.pi fun j => p.flip (s (Pi.single j 1))
  have hτ : ∀ m j, τ m j = p m (s (Pi.single j 1)) := fun _ _ => rfl
  have hτψ : ∀ a, τ (ψ a) = a := by
    intro a
    funext j
    rw [hτ, hψ]
    have : φ (s (Pi.single j 1)) = Pi.single j 1 := LinearMap.congr_fun hs _
    rw [this]
    simp
  have hτs : Function.Surjective τ := fun a => ⟨ψ a, hτψ a⟩
  let Θ : M × (κ → ℤ) →ₗ[ℤ] LinearMap.ker τ × (κ → ℤ) :=
    LinearMap.prod
      (LinearMap.codRestrict (LinearMap.ker τ)
        (LinearMap.fst ℤ M (κ → ℤ) - ψ ∘ₗ τ ∘ₗ LinearMap.fst ℤ M (κ → ℤ))
        (fun x => by simp [hτψ]))
      (LinearMap.snd ℤ M (κ → ℤ) + h.vecMulLinear ∘ₗ τ ∘ₗ LinearMap.fst ℤ M (κ → ℤ))
  have hΘ : ∀ x, Θ x = (⟨x.1 - ψ (τ x.1), by simp [hτψ]⟩, x.2 + τ x.1 ᵥ* h) := fun x => rfl
  have hΘs : Function.Surjective Θ := by
    rintro ⟨⟨m, hm⟩, c⟩
    refine ⟨(m, c), ?_⟩
    have hm' : τ m = 0 := hm
    rw [hΘ]
    simp [hm']
  have hker : Submodule.span ℤ
      {x : M × (κ → ℤ) | ∃ a : ι → ℤ, (∀ v, p x.1 v = a ⬝ᵥ φ v) ∧ x.2 = -(a ᵥ* h)} =
      LinearMap.ker Θ := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro x ⟨a, ha, hx⟩
      have h1 : x.1 = ψ a := by
        apply (LinearMap.IsPerfPair.bijective_left p).1
        ext v
        rw [ha, hψ]
      have h2 : τ x.1 = a := by rw [h1, hτψ]
      rw [SetLike.mem_coe, LinearMap.mem_ker, hΘ]
      simp only [h2, h1, hτψ, sub_self, hx]
      ext <;> simp
    · intro x hx
      rw [LinearMap.mem_ker, hΘ] at hx
      have hx1 : x.1 = ψ (τ x.1) := by
        have := congrArg (fun y : LinearMap.ker τ × (κ → ℤ) => (y.1 : M)) hx
        simpa [sub_eq_zero] using this
      have hx2 : x.2 = -(τ x.1 ᵥ* h) := by
        have := congrArg (fun y : LinearMap.ker τ × (κ → ℤ) => y.2) hx
        simpa [add_eq_zero_iff_eq_neg] using this
      apply Submodule.subset_span
      refine ⟨τ x.1, fun v => ?_, hx2⟩
      conv_lhs => rw [hx1]
      exact hψ _ v
  let E : pushoutLattice p φ h ≃ₗ[ℤ] LinearMap.ker τ × (κ → ℤ) :=
    (Submodule.quotEquivOfEq _ _ hker).trans (Θ.quotKerEquivOfSurjective hΘs)
  haveI : Module.Free ℤ (pushoutLattice p φ h) := Module.Free.of_equiv E.symm
  haveI : Module.Finite ℤ (pushoutLattice p φ h) := Module.Finite.equiv E.symm
  refine ⟨inferInstance, inferInstance, ?_⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker τ
  rw [LinearMap.range_eq_top.2 hτs, finrank_top, Module.finrank_pi] at h1
  have h2 : Module.finrank ℤ M = Module.finrank ℤ N := by
    rw [e.finrank_eq, Module.finrank_linearMap]
    simp
  rw [E.finrank_eq, Module.finrank_prod, Module.finrank_pi]
  omega

end MMP

end
