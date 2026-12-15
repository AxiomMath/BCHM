module
public import MMP.Analysis.Convex.Fan.LinearitySubdivisionExposedFaces

/-!
# Refining a hyperplane arrangement by a linearity subdivision

Let `N` be a lattice with dual lattice `M` and pairing `⟨·, ·⟩`, write `N_ℝ = ℝ ⊗ N`, let `σ ⊆ N_ℝ`
be a strictly convex rational polyhedral cone with dual cone `σ^∨`, and let `l_1, …, l_t ∈ M` be
finitely many lattice points (`t ≥ 0`). Write `P_σ = σ^∨ ∩ M` for the monoid of lattice points of
the dual cone (`toricMonoid`). Then there is a finite nonempty set `A ⊆ P_σ` whose linearity
subdivision `Σ_A` (`linearitySubdivision`) refines the hyperplane arrangement cut out by the `l_j`:
every cone `τ ∈ Σ_A` lies, for every `j`, on one side of the hyperplane `⟨l_j, ·⟩ = 0`.

Indeed, for each subset `J ⊆ {1, …, t}` the cone
`κ_J = σ ∩ {u : ⟨l_j, u⟩ ≤ 0 (j ∈ J), ⟨l_j, u⟩ ≥ 0 (j ∉ J)}` is exactly the locus where the form
`∑_{j ∈ J} l_j` is minimal among the forms `∑_{j ∈ J'} l_j` for all subsets `J' ⊆ {1, …, t}`, so
`PointedCone.IsRationalPolyhedral.exists_linearitySubdivision_eq_setOf_isExposedFaceOf` gives `A`
with `Σ_A` the set of exposed faces of the cones `κ_J`, and each `κ_J` lies on one side of each
hyperplane.

## Main results

* `PointedCone.IsRationalPolyhedral.exists_linearitySubdivision_nonneg_or_nonpos`: for a
  salient rational polyhedral cone `σ` and a finite family `l` of lattice points of `M`, there is
  a nonempty finite `A ⊆ P_σ` such that on every cone `τ ∈ Σ_A` each form `⟨l j, ·⟩` is either
  nonnegative or nonpositive.

## Implementation notes

The lattices `N` and `M` are encoded by a perfect pairing `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ` with `N` free of
finite rank, and `N_ℝ` is generalized to `𝕜 ⊗[ℤ] N` for a linearly ordered field `𝕜`. The pairing
`⟨l, u⟩` of `l ∈ M` with `u ∈ N_ℝ` is `pairingBaseChange 𝕜 p (1 ⊗ₜ l) u`. The forms are indexed by
an arbitrary finite type `ι`, possibly empty, rather than by `{1, …, t}`.

Salience of `σ` cannot be dropped: for `σ` the whole line `𝕜 ⊗[ℤ] ℤ` and `l_1 = 1`, one has
`P_σ = {0}`, so the only linearity subdivision is `{σ}`, and `σ` lies on neither side of `0`.

## References

* [G. Kempf, F. Knudsen, D. Mumford, B. Saint-Donat, *Toroidal Embeddings I*][KKMS73], §I.2
-/

open TensorProduct

public section

namespace MMP

/-- `J` minimizes `J' ↦ ∑ j ∈ J', a j` exactly when `a` is nonpositive on `J` and nonnegative
off `J`. -/
public lemma forall_sum_le_sum_iff_nonpos_nonneg {𝕜 ι : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [Fintype ι] (J : Finset ι) (a : ι → 𝕜) :
    ((∀ j ∈ J, a j ≤ 0) ∧ ∀ j, j ∉ J → 0 ≤ a j) ↔
      ∀ J' : Finset ι, ∑ j ∈ J, a j ≤ ∑ j ∈ J', a j := by
  classical
  constructor
  · rintro ⟨h1, h2⟩ J'
    have : ∀ j, (if j ∈ J then a j else 0) ≤ (if j ∈ J' then a j else 0) := by
      intro j
      by_cases hJ : j ∈ J
      · by_cases hJ' : j ∈ J'
        · simp [hJ, hJ']
        · simp [hJ, hJ', h1 j hJ]
      · by_cases hJ' : j ∈ J'
        · simp [hJ, hJ', h2 j hJ]
        · simp [hJ, hJ']
    have := Finset.sum_le_sum (s := Finset.univ) fun j _ => this j
    simpa [← Finset.sum_filter] using this
  · intro h
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · by_contra hc
      rw [not_le] at hc
      have := h (J.erase j)
      rw [← Finset.add_sum_erase J _ hj] at this
      linarith
    · by_contra hc
      rw [not_le] at hc
      have := h (insert j J)
      rw [Finset.sum_insert hj] at this
      linarith

/-- **Refining a hyperplane arrangement.** Let `σ ⊆ N_ℝ` be a strictly convex rational
polyhedral cone and `l j ∈ M` (`j ∈ ι`, `ι` finite) lattice points of the dual lattice. Then there
is a finite nonempty `A ⊆ σ^∨ ∩ M` such that every cone `τ` of the linearity subdivision of `σ`
by `A` lies on one side of each hyperplane `⟨l j, ·⟩ = 0`: either `0 ≤ ⟨l j, u⟩` for all `u ∈ τ`,
or `⟨l j, u⟩ ≤ 0` for all `u ∈ τ`. -/
@[mmp "lem_tsr_arrangement_refinement"]
public theorem PointedCone.IsRationalPolyhedral.exists_linearitySubdivision_nonneg_or_nonpos
    {𝕜 M N ι : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] [Finite ι]
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient) (l : ι → M) :
    ∃ (A : Finset M) (hA : A.Nonempty), (A : Set M) ⊆ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) ∧
      ∀ τ ∈ linearitySubdivision 𝕜 p σ A hA, ∀ j,
        (∀ u ∈ τ, 0 ≤ pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[ℤ] l j) u) ∨
          (∀ u ∈ τ, pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[ℤ] l j) u ≤ 0) := by
  classical
  haveI : Fintype ι := Fintype.ofFinite ι
  set f : ι → 𝕜 ⊗[ℤ] N → 𝕜 := fun j u => pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[ℤ] l j) u with hf
  let S : Finset ι → Set (𝕜 ⊗[ℤ] M) := fun J =>
    {x | (∃ j ∈ J, x = (1 : 𝕜) ⊗ₜ[ℤ] (-l j)) ∨ ∃ j, j ∉ J ∧ x = (1 : 𝕜) ⊗ₜ[ℤ] l j}
  let κ : Finset ι → _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N) := fun J =>
    σ ⊓ _root_.MMP.dualConeBaseChange 𝕜 p (S J)
  let ℓ : Finset ι → 𝕜 ⊗[ℤ] M := fun J => (1 : 𝕜) ⊗ₜ[ℤ] (∑ j ∈ J, l j)
  have hℓsum : ∀ J u, pairingBaseChange 𝕜 p (ℓ J) u = ∑ j ∈ J, f j u := by
    intro J u
    simp only [ℓ, hf]
    rw [TensorProduct.tmul_sum, map_sum, LinearMap.sum_apply]
  have hmem : ∀ J u, u ∈ κ J ↔ u ∈ σ ∧ (∀ j ∈ J, f j u ≤ 0) ∧ ∀ j, j ∉ J → 0 ≤ f j u := by
    intro J u
    simp only [κ]
    rw [Submodule.mem_inf, PointedCone.mem_dual]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · have := h (Or.inl ⟨j, hj, rfl⟩)
        simp only [TensorProduct.tmul_neg, map_neg, LinearMap.neg_apply] at this
        simp only [hf]
        linarith
      · exact h (Or.inr ⟨j, hj, rfl⟩)
    · rintro ⟨h1, h2⟩ x (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
      · have := h1 j hj
        simp only [TensorProduct.tmul_neg, map_neg, LinearMap.neg_apply]
        simp only [hf] at this
        linarith
      · exact h2 j hj
  have hκ : ∀ J, (κ J : Set (𝕜 ⊗[ℤ] N)) = {u | u ∈ σ ∧ ∀ J',
      pairingBaseChange 𝕜 p (ℓ J) u ≤ pairingBaseChange 𝕜 p (ℓ J') u} := by
    intro J
    ext u
    simp only [SetLike.mem_coe, Set.mem_setOf_eq, hmem, hℓsum]
    refine and_congr_right fun _ => ?_
    exact forall_sum_le_sum_iff_nonpos_nonneg J fun j => f j u
  obtain ⟨A, hA, hsub, heq⟩ :=
    PointedCone.IsRationalPolyhedral.exists_linearitySubdivision_eq_setOf_isExposedFaceOf
      (ι := Finset ι) p hσ hσs ℓ
      (fun J => ⟨1, one_ne_zero, ∑ j ∈ J, l j, by simp [ℓ]⟩) κ hκ
  refine ⟨A, hA, hsub, fun τ hτ j => ?_⟩
  rw [heq] at hτ
  obtain ⟨J, m, -, hτJ⟩ := hτ
  have hτκ : ∀ u ∈ τ, u ∈ κ J := fun u hu => by
    rw [← SetLike.mem_coe, hτJ] at hu
    exact hu.1
  by_cases hj : j ∈ J
  · exact Or.inr fun u hu => ((hmem J u).1 (hτκ u hu)).2.1 j hj
  · exact Or.inl fun u hu => ((hmem J u).1 (hτκ u hu)).2.2 j hj

end MMP

end
