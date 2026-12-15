module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Functor
public import MMP.Attr

/-!
# Normal cones of a lattice zonotope

Let `I` be a finite set and `𝒞` a finite family of cones in `ℝ^I`, each cut out by finitely many
homogeneous linear inequalities `⟨n, s⟩ ≥ 0` with integer coefficient vectors `n ∈ ℤ^I`. There is
a finite non-empty set `A ⊆ ℕ^I` (the vertices of a translated lattice zonotope `∑ₖ [-nₖ, nₖ]`)
whose normal cones `N(a) = {s | ⟨a, s⟩ ≤ ⟨a', s⟩ for all a' ∈ A}` refine `𝒞`: if a convex cone
`S ⊆ N(a)` has a relatively interior point lying in some `C ∈ 𝒞`, then `S ⊆ C`. A point `x ∈ S` is
relatively interior if for every `y ∈ S` there is `δ > 0` with `x - δ • (y - x) ∈ S`.

## Main results

* `exists_finset_nat_subset_of_relInterior_mem_of_subset_normalCone`: for a finite family of
  rational polyhedral cones in `ℝ^I`, there is a finite non-empty set `A ⊆ ℕ^I` whose normal cones
  refine the family.

## Implementation notes

* The pairing `⟨v, s⟩` of a coefficient vector with a point `s : I → ℝ` is written as the sum
  `∑ i, (v i : ℝ) * s i`.
* The set `S` is an arbitrary subset of `ℝ^I` rather than a convex cone: the refinement property
  needs only that `S` lies in the normal cone `N(a)` and has a relatively interior point in `C`.
  A convex cone is covered through its coercion to a set.
-/

namespace MMP

open Classical in
/-- The integer point `∑ m ∈ M, |m| - ∑ m ∈ M, ε m • m` where `ε m = 1` for `m ∈ T` and `-1`
otherwise. -/
private noncomputable def zonoPt {I : Type*} (M T : Finset (I → ℤ)) (i : I) : ℤ :=
  ∑ m ∈ M, |m i| - ∑ m ∈ M, (if m ∈ T then (1 : ℤ) else -1) * m i

private lemma zonoPt_nonneg {I : Type*} (M T : Finset (I → ℤ)) (i : I) : 0 ≤ zonoPt M T i := by
  classical
  unfold zonoPt
  rw [sub_nonneg]
  refine Finset.sum_le_sum fun m _ => ?_
  split_ifs
  · simpa using le_abs_self (m i)
  · simpa using neg_le_abs (m i)

open Classical in
private noncomputable def zonoNat {I : Type*} (M T : Finset (I → ℤ)) : I → ℕ :=
  fun i => (zonoPt M T i).toNat

private lemma zonoNat_cast {I : Type*} (M T : Finset (I → ℤ)) (i : I) :
    ((zonoNat M T i : ℕ) : ℤ) = zonoPt M T i := by
  classical
  simp only [zonoNat]
  exact Int.toNat_of_nonneg (zonoPt_nonneg M T i)

open Classical in
private lemma zonoPt_flip {I : Type*} (M T : Finset (I → ℤ)) (m : I → ℤ) (hm : m ∈ M) (i : I) :
    zonoPt M (if m ∈ T then T.erase m else insert m T) i =
      zonoPt M T i + 2 * (if m ∈ T then (1 : ℤ) else -1) * m i := by
  unfold zonoPt
  have h : ∀ m' ∈ M, (if m' ∈ (if m ∈ T then T.erase m else insert m T) then (1 : ℤ) else -1)
        * m' i = (if m' ∈ T then (1 : ℤ) else -1) * m' i
          - (if m' = m then 2 * (if m ∈ T then (1 : ℤ) else -1) * m i else 0) := by
    intro m' _
    by_cases h1 : m' = m
    · subst h1
      by_cases h2 : m' ∈ T <;> simp [h2] <;> ring
    · by_cases h2 : m ∈ T <;> simp [h1, h2, Finset.mem_erase, Finset.mem_insert]
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', hm, if_true]
  ring

/-- **Normal cones of a lattice zonotope.** For a finite family `𝒞` of cones in `ℝ^I`, each cut
out by finitely many integral linear inequalities, there is a finite non-empty `A ⊆ ℕ^I` such
that, for `a ∈ A`, `C ∈ 𝒞` and a set `S` (e.g. a convex cone) contained in the normal cone
`{s | ⟨a, s⟩ ≤ ⟨a', s⟩ for all a' ∈ A}`, if some relatively interior point `x` of `S` lies in
`C`, then `S ⊆ C`. -/
@[mmp "lem_tzn1_or_flatten_zonotope"]
public theorem exists_finset_nat_subset_of_relInterior_mem_of_subset_normalCone
    {I : Type*} [Fintype I] (𝒞 : Set (Set (I → ℝ))) (h𝒞 : 𝒞.Finite)
    (hform : ∀ C ∈ 𝒞, ∃ N : Finset (I → ℤ), C = {s | ∀ n ∈ N, 0 ≤ ∑ i, (n i : ℝ) * s i}) :
    ∃ A : Finset (I → ℕ), A.Nonempty ∧
      ∀ a ∈ A, ∀ C ∈ 𝒞, ∀ S : Set (I → ℝ),
        (∀ s ∈ S, ∀ a' ∈ A, ∑ i, (a i : ℝ) * s i ≤ ∑ i, (a' i : ℝ) * s i) →
        ∀ x ∈ S, x ∈ C → (∀ y ∈ S, ∃ δ : ℝ, 0 < δ ∧ x - δ • (y - x) ∈ S) → S ⊆ C := by
  classical
  choose! Nf hNf using hform
  set M : Finset (I → ℤ) := h𝒞.toFinset.biUnion Nf with hM
  refine ⟨M.powerset.image (zonoNat M),
    ⟨_, Finset.mem_image_of_mem _ (Finset.empty_mem_powerset M)⟩, ?_⟩
  intro a ha C hC S hS x hxS hxC hrel
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 ha
  have key : ∀ m ∈ M, ∀ s ∈ S, 0 ≤ (if m ∈ T then (1 : ℝ) else -1) * ∑ i, (m i : ℝ) * s i := by
    intro m hm s hs
    have hT' : (if m ∈ T then T.erase m else insert m T) ∈ M.powerset := by
      rw [Finset.mem_powerset] at hT ⊢
      split_ifs
      · exact (Finset.erase_subset _ _).trans hT
      · exact Finset.insert_subset hm hT
    have h1 := hS s hs _ (Finset.mem_image_of_mem _ hT')
    have h2 : ∀ i, ((zonoNat M (if m ∈ T then T.erase m else insert m T) i : ℕ) : ℝ) =
        (zonoNat M T i : ℝ) + 2 * (if m ∈ T then (1 : ℝ) else -1) * m i := by
      intro i
      have e' : ((zonoNat M (if m ∈ T then T.erase m else insert m T) i : ℕ) : ℤ) =
          ((zonoNat M T i : ℕ) : ℤ) + 2 * (if m ∈ T then (1 : ℤ) else -1) * m i := by
        rw [zonoNat_cast, zonoNat_cast]
        convert zonoPt_flip M T m hm i
      by_cases hmT : m ∈ T
      · simp only [hmT, if_true] at e' ⊢
        exact_mod_cast e'
      · simp only [hmT, if_false] at e' ⊢
        exact_mod_cast e'
    simp_rw [h2] at h1
    have h3 : ∑ i, ((zonoNat M T i : ℝ) + 2 * (if m ∈ T then (1 : ℝ) else -1) * m i) * s i =
        ∑ i, (zonoNat M T i : ℝ) * s i +
          2 * (if m ∈ T then (1 : ℝ) else -1) * ∑ i, (m i : ℝ) * s i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h3] at h1
    linarith
  have hsub : Nf C ⊆ M := fun n hn =>
    Finset.mem_biUnion.2 ⟨C, h𝒞.mem_toFinset.2 hC, hn⟩
  intro y hy
  refine (Set.ext_iff.1 (hNf C hC) y).2 ?_
  intro n hn
  have hnM := hsub hn
  have hx0 : 0 ≤ ∑ i, (n i : ℝ) * x i := (Set.ext_iff.1 (hNf C hC) x).1 hxC n hn
  obtain ⟨δ, hδ, hz⟩ := hrel y hy
  have k1 := key n hnM y hy
  have k2 := key n hnM _ hz
  have hlin : ∑ i, (n i : ℝ) * (x - δ • (y - x)) i =
      (1 + δ) * ∑ i, (n i : ℝ) * x i - δ * ∑ i, (n i : ℝ) * y i := by
    have : ∀ i, (n i : ℝ) * (x - δ • (y - x)) i =
        (1 + δ) * ((n i : ℝ) * x i) - δ * ((n i : ℝ) * y i) := fun i => by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hlin] at k2
  by_cases hmT : n ∈ T
  · simpa [hmT] using k1
  · simp only [hmT, if_false] at k1 k2
    by_contra hneg
    rw [not_le] at hneg
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + δ) hx0, mul_pos hδ (neg_pos.2 hneg)]

end MMP
