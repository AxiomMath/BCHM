module
public import MMP.Analysis.Convex.Fan.Barycentric.DualConeMembership
public import MMP.Analysis.Convex.Fan.OrderFunction

/-!
# The chambers of the barycentric set

Let `e₁, …, eₙ` be a basis of a lattice `N` with dual basis `e*₁, …, e*ₙ` of `M = Hom(N, ℤ)`, let
`0 ≤ c ≤ n`, `σ = cone(e₁, …, e_c)` and let `A_c ⊆ M` be the barycentric set `barycentricSet` of
`e*₁, …, e*_c`, and let `ψ_{A_c}(u) = min_{a ∈ A_c} ⟨a, u⟩` be its order function `orderFunction`.
For a permutation `π` of `{1, …, c}` the element `a_π = ∑_{l=1}^{c-1} e*_{π({1, …, l})}` lies in
`A_c`, and its linearity cone `σ_{a_π} = {u ∈ σ : ⟨a_π, u⟩ = ψ_{A_c}(u)}` is the simplicial cone
`cone(e_{π({l, …, c})} : 1 ≤ l ≤ c)`, where `e*_K = ∑_{k ∈ K} e*_k` and `e_K = ∑_{k ∈ K} e_k`.
Equivalently, it is the chamber `{u ∈ σ : u_{π(1)} ≤ ⋯ ≤ u_{π(c)}}` of the barycentric subdivision
of the orthant `σ`, where `u_k = ⟨e*_k, u⟩`.

## Main results

* `barycentricSet_linearityCone_eq_hull`: for a basis `b` of `N` with dual basis `b*` and an
  injective enumeration `π : Fin c ↪ ι` of `c` basis indices, the element
  `∑_{l=1}^{c-1} ∑_{j < l} b*_{π j}` lies in the barycentric set of `{π j}` and its linearity cone
  in `cone(b (π j))` is `cone(∑_{j ≥ l} b (π j) : l < c)`.

## Implementation notes

A permutation `π` of `{1, …, c}` inside a basis indexed by `ι` is encoded as an embedding
`π : Fin c ↪ ι`, with `0`-based indices: the index set `{1, …, c}` is the image
`Finset.univ.map π`, `π({1, …, l})` is `{π j : j < l}` and `π({l, …, c})` is `{π j : j ≥ l - 1}`.
Kollár's statement is the case `ι = Fin n`, `𝕜 = ℝ` and `π` the composite of a permutation of
`{k : k < c}` with the inclusion. The barycentric set is turned into a `Finset` using its
finiteness (`barycentricSet_dualBasis_finite_nonempty_subset_toricMonoid`), and the linearity cone
is the set `{u ∈ σ | ⟨1 ⊗ₜ a, u⟩ = ψ_{A_c}(u)}` used in `linearitySubdivision`. The real numbers
are replaced by an arbitrary linearly ordered commutative ring `𝕜`.

## References

* [J. Kollár, *Lectures on resolution of singularities*, §3.6]
-/

open TensorProduct Finset

public section

namespace MMP

private lemma pair_tmul {𝕜 N : Type*} [CommRing 𝕜] [AddCommGroup N] (a : Module.Dual ℤ N)
    (n : N) :
    pairingBaseChange 𝕜 (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
      ((1 : 𝕜) ⊗ₜ[ℤ] a) ((1 : 𝕜) ⊗ₜ[ℤ] n) = ((a n : ℤ) : 𝕜) := by
  simp

private lemma pair_sum {𝕜 N ι : Type*} [CommRing 𝕜] [AddCommGroup N] (s : Finset ι)
    (f : ι → Module.Dual ℤ N) (u : 𝕜 ⊗[ℤ] N) :
    pairingBaseChange 𝕜 (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
        ((1 : 𝕜) ⊗ₜ[ℤ] ∑ i ∈ s, f i) u =
      ∑ i ∈ s, pairingBaseChange 𝕜 (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
        ((1 : 𝕜) ⊗ₜ[ℤ] f i) u := by
  simp [TensorProduct.tmul_sum, map_sum, LinearMap.sum_apply]

private lemma card_filter_fin (c : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    #(univ.filter fun j : Fin c => p j.val) = #((range c).filter p) := by
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext n
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j.2, hj⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨n, h1⟩, h2, rfl⟩

private lemma card_map_filter_lt {ι : Type*} {c : ℕ} (π : Fin c ↪ ι) {l : ℕ} (hl : l ≤ c) :
    #((univ.filter fun j : Fin c => j.val < l).map π) = l := by
  rw [Finset.card_map, card_filter_fin c (· < l)]
  have : (range c).filter (· < l) = range l := by
    ext n
    simp only [mem_filter, mem_range]
    omega
  rw [this, Finset.card_range]

private lemma update_mem_valid {ι : Type*} [DecidableEq ι] {c : ℕ} (π : Fin c ↪ ι)
    {K0 : ℕ → Finset ι} {S : Finset ι} {m : ℕ}
    (hK0 : ∀ l, l ≤ c → K0 l ⊆ univ.map π ∧ #(K0 l) = l) (hSsub : S ⊆ univ.map π)
    (hScard : #S = m + 1) :
    ∀ l ∈ Ico 1 #(univ.map π),
      (Function.update K0 (m + 1) S) l ⊆ univ.map π ∧ #((Function.update K0 (m + 1) S) l) = l := by
  intro l hl
  have hl' : l < c := by simpa using (Finset.mem_Ico.1 hl).2
  by_cases hlm : l = m + 1
  · subst hlm
    rw [Function.update_self]
    exact ⟨hSsub, hScard⟩
  · rw [Function.update_of_ne hlm]
    exact hK0 l hl'.le

private lemma eq_orderFunction_iff {𝕜 R M N : Type*} [CommRing R] [CommSemiring 𝕜]
    [LinearOrder 𝕜] [Algebra R 𝕜] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
    [Module R N] (p : M →ₗ[R] N →ₗ[R] R) (A : Finset M) (hA : A.Nonempty) (a₀ : M)
    (h₀ : a₀ ∈ A) (u : 𝕜 ⊗[R] N) :
    pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[R] a₀) u = orderFunction 𝕜 p A hA u ↔
      ∀ a ∈ A, pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[R] a₀) u ≤
        pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[R] a) u := by
  constructor
  · intro h a ha
    rw [h]; exact Finset.inf'_le _ ha
  · intro h
    exact le_antisymm (Finset.le_inf' _ _ h) (Finset.inf'_le _ h₀)

private lemma dual_apply_sum {N ι : Type*} [AddCommGroup N] [Finite ι] [DecidableEq ι]
    (b : Module.Basis ι ℤ N) {c : ℕ} (π : Fin c ↪ ι) (K : Finset ι) (J : Finset (Fin c)) :
    (∑ k ∈ K, b.dualBasis k) (∑ j ∈ J, b (π j)) = (#(K ∩ J.map π) : ℤ) := by
  rw [LinearMap.sum_apply]
  have : ∀ k, (b.dualBasis k) (∑ j ∈ J, b (π j)) = if k ∈ J.map π then 1 else 0 := by
    intro k
    simp only [map_sum, Module.Basis.coe_dualBasis, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
    by_cases h : k ∈ J.map π
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 h
      rw [if_pos h]
      simp [π.injective.eq_iff, hj]
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [if_neg]
      rintro rfl
      exact h (Finset.mem_map_of_mem _ hx)
  simp only [this]
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter]

private lemma pair_coord {𝕜 N ι : Type*} [CommRing 𝕜] [AddCommGroup N] [Finite ι] [DecidableEq ι]
    (b : Module.Basis ι ℤ N) {c : ℕ} (π : Fin c ↪ ι) (r : Fin c → 𝕜) (i : Fin c) :
    pairingBaseChange 𝕜 (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
      ((1 : 𝕜) ⊗ₜ[ℤ] b.dualBasis (π i)) (∑ j, r j • ((1 : 𝕜) ⊗ₜ[ℤ] b (π j))) = r i := by
  simp only [map_sum, map_smul, pair_tmul]
  simp [Module.Basis.coe_dualBasis, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply, π.injective.eq_iff]

private lemma a₀_mem {N ι : Type*} [AddCommGroup N] [Finite ι] [DecidableEq ι]
    (b : Module.Basis ι ℤ N) {c : ℕ} (π : Fin c ↪ ι) :
    (∑ l ∈ Ico 1 c, ∑ j : Fin c with j.val < l, b.dualBasis (π j)) ∈
      barycentricSet b.dualBasis (univ.map π) := by
  have hcard : #(univ.map π) = c := by simp
  refine ⟨fun l => (univ.filter fun j : Fin c => j.val < l).map π, ?_, ?_⟩
  · rw [hcard]
    intro l hl
    have hl' := (Finset.mem_Ico.1 hl).2
    exact ⟨Finset.map_subset_map.2 (Finset.filter_subset _ _), card_map_filter_lt π hl'.le⟩
  · rw [hcard]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_map]

private lemma inter_card_le {ι : Type*} [DecidableEq ι] {c : ℕ} (π : Fin c ↪ ι) (l0 : Fin c)
    (l : ℕ) (hl : l < c) (K' : Finset ι) (hK'1 : K' ⊆ univ.map π) (hK'2 : #K' = l) :
    #(((univ.filter fun j : Fin c => j.val < l).map π) ∩
        ((univ.filter fun j : Fin c => l0 ≤ j).map π)) ≤
      #(K' ∩ ((univ.filter fun j : Fin c => l0 ≤ j).map π)) := by
  have hT : #((univ.filter fun j : Fin c => l0 ≤ j).map π) = c - l0.val := by
    rw [Finset.card_map]
    have : (univ.filter fun j : Fin c => l0 ≤ j) =
        univ.filter fun j : Fin c => l0.val ≤ j.val := rfl
    rw [this, card_filter_fin c (l0.val ≤ ·)]
    have : (range c).filter (l0.val ≤ ·) = Ico l0.val c := by
      ext n; simp only [mem_filter, mem_range, mem_Ico]; omega
    rw [this, Nat.card_Ico]
  have hU : #(K' ∪ ((univ.filter fun j : Fin c => l0 ≤ j).map π)) ≤ c := by
    calc _ ≤ #(univ.map π) :=
          Finset.card_le_card (Finset.union_subset hK'1
            (Finset.map_subset_map.2 (Finset.subset_univ _)))
      _ = c := by simp
  have h1 := Finset.card_union_add_card_inter K' ((univ.filter fun j : Fin c => l0 ≤ j).map π)
  have h2 : #(((univ.filter fun j : Fin c => j.val < l).map π) ∩
        ((univ.filter fun j : Fin c => l0 ≤ j).map π)) ≤ l - l0.val := by
    rw [← Finset.map_inter, Finset.card_map]
    have : (univ.filter fun j : Fin c => j.val < l) ∩ (univ.filter fun j : Fin c => l0 ≤ j) =
        univ.filter fun j : Fin c => l0.val ≤ j.val ∧ j.val < l := by
      ext j; simp only [mem_inter, mem_filter, mem_univ, true_and, Fin.le_def]; tauto
    rw [this, card_filter_fin c (fun n => l0.val ≤ n ∧ n < l)]
    calc _ ≤ #(Ico l0.val l) := by
          apply Finset.card_le_card
          intro n; simp only [mem_filter, mem_range, mem_Ico]; omega
      _ = _ := Nat.card_Ico _ _
  omega

private lemma gen_le {𝕜 N ι : Type*} [CommRing 𝕜] [LinearOrder 𝕜] [IsOrderedRing 𝕜]
    [AddCommGroup N] [Finite ι] [DecidableEq ι]
    (b : Module.Basis ι ℤ N) {c : ℕ} (π : Fin c ↪ ι) (l0 : Fin c) (K' : ℕ → Finset ι)
    (hK' : ∀ l ∈ Ico 1 #(univ.map π), K' l ⊆ univ.map π ∧ #(K' l) = l) :
    pairingBaseChange 𝕜 (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
        ((1 : 𝕜) ⊗ₜ[ℤ] ∑ l ∈ Ico 1 c, ∑ j : Fin c with j.val < l, b.dualBasis (π j))
        ((1 : 𝕜) ⊗ₜ[ℤ] ∑ j : Fin c with l0 ≤ j, b (π j)) ≤
      pairingBaseChange 𝕜 (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
        ((1 : 𝕜) ⊗ₜ[ℤ] ∑ l ∈ Ico 1 #(univ.map π), ∑ k ∈ K' l, b.dualBasis k)
        ((1 : 𝕜) ⊗ₜ[ℤ] ∑ j : Fin c with l0 ≤ j, b (π j)) := by
  have hcard : #(univ.map π) = c := by simp
  rw [pair_tmul, pair_tmul]
  refine Int.cast_mono ?_
  rw [LinearMap.sum_apply, LinearMap.sum_apply, hcard]
  refine Finset.sum_le_sum fun l hl => ?_
  have hl' := Finset.mem_Ico.1 hl
  have hK := hK' l (by rw [hcard]; exact hl)
  have e1 : ∑ j : Fin c with j.val < l, b.dualBasis (π j) =
      ∑ k ∈ (univ.filter fun j : Fin c => j.val < l).map π, b.dualBasis k := by
    rw [Finset.sum_map]
  rw [e1, dual_apply_sum, dual_apply_sum]
  exact_mod_cast inter_card_le π l0 l hl'.2 (K' l) hK.1 hK.2

private lemma exists_coeffs_of_mem_hull {𝕜 E ι : Type*} [CommRing 𝕜] [PartialOrder 𝕜]
    [IsOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [Fintype ι] (v : ι → E) (u : E)
    (h : u ∈ PointedCone.hull 𝕜 (Set.range v)) :
    ∃ r : ι → 𝕜, (∀ j, 0 ≤ r j) ∧ u = ∑ j, r j • v j := by
  rw [PointedCone.hull, Submodule.mem_span_range_iff_exists_fun] at h
  obtain ⟨r, hr⟩ := h
  exact ⟨fun j => (r j : 𝕜), fun j => (r j).2, hr.symm⟩

private lemma gen_mem_hull {𝕜 N ι : Type*} [CommRing 𝕜] [PartialOrder 𝕜]
    [IsOrderedRing 𝕜] [AddCommGroup N] (b : Module.Basis ι ℤ N) {c : ℕ} (π : Fin c ↪ ι)
    (l : Fin c) :
    ((1 : 𝕜) ⊗ₜ[ℤ] ∑ j : Fin c with l ≤ j, b (π j)) ∈
      PointedCone.hull 𝕜 (Set.range fun j : Fin c => (1 : 𝕜) ⊗ₜ[ℤ] b (π j)) := by
  rw [TensorProduct.tmul_sum]
  exact Submodule.sum_mem _ fun j _ => PointedCone.subset_hull ⟨j, rfl⟩

private lemma hull_gen_subset {𝕜 N ι : Type*} [CommRing 𝕜] [LinearOrder 𝕜] [IsOrderedRing 𝕜]
    [AddCommGroup N] [Finite ι] [DecidableEq ι]
    (b : Module.Basis ι ℤ N) {c : ℕ} (π : Fin c ↪ ι) (u : 𝕜 ⊗[ℤ] N)
    (hu : u ∈ PointedCone.hull 𝕜 (Set.range fun l : Fin c =>
      (1 : 𝕜) ⊗ₜ[ℤ] ∑ j : Fin c with l ≤ j, b (π j))) :
    u ∈ PointedCone.hull 𝕜 (Set.range fun j : Fin c => (1 : 𝕜) ⊗ₜ[ℤ] b (π j)) ∧
      ∀ K' : ℕ → Finset ι, (∀ l ∈ Ico 1 #(univ.map π), K' l ⊆ univ.map π ∧ #(K' l) = l) →
        pairingBaseChange 𝕜 (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
          ((1 : 𝕜) ⊗ₜ[ℤ] ∑ l ∈ Ico 1 c, ∑ j : Fin c with j.val < l, b.dualBasis (π j)) u ≤
        pairingBaseChange 𝕜 (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
          ((1 : 𝕜) ⊗ₜ[ℤ] ∑ l ∈ Ico 1 #(univ.map π), ∑ k ∈ K' l, b.dualBasis k) u := by
  refine ⟨(Submodule.span_le.2 ?_ : PointedCone.hull 𝕜 (Set.range fun l : Fin c =>
      (1 : 𝕜) ⊗ₜ[ℤ] ∑ j : Fin c with l ≤ j, b (π j)) ≤ _) hu, fun K' hK' => ?_⟩
  · rintro _ ⟨l, rfl⟩
    exact gen_mem_hull b π l
  · induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      exact gen_le b π l K' hK'
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, map_add]
      exact add_le_add hx hy
    | smul r x _ hx =>
      have hr : r • x = (r : 𝕜) • x := rfl
      rw [hr, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left hx r.2

private lemma adjacent_le {𝕜 N ι : Type*} [CommRing 𝕜] [LinearOrder 𝕜] [IsOrderedRing 𝕜]
    [AddCommGroup N] [Finite ι] [DecidableEq ι]
    (b : Module.Basis ι ℤ N) {c : ℕ} (π : Fin c ↪ ι) (u : 𝕜 ⊗[ℤ] N)
    (hQ : ∀ K' : ℕ → Finset ι, (∀ l ∈ Ico 1 #(univ.map π), K' l ⊆ univ.map π ∧ #(K' l) = l) →
        pairingBaseChange 𝕜 (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
          ((1 : 𝕜) ⊗ₜ[ℤ] ∑ l ∈ Ico 1 c, ∑ j : Fin c with j.val < l, b.dualBasis (π j)) u ≤
        pairingBaseChange 𝕜 (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
          ((1 : 𝕜) ⊗ₜ[ℤ] ∑ l ∈ Ico 1 #(univ.map π), ∑ k ∈ K' l, b.dualBasis k) u)
    (m : ℕ) (hm : m + 1 < c) :
    pairingBaseChange 𝕜 (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
        ((1 : 𝕜) ⊗ₜ[ℤ] b.dualBasis (π ⟨m, by omega⟩)) u ≤
      pairingBaseChange 𝕜 (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
        ((1 : 𝕜) ⊗ₜ[ℤ] b.dualBasis (π ⟨m + 1, hm⟩)) u := by
  have hcard : #(univ.map π) = c := by simp
  set x : ι → 𝕜 := fun k => pairingBaseChange 𝕜
    (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) ((1 : 𝕜) ⊗ₜ[ℤ] b.dualBasis k) u
    with hx
  set K0 : ℕ → Finset ι := fun l => (univ.filter fun j : Fin c => j.val < l).map π with hK0
  have hsum : ∀ K : ℕ → Finset ι,
      pairingBaseChange 𝕜 (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
        ((1 : 𝕜) ⊗ₜ[ℤ] ∑ l ∈ Ico 1 #(univ.map π), ∑ k ∈ K l, b.dualBasis k) u =
        ∑ l ∈ Ico 1 #(univ.map π), ∑ k ∈ K l, x k := by
    intro K
    simp only [pair_sum, hx]
  have h0 : pairingBaseChange 𝕜 (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
        ((1 : 𝕜) ⊗ₜ[ℤ] ∑ l ∈ Ico 1 c, ∑ j : Fin c with j.val < l, b.dualBasis (π j)) u =
        ∑ l ∈ Ico 1 #(univ.map π), ∑ k ∈ K0 l, x k := by
    rw [hcard]
    simp only [pair_sum, hx, hK0, Finset.sum_map]
  have hmem : π ⟨m, by omega⟩ ∈ K0 (m + 1) :=
    Finset.mem_map.2 ⟨⟨m, by omega⟩, by simp, rfl⟩
  have hnmem : π ⟨m + 1, hm⟩ ∉ K0 (m + 1) := by
    simp only [hK0, Finset.mem_map, mem_filter, mem_univ, true_and, not_exists, not_and]
    intro j hj hjj
    have := π.injective hjj
    subst this
    simp at hj
  set S : Finset ι := insert (π ⟨m + 1, hm⟩) ((K0 (m + 1)).erase (π ⟨m, by omega⟩)) with hS
  have hK0card : ∀ l, l ≤ c → #(K0 l) = l := fun l hl => card_map_filter_lt π hl
  have hSnot : π ⟨m + 1, hm⟩ ∉ (K0 (m + 1)).erase (π ⟨m, by omega⟩) :=
    fun h => hnmem (Finset.mem_of_mem_erase h)
  have hScard : #S = m + 1 := by
    rw [hS, Finset.card_insert_of_notMem hSnot, Finset.card_erase_of_mem hmem,
      hK0card _ (by omega)]
    omega
  have hSsub : S ⊆ univ.map π := by
    intro k hk
    rw [hS, Finset.mem_insert] at hk
    rcases hk with rfl | hk
    · exact Finset.mem_map_of_mem _ (mem_univ _)
    · exact Finset.map_subset_map.2 (Finset.subset_univ _)
        (Finset.mem_of_mem_erase hk)
  have hvalid := update_mem_valid π (K0 := K0) (S := S) (m := m)
    (fun l hl => ⟨Finset.map_subset_map.2 (Finset.subset_univ _), hK0card l hl⟩) hSsub hScard
  have key := hQ _ hvalid
  rw [hsum, h0] at key
  have hmI : m + 1 ∈ Ico 1 #(univ.map π) := by
    rw [hcard]; simp only [mem_Ico]; omega
  rw [← Finset.add_sum_erase _ _ hmI, ← Finset.add_sum_erase _ _ hmI] at key
  have hrest : ∑ l ∈ (Ico 1 #(univ.map π)).erase (m + 1),
      ∑ k ∈ (Function.update K0 (m + 1) S) l, x k =
      ∑ l ∈ (Ico 1 #(univ.map π)).erase (m + 1), ∑ k ∈ K0 l, x k := by
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [hrest, Function.update_self] at key
  have : ∑ k ∈ K0 (m + 1), x k ≤ ∑ k ∈ S, x k := (add_le_add_iff_right _).1 key
  rw [hS, Finset.sum_insert hSnot, Finset.sum_erase_eq_sub hmem] at this
  change x (π ⟨m, by omega⟩) ≤ x (π ⟨m + 1, hm⟩)
  grind

private lemma sum_mem_hull_of_monotone {𝕜 E : Type*} [CommRing 𝕜] [PartialOrder 𝕜]
    [IsOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] {c : ℕ} (e g : Fin c → E)
    (hg : ∀ l, g l = ∑ j : Fin c with l ≤ j, e j) (r : Fin c → 𝕜) (h0 : ∀ j, 0 ≤ r j)
    (hmono : ∀ (m : ℕ) (hm : m + 1 < c), r ⟨m, by omega⟩ ≤ r ⟨m + 1, hm⟩) :
    ∑ j, r j • e j ∈ PointedCone.hull 𝕜 (Set.range g) := by
  set ρ : ℕ → 𝕜 := fun n => if h : n < c then r ⟨n, h⟩ else 0 with hρ
  set d : ℕ → 𝕜 := fun n => ρ n - (if n = 0 then 0 else ρ (n - 1)) with hd
  have htel : ∀ m, ∑ n ∈ range (m + 1), d n = ρ m := by
    intro m
    induction m with
    | zero => simp [hd]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [hd, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      ring
  have hdnn : ∀ l : Fin c, 0 ≤ d l.val := by
    intro ⟨n, hn⟩
    rcases n with _ | m
    · simp [hd, hρ, hn, h0]
    · have h1 := hmono m hn
      simp only [hd, hρ, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, hn, dif_pos,
        show m < c by omega]
      exact sub_nonneg.2 h1
  have hρr : ∀ j : Fin c, ρ j.val = r j := fun j => by simp [hρ, j.2]
  have key : ∑ j, r j • e j = ∑ l : Fin c, d l.val • g l := by
    simp_rw [hg, Finset.smul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : ∀ l : Fin c, (if l ≤ j then d l.val • e j else 0) =
        (if l ≤ j then d l.val else 0) • e j := fun l => by split_ifs <;> simp
    simp_rw [this]
    rw [← Finset.sum_smul]
    congr 1
    have h2 := Fin.sum_univ_eq_sum_range (fun n => if n ≤ j.val then d n else 0) c
    have h3 : ∀ l : Fin c, (if l ≤ j then d l.val else 0) =
        (fun n => if n ≤ j.val then d n else 0) l.val := fun l => rfl
    simp_rw [h3]
    rw [h2, ← Finset.sum_filter]
    have : (range c).filter (· ≤ j.val) = range (j.val + 1) := by
      ext n; simp only [mem_filter, mem_range]; have := j.2; omega
    rw [this, htel, hρr]
  rw [key]
  exact Submodule.sum_mem _ fun l _ =>
    PointedCone.smul_mem _ (hdnn l) (PointedCone.subset_hull ⟨l, rfl⟩)

/-- Let `b` be a basis of a lattice `N`, with dual basis `b*_k = b.dualBasis k`, let
`π : Fin c ↪ ι` enumerate `c` of the basis indices, let `σ = cone(b (π j) : j < c)` and let
`A = barycentricSet b.dualBasis (univ.map π)`, with order function `ψ_A(u) = min_{a' ∈ A} ⟨a', u⟩`
(`orderFunction`). Then `a = ∑_{l=1}^{c-1} ∑_{j < l} b*_{π j}` lies in `A`, and its linearity cone
`{u ∈ σ | ⟨a, u⟩ = ψ_A(u)}` is the cone spanned by the vectors `∑_{j ≥ l} b (π j)`, `l < c`. -/
@[mmp "lem_tsr_res2_barycentric_chambers"]
public theorem barycentricSet_linearityCone_eq_hull
    {𝕜 N ι : Type*} [CommRing 𝕜] [LinearOrder 𝕜] [IsOrderedRing 𝕜]
    [AddCommGroup N] [Finite ι] [DecidableEq ι] (b : Module.Basis ι ℤ N) {c : ℕ}
    (π : Fin c ↪ ι) :
    (∑ l ∈ Ico 1 c, ∑ j : Fin c with j.val < l, b.dualBasis (π j)) ∈
        barycentricSet b.dualBasis (univ.map π) ∧
      {u : 𝕜 ⊗[ℤ] N | u ∈ PointedCone.hull 𝕜 (Set.range fun j : Fin c => (1 : 𝕜) ⊗ₜ[ℤ] b (π j)) ∧
        pairingBaseChange 𝕜 (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
            ((1 : 𝕜) ⊗ₜ[ℤ] ∑ l ∈ Ico 1 c, ∑ j : Fin c with j.val < l, b.dualBasis (π j)) u =
          orderFunction 𝕜 (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
            (barycentricSet_dualBasis_finite_nonempty_subset_toricMonoid (𝕜 := 𝕜) b
              (univ.map π)).1.toFinset
            ((barycentricSet_dualBasis_finite_nonempty_subset_toricMonoid (𝕜 := 𝕜) b
              (univ.map π)).1.toFinset_nonempty.2
              (barycentricSet_dualBasis_finite_nonempty_subset_toricMonoid (𝕜 := 𝕜) b
                (univ.map π)).2.1) u} =
        (PointedCone.hull 𝕜 (Set.range fun l : Fin c =>
          (1 : 𝕜) ⊗ₜ[ℤ] ∑ j : Fin c with l ≤ j, b (π j)) : Set (𝕜 ⊗[ℤ] N)) := by
  refine ⟨a₀_mem b π, ?_⟩
  ext u
  simp only [Set.mem_setOf_eq, SetLike.mem_coe]
  have hfin := barycentricSet_dualBasis_finite_nonempty_subset_toricMonoid (𝕜 := 𝕜) b
    (univ.map π)
  have hmem : (∑ l ∈ Ico 1 c, ∑ j : Fin c with j.val < l, b.dualBasis (π j)) ∈
      hfin.1.toFinset := (Set.Finite.mem_toFinset _).2 (a₀_mem b π)
  constructor
  · rintro ⟨hσ, hψ⟩
    have hψ' := (eq_orderFunction_iff _ _ _ _ hmem u).1 hψ
    have hQ : ∀ K' : ℕ → Finset ι,
        (∀ l ∈ Ico 1 #(univ.map π), K' l ⊆ univ.map π ∧ #(K' l) = l) →
        pairingBaseChange 𝕜 (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
          ((1 : 𝕜) ⊗ₜ[ℤ] ∑ l ∈ Ico 1 c, ∑ j : Fin c with j.val < l, b.dualBasis (π j)) u ≤
        pairingBaseChange 𝕜 (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
          ((1 : 𝕜) ⊗ₜ[ℤ] ∑ l ∈ Ico 1 #(univ.map π), ∑ k ∈ K' l, b.dualBasis k) u :=
      fun K' hK' => hψ' _ ((Set.Finite.mem_toFinset _).2 ⟨K', hK', rfl⟩)
    obtain ⟨r, hr0, hu⟩ := exists_coeffs_of_mem_hull _ u hσ
    have hrx : ∀ i, r i = pairingBaseChange 𝕜
        (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
        ((1 : 𝕜) ⊗ₜ[ℤ] b.dualBasis (π i)) u := fun i => by
      conv_rhs => rw [hu]
      rw [pair_coord]
    have hmono : ∀ (m : ℕ) (hm : m + 1 < c), r ⟨m, by omega⟩ ≤ r ⟨m + 1, hm⟩ := by
      intro m hm
      rw [hrx, hrx]
      exact adjacent_le b π u hQ m hm
    rw [hu]
    exact sum_mem_hull_of_monotone (fun j => (1 : 𝕜) ⊗ₜ[ℤ] b (π j))
      (fun l : Fin c => (1 : 𝕜) ⊗ₜ[ℤ] ∑ j : Fin c with l ≤ j, b (π j))
      (fun l => TensorProduct.tmul_sum _ _ _) r hr0 hmono
  · intro hu
    obtain ⟨h1, h2⟩ := hull_gen_subset b π u hu
    refine ⟨h1, (eq_orderFunction_iff _ _ _ _ hmem u).2 fun a ha => ?_⟩
    obtain ⟨K', hK', rfl⟩ := (Set.Finite.mem_toFinset _).1 ha
    exact h2 K' hK'

end MMP

end
