module
public import MMP.Analysis.Convex.Polyhedron.FourierMotzkinStep
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Finite.Sum

/-!
# Fourier–Motzkin elimination

Fourier–Motzkin elimination: for finitely many integer vectors $a_k ∈ ℤ^σ$ and $b_k ∈ ℤ^τ$, the
projection to $ℝ^σ$ of $\{(x, y) ∈ ℝ^σ × ℝ^τ : ⟨a_k, x⟩ + ⟨b_k, y⟩ ≥ 0 \text{ for all } k\}$ equals
$\{x ∈ ℝ^σ : ⟨c_l, x⟩ ≥ 0 \text{ for all } l\}$ for a finite family of integer vectors $c_l ∈ ℤ^σ$.

## Main results

* `exists_image_fst_eq_setOf_fourierMotzkin`: the projection of a rational polyhedral cone in
  $ℝ^σ × ℝ^τ$ to $ℝ^σ$ is cut out by finitely many integral inequalities.

## Implementation notes

* The ambient space is `(σ → ℝ) × (τ → ℝ)` for arbitrary finite types `σ` and `τ`, and each
  inequality is given by a pair of coefficient vectors `a k : σ → ℤ` and `b k : τ → ℤ`. The
  inequalities are indexed by an arbitrary finite type `ι`.
* The output inequalities are indexed by `Fin L`; `L = 0` is allowed and gives all of $ℝ^σ$.

## References

* [G. M. Ziegler, *Lectures on Polytopes*, Section 1.2]
-/

namespace MMP

universe u v

/-- Splitting a sum over `α ⊕ β` into the two summands. -/
theorem sum_sum_elim_mul {α β : Type*} [Fintype α] [Fintype β]
    (c : α ⊕ β → ℤ) (x : α → ℝ) (y : β → ℝ) :
    ∑ i, (c (Sum.inl i) : ℝ) * x i + ∑ j, (c (Sum.inr j) : ℝ) * y j =
      ∑ i, (c i : ℝ) * Sum.elim x y i := by
  rw [Fintype.sum_sum_type]
  simp

/-- A point satisfies the Fourier–Motzkin eliminated inequalities iff it satisfies the combined
family `c`. -/
theorem fourierMotzkin_combined_iff {α ι : Type*} [Fintype α] (a' : ι → α → ℤ) (b' : ι → ℤ)
    (c : ι ⊕ (ι × ι) → α → ℤ)
    (hc : c = Sum.elim (fun k => if b' k = 0 then a' k else 0)
      (fun kl => if 0 < b' kl.1 ∧ b' kl.2 < 0 then
        (fun i => b' kl.1 * a' kl.2 i - b' kl.2 * a' kl.1 i) else 0))
    (z : α → ℝ) :
    ((∀ k, b' k = 0 → 0 ≤ ∑ i, (a' k i : ℝ) * z i) ∧
      ∀ k l, 0 < b' k → b' l < 0 →
        0 ≤ ∑ i, ((b' k * a' l i - b' l * a' k i : ℤ) : ℝ) * z i) ↔
    ∀ k', 0 ≤ ∑ i, (c k' i : ℝ) * z i := by
  subst hc
  constructor
  · rintro ⟨h1, h2⟩ k'
    rcases k' with k | ⟨k, l⟩
    · by_cases h : b' k = 0
      · simpa [h] using h1 k h
      · simp [h]
    · by_cases h : 0 < b' k ∧ b' l < 0
      · simpa [h] using h2 k l h.1 h.2
      · simp [h]
  · intro h
    refine ⟨fun k hk => ?_, fun k l hk hl => ?_⟩
    · simpa [hk] using h (Sum.inl k)
    · simpa [hk, hl] using h (Sum.inr (k, l))

private theorem exists_image_fst_eq_fin (m : ℕ) :
    ∀ {σ : Type u} {ι : Type v} [Fintype σ] [Finite ι] (a : ι → σ → ℤ) (b : ι → Fin m → ℤ),
    ∃ (L : ℕ) (c : Fin L → σ → ℤ),
      Prod.fst '' {p : (σ → ℝ) × (Fin m → ℝ) |
          ∀ k, 0 ≤ ∑ i, (a k i : ℝ) * p.1 i + ∑ j, (b k j : ℝ) * p.2 j} =
        {x : σ → ℝ | ∀ l, 0 ≤ ∑ i, (c l i : ℝ) * x i} := by
  induction m with
  | zero =>
    intro σ ι _ _ a b
    haveI := Fintype.ofFinite ι
    let e := Fintype.equivFin ι
    refine ⟨Fintype.card ι, fun l => a (e.symm l), ?_⟩
    ext x
    simp only [Set.mem_image, Set.mem_setOf_eq, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    constructor
    · rintro ⟨p, hp, rfl⟩ l
      exact hp _
    · intro h
      exact ⟨(x, fun j => j.elim0), fun k => by simpa using h (e k), rfl⟩
  | succ m ih =>
    intro σ ι _ _ a b
    haveI := Fintype.ofFinite ι
    let a' : ι → σ ⊕ Fin m → ℤ := fun k => Sum.elim (a k) (fun j => b k j.castSucc)
    let b' : ι → ℤ := fun k => b k (Fin.last m)
    let c : ι ⊕ (ι × ι) → σ ⊕ Fin m → ℤ := Sum.elim
      (fun k => if b' k = 0 then a' k else 0)
      (fun kl => if 0 < b' kl.1 ∧ b' kl.2 < 0 then
        (fun i => b' kl.1 * a' kl.2 i - b' kl.2 * a' kl.1 i) else 0)
    obtain ⟨L, d, hd⟩ := ih (σ := σ) (ι := ι ⊕ (ι × ι))
      (fun k i => c k (Sum.inl i)) (fun k j => c k (Sum.inr j))
    refine ⟨L, d, ?_⟩
    rw [← hd]
    have hstep := image_fst_setOf_fourierMotzkin a' b'
    have K2 := fourierMotzkin_combined_iff a' b' c rfl
    ext x
    simp only [Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hz : Sum.elim p.1 (fun j : Fin m => p.2 j.castSucc) ∈
          Prod.fst '' {q : (σ ⊕ Fin m → ℝ) × ℝ |
            ∀ k, 0 ≤ ∑ i, (a' k i : ℝ) * q.1 i + (b' k : ℝ) * q.2} := by
        refine ⟨(Sum.elim p.1 (fun j : Fin m => p.2 j.castSucc), p.2 (Fin.last m)), fun k => ?_, rfl⟩
        have := hp k
        rw [Fin.sum_univ_castSucc] at this
        simp only [a', b', Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
        linarith
      rw [hstep] at hz
      obtain ⟨h1, h2⟩ := hz
      have hz' := (K2 _).1 ⟨h1, h2⟩
      refine ⟨(p.1, fun j => p.2 j.castSucc), fun k' => ?_, rfl⟩
      rw [sum_sum_elim_mul (c k')]
      exact hz' k'
    · rintro ⟨q, hq, rfl⟩
      have hz : Sum.elim q.1 q.2 ∈ {x : σ ⊕ Fin m → ℝ |
          (∀ k, b' k = 0 → 0 ≤ ∑ i, (a' k i : ℝ) * x i) ∧
          ∀ k l, 0 < b' k → b' l < 0 →
            0 ≤ ∑ i, ((b' k * a' l i - b' l * a' k i : ℤ) : ℝ) * x i} := by
        refine (K2 _).2 fun k' => ?_
        rw [← sum_sum_elim_mul (c k')]
        exact hq k'
      rw [← hstep] at hz
      obtain ⟨⟨z, t⟩, hzt, hz1⟩ := hz
      refine ⟨(q.1, Fin.snoc (α := fun _ => ℝ) q.2 t), fun k => ?_, rfl⟩
      have := hzt k
      have hz1' : z = Sum.elim q.1 q.2 := hz1
      simp only [hz1'] at this
      rw [Fin.sum_univ_castSucc]
      simp only [a', b', Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at this
      simpa [Fin.snoc_castSucc, Fin.snoc_last, add_assoc] using this

/-- **Fourier–Motzkin elimination.** The projection to $ℝ^σ$ of the set of solutions in
$ℝ^σ × ℝ^τ$ of finitely many integral homogeneous linear inequalities is the set of solutions of
finitely many integral homogeneous linear inequalities on $ℝ^σ$. -/
@[mmp "lem_tzn1_or_fm_projection"]
public theorem exists_image_fst_eq_setOf_fourierMotzkin {σ τ ι : Type*} [Fintype σ] [Fintype τ]
    [Finite ι] (a : ι → σ → ℤ) (b : ι → τ → ℤ) :
    ∃ (L : ℕ) (c : Fin L → σ → ℤ),
      Prod.fst '' {p : (σ → ℝ) × (τ → ℝ) |
          ∀ k, 0 ≤ ∑ i, (a k i : ℝ) * p.1 i + ∑ j, (b k j : ℝ) * p.2 j} =
        {x : σ → ℝ | ∀ l, 0 ≤ ∑ i, (c l i : ℝ) * x i} := by
  let e := Fintype.equivFin τ
  obtain ⟨L, c, hc⟩ := exists_image_fst_eq_fin (Fintype.card τ) a (fun k j => b k (e.symm j))
  refine ⟨L, c, ?_⟩
  rw [← hc]
  ext x
  simp only [Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨(p.1, fun j => p.2 (e.symm j)), fun k => ?_, rfl⟩
    have := hp k
    rwa [← Equiv.sum_comp e.symm] at this
  · rintro ⟨q, hq, rfl⟩
    refine ⟨(q.1, fun j => q.2 (e j)), fun k => ?_, rfl⟩
    have := hq k
    simpa [← Equiv.sum_comp e.symm] using this

end MMP
