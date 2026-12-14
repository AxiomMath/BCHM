module
public import MMP.Formalized.def_bcv_rational_affine_subspace_euclidean
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit

/-!
# Rational coordinates on a rational affine subspace

For every rational affine subspace `W ⊆ ℝ^n` there are `0 ≤ m ≤ n`, a rational point `w₀ ∈ W`,
rational vectors `e₁, …, eₙ` forming a basis of `ℝ^n` and rational affine functions
`s₁, …, sₙ : ℝ^n → ℝ` with `x = w₀ + ∑ₖ sₖ(x) eₖ` for every `x`, such that `W` is cut out by the
equations `sₖ = 0` for `m < k ≤ n`.

## Main results

* `BCHM.IsRationalAffineSubspace.exists_rational_coordinates`: rational affine coordinates adapted
  to a rational affine subspace.

## Implementation notes

The ambient space is `ι → ℝ` for a finite type `ι`, and `n = Fintype.card ι`; the coordinate
functions and basis vectors are indexed by `Fin n`, the index `k` of [BCHM, §3.7] being `k + 1`
here, so the defining equations of `W` are those with `m ≤ k`. A rational affine function is
`x ↦ ∑ⱼ aⱼ xⱼ + c` with `a : ι → ℚ` and `c : ℚ`; the function `sₖ` is given by its data
`(a k, c k)`. That the `eₖ` form a basis of `ℝ^n` is recorded as their linear independence over
`ℝ`, which suffices since there are `n` of them. In [BCHM, §3.7] `W` is assumed nonempty; a
rational affine subspace in the parametric sense `BCHM.IsRationalAffineSubspace` always contains
its base point, so this hypothesis is omitted.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.7
-/

namespace MMP.BCHM

variable {ι : Type*} [Fintype ι]

/-- Expansion of a real vector in a rational basis, in coordinates given by the dual basis. -/
private lemma eq_sum_repr_smul [DecidableEq ι] {κ : Type*} [Fintype κ]
    (B : Module.Basis κ ℚ (ι → ℚ)) (y : ι → ℝ) :
    y = ∑ k, (∑ j, ((B.repr (Pi.single j 1) k : ℚ) : ℝ) * y j) • fun i => ((B k i : ℚ) : ℝ) := by
  have h : ∀ i j, ∑ k, B.repr (Pi.single j 1) k * B k i = (Pi.single j 1 : ι → ℚ) i := by
    intro i j
    have := congrFun (B.sum_repr (Pi.single j 1)) i
    simpa [Finset.sum_apply] using this
  have h' : ∀ i j, ∑ k, ((B.repr (Pi.single j 1) k : ℚ) : ℝ) * (B k i : ℝ) =
      (((Pi.single j 1 : ι → ℚ) i : ℚ) : ℝ) := by
    intro i j
    have := congrArg (fun q : ℚ => (q : ℝ)) (h i j)
    simpa using this
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc y i = ∑ j, y j * (((Pi.single j 1 : ι → ℚ) i : ℚ) : ℝ) := by
        simp [Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)]
    _ = ∑ j, ∑ k, ((B.repr (Pi.single j 1) k : ℚ) : ℝ) * (B k i : ℝ) * y j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← h' i j, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring

/-- The coordinates of a rational vector in the basis `B` are given by the dual-basis forms. -/
private lemma sum_repr_mul_cast [DecidableEq ι] {κ : Type*}
    (B : Module.Basis κ ℚ (ι → ℚ)) (q : ι → ℚ) (k : κ) :
    ∑ j, ((B.repr (Pi.single j 1) k : ℚ) : ℝ) * (q j : ℝ) = ((B.repr q k : ℚ) : ℝ) := by
  have : ∀ x, (Pi.single x (q x) : ι → ℚ) = q x • (Pi.single x 1 : ι → ℚ) := by
    intro x
    ext z
    simp [Pi.single_apply]
  conv_rhs => rw [← Finset.univ_sum_single q]
  simp [map_sum, this, mul_comm]

/-- A rational subspace of `ℚ^ι` is spanned by the first `m` vectors of a basis of `ℚ^ι` indexed
by `Fin |ι|`, and the later coordinates of its elements vanish. -/
private lemma exists_adapted_basis (U : Submodule ℚ (ι → ℚ)) :
    ∃ (m : ℕ) (_ : m ≤ Fintype.card ι) (B : Module.Basis (Fin (Fintype.card ι)) ℚ (ι → ℚ)),
      (∀ k : Fin (Fintype.card ι), (k : ℕ) < m → B k ∈ U) ∧
      (∀ u ∈ U, ∀ k : Fin (Fintype.card ι), m ≤ (k : ℕ) → B.repr u k = 0) := by
  obtain ⟨U', hU'⟩ := Submodule.exists_isCompl U
  let bU := Module.finBasis ℚ U
  let bU' := Module.finBasis ℚ U'
  have hmm : Module.finrank ℚ U + Module.finrank ℚ U' = Fintype.card ι := by
    simpa using Submodule.finrank_add_eq_of_isCompl hU'
  let B0 : Module.Basis (Fin (Module.finrank ℚ U) ⊕ Fin (Module.finrank ℚ U')) ℚ (ι → ℚ) :=
    (bU.prod bU').map (Submodule.prodEquivOfIsCompl U U' hU')
  let σ : Fin (Module.finrank ℚ U) ⊕ Fin (Module.finrank ℚ U') ≃ Fin (Fintype.card ι) :=
    finSumFinEquiv.trans (finCongr hmm)
  have hl : ∀ i, B0 (Sum.inl i) = (bU i : ι → ℚ) := by
    intro i; simp [B0]
  have hσl : ∀ i, ((σ (Sum.inl i) : Fin _) : ℕ) = i := by intro i; simp [σ]
  have hσr : ∀ i, ((σ (Sum.inr i) : Fin _) : ℕ) = Module.finrank ℚ U + i := by
    intro i; simp [σ]
  refine ⟨Module.finrank ℚ U, by omega, B0.reindex σ, ?_, ?_⟩
  · intro k hk
    obtain ⟨x, rfl⟩ := σ.surjective k
    cases x with
    | inl i => simp [hl]
    | inr i => rw [hσr] at hk; omega
  · intro u hu k hk
    obtain ⟨x, rfl⟩ := σ.surjective k
    cases x with
    | inl i => rw [hσl] at hk; omega
    | inr i =>
      simp only [Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply]
      have key : ∀ v : U, B0.repr (v : ι → ℚ) (Sum.inr i) = 0 := by
        intro v
        have : (v : ι → ℚ) = ∑ j, bU.repr v j • B0 (Sum.inl j) := by
          simp only [hl]
          have h2 := congrArg Subtype.val (bU.sum_repr v)
          simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
          exact h2.symm
        rw [this]
        simp [map_sum, Finsupp.single_apply]
      exact key ⟨u, hu⟩

/-- A real linear combination of rational vectors, each killed by a rational form, is killed by
it. -/
private lemma sum_mul_sum_smul_eq_zero {p : ℕ} (a : ι → ℚ) (d : Fin p → ι → ℚ) (t : Fin p → ℝ)
    (hz : ∀ i, ∑ j, (a j : ℝ) * (d i j : ℝ) = 0) :
    ∑ j, (a j : ℝ) * (∑ i, t i • fun j => (d i j : ℝ)) j = 0 := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  calc ∑ j, (a j : ℝ) * (t i * (d i j : ℝ)) = t i * ∑ j, (a j : ℝ) * (d i j : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = 0 := by rw [hz i, mul_zero]

/-- Regrouping a double sum of real multiples of rational vectors, where each `B k` is a rational
combination of the `d i` or its coefficient vanishes. -/
private lemma sum_sum_mul_smul_eq {κ : Type*} [Fintype κ] {p : ℕ} (d : Fin p → ι → ℚ)
    (B : κ → ι → ℚ) (q : κ → Fin p → ℚ) (s : κ → ℝ)
    (h : ∀ k, s k = 0 ∨ ∑ i, q k i • d i = B k) :
    ∑ i, (∑ k, s k * (q k i : ℝ)) • (fun j => (d i j : ℝ)) =
      ∑ k, s k • fun i => ((B k i : ℚ) : ℝ) := by
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases h k with h0 | h1
  · simp [h0]
  · have h3 : ∑ i, (q k i : ℝ) • (fun j => (d i j : ℝ)) = fun j => (B k j : ℝ) := by
      funext j
      have := congrFun (congrArg (fun v : ι → ℚ => fun j => (v j : ℝ)) h1) j
      simpa [Finset.sum_apply] using this
    simp_rw [mul_smul]
    rw [← Finset.smul_sum, h3]

/-- If the coordinates of `x - d₀` in the real basis `B` vanish from index `m` on, and the first
`m` basis vectors lie in the rational span of the `d i`, then `x` lies in the real affine span. -/
private lemma exists_smul_sum_eq {n p m : ℕ} (d₀ : ι → ℚ) (d : Fin p → ι → ℚ)
    (B a : Fin n → ι → ℚ) (hB1 : ∀ k : Fin n, (k : ℕ) < m → B k ∈ Submodule.span ℚ (Set.range d))
    (hid : ∀ y : ι → ℝ, y = ∑ k, (∑ j, (a k j : ℝ) * y j) • fun i => ((B k i : ℚ) : ℝ))
    (x : ι → ℝ) (hx : ∀ k : Fin n, m ≤ (k : ℕ) → ∑ j, (a k j : ℝ) * (x j - d₀ j) = 0) :
    ∃ t : Fin p → ℝ, (fun j => (d₀ j : ℝ)) + ∑ i, t i • (fun j => (d i j : ℝ)) = x := by
  classical
  have hq : ∀ k : Fin n, ∃ q : Fin p → ℚ, (k : ℕ) < m → ∑ i, q i • d i = B k := by
    intro k
    by_cases hk : (k : ℕ) < m
    · obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (hB1 k hk)
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose q hq using hq
  obtain ⟨s, hsd⟩ : ∃ s : Fin n → ℝ, ∀ k, s k = ∑ j, (a k j : ℝ) * (x j - d₀ j) :=
    ⟨_, fun _ => rfl⟩
  have h : (fun j => x j - (d₀ j : ℝ)) = ∑ k, s k • fun i => ((B k i : ℚ) : ℝ) := by
    simp only [hsd]
    exact hid _
  refine ⟨fun i => ∑ k, s k * (q k i : ℝ), ?_⟩
  have hsum : ∑ i, (∑ k, s k * (q k i : ℝ)) • (fun j => (d i j : ℝ)) =
      fun j => x j - d₀ j := by
    rw [h]
    refine sum_sum_mul_smul_eq d B q s fun k => ?_
    by_cases hk : (k : ℕ) < m
    · exact Or.inr (hq k hk)
    · exact Or.inl ((hsd k).trans (hx k (not_lt.1 hk)))
  funext j
  have := congrFun hsum j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at this ⊢
  linarith

/-- A rational affine subspace `W ⊆ ℝ^ι` has rational affine coordinates adapted to it: there are
`m ≤ n = |ι|`, a rational point `w₀ ∈ W`, rational vectors `e₀, …, e_{n-1}` linearly independent
over `ℝ` (hence a basis of `ℝ^ι`) and rational affine functions `sₖ(x) = ∑ⱼ aₖⱼ xⱼ + cₖ` with
`x = w₀ + ∑ₖ sₖ(x) eₖ` for all `x`, such that `W = {x | sₖ(x) = 0 for all k ≥ m}`. -/
@[mmp "lem_bcv_poly_rational_coordinates"]
public theorem IsRationalAffineSubspace.exists_rational_coordinates {W : Set (ι → ℝ)}
    (hW : IsRationalAffineSubspace W) :
    ∃ (m : ℕ) (_ : m ≤ Fintype.card ι) (w₀ : ι → ℚ) (e : Fin (Fintype.card ι) → ι → ℚ)
      (a : Fin (Fintype.card ι) → ι → ℚ) (c : Fin (Fintype.card ι) → ℚ),
      (fun j => (w₀ j : ℝ)) ∈ W ∧
      LinearIndependent ℝ (fun k j => (e k j : ℝ)) ∧
      (∀ x : ι → ℝ, x = (fun j => (w₀ j : ℝ)) +
        ∑ k, (∑ j, (a k j : ℝ) * x j + c k) • fun j => (e k j : ℝ)) ∧
      W = {x | ∀ k : Fin (Fintype.card ι), m ≤ (k : ℕ) → ∑ j, (a k j : ℝ) * x j + c k = 0} := by
  classical
  obtain ⟨p, d₀, d, rfl⟩ := hW
  obtain ⟨m, hm, B, hB1, hB2⟩ := exists_adapted_basis (Submodule.span ℚ (Set.range d))
  obtain ⟨a, ha⟩ : ∃ a : Fin (Fintype.card ι) → ι → ℚ,
      ∀ k j, a k j = B.repr (Pi.single j 1) k := ⟨_, fun _ _ => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin (Fintype.card ι) → ℚ, ∀ k, c k = -∑ j, a k j * d₀ j :=
    ⟨_, fun _ => rfl⟩
  have hS : ∀ (q : ι → ℚ) k, ∑ j, (a k j : ℝ) * (q j : ℝ) = ((B.repr q k : ℚ) : ℝ) := by
    intro q k
    simpa only [ha] using sum_repr_mul_cast B q k
  have hid : ∀ y : ι → ℝ, y = ∑ k, (∑ j, (a k j : ℝ) * y j) • fun i => ((B k i : ℚ) : ℝ) := by
    intro y
    simpa only [ha] using eq_sum_repr_smul B y
  have hs : ∀ (x : ι → ℝ) k, ∑ j, (a k j : ℝ) * x j + (c k : ℝ) =
      ∑ j, (a k j : ℝ) * (x j - d₀ j) := by
    intro x k
    simp only [hc, mul_sub, Finset.sum_sub_distrib]
    push_cast
    ring
  refine ⟨m, hm, d₀, B, a, c, ⟨0, by simp⟩, ?_, ?_, ?_⟩
  · refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ ?_
    · intro y _
      rw [hid y]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · simp
  · intro x
    have h := hid (fun j => x j - d₀ j)
    simp only [hs]
    rw [← h]
    ext j
    simp
  · ext x
    constructor
    · rintro ⟨t, rfl⟩ k hk
      rw [hs]
      simp only [Pi.add_apply, add_sub_cancel_left]
      refine sum_mul_sum_smul_eq_zero (a k) d t fun i => ?_
      rw [hS (d i) k, hB2 (d i) (Submodule.subset_span ⟨i, rfl⟩) k hk]
      simp
    · intro hx
      exact exists_smul_sum_eq d₀ d B a hB1 hid x fun k hk =>
        (hs x k).symm.trans (hx k hk)

end MMP.BCHM
