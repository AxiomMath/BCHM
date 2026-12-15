module
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.RationalAffineSubspace
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

/-!
# Bounded sets in a rational affine subspace lie in a rational simplex

Let `X` be a scheme, let `C` be a rational affine subspace of the `ℝ`-divisors on `X`, of
dimension `d`, and let `K ⊆ C` be bounded, in the sense that the coefficients of the divisors in
`K` are uniformly bounded. Then there are `ℚ`-divisors `c₀, …, c_d` lying in `C`, affinely
independent over `ℝ`, such that every element of `K` is a convex combination `∑ᵢ μᵢ cᵢ` with every
`μᵢ > 0`; that is, `K` lies in the interior (relative to `C`) of a rational simplex spanning `C`.

## Main results

* `RDivisor.IsRationalAffineSubspace.exists_rational_simplex_of_bounded`: a bounded subset of a
  `d`-dimensional rational affine subspace lies in the relative interior of a simplex with
  `d + 1` rational vertices in the subspace.

## Implementation notes

Boundedness is stated as a uniform bound on all coefficients, `|D.coeff P| ≤ M`. Every element of
a rational affine subspace is supported on the finitely many prime divisors in the supports of
its rational generators, so this is the same as boundedness of the coefficient vectors in `ℝ^r`
for those `r` primes. The dimension of `C` is the `ℝ`-dimension of its direction
`vectorSpan ℝ C`.

## References

* [BCHM10] C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for
  varieties of log general type*, Section 3.7.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

variable {X : Scheme.{u}}

private lemma toR_smul (q : ℚ) (D : QDivisor X) :
    QDivisor.toRDivisor (q • D) = (q : ℝ) • QDivisor.toRDivisor D := by
  ext P
  show (((q • D) P : ℚ) : ℝ) = (q : ℝ) * ((D P : ℚ) : ℝ)
  simp

private lemma vectorSpan_range_affine {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (v0 : V) (e : Fin n → V) :
    vectorSpan ℝ (Set.range fun s : Fin n → ℝ => v0 + ∑ j, s j • e j) =
      Submodule.span ℝ (Set.range e) := by
  apply le_antisymm
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, ⟨s, rfl⟩, y, ⟨t, rfl⟩, rfl⟩
    refine (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨fun j => s j - t j, ?_⟩
    simp [sub_smul, Finset.sum_sub_distrib]
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have h := vsub_mem_vectorSpan ℝ (s := Set.range fun s : Fin n → ℝ => v0 + ∑ j, s j • e j)
      ⟨Pi.single j 1, rfl⟩ ⟨0, rfl⟩
    convert h using 1
    simp [Pi.single_apply]

private lemma exists_independent_generators {p : ℕ} (D₀ : QDivisor X) (D : Fin p → QDivisor X) :
    ∃ (n : ℕ) (E : Fin n → QDivisor X),
      LinearIndependent ℝ (fun j => QDivisor.toRDivisor (E j)) ∧
      (Set.range fun t : Fin p → ℝ =>
        QDivisor.toRDivisor D₀ + ∑ i, t i • QDivisor.toRDivisor (D i)) =
      Set.range fun s : Fin n → ℝ =>
        QDivisor.toRDivisor D₀ + ∑ j, s j • QDivisor.toRDivisor (E j) := by
  classical
  set w : Fin p → RDivisor X := fun i => QDivisor.toRDivisor (D i) with hw
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent ℝ (Set.range w)
  have hbfin : b.Finite := (Set.finite_range w).subset hbsub
  haveI := hbfin.fintype
  let eqv : Fin (Fintype.card b) ≃ b := (Fintype.equivFin b).symm
  have hsub : ∀ j : Fin (Fintype.card b), ∃ i, w i = (eqv j : RDivisor X) :=
    fun j => hbsub (eqv j).2
  choose idx hidx using hsub
  have hLI : LinearIndependent ℝ (fun j : Fin (Fintype.card b) => (eqv j : RDivisor X)) :=
    hbli.comp eqv eqv.injective
  have hfun : (fun j : Fin (Fintype.card b) => QDivisor.toRDivisor (D (idx j))) =
      fun j => (eqv j : RDivisor X) := funext hidx
  have hrange :
      Set.range (fun j : Fin (Fintype.card b) => QDivisor.toRDivisor (D (idx j))) = b := by
    rw [hfun]
    ext x
    constructor
    · rintro ⟨j, rfl⟩; exact (eqv j).2
    · intro hx; exact ⟨eqv.symm ⟨x, hx⟩, by simp⟩
  have hspan : Submodule.span ℝ
      (Set.range (fun j : Fin (Fintype.card b) => QDivisor.toRDivisor (D (idx j)))) =
      Submodule.span ℝ (Set.range w) := by rw [hrange, hbspan]
  refine ⟨Fintype.card b, fun j => D (idx j), ?_, ?_⟩
  · rw [hfun]; exact hLI
  · ext x
    simp only [Set.mem_range]
    constructor
    · rintro ⟨t, rfl⟩
      have h : ∑ i, t i • w i ∈ Submodule.span ℝ (Set.range w) :=
        Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      rw [← hspan, Submodule.mem_span_range_iff_exists_fun] at h
      obtain ⟨s, hs⟩ := h
      exact ⟨s, by rw [hs]⟩
    · rintro ⟨s, rfl⟩
      have h : ∑ j, s j • QDivisor.toRDivisor (D (idx j)) ∈
          Submodule.span ℝ (Set.range w) := by
        rw [← hspan]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      rw [Submodule.mem_span_range_iff_exists_fun] at h
      obtain ⟨t, ht⟩ := h
      exact ⟨t, by rw [ht]⟩

private lemma exists_bound_coords {n : ℕ} (D₀ : QDivisor X) (E : Fin n → QDivisor X)
    (hE : LinearIndependent ℝ (fun j => QDivisor.toRDivisor (E j)))
    {K : Set (RDivisor X)} (hK : ∃ M : ℝ, ∀ D ∈ K, ∀ P : PrimeDivisor X, |D.coeff P| ≤ M) :
    ∃ B : ℝ, ∀ D ∈ K, ∀ s : Fin n → ℝ,
      D = QDivisor.toRDivisor D₀ + ∑ j, s j • QDivisor.toRDivisor (E j) → ∀ j, |s j| ≤ B := by
  classical
  obtain ⟨M, hM⟩ := hK
  let S : Finset (PrimeDivisor X) :=
    Finset.univ.biUnion fun j => (QDivisor.toRDivisor (E j)).support
  let T : (Fin n → ℝ) →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun s P => ∑ j, s j * (QDivisor.toRDivisor (E j)) P.1
      map_add' := by intro s t; ext P; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro c s; ext P; simp [Finset.mul_sum, mul_assoc] }
  have hT : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro s hs
    have h : ∑ j, s j • QDivisor.toRDivisor (E j) = 0 := by
      refine Finsupp.ext fun P => ?_
      by_cases hP : P ∈ S
      · have := congrFun hs ⟨P, hP⟩
        simpa [T, Finsupp.finset_sum_apply] using this
      · have h0 : ∀ j, (QDivisor.toRDivisor (E j)) P = 0 := by
          intro j; by_contra h
          exact hP (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finsupp.mem_support_iff.2 h⟩)
        simp [Finsupp.finset_sum_apply, h0]
    exact funext (Fintype.linearIndependent_iff.1 hE s h)
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective T hT
  let L' := LinearMap.toContinuousLinearMap L
  set M₀ : ℝ := ∑ P : S, |(QDivisor.toRDivisor D₀) P.1| with hM₀
  have hM₀0 : 0 ≤ M₀ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨‖L'‖ * (|M| + M₀), ?_⟩
  intro D hD s hs j
  have hs' : s = L (T s) := by
    have := congrArg (fun f => f s) hL
    simpa using this.symm
  have hTs : ‖T s‖ ≤ |M| + M₀ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun P => ?_
    have h1 : T s P = D P.1 - (QDivisor.toRDivisor D₀) P.1 := by
      subst hs
      simp [T, Finsupp.finset_sum_apply]
    rw [h1, Real.norm_eq_abs]
    calc |D P.1 - (QDivisor.toRDivisor D₀) P.1|
        ≤ |D P.1| + |(QDivisor.toRDivisor D₀) P.1| := abs_sub _ _
      _ ≤ |M| + M₀ := add_le_add ((hM D hD P.1).trans (le_abs_self M))
          (Finset.single_le_sum (f := fun P : S => |(QDivisor.toRDivisor D₀) P.1|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ P))
  calc |s j| = ‖(L' (T s)) j‖ := by
        rw [Real.norm_eq_abs]
        conv_lhs => rw [hs']
        rfl
    _ ≤ ‖L' (T s)‖ := norm_le_pi_norm _ j
    _ ≤ ‖L'‖ * ‖T s‖ := L'.le_opNorm _
    _ ≤ ‖L'‖ * (|M| + M₀) := mul_le_mul_of_nonneg_left hTs (norm_nonneg _)

private lemma affineIndependent_of_succ_eq_add_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    {n : ℕ} {f : Fin (n + 1) → V} {a : ℝ} (v : V) (e : Fin n → V)
    (he : LinearIndependent ℝ e) (ha : ∀ _ : Fin n, a ≠ 0) (hf0 : f 0 = v)
    (hfs : ∀ j, f j.succ = v + a • e j) : AffineIndependent ℝ f := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw0 hw
  rw [Finset.weightedVSub_eq_linear_combination _ hw0] at hw
  have hsum : ∑ i, w i • f i = (∑ i, w i) • v + ∑ j : Fin n, (w j.succ * a) • e j := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ w]
    simp only [hfs, hf0, smul_add, Finset.sum_add_distrib, smul_smul, add_smul, Finset.sum_smul]
    abel
  rw [hsum, hw0, zero_smul, zero_add] at hw
  have hw1 : ∀ j : Fin n, w j.succ = 0 := fun j => by
    rcases mul_eq_zero.1 (Fintype.linearIndependent_iff.1 he _ hw j) with h | h
    · exact h
    · exact absurd h (ha j)
  intro i
  refine Fin.cases ?_ hw1 i
  simpa [Fin.sum_univ_succ, hw1] using hw0

private lemma exists_pos_weights {n : ℕ} {R : ℝ} (hR : 0 < R) (s : Fin n → ℝ)
    (hs : ∀ j, |s j| < R) :
    ∃ μ : Fin n → ℝ, (∀ j, 0 < μ j) ∧ ∑ j, μ j ≤ 3 / 4 ∧
      ∀ j, μ j * (4 * n * R) = s j + 2 * R := by
  have hs1 : ∀ j, -R < s j := fun j => (abs_lt.1 (hs j)).1
  have hs2 : ∀ j, s j < R := fun j => (abs_lt.1 (hs j)).2
  set μ' : Fin n → ℝ := fun j => (s j + 2 * R) / (4 * n * R) with hμ'
  have hn : ∀ j : Fin n, (0 : ℝ) < n := fun j => by exact_mod_cast Fin.pos j
  have hμ'pos : ∀ j, 0 < μ' j := fun j => by
    have := hn j
    have := hs1 j
    simp only [hμ']
    apply div_pos
    · linarith
    · positivity
  have hμ'le : ∀ j, μ' j ≤ 3 / (4 * n) := fun j => by
    have := hn j
    have := hs2 j
    simp only [hμ']
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hsumle : ∑ j, μ' j ≤ 3 / 4 := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      norm_num
    · calc ∑ j, μ' j ≤ ∑ _j : Fin n, 3 / (4 * (n : ℝ)) := Finset.sum_le_sum fun j _ => hμ'le j
        _ = 3 / 4 := by
          have : (0 : ℝ) < n := by exact_mod_cast h0
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  refine ⟨μ', hμ'pos, hsumle, fun j => ?_⟩
  have := hn j
  simp only [hμ']
  field_simp

private lemma add_sum_smul_eq_convex {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (v0 c0 : V) (e : Fin n → V) (R a : ℝ) (μ s : Fin n → ℝ)
    (hc0 : c0 = v0 + (-2 * R) • ∑ j, e j) (key : ∀ j, μ j * a = s j + 2 * R) :
    v0 + ∑ j, s j • e j = (1 - ∑ j, μ j) • c0 + ∑ j, μ j • (c0 + a • e j) := by
  have h2 : ∑ j, μ j • (c0 + a • e j) = (∑ j, μ j) • c0 + ∑ j, (s j + 2 * R) • e j := by
    simp only [smul_add, smul_smul, key, Finset.sum_add_distrib, Finset.sum_smul]
  rw [h2, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, hc0]
  simp only [add_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  have h3 : (-2 * R) • ∑ j, e j + (2 * R) • ∑ j, e j = 0 := by
    rw [← add_smul]; ring_nf; simp
  rw [add_assoc, add_right_inj, add_left_comm, h3, add_zero]

private lemma exists_simplex_core {n : ℕ} (D₀ : QDivisor X) (E : Fin n → QDivisor X)
    (hE : LinearIndependent ℝ (fun j => QDivisor.toRDivisor (E j)))
    {K : Set (RDivisor X)}
    (hKC : K ⊆ Set.range fun s : Fin n → ℝ =>
      QDivisor.toRDivisor D₀ + ∑ j, s j • QDivisor.toRDivisor (E j))
    (hK : ∃ M : ℝ, ∀ D ∈ K, ∀ P : PrimeDivisor X, |D.coeff P| ≤ M) :
    ∃ c : Fin (n + 1) → QDivisor X,
      (∀ i, QDivisor.toRDivisor (c i) ∈ Set.range fun s : Fin n → ℝ =>
        QDivisor.toRDivisor D₀ + ∑ j, s j • QDivisor.toRDivisor (E j)) ∧
      AffineIndependent ℝ (fun i => QDivisor.toRDivisor (c i)) ∧
      ∀ D ∈ K, ∃ μ : Fin (n + 1) → ℝ, (∀ i, 0 < μ i) ∧ ∑ i, μ i = 1 ∧
        D = ∑ i, μ i • QDivisor.toRDivisor (c i) := by
  classical
  obtain ⟨B, hB⟩ := exists_bound_coords D₀ E hE hK
  obtain ⟨R, hR⟩ := exists_rat_gt |B|
  have hRpos : (0 : ℝ) < R := lt_of_le_of_lt (abs_nonneg _) hR
  set a : ℚ := 4 * n * R with ha
  set c0 : QDivisor X := D₀ + (-2 * R : ℚ) • ∑ j, E j with hc0
  let c : Fin (n + 1) → QDivisor X := Fin.cons c0 fun j => c0 + a • E j
  have ha' : (a : ℝ) = 4 * n * R := by simp [ha]
  have hr0 : QDivisor.toRDivisor c0 = QDivisor.toRDivisor D₀ +
      (-2 * (R : ℝ)) • ∑ j, QDivisor.toRDivisor (E j) := by
    rw [hc0, map_add, toR_smul, map_sum]; push_cast; rfl
  have hrs : ∀ j, QDivisor.toRDivisor (c j.succ) =
      QDivisor.toRDivisor c0 + (a : ℝ) • QDivisor.toRDivisor (E j) := by
    intro j
    show QDivisor.toRDivisor (c0 + a • E j) = _
    rw [map_add, toR_smul]
  have hc_zero : c 0 = c0 := rfl
  refine ⟨c, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · refine ⟨fun _ => -2 * (R : ℝ), ?_⟩
      rw [hc_zero, hr0, Finset.smul_sum]
    · refine ⟨fun l => -2 * (R : ℝ) + (if l = j then (a : ℝ) else 0), ?_⟩
      rw [hrs, hr0, Finset.smul_sum]
      simp [add_smul, Finset.sum_add_distrib, ite_smul, add_assoc]
  · refine affineIndependent_of_succ_eq_add_smul (a := (a : ℝ)) (QDivisor.toRDivisor c0)
      (fun j => QDivisor.toRDivisor (E j)) hE (fun j => ?_) rfl hrs
    have : (0 : ℝ) < n := by exact_mod_cast Fin.pos j
    rw [ha']
    positivity
  · intro D hD
    obtain ⟨s, rfl⟩ := hKC hD
    have hs : ∀ j, |s j| < R := fun j =>
      lt_of_le_of_lt ((hB _ hD s rfl j).trans (le_abs_self B)) hR
    obtain ⟨μ', hμ'pos, hsumle, key⟩ := exists_pos_weights hRpos s hs
    refine ⟨Fin.cons (1 - ∑ j, μ' j) μ', ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero]
        linarith
      · simpa using hμ'pos j
    · rw [Fin.sum_univ_succ]; simp
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hc_zero, hrs]
      exact add_sum_smul_eq_convex (QDivisor.toRDivisor D₀) _ (fun j => QDivisor.toRDivisor (E j))
        (R : ℝ) (a : ℝ) μ' s hr0 fun j => by rw [ha']; exact key j

/-- A bounded subset `K` of a `d`-dimensional rational affine subspace `C` of `ℝ`-divisors lies in
the relative interior of a rational simplex in `C`: there are affinely independent `ℚ`-divisors
`c₀, …, c_d ∈ C` such that every `D ∈ K` is `∑ᵢ μᵢ cᵢ` with `∑ᵢ μᵢ = 1` and every `μᵢ > 0`. -/
@[mmp "lem_bcv_bounded_in_rational_simplex"]
public theorem RDivisor.IsRationalAffineSubspace.exists_rational_simplex_of_bounded
    {C K : Set (RDivisor X)} (hC : RDivisor.IsRationalAffineSubspace C) {d : ℕ}
    (hd : Module.finrank ℝ (vectorSpan ℝ C) = d) (hKC : K ⊆ C)
    (hK : ∃ M : ℝ, ∀ D ∈ K, ∀ P : PrimeDivisor X, |D.coeff P| ≤ M) :
    ∃ c : Fin (d + 1) → QDivisor X,
      (∀ i, QDivisor.toRDivisor (c i) ∈ C) ∧
      AffineIndependent ℝ (fun i => QDivisor.toRDivisor (c i)) ∧
      ∀ D ∈ K, ∃ μ : Fin (d + 1) → ℝ, (∀ i, 0 < μ i) ∧ ∑ i, μ i = 1 ∧
        D = ∑ i, μ i • QDivisor.toRDivisor (c i) := by
  obtain ⟨p, D₀, D, hCeq⟩ := hC
  obtain ⟨n, E, hEli, hrange⟩ := exists_independent_generators D₀ D
  rw [hrange] at hCeq
  have hn : n = d := by
    rw [← hd, hCeq, vectorSpan_range_affine, finrank_span_eq_card hEli, Fintype.card_fin]
  subst hn
  obtain ⟨c, hc1, hc2, hc3⟩ := exists_simplex_core D₀ E hEli (hCeq ▸ hKC) hK
  exact ⟨c, fun i => hCeq ▸ hc1 i, hc2, hc3⟩

end MMP.Mori
