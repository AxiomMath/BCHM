module
public import MMP.AlgebraicGeometry.Divisor.Principal

/-!
# A real configuration of linear relations is a convex combination of rational ones

Let `X` be a Noetherian normal scheme, `φ₁, …, φₖ` units of the ring of rational functions of
`X`, `L₁, …, Lₑ` integral divisors on `X`, and `G⁰, …, Gᴺ` `ℝ`-divisors on `X` with
`Gʲ - G⁰ = ∑ᵢ rᵢⱼ div(φᵢ) + ∑ₗ sₗⱼ Lₗ` for real numbers `rᵢⱼ, sₗⱼ` (`1 ≤ j ≤ N`). Then the
configuration `(G⁰, …, Gᴺ)` is a convex combination `Gʲ = ∑_κ λ_κ C^{(κ),j}` with weights
`λ_κ > 0`, `∑_κ λ_κ = 1`, of configurations of `ℚ`-divisors `C^{(κ),0}, …, C^{(κ),N}` satisfying
the same kind of relations `C^{(κ),j} - C^{(κ),0} = ∑ᵢ xᵢⱼ div(φᵢ) + ∑ₗ yₗⱼ Lₗ` with rational
`xᵢⱼ, yₗⱼ`, and such that every coefficient of `C^{(κ),j}` has the sign of the corresponding
coefficient of `Gʲ`.

The proof is linear algebra over the finitely many prime divisors involved: the real solution
lies in the real solution space of a homogeneous linear system with integer coefficients, which
has a rational basis; approximate the coordinates of the real solution in that basis from
above and below by rationals and expand it as a convex combination of the `2^d` vertices of
the resulting box.

## Main results

* `RDivisor.exists_rational_configuration_convex_combination`: the convex decomposition into
  rational configurations.

## Implementation notes

[BCHM] state the result for a normal complex variety. Only the hypotheses under which principal
divisors are defined are used: `X` is locally Noetherian, quasi-compact and normal. The indices
`0, …, N` are `Fin (N + 1)`, and the relations are imposed at the successors `j.succ`. The number
`K` of rational configurations is at least `1` because the weights sum to `1`, so it is not stated
separately. Signs are compared through `SignType.sign`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RDivisor

open scoped Topology

private theorem sign_ratCast_real (q : ℚ) : SignType.sign (q : ℝ) = SignType.sign q := by
  rcases lt_trichotomy q 0 with h | h | h
  · rw [sign_neg h, sign_neg (by exact_mod_cast h)]
  · subst h; simp
  · rw [sign_pos h, sign_pos (by exact_mod_cast h)]

/-- A finite set of reals lies in the `ℚ`-span of finitely many `ℚ`-linearly independent reals,
with a coordinate function vanishing at `0`. -/
private theorem exists_rat_coordinates (T : Set ℝ) (hT : T.Finite) :
    ∃ (d : ℕ) (h : Fin d → ℝ) (cv : ℝ → Fin d → ℚ), LinearIndependent ℚ h ∧
      (∀ m, cv 0 m = 0) ∧ ∀ x ∈ T, ∑ m, cv x m • h m = x := by
  classical
  let M : Submodule ℚ ℝ := Submodule.span ℚ T
  haveI : FiniteDimensional ℚ M := FiniteDimensional.span_of_finite ℚ hT
  let b := Module.finBasis ℚ M
  refine ⟨Module.finrank ℚ M, fun m => (b m : ℝ),
    fun x m => if hx : x ∈ M then b.repr ⟨x, hx⟩ m else 0, ?_, ?_, ?_⟩
  · exact b.linearIndependent.map' M.subtype (Submodule.ker_subtype M)
  · intro m
    have : (⟨0, M.zero_mem⟩ : M) = 0 := rfl
    simp [this]
  · intro x hx
    have hxM : x ∈ M := Submodule.subset_span hx
    have h := congrArg Subtype.val (b.sum_repr ⟨x, hxM⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    simpa only [dif_pos hxM] using h

private theorem sum_box_weight {d : ℕ} (f : Fin d → Bool → ℝ)
    (hf : ∀ m, f m true + f m false = 1) :
    ∑ ε : Fin d → Bool, ∏ m, f m (ε m) = 1 := by
  classical
  have := Finset.prod_univ_sum (fun m => (Finset.univ : Finset Bool)) f
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  simp [Fintype.sum_bool, hf]

private theorem sum_box_weight_mul {d : ℕ} (f : Fin d → Bool → ℝ)
    (hf : ∀ m, f m true + f m false = 1) (m₀ : Fin d) (u : Bool → ℝ) :
    ∑ ε : Fin d → Bool, (∏ m, f m (ε m)) * u (ε m₀) =
      f m₀ true * u true + f m₀ false * u false := by
  classical
  have := Finset.prod_univ_sum (fun m => (Finset.univ : Finset Bool))
    (fun m b => f m b * (if m = m₀ then u b else 1))
  rw [Fintype.piFinset_univ] at this
  have h2 : ∀ ε : Fin d → Bool, ∏ m, (f m (ε m) * (if m = m₀ then u (ε m) else 1)) =
      (∏ m, f m (ε m)) * u (ε m₀) := by
    intro ε
    rw [Finset.prod_mul_distrib]
    simp
  simp_rw [h2] at this
  rw [← this]
  have h3 : ∀ m, ∑ b : Bool, f m b * (if m = m₀ then u b else 1) =
      if m = m₀ then f m true * u true + f m false * u false else 1 := by
    intro m
    by_cases hm : m = m₀
    · simp [hm, Fintype.sum_bool]
    · simp [hm, Fintype.sum_bool, hf]
  simp_rw [h3]
  simp

/-- Every point of `ℝᵈ` is a convex combination, with positive weights, of finitely many rational
points within distance `ρ` of it (the vertices of a small rational box). -/
private theorem exists_box_convex {d : ℕ} (h : Fin d → ℝ) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ (K : ℕ) (w : Fin K → ℝ) (v : Fin K → Fin d → ℚ), (∀ κ, 0 < w κ) ∧ ∑ κ, w κ = 1 ∧
      (∀ κ m, |(v κ m : ℝ) - h m| < ρ) ∧ ∀ m, ∑ κ, w κ * (v κ m : ℝ) = h m := by
  classical
  have hab : ∀ m, ∃ a b : ℚ, h m - ρ < a ∧ (a : ℝ) < h m ∧ h m < b ∧ (b : ℝ) < h m + ρ := by
    intro m
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show h m - ρ < h m by linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show h m < h m + ρ by linarith)
    exact ⟨a, b, ha1, ha2, hb1, hb2⟩
  choose a b ha1 ha2 hb1 hb2 using hab
  let μ : Fin d → ℝ := fun m => ((b m : ℝ) - h m) / ((b m : ℝ) - a m)
  have hba : ∀ m, 0 < (b m : ℝ) - a m := fun m => by linarith [ha2 m, hb1 m]
  have hμ : ∀ m, 0 < μ m := fun m => div_pos (by linarith [hb1 m]) (hba m)
  have hμ' : ∀ m, 0 < 1 - μ m := fun m => by
    have hne := (hba m).ne'
    have : 1 - μ m = (h m - a m) / ((b m : ℝ) - a m) := by
      simp only [μ]; field_simp; ring
    rw [this]; exact div_pos (by linarith [ha2 m]) (hba m)
  let f : Fin d → Bool → ℝ := fun m c => if c then 1 - μ m else μ m
  have hf : ∀ m, f m true + f m false = 1 := fun m => by simp [f]
  let vv : (Fin d → Bool) → Fin d → ℚ := fun ε m => if ε m then b m else a m
  let e := Fintype.equivFin (Fin d → Bool)
  refine ⟨Fintype.card (Fin d → Bool), fun κ => ∏ m, f m (e.symm κ m),
    fun κ => vv (e.symm κ), ?_, ?_, ?_, ?_⟩
  · intro κ
    refine Finset.prod_pos fun m _ => ?_
    cases e.symm κ m <;> simp [f, hμ, hμ']
  · rw [Equiv.sum_comp e.symm (fun ε => ∏ m, f m (ε m))]
    exact sum_box_weight f hf
  · intro κ m
    simp only [vv]
    cases e.symm κ m
    · simp only [Bool.false_eq_true, if_false]
      rw [abs_lt]; constructor <;> linarith [ha1 m, ha2 m]
    · simp only [if_true]
      rw [abs_lt]; constructor <;> linarith [hb1 m, hb2 m]
  · intro m
    rw [Equiv.sum_comp e.symm (fun ε => (∏ m, f m (ε m)) * ((vv ε m : ℚ) : ℝ))]
    have := sum_box_weight_mul f hf m (fun c => if c then (b m : ℝ) else (a m : ℝ))
    have h2 : ∀ ε : Fin d → Bool, (∏ m, f m (ε m)) * ((vv ε m : ℚ) : ℝ) =
        (∏ m, f m (ε m)) * (fun c => if c then (b m : ℝ) else (a m : ℝ)) (ε m) := by
      intro ε
      simp only [vv]
      cases ε m <;> simp
    simp_rw [h2]
    rw [this]
    simp only [f, if_true, Bool.false_eq_true, if_false, μ]
    have := (hba m).ne'
    field_simp
    ring

/-- Coordinatewise form of a real linear relation, given coordinates in a `ℚ`-independent
family. -/
private theorem coord_relation_of_linearIndependent
    {ι : Type*} {k e N d : ℕ} (A : Fin k → ι →₀ ℤ) (B : Fin e → ι →₀ ℤ)
    (G : Fin (N + 1) → ι →₀ ℝ) (r : Fin k → Fin N → ℝ) (s : Fin e → Fin N → ℝ)
    (hG : ∀ (j : Fin N) (P : ι), G j.succ P - G 0 P =
      ∑ i, r i j * (A i P : ℝ) + ∑ l, s l j * (B l P : ℝ))
    (T : Set ℝ) (hGT : ∀ j P, G j P ∈ T) (hrT : ∀ i j, r i j ∈ T) (hsT : ∀ l j, s l j ∈ T)
    (h : Fin d → ℝ) (cv : ℝ → Fin d → ℚ) (hli : LinearIndependent ℚ h)
    (hcvR : ∀ x ∈ T, ∑ m, (cv x m : ℝ) * h m = x) (m : Fin d) (j : Fin N) (P : ι) :
    cv (G j.succ P) m - cv (G 0 P) m =
      ∑ i, cv (r i j) m * (A i P : ℚ) + ∑ l, cv (s l j) m * (B l P : ℚ) := by
  let δ : Fin d → ℚ := fun m => cv (G j.succ P) m - cv (G 0 P) m -
    (∑ i, cv (r i j) m * (A i P : ℚ) + ∑ l, cv (s l j) m * (B l P : ℚ))
  have hδ : ∑ m, δ m • h m = 0 := by
    have key : ∀ m, δ m • h m = (cv (G j.succ P) m : ℝ) * h m - (cv (G 0 P) m : ℝ) * h m -
        (∑ i, ((cv (r i j) m : ℝ) * h m) * (A i P : ℝ) +
          ∑ l, ((cv (s l j) m : ℝ) * h m) * (B l P : ℝ)) := by
      intro m
      simp only [δ, Rat.smul_def]
      push_cast
      rw [sub_mul, sub_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
      congr 2
      · exact Finset.sum_congr rfl fun i _ => by ring
      · exact Finset.sum_congr rfl fun i _ => by ring
    rw [Finset.sum_congr rfl fun m _ => key m]
    have e1 : ∑ m, ∑ i, ((cv (r i j) m : ℝ) * h m) * (A i P : ℝ) =
        ∑ i, r i j * (A i P : ℝ) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hcvR _ (hrT i j)]
    have e2 : ∑ m, ∑ l, ((cv (s l j) m : ℝ) * h m) * (B l P : ℝ) =
        ∑ l, s l j * (B l P : ℝ) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => by rw [← Finset.sum_mul, hcvR _ (hsT l j)]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, e1, e2,
      hcvR _ (hGT _ _), hcvR _ (hGT _ _), hG j P]
    ring
  have := Fintype.linearIndependent_iff.mp hli δ hδ m
  simp only [δ] at this
  linarith

/-- A continuous-coordinate sign condition holds on a neighbourhood of a point. -/
private theorem eventually_sign_sum_eq {ι : Type*} {d : ℕ} (G : ι →₀ ℝ) (c : Fin d → ι → ℝ)
    (h : Fin d → ℝ) (hc : ∀ P, ∑ m, h m * c m P = G P) :
    ∀ᶠ t in 𝓝 h, ∀ P ∈ G.support, SignType.sign (∑ m, t m * c m P) = SignType.sign (G P) := by
  rw [Filter.eventually_all_finset]
  intro P hP
  have hne : G P ≠ 0 := Finsupp.mem_support_iff.mp hP
  have hcont : Continuous fun t : Fin d → ℝ => ∑ m, t m * c m P :=
    continuous_finset_sum _ fun m _ => (continuous_apply m).mul continuous_const
  have hmem : {x : ℝ | SignType.sign x = SignType.sign (G P)} ∈ 𝓝 (G P) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · filter_upwards [Iio_mem_nhds hlt] with x hx
      rw [sign_neg hx, sign_neg hlt]
    · filter_upwards [Ioi_mem_nhds hgt] with x hx
      rw [sign_pos hx, sign_pos hgt]
  exact hcont.continuousAt.preimage_mem_nhds (x := h) (by simpa only [hc] using hmem)

private theorem sum_mul_add_eq {d k e : ℕ} (u : Fin d → ℚ) (ρ : Fin k → Fin d → ℚ)
    (σ : Fin e → Fin d → ℚ) (a : Fin k → ℚ) (b : Fin e → ℚ) :
    ∑ m, u m * (∑ i, ρ i m * a i + ∑ l, σ l m * b l) =
      ∑ i, (∑ m, u m * ρ i m) * a i + ∑ l, (∑ m, u m * σ l m) * b l := by
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring

private theorem sum_weight_mul_sum {K d : ℕ} (w : Fin K → ℝ) (v : Fin K → Fin d → ℚ)
    (h : Fin d → ℝ) (hconv : ∀ m, ∑ κ, w κ * (v κ m : ℝ) = h m) (c : Fin d → ℚ) :
    ∑ κ, w κ * ((∑ m, v κ m * c m : ℚ) : ℝ) = ∑ m, h m * (c m : ℝ) := by
  push_cast
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← hconv m, Finset.sum_mul]
  exact Finset.sum_congr rfl fun κ _ => by ring

/-- The statement of the theorem for an arbitrary index type of prime divisors, written
coefficientwise. -/
private theorem exists_rational_configuration_convex_aux
    {ι : Type*} {k e N : ℕ} (A : Fin k → ι →₀ ℤ) (B : Fin e → ι →₀ ℤ)
    (G : Fin (N + 1) → ι →₀ ℝ) (r : Fin k → Fin N → ℝ) (s : Fin e → Fin N → ℝ)
    (hG : ∀ (j : Fin N) (P : ι), G j.succ P - G 0 P =
      ∑ i, r i j * (A i P : ℝ) + ∑ l, s l j * (B l P : ℝ)) :
    ∃ (K : ℕ) (w : Fin K → ℝ) (C : Fin K → Fin (N + 1) → ι →₀ ℚ)
      (x : Fin K → Fin k → Fin N → ℚ) (y : Fin K → Fin e → Fin N → ℚ),
      (∀ κ, 0 < w κ) ∧ ∑ κ, w κ = 1 ∧
      (∀ κ j P, SignType.sign (C κ j P) = SignType.sign (G j P)) ∧
      (∀ κ (j : Fin N) P, C κ j.succ P - C κ 0 P =
        ∑ i, x κ i j * (A i P : ℚ) + ∑ l, y κ l j * (B l P : ℚ)) ∧
      ∀ j P, ∑ κ, w κ * (C κ j P : ℝ) = G j P := by
  classical
  let T : Set ℝ := ((⋃ j, Set.range (G j)) ∪ Set.range (fun p : Fin k × Fin N => r p.1 p.2)) ∪
    Set.range (fun p : Fin e × Fin N => s p.1 p.2)
  have hTfin : T.Finite :=
    ((Set.finite_iUnion fun j => (G j).finite_range).union (Set.finite_range _)).union
      (Set.finite_range _)
  have hGT : ∀ j P, G j P ∈ T := fun j P => Or.inl (Or.inl (Set.mem_iUnion.2 ⟨j, P, rfl⟩))
  have hrT : ∀ i j, r i j ∈ T := fun i j => Or.inl (Or.inr ⟨(i, j), rfl⟩)
  have hsT : ∀ l j, s l j ∈ T := fun l j => Or.inr ⟨(l, j), rfl⟩
  obtain ⟨d, h, cv, hli, hcv0, hcv⟩ := exists_rat_coordinates T hTfin
  have hcvR : ∀ x ∈ T, ∑ m, (cv x m : ℝ) * h m = x := fun x hx => by
    have := hcv x hx
    simpa [Rat.smul_def] using this
  let g : Fin d → Fin (N + 1) → ι →₀ ℚ := fun m j => (G j).mapRange (fun x => cv x m) (hcv0 m)
  have hg : ∀ m j P, g m j P = cv (G j P) m := fun m j P => by simp [g]
  have hrel : ∀ (m : Fin d) (j : Fin N) (P : ι), g m j.succ P - g m 0 P =
      ∑ i, cv (r i j) m * (A i P : ℚ) + ∑ l, cv (s l j) m * (B l P : ℚ) := fun m j P => by
    rw [hg, hg]
    exact coord_relation_of_linearIndependent A B G r s hG T hGT hrT hsT h cv hli hcvR m j P
  have hF : ∀ j P, ∑ m, h m * (cv (G j P) m : ℝ) = G j P := fun j P =>
    Eq.trans (Finset.sum_congr rfl fun m _ => mul_comm _ _) (hcvR _ (hGT j P))
  have hev : ∀ᶠ t in 𝓝 h, ∀ j, ∀ P ∈ (G j).support,
      SignType.sign (∑ m, t m * (cv (G j P) m : ℝ)) = SignType.sign (G j P) :=
    Filter.eventually_all.2 fun j =>
      eventually_sign_sum_eq (G j) (fun m P => (cv (G j P) m : ℝ)) h (hF j)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨K, w, v, hw, hsum, hclose, hconv⟩ := exists_box_convex h ρ hρ
  have hcoef : ∀ κ j P, (∑ m, v κ m • g m j) P = ∑ m, v κ m * cv (G j P) m := by
    intro κ j P
    simp [hg, Finsupp.finset_sum_apply]
  refine ⟨K, w, fun κ j => ∑ m, v κ m • g m j, fun κ i j => ∑ m, v κ m * cv (r i j) m,
    fun κ l j => ∑ m, v κ m * cv (s l j) m, hw, hsum, ?_, ?_, ?_⟩
  · intro κ j P
    by_cases hP : P ∈ (G j).support
    · have hdist : dist (fun m => (v κ m : ℝ)) h < ρ :=
        (dist_pi_lt_iff hρ).2 fun m => by rw [Real.dist_eq]; exact hclose κ m
      have := hball hdist j P hP
      rw [← sign_ratCast_real, hcoef]
      push_cast
      simpa using this
    · have h0 : G j P = 0 := Finsupp.notMem_support_iff.mp hP
      rw [hcoef, h0]
      simp [hcv0]
  · intro κ j P
    simp only [Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul]
    rw [← Finset.sum_sub_distrib]
    have : ∀ m, v κ m * g m j.succ P - v κ m * g m 0 P = v κ m *
        (∑ i, cv (r i j) m * (A i P : ℚ) + ∑ l, cv (s l j) m * (B l P : ℚ)) := fun m => by
      rw [← mul_sub, hrel]
    rw [Finset.sum_congr rfl fun m _ => this m]
    exact sum_mul_add_eq (v κ) (fun i m => cv (r i j) m) (fun l m => cv (s l j) m)
      (fun i => (A i P : ℚ)) (fun l => (B l P : ℚ))
  · intro j P
    simp only [hcoef]
    exact (sum_weight_mul_sum w v h hconv fun m => cv (G j P) m).trans (hF j P)

/-- A configuration `G⁰, …, Gᴺ` of `ℝ`-divisors with `Gʲ - G⁰ = ∑ᵢ rᵢⱼ div(φᵢ) + ∑ₗ sₗⱼ Lₗ`
(`1 ≤ j ≤ N`, real `rᵢⱼ, sₗⱼ`, integral divisors `Lₗ`) is a convex combination
`Gʲ = ∑_κ λ_κ C^{(κ),j}` (`λ_κ > 0`, `∑_κ λ_κ = 1`) of configurations of `ℚ`-divisors
`C^{(κ),0}, …, C^{(κ),N}` with `C^{(κ),j} - C^{(κ),0} = ∑ᵢ xᵢⱼ div(φᵢ) + ∑ₗ yₗⱼ Lₗ` for rational
`xᵢⱼ, yₗⱼ`, whose coefficient at every prime divisor `P` has the sign of `coeff_P Gʲ`. -/
@[mmp "lem_bpr_rational_configuration_convex"]
public theorem exists_rational_configuration_convex_combination
    {X : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    {k e N : ℕ} (φ : Fin k → (RationalFunctions X)ˣ) (L : Fin e → Divisor X)
    (G : Fin (N + 1) → RDivisor X) (r : Fin k → Fin N → ℝ) (s : Fin e → Fin N → ℝ)
    (hG : ∀ j : Fin N, G j.succ - G 0 =
      ∑ i, r i j • Divisor.toRDivisor (principalDivisor (φ i)) +
        ∑ l, s l j • Divisor.toRDivisor (L l)) :
    ∃ (K : ℕ) (w : Fin K → ℝ) (C : Fin K → Fin (N + 1) → QDivisor X)
      (x : Fin K → Fin k → Fin N → ℚ) (y : Fin K → Fin e → Fin N → ℚ),
      (∀ κ, 0 < w κ) ∧ ∑ κ, w κ = 1 ∧
      (∀ κ j (P : PrimeDivisor X),
        SignType.sign ((C κ j).coeff P) = SignType.sign ((G j).coeff P)) ∧
      (∀ κ (j : Fin N), C κ j.succ - C κ 0 =
        ∑ i, x κ i j • Divisor.toQDivisor (principalDivisor (φ i)) +
          ∑ l, y κ l j • Divisor.toQDivisor (L l)) ∧
      ∀ j, ∑ κ, w κ • QDivisor.toRDivisor (C κ j) = G j := by
  have hR : ∀ (D : Divisor X) (P : PrimeDivisor X), (Divisor.toRDivisor D) P = (D P : ℝ) :=
    fun D P => rfl
  have hQ : ∀ (D : Divisor X) (P : PrimeDivisor X), (Divisor.toQDivisor D) P = (D P : ℚ) :=
    fun D P => rfl
  have hQR : ∀ (D : QDivisor X) (P : PrimeDivisor X), (QDivisor.toRDivisor D) P = (D P : ℝ) :=
    fun D P => rfl
  obtain ⟨K, w, C, x, y, hw, hsum, hsign, hrel, hconv⟩ :=
    exists_rational_configuration_convex_aux (fun i => principalDivisor (φ i)) L G r s
      (fun j P => by
        have := congrArg (fun D : RDivisor X => D P) (hG j)
        simpa [Finsupp.finset_sum_apply, hR] using this)
  refine ⟨K, w, C, x, y, hw, hsum, hsign, ?_, ?_⟩
  · intro κ j
    refine Finsupp.ext fun P => ?_
    have := hrel κ j P
    simpa [Finsupp.finset_sum_apply, hQ] using this
  · intro j
    refine Finsupp.ext fun P => ?_
    have := hconv j P
    simpa [Finsupp.finset_sum_apply, hQR] using this

end MMP.Mori.RDivisor

end
