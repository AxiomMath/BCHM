module
public import MMP.Analysis.Convex.Polyhedron.RationalPolytope
public import MMP.Analysis.Convex.Polyhedron.OrthantHull
public import MMP.Analysis.Convex.Polyhedron.SubspaceInRationalHyperplane
public import MMP.NumberTheory.DiophantineApproximation.DensePositiveMultiples

/-!
# Diophantine approximation by rational points of a rational polytope

Let `𝒞 ⊆ ℝ^n` be a rational polytope, `k ≥ 1` an integer, `α > 0` a real number and `v ∈ 𝒞`.
Then `v` is a convex combination `v = ∑ᵢ rᵢ vᵢ`, with all weights `rᵢ > 0`, of finitely many
rational points `vᵢ ∈ 𝒞 ∩ ℚ^n`, each coming with a positive integer `mᵢ` divisible by `k` such
that `(mᵢ / k) vᵢ` is an integral vector and `‖vᵢ - v‖ < α / mᵢ`.

## Main results

* `IsRationalPolytope.exists_diophantine_approx`: every point `v` of a rational polytope is a
  positive convex combination of rational points `vᵢ` of the polytope with `‖vᵢ - v‖ < α / mᵢ`
  and `(mᵢ / k) vᵢ` integral, for positive integers `mᵢ` divisible by `k`.

## Implementation notes

The space `ℝ^n` is `Fin n → ℝ` and `‖·‖` is its sup norm. The `p` points, integers and weights
are families indexed by `Fin p`, with `0 < p`. The integrality condition is stated as
`((mᵢ : ℝ) / k) • vᵢ = z` for an integer vector `z : Fin n → ℤ` cast coordinatewise to `ℝ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Lemma 3.7.7
-/

namespace MMP

/-- A finite family of rationals has a common positive natural denominator. -/
private theorem exists_pos_nat_mul_eq_int {ι : Type*} [Fintype ι] (q : ι → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∀ i, ∃ z : ℤ, (N : ℚ) * q i = z := by
  classical
  refine ⟨∏ i, (q i).den, Finset.prod_pos fun i _ => (q i).den_pos, fun i => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
  refine ⟨(c : ℤ) * (q i).num, ?_⟩
  rw [hc]
  push_cast
  rw [mul_comm ((q i).den : ℚ) (c : ℚ), mul_assoc, Rat.den_mul_eq_num]

/-- For linearly independent rational vectors `eᵢ`, every rational vector `b` of coefficients is
realised by a rational functional `β`: `β ⬝ eᵢ = bᵢ`. -/
private theorem exists_rat_functional {n m : ℕ} {e : Fin m → Fin n → ℚ}
    (hind : LinearIndependent ℚ e) (b : Fin m → ℚ) :
    ∃ β : Fin n → ℚ, ∀ i, ∑ j, β j * e i j = b i := by
  classical
  let Φ : (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ) := Fintype.linearCombination ℚ e
  obtain ⟨Ψ, hΨ⟩ := Φ.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hind.fintypeLinearCombination_injective)
  have hΨe : ∀ i, Ψ (e i) = Pi.single i 1 := by
    intro i
    have h1 : Φ (Pi.single i 1) = e i := by simp [Φ]
    rw [← h1]
    exact LinearMap.congr_fun hΨ (Pi.single i 1)
  have hexp : ∀ i, e i = ∑ j, e i j • (Pi.single j 1 : Fin n → ℚ) := by
    intro i; ext l; simp [Finset.sum_apply, Pi.single_apply]
  have key : ∀ i k, ∑ j, e i j * Ψ (Pi.single j 1) k = (Pi.single i 1 : Fin m → ℚ) k := by
    intro i k
    rw [← hΨe i]
    conv_rhs => rw [hexp i]
    simp [map_sum, Finset.sum_apply]
  refine ⟨fun j => ∑ k, b k * Ψ (Pi.single j 1) k, fun i => ?_⟩
  calc ∑ j, (∑ k, b k * Ψ (Pi.single j 1) k) * e i j
      = ∑ k, b k * ∑ j, e i j * Ψ (Pi.single j 1) k := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    _ = b i := by
        simp only [key]
        simp [Pi.single_apply]

/-- If `v = p + ∑ tᵢ eᵢ` lies in the smallest rational affine subspace
`{p + ∑ sᵢ eᵢ}` and this subspace is minimal, then `t` lies in no proper rational affine
subspace of `ℝ^m`. -/
private theorem eq_univ_of_isRationalAffineSubspace {n m : ℕ} {p : Fin n → ℚ}
    {e : Fin m → Fin n → ℚ} (hind : LinearIndependent ℚ e) {v : Fin n → ℝ} {t : Fin m → ℝ}
    (hvt : v = fun j => (p j : ℝ) + ∑ i, t i * (e i j : ℝ))
    (hmin : ∀ f : (Fin n → ℚ) × ℚ, Fourfold.ratAffineForm f v = 0 → ∀ s : Fin m → ℝ,
      Fourfold.ratAffineForm f (fun j => (p j : ℝ) + ∑ i, s i * (e i j : ℝ)) = 0)
    (V : Set (Fin m → ℝ)) (hV : BCHM.IsRationalAffineSubspace V) (htV : t ∈ V) :
    V = Set.univ := by
  by_contra hne
  obtain ⟨q, d₀, d, rfl⟩ := hV
  obtain ⟨b, hb0, hb⟩ := BCHM.exists_ne_zero_forall_dotProduct_add_sum_smul_eq d₀ d hne
  obtain ⟨u, hu⟩ := htV
  have hbt : (fun j => (b j : ℝ)) ⬝ᵥ t = (fun j => (b j : ℝ)) ⬝ᵥ (fun j => (d₀ j : ℝ)) := by
    rw [← hu]; exact hb u
  obtain ⟨β, hβ⟩ := exists_rat_functional hind b
  set cq : ℚ := ∑ j, b j * d₀ j with hcq
  have hc : (fun j => (b j : ℝ)) ⬝ᵥ (fun j => (d₀ j : ℝ)) = (cq : ℝ) := by
    simp [hcq, dotProduct]
  let f : (Fin n → ℚ) × ℚ := (β, -(∑ j, β j * p j) - cq)
  have hform : ∀ s : Fin m → ℝ,
      Fourfold.ratAffineForm f (fun j => (p j : ℝ) + ∑ i, s i * (e i j : ℝ)) =
        (∑ j, (b j : ℝ) * s j) - cq := by
    intro s
    have hβ' : ∀ i, ∑ j, (β j : ℝ) * (e i j : ℝ) = (b i : ℝ) := fun i => by
      exact_mod_cast hβ i
    simp only [Fourfold.ratAffineForm, f]
    push_cast
    have : ∑ j, (β j : ℝ) * ((p j : ℝ) + ∑ i, s i * (e i j : ℝ)) =
        ∑ j, (β j : ℝ) * p j + ∑ i, s i * ∑ j, (β j : ℝ) * (e i j : ℝ) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    simp only [hβ']
    have : ∑ i, s i * (b i : ℝ) = ∑ j, (b j : ℝ) * s j :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [this]
    ring
  have h0 : ∀ s : Fin m → ℝ, (∑ j, (b j : ℝ) * s j) = cq := by
    intro s
    have h1 := hmin f (by
      rw [hvt, hform t]
      have : ∑ j, (b j : ℝ) * t j = (fun j => (b j : ℝ)) ⬝ᵥ t := rfl
      rw [this, hbt, hc]
      ring) s
    rw [hform s] at h1
    linarith
  have hcq0 : (cq : ℝ) = 0 := by
    have := h0 0
    simpa using this.symm
  have hbb := h0 (fun j => (b j : ℝ))
  rw [hcq0] at hbb
  apply hb0
  funext j
  have h2 : ∑ j, (b j : ℝ) * (b j : ℝ) = 0 := hbb
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (b j : ℝ))).1 h2 j
    (Finset.mem_univ j)
  simpa using mul_self_eq_zero.1 h3

/-- If `t ∈ ℝ^m` lies in no proper rational affine subspace, then for every `y` and
`θ > 0` there are `M ≥ 1` and an integer vector `c` with `|M tⱼ + cⱼ - yⱼ| < θ` for all `j`. -/
private theorem exists_nat_int_approx {m : ℕ} {t : Fin m → ℝ}
    (ht : ∀ V : Set (Fin m → ℝ), BCHM.IsRationalAffineSubspace V → t ∈ V → V = Set.univ)
    (y : Fin m → ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ (M : ℕ) (c : Fin m → ℤ), 0 < M ∧ ∀ j, |(M : ℝ) * t j + c j - y j| < θ := by
  classical
  have hlin : LinearIndependent ℚ (fun i : Fin m => (Pi.single i 1 : Fin m → ℚ)) :=
    Pi.linearIndependent_single_one (Fin m) ℚ
  have hD := BCHM.dense_setOf_pos_zsmul_add_sum_zsmul ht hlin
  obtain ⟨x, hxb, M, hM, c, rfl⟩ := Metric.dense_iff.1 hD y θ hθ
  refine ⟨M.toNat, c, by omega, fun j => ?_⟩
  have h1 := (dist_pi_lt_iff hθ).1 (Metric.mem_ball.1 hxb) j
  rw [Real.dist_eq] at h1
  have h2 : ((M.toNat : ℕ) : ℝ) = (M : ℝ) := by
    have : ((M.toNat : ℤ)) = M := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  rw [h2]
  have h3 : ((M : ℝ) • t + ∑ i, (c i : ℝ) • fun j => (((Pi.single i 1 : Fin m → ℚ) j : ℚ) : ℝ)) j
      = (M : ℝ) * t j + c j := by
    simp [Finset.sum_apply, Pi.single_apply, apply_ite ((↑) : ℚ → ℝ), mul_ite]
  rwa [h3] at h1

/-- For a point `t` in no proper rational affine subspace and every orthant `I`
there is a rational point `s = -c / M` within `β₀ / M` of `t`, lying strictly on the side of `t`
prescribed by `I`. -/
private theorem exists_orthant_point {m : ℕ} {t : Fin m → ℝ}
    (ht : ∀ V : Set (Fin m → ℝ), BCHM.IsRationalAffineSubspace V → t ∈ V → V = Set.univ)
    {β₀ : ℝ} (hβ : 0 < β₀) (I : Finset (Fin m)) :
    ∃ (M : ℕ) (c : Fin m → ℤ), 0 < M ∧
      (∀ j ∈ I, -(c j : ℝ) / M < t j) ∧ (∀ j ∉ I, t j < -(c j : ℝ) / M) ∧
      ∀ j, |-(c j : ℝ) / M - t j| < β₀ / M := by
  classical
  obtain ⟨M, c, hM, h⟩ := exists_nat_int_approx ht
    (fun j => if j ∈ I then β₀ / 2 else -(β₀ / 2)) (half_pos hβ)
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hdiff : ∀ j, -(c j : ℝ) / M - t j = -((M : ℝ) * t j + c j) / M := by
    intro j; field_simp; ring
  refine ⟨M, c, hM, fun j hj => ?_, fun j hj => ?_, fun j => ?_⟩
  · have h1 := h j
    rw [if_pos hj, abs_lt] at h1
    have h2 : -(c j : ℝ) / M - t j < 0 := by
      rw [hdiff]; exact div_neg_of_neg_of_pos (by linarith [h1.1]) hMr
    linarith
  · have h1 := h j
    rw [if_neg hj, abs_lt] at h1
    have h2 : 0 < -(c j : ℝ) / M - t j := by
      rw [hdiff]; exact div_pos (by linarith [h1.2]) hMr
    linarith
  · have h1 := h j
    rw [hdiff, abs_div, abs_neg, abs_of_pos hMr]
    apply div_lt_div_of_pos_right _ hMr
    by_cases hj : j ∈ I
    · rw [if_pos hj, abs_lt] at h1
      rw [abs_lt]; constructor <;> linarith [h1.1, h1.2]
    · rw [if_neg hj, abs_lt] at h1
      rw [abs_lt]; constructor <;> linarith [h1.1, h1.2]

/-- The coordinate functions `s ↦ p + ∑ sᵢ eᵢ` are Lipschitz. -/
private theorem exists_lipschitz_affine {n m : ℕ} (p : Fin n → ℚ) (e : Fin m → Fin n → ℚ) :
    ∃ K : ℝ, 0 < K ∧ ∀ s s' : Fin m → ℝ,
      ‖(fun j => (p j : ℝ) + ∑ i, s i * (e i j : ℝ)) -
          fun j => (p j : ℝ) + ∑ i, s' i * (e i j : ℝ)‖ ≤ K * ‖s - s'‖ := by
  let Λ : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) :=
    LinearMap.toContinuousLinearMap (Fintype.linearCombination ℝ (fun i j => (e i j : ℝ)))
  have hΛ : ∀ s, Λ s = fun j => ∑ i, s i * (e i j : ℝ) := by
    intro s
    ext j
    simp [Λ, Fintype.linearCombination_apply, Finset.sum_apply]
  refine ⟨‖Λ‖ + 1, by positivity, fun s s' => ?_⟩
  have h : ((fun j => (p j : ℝ) + ∑ i, s i * (e i j : ℝ)) -
      fun j => (p j : ℝ) + ∑ i, s' i * (e i j : ℝ)) = Λ (s - s') := by
    ext j
    simp [hΛ, sub_mul, Finset.sum_sub_distrib]
  rw [h]
  calc ‖Λ (s - s')‖ ≤ ‖Λ‖ * ‖s - s'‖ := Λ.le_opNorm _
    _ ≤ (‖Λ‖ + 1) * ‖s - s'‖ := by nlinarith [norm_nonneg (s - s')]

/-- A point `p + ∑ (-cᵢ/M) eᵢ` with `Np * p` and `Ne * eᵢ` integral becomes integral after
multiplication by `(k * Np * Ne * M) / k`. -/
private theorem exists_int_smul_affine {n m : ℕ} {p : Fin n → ℚ} {e : Fin m → Fin n → ℚ}
    {Np Ne : ℕ} {zp : Fin n → ℤ} {ze : Fin m × Fin n → ℤ}
    (hzp : ∀ j, (Np : ℚ) * p j = zp j) (hze : ∀ x : Fin m × Fin n, (Ne : ℚ) * e x.1 x.2 = ze x)
    {k : ℕ} (hk : 0 < k) {M : ℕ} (hM : 0 < M) (c : Fin m → ℤ) :
    ∃ z : Fin n → ℤ, (((k * (Np * Ne) * M : ℕ) : ℝ) / k) •
      (fun j => (p j : ℝ) + ∑ i, (-(c i : ℝ) / M) * (e i j : ℝ)) = fun j => (z j : ℝ) := by
  refine ⟨fun j => (M : ℤ) * Ne * zp j - Np * ∑ i, c i * ze (i, j), ?_⟩
  funext j
  have hp : (Np : ℝ) * p j = zp j := by exact_mod_cast hzp j
  have he : ∀ i, (Ne : ℝ) * e i j = ze (i, j) := fun i => by exact_mod_cast hze (i, j)
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast
  rw [← hp]
  simp_rw [← he]
  have e1 : (k : ℝ) * (Np * Ne) * M / k = Np * Ne * M := by field_simp
  rw [e1, mul_add, Finset.mul_sum]
  have e2 : ∑ i, (Np : ℝ) * Ne * M * (-(c i : ℝ) / M * e i j) =
      -∑ i, (Np : ℝ) * ((c i : ℝ) * (Ne * e i j)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  rw [e2, sub_eq_add_neg, ← Finset.mul_sum]
  ring

/-- Reindexing a sum over a finset by `Fin 𝓘.card`. -/
private theorem sum_equiv_coe {ι M : Type*} [AddCommMonoid M] {𝓘 : Finset ι}
    (σ : Fin 𝓘.card ≃ 𝓘) (g : ι → M) : ∑ i, g (σ i) = ∑ I ∈ 𝓘, g I := by
  rw [Fintype.sum_equiv σ (fun i => g (σ i)) (fun I : 𝓘 => g I) (fun _ => rfl)]
  exact Finset.sum_coe_sort 𝓘 g

/-- Convex combinations commute with the affine parametrisation `s ↦ p + ∑ sᵢ eᵢ`. -/
private theorem sum_smul_affine {ι : Type*} {n m : ℕ} (p : Fin n → ℚ) (e : Fin m → Fin n → ℚ)
    (𝓘 : Finset ι) (w : ι → ℝ) (s : ι → Fin m → ℝ) (t : Fin m → ℝ)
    (hsum : ∑ I ∈ 𝓘, w I = 1) (hcomb : ∑ I ∈ 𝓘, w I • s I = t) :
    ∑ I ∈ 𝓘, w I • (fun j => (p j : ℝ) + ∑ i, s I i * (e i j : ℝ)) =
      fun j => (p j : ℝ) + ∑ i, t i * (e i j : ℝ) := by
  have hj : ∀ i, ∑ I ∈ 𝓘, w I * s I i = t i := fun i => by
    have := congrFun hcomb i
    simpa [Finset.sum_apply] using this
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have key : ∑ I ∈ 𝓘, w I * ((p j : ℝ) + ∑ i, s I i * (e i j : ℝ)) =
      (∑ I ∈ 𝓘, w I) * p j + ∑ i, (∑ I ∈ 𝓘, w I * s I i) * (e i j : ℝ) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun I _ => by ring
  rw [key, hsum]
  simp only [hj, one_mul]

/-- A point `v` of a rational polytope `C` has a chart `s ↦ p + ∑ sᵢ eᵢ` of its rational affine
hull, in which `v` corresponds to a point `t` lying in no proper rational affine subspace and a
ball around `t` is mapped into `C`. -/
private theorem exists_affine_chart {n : ℕ} {C : Set (Fin n → ℝ)} (hC : IsRationalPolytope C)
    {v : Fin n → ℝ} (hv : v ∈ C) :
    ∃ (m : ℕ) (p : Fin n → ℚ) (e : Fin m → Fin n → ℚ) (t : Fin m → ℝ) (ρ : ℝ), 0 < ρ ∧
      (∀ V : Set (Fin m → ℝ), BCHM.IsRationalAffineSubspace V → t ∈ V → V = Set.univ) ∧
      (fun j => (p j : ℝ) + ∑ i, t i * (e i j : ℝ)) = v ∧
      ∀ s : Fin m → ℝ, ‖s - t‖ < ρ → (fun j => (p j : ℝ) + ∑ i, s i * (e i j : ℝ)) ∈ C := by
  classical
  obtain ⟨m, p, e, hind, hpW, hchar⟩ := Fourfold.exists_rational_frame v
  obtain ⟨t, htv⟩ := (hchar v).1 (Fourfold.self_mem_rationalAffineHull v)
  set φ : (Fin m → ℝ) → (Fin n → ℝ) := fun s j => (p j : ℝ) + ∑ i, s i * (e i j : ℝ) with hφ
  have hφW : ∀ s, φ s ∈ Fourfold.rationalAffineHull v := fun s => (hchar _).2 ⟨s, rfl⟩
  have hφc : Continuous φ := by
    refine continuous_pi fun j => ?_
    simp only [hφ]
    fun_prop
  have ht' : φ t = v := htv.symm
  have hNn := Fourfold.mem_nhdsWithin_rationalAffineHull hC.1 hv
  have hpre : φ ⁻¹' C ∈ nhds t :=
    tendsto_nhdsWithin_iff.2 ⟨ht' ▸ hφc.tendsto t, Filter.Eventually.of_forall hφW⟩ hNn
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hpre
  refine ⟨m, p, e, t, ρ, hρ, fun V hV htV => eq_univ_of_isRationalAffineSubspace hind htv
    (fun f hf s => hφW s f hf) V hV htV, ht', fun s hs => ?_⟩
  have hs' : s ∈ Metric.ball t ρ := by rwa [Metric.mem_ball, dist_eq_norm]
  exact hball hs'

/-- Around a chart point `t` in no proper rational affine subspace, every open orthant contains
a rational point `s` of the chart whose image in `C` is within `α / μ` of `v` and becomes integral
after multiplication by `μ / k`, for some positive `μ` divisible by `k`. -/
private theorem exists_orthant_approx {n m : ℕ} {C : Set (Fin n → ℝ)} {p : Fin n → ℚ}
    {e : Fin m → Fin n → ℚ} {t : Fin m → ℝ} {v : Fin n → ℝ}
    (ht : ∀ V : Set (Fin m → ℝ), BCHM.IsRationalAffineSubspace V → t ∈ V → V = Set.univ)
    (htv : (fun j => (p j : ℝ) + ∑ i, t i * (e i j : ℝ)) = v) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ∀ s : Fin m → ℝ, ‖s - t‖ < ρ → (fun j => (p j : ℝ) + ∑ i, s i * (e i j : ℝ)) ∈ C)
    {k : ℕ} (hk : 0 < k) {α : ℝ} (hα : 0 < α) (I : Finset (Fin m)) :
    ∃ (s : Fin m → ℝ) (μ : ℕ), (∀ j ∈ I, s j < t j) ∧ (∀ j ∉ I, t j < s j) ∧
      (fun j => (p j : ℝ) + ∑ i, s i * (e i j : ℝ)) ∈ C ∧
      (∀ j, (p j : ℝ) + ∑ i, s i * (e i j : ℝ) ∈ Set.range ((↑) : ℚ → ℝ)) ∧
      (0 < μ ∧ k ∣ μ) ∧
      ‖(fun j => (p j : ℝ) + ∑ i, s i * (e i j : ℝ)) - v‖ < α / μ ∧
      ∃ z : Fin n → ℤ, ((μ : ℝ) / k) • (fun j => (p j : ℝ) + ∑ i, s i * (e i j : ℝ)) =
        fun j => (z j : ℝ) := by
  classical
  obtain ⟨Np, hNp, hNpz⟩ := exists_pos_nat_mul_eq_int p
  obtain ⟨Ne, hNe, hNez⟩ := exists_pos_nat_mul_eq_int (fun x : Fin m × Fin n => e x.1 x.2)
  choose zp hzp using hNpz
  choose ze hze using hNez
  obtain ⟨K, hK, hbound⟩ := exists_lipschitz_affine p e
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hNpR : (0 : ℝ) < Np := by exact_mod_cast hNp
  have hNeR : (0 : ℝ) < Ne := by exact_mod_cast hNe
  obtain ⟨β₀, hβ, hβK, hβρ⟩ : ∃ β₀ : ℝ, 0 < β₀ ∧ β₀ ≤ α / (k * (Np * Ne) * K) ∧ β₀ ≤ ρ :=
    ⟨min ρ (α / (k * (Np * Ne) * K)), lt_min hρ (div_pos hα (by positivity)),
      min_le_right _ _, min_le_left _ _⟩
  obtain ⟨M, c, hM, hlt, hgt, habs⟩ := exists_orthant_point ht hβ I
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  set s : Fin m → ℝ := fun j => -(c j : ℝ) / M with hsdef
  have hsnorm : ‖s - t‖ < β₀ / M := by
    rw [pi_norm_lt_iff (div_pos hβ hMR)]
    intro j
    rw [Real.norm_eq_abs]
    exact habs j
  have hMge : β₀ / M ≤ β₀ := div_le_self hβ.le (Nat.one_le_cast.2 hM)
  refine ⟨s, k * (Np * Ne) * M, hlt, hgt, hball _ (hsnorm.trans_le (hMge.trans hβρ)),
    fun j => ?_, ⟨Nat.mul_pos (Nat.mul_pos hk (Nat.mul_pos hNp hNe)) hM,
      dvd_mul_of_dvd_left (dvd_mul_right _ _) _⟩, ?_, exists_int_smul_affine hzp hze hk hM c⟩
  · refine ⟨p j + ∑ i, (-(c i : ℚ) / (M : ℚ)) * e i j, ?_⟩
    simp [hsdef]
  · rw [← htv]
    refine (hbound s t).trans_lt ?_
    have := hkR.ne'
    have := hNpR.ne'
    have := hNeR.ne'
    have := hMR.ne'
    have := hK.ne'
    calc K * ‖s - t‖ < K * (β₀ / M) := mul_lt_mul_of_pos_left hsnorm hK
      _ ≤ K * (α / (k * (Np * Ne) * K) / M) := by gcongr
      _ = α / ((k * (Np * Ne) * M : ℕ) : ℝ) := by
        push_cast
        field_simp

/-- **Diophantine approximation in a rational polytope** (BCHM, Lemma 3.7.7). Every point `v` of
a rational polytope `C ⊆ ℝ^n` is a convex combination `v = ∑ᵢ rᵢ xᵢ` with positive weights of
rational points `xᵢ ∈ C`, together with positive integers `mᵢ` divisible by `k` such that
`‖xᵢ - v‖ < α / mᵢ` and `(mᵢ / k) • xᵢ` is an integer vector. -/
@[mmp "lem_bcv_diophantine"]
public theorem IsRationalPolytope.exists_diophantine_approx {n : ℕ} {C : Set (Fin n → ℝ)}
    (hC : IsRationalPolytope C) {k : ℕ} (hk : 0 < k) {α : ℝ} (hα : 0 < α)
    {v : Fin n → ℝ} (hv : v ∈ C) :
    ∃ (p : ℕ) (x : Fin p → Fin n → ℝ) (m : Fin p → ℕ) (r : Fin p → ℝ),
      0 < p ∧
      (∀ i, x i ∈ C) ∧
      (∀ i j, x i j ∈ Set.range ((↑) : ℚ → ℝ)) ∧
      (∀ i, 0 < m i ∧ k ∣ m i) ∧
      (∀ i, 0 < r i) ∧
      ∑ i, r i = 1 ∧
      ∑ i, r i • x i = v ∧
      (∀ i, ‖x i - v‖ < α / m i) ∧
      ∀ i, ∃ z : Fin n → ℤ, ((m i : ℝ) / k) • x i = fun j => (z j : ℝ) := by
  classical
  obtain ⟨d, q, e, t, ρ, hρ, ht, htv, hball⟩ := exists_affine_chart hC hv
  choose s μ hlt hgt hxC hxrat hμ hdist hint using fun I =>
    exists_orthant_approx ht htv hρ hball hk hα I
  obtain ⟨𝓘, ρw, hne, hpos, hsum, hcomb⟩ :=
    exists_finset_pos_sum_eq_one_sum_smul_eq_of_orthant t s hlt hgt
  let σ : Fin 𝓘.card ≃ 𝓘 := (Fintype.equivFinOfCardEq (Fintype.card_coe 𝓘)).symm
  exact ⟨𝓘.card, fun i => fun j => (q j : ℝ) + ∑ l, s (σ i) l * (e l j : ℝ), fun i => μ (σ i),
    fun i => ρw (σ i), Finset.card_pos.2 hne, fun i => hxC _, fun i j => hxrat _ j,
    fun i => hμ _, fun i => hpos _ (σ i).2, (sum_equiv_coe σ ρw).trans hsum,
    (sum_equiv_coe σ fun I => ρw I • fun j => (q j : ℝ) + ∑ l, s I l * (e l j : ℝ)).trans
      ((sum_smul_affine q e 𝓘 ρw s t hsum hcomb).trans htv),
    fun i => hdist _, fun i => hint _⟩

end MMP
