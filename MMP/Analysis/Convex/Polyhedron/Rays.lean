module
public import MMP.Analysis.Convex.Polyhedron.RationalPolytope
public import MMP.Analysis.Convex.Polyhedron.AffineDimension
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

/-!
# Rays from a point of a rational polytope

For a rational polytope `𝒞 ⊆ ℝ^r` and a point `δ₀ ∈ 𝒞`, the polytope `𝒞` is the union of the
segments joining `δ₀` to the points of finitely many rational polytopes contained in `𝒞`, each of
dimension strictly less than `dim 𝒞`. Precisely, there are finitely many nonempty rational
polytopes `𝒞₁, …, 𝒞ₛ ⊆ 𝒞` (possibly `s = 0`) with `dim 𝒞ₖ < dim 𝒞` such that for every `θ ∈ 𝒞` with
`θ ≠ δ₀` there are `k`, `δ ∈ 𝒞ₖ` and `0 < λ ≤ 1` with `θ - δ₀ = λ • (δ - δ₀)`. Writing `𝒞` as the
set where finitely many rational affine functions `μᵢ` are nonnegative, the `𝒞ₖ` are the faces
`{μᵢ = 0} ∩ 𝒞` for those `μᵢ` that do not vanish identically on `𝒞`.

## Main results

* `IsRationalPolytope.isClosed`: a rational polytope is closed.
* `IsRationalPolytope.inter_ratAffineForm_eq_zero`: cutting a rational polytope by a rational
  affine equation gives a rational polytope.
* `exists_ray_facet`: a ray from a point of a polyhedron leaves it through a facet.
* `IsRationalPolytope.exists_finset_star`: a rational polytope is the union of the segments from
  one of its points to finitely many lower-dimensional rational polytopes contained in it.

## Implementation notes

The family `𝒞₁, …, 𝒞ₛ` is a `Finset` of subsets of `ℝ^r = Fin r → ℝ`, and the dimension is
`BCHM.affineDim ℝ`. The hypothesis in [BCHM] that `𝒞` be nonempty is omitted, since it follows from
`δ₀ ∈ 𝒞`. The point `δ₀` need not be rational.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of log
  general type*][BCHM], Section 3.7
-/

namespace MMP

/-- Rational affine functions are affine along lines. -/
private lemma phi_line {r : ℕ} (f : (Fin r → ℚ) × ℚ) (a b : Fin r → ℝ) (t : ℝ) :
    Fourfold.ratAffineForm f (a + t • (b - a)) =
      Fourfold.ratAffineForm f a +
        t * (Fourfold.ratAffineForm f b - Fourfold.ratAffineForm f a) := by
  have := Fourfold.ratAffineForm_affine f t b a a
  rw [add_comm a (t • (b - a))]
  linarith

/-- The linear part of a rational affine function. -/
private noncomputable def linPart {r : ℕ} (f : (Fin r → ℚ) × ℚ) : (Fin r → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ j, (f.1 j : ℝ) * v j
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

private lemma phi_sub {r : ℕ} (f : (Fin r → ℚ) × ℚ) (x y : Fin r → ℝ) :
    Fourfold.ratAffineForm f x - Fourfold.ratAffineForm f y = linPart f (x - y) := by
  simp [linPart, Fourfold.ratAffineForm, mul_sub, Finset.sum_sub_distrib]

private lemma affineDim_lt_of_facet {r : ℕ} {C D : Set (Fin r → ℝ)} (f : (Fin r → ℚ) × ℚ)
    (hDC : D ⊆ C) (hD : D.Nonempty) (hz : ∀ x ∈ D, Fourfold.ratAffineForm f x = 0)
    (hx : ∃ x ∈ C, Fourfold.ratAffineForm f x ≠ 0) :
    BCHM.affineDim ℝ D < BCHM.affineDim ℝ C := by
  obtain ⟨x₀, hx₀⟩ := hD
  obtain ⟨x, hxC, hxne⟩ := hx
  have hle : vectorSpan ℝ D ≤ vectorSpan ℝ C ⊓ LinearMap.ker (linPart f) := by
    refine le_inf (vectorSpan_mono ℝ hDC) ?_
    rw [vectorSpan_def]
    apply Submodule.span_le.2
    rintro _ ⟨a, ha, b, hb, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, vsub_eq_sub]
    rw [← phi_sub, hz a ha, hz b hb, sub_zero]
  have hlt : vectorSpan ℝ C ⊓ LinearMap.ker (linPart f) < vectorSpan ℝ C := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro h
    have hmem : x - x₀ ∈ vectorSpan ℝ C := vsub_mem_vectorSpan ℝ hxC (hDC hx₀)
    rw [← h] at hmem
    have h2 : linPart f (x - x₀) = 0 := hmem.2
    rw [← phi_sub, hz x₀ hx₀, sub_zero] at h2
    exact hxne h2
  exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_lt hle hlt)

/-- A rational polytope is closed. -/
public lemma IsRationalPolytope.isClosed {r : ℕ} {C : Set (Fin r → ℝ)}
    (hC : IsRationalPolytope C) : IsClosed C := by
  obtain ⟨⟨E, I, rfl⟩, -⟩ := hC
  simp only [Set.setOf_and, Set.setOf_forall]
  refine IsClosed.inter (isClosed_iInter fun f => isClosed_iInter fun _ => ?_)
    (isClosed_iInter fun f => isClosed_iInter fun _ => ?_)
  · exact isClosed_eq (Fourfold.continuous_ratAffineForm f) continuous_const
  · exact isClosed_le continuous_const (Fourfold.continuous_ratAffineForm f)

/-- Cutting a rational polytope by a rational affine equation gives a rational polytope. -/
public lemma IsRationalPolytope.inter_ratAffineForm_eq_zero {r : ℕ} {C : Set (Fin r → ℝ)}
    (hC : IsRationalPolytope C) (f : (Fin r → ℚ) × ℚ) :
    IsRationalPolytope {x | x ∈ C ∧ Fourfold.ratAffineForm f x = 0} := by
  classical
  obtain ⟨⟨E, I, rfl⟩, hCb⟩ := hC
  refine ⟨⟨insert f E, I, ?_⟩, hCb.subset fun x hx => hx.1⟩
  ext x
  simp only [Set.mem_setOf_eq, Finset.mem_insert, forall_eq_or_imp]
  tauto

/-- Along the ray `δ₀ + s • v` leaving a point `δ₀` of a polyhedron `C = {μ ≥ 0, λ = 0}` through
another point `δ₀ + v`, the largest `s` with `δ₀ + s • v ∈ C` is at least `1` and is attained on a
facet `μ = 0` not vanishing identically on `C`. -/
public lemma exists_ray_facet {r : ℕ} {C : Set (Fin r → ℝ)}
    (E I : Finset ((Fin r → ℚ) × ℚ))
    (memC : ∀ x, x ∈ C ↔ (∀ f ∈ E, Fourfold.ratAffineForm f x = 0) ∧
      ∀ f ∈ I, 0 ≤ Fourfold.ratAffineForm f x)
    (hCclosed : IsClosed C) (hCb : Bornology.IsBounded C) {δ₀ v : Fin r → ℝ} (hδ₀ : δ₀ ∈ C)
    (hθ : δ₀ + v ∈ C) (hv0 : v ≠ 0) :
    ∃ s : ℝ, 1 ≤ s ∧ δ₀ + s • v ∈ C ∧ ∃ f ∈ I, (∃ x ∈ C, Fourfold.ratAffineForm f x ≠ 0) ∧
      Fourfold.ratAffineForm f (δ₀ + s • v) = 0 := by
  have hline : ∀ g t, Fourfold.ratAffineForm g (δ₀ + t • v) =
      Fourfold.ratAffineForm g δ₀ +
        t * (Fourfold.ratAffineForm g (δ₀ + v) - Fourfold.ratAffineForm g δ₀) := by
    intro g t
    have := phi_line g δ₀ (δ₀ + v) t
    rwa [add_sub_cancel_left] at this
  have hE : ∀ g ∈ E, ∀ t : ℝ, Fourfold.ratAffineForm g (δ₀ + t • v) = 0 := by
    intro g hg t
    rw [hline, ((memC _).1 hδ₀).1 g hg, ((memC _).1 hθ).1 g hg]
    ring
  have hcont : ∀ g : (Fin r → ℚ) × ℚ,
      Continuous fun t : ℝ => Fourfold.ratAffineForm g (δ₀ + t • v) := fun g =>
    (Fourfold.continuous_ratAffineForm g).comp (by fun_prop)
  let T : Set ℝ := {t | 1 ≤ t ∧ δ₀ + t • v ∈ C}
  have hTclosed : IsClosed T :=
    isClosed_Ici.inter (hCclosed.preimage (by fun_prop))
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hCb
  have hTsub : T ⊆ Set.Icc 1 ((R + ‖δ₀‖) / ‖v‖) := by
    rintro t ⟨ht1, htC⟩
    refine ⟨ht1, ?_⟩
    rw [le_div_iff₀ (norm_pos_iff.2 hv0)]
    have h1 : ‖t • v‖ = t * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have h2 : ‖t • v‖ ≤ ‖δ₀ + t • v‖ + ‖δ₀‖ := by
      calc ‖t • v‖ = ‖(δ₀ + t • v) - δ₀‖ := by rw [add_sub_cancel_left]
        _ ≤ _ := norm_sub_le _ _
    linarith [hR _ htC]
  have hTcomp : IsCompact T := isCompact_Icc.of_isClosed_subset hTclosed hTsub
  have hT1 : (1 : ℝ) ∈ T := ⟨le_rfl, by rwa [one_smul]⟩
  obtain ⟨hts1, htsC⟩ := hTcomp.sSup_mem ⟨1, hT1⟩
  refine ⟨sSup T, hts1, htsC, ?_⟩
  by_contra hcon
  push Not at hcon
  have hev : ∀ f ∈ I, ∀ᶠ t in nhds (sSup T), 0 ≤ Fourfold.ratAffineForm f (δ₀ + t • v) := by
    intro f hf
    by_cases h : ∃ x ∈ C, Fourfold.ratAffineForm f x ≠ 0
    · have h0 : 0 ≤ Fourfold.ratAffineForm f (δ₀ + sSup T • v) := ((memC _).1 htsC).2 f hf
      have h2 : 0 < Fourfold.ratAffineForm f (δ₀ + sSup T • v) :=
        lt_of_le_of_ne h0 (Ne.symm (hcon f hf h))
      exact (continuousAt_const.eventually_lt (hcont f).continuousAt h2).mono
        fun t ht => ht.le
    · push Not at h
      refine Filter.Eventually.of_forall fun t => ?_
      rw [hline, h δ₀ hδ₀, h (δ₀ + v) hθ]
      simp
  obtain ⟨t, hgt, ht⟩ := ((Filter.eventually_all_finset I).2 hev).exists_gt
  have htT : t ∈ T := ⟨by linarith, (memC _).2 ⟨fun g hg => hE g hg t, ht⟩⟩
  linarith [le_csSup hTcomp.bddAbove htT]

/-- **Star decomposition of a rational polytope.** For a rational polytope `C ⊆ ℝ^r` and a point
`δ₀ ∈ C` there is a finite family of nonempty rational polytopes `D ⊆ C` with `dim D < dim C`
such that every `θ ∈ C`, `θ ≠ δ₀`, satisfies `θ - δ₀ = λ • (δ - δ₀)` for some `D` in the family,
`δ ∈ D` and `λ ∈ (0, 1]`. -/
@[mmp "lem_bfm_polytope_star"]
public theorem IsRationalPolytope.exists_finset_star {r : ℕ} {C : Set (Fin r → ℝ)}
    (hC : IsRationalPolytope C) {δ₀ : Fin r → ℝ} (hδ₀ : δ₀ ∈ C) :
    ∃ 𝒮 : Finset (Set (Fin r → ℝ)),
      (∀ D ∈ 𝒮, IsRationalPolytope D ∧ D ⊆ C ∧ D.Nonempty ∧
        BCHM.affineDim ℝ D < BCHM.affineDim ℝ C) ∧
      ∀ θ ∈ C, θ ≠ δ₀ → ∃ D ∈ 𝒮, ∃ δ ∈ D, ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
        θ - δ₀ = t • (δ - δ₀) := by
  classical
  have hCclosed := hC.isClosed
  have facet_poly := hC.inter_ratAffineForm_eq_zero
  obtain ⟨⟨E, I, hCE⟩, hCb⟩ := hC
  have memC : ∀ x, x ∈ C ↔ (∀ f ∈ E, Fourfold.ratAffineForm f x = 0) ∧
      ∀ f ∈ I, 0 ≤ Fourfold.ratAffineForm f x := by
    intro x; rw [hCE]; rfl
  let I' : Finset ((Fin r → ℚ) × ℚ) :=
    I.filter (fun f => ∃ x ∈ C, Fourfold.ratAffineForm f x ≠ 0)
  let facet : (Fin r → ℚ) × ℚ → Set (Fin r → ℝ) :=
    fun f => {x | x ∈ C ∧ Fourfold.ratAffineForm f x = 0}
  refine ⟨(I'.image facet).filter (fun D => D.Nonempty), ?_, ?_⟩
  · intro D hD
    rw [Finset.mem_filter, Finset.mem_image] at hD
    obtain ⟨⟨f, hf, rfl⟩, hne⟩ := hD
    exact ⟨facet_poly f, fun x hx => hx.1, hne,
      affineDim_lt_of_facet f (fun x hx => hx.1) hne (fun x hx => hx.2) (Finset.mem_filter.1 hf).2⟩
  · intro θ hθ hne
    obtain ⟨s, hs1, hsC, f, hfI, hfne, hf0⟩ := exists_ray_facet E I memC hCclosed hCb hδ₀
      (v := θ - δ₀) (by simpa using hθ) (sub_ne_zero.2 hne)
    have hmemδ : δ₀ + s • (θ - δ₀) ∈ facet f := ⟨hsC, hf0⟩
    have hpos : 0 < s := by linarith
    refine ⟨facet f, Finset.mem_filter.2
      ⟨Finset.mem_image.2 ⟨f, Finset.mem_filter.2 ⟨hfI, hfne⟩, rfl⟩, _, hmemδ⟩,
      δ₀ + s • (θ - δ₀), hmemδ, 1 / s, by positivity, (div_le_one hpos).2 hs1, ?_⟩
    rw [add_sub_cancel_left, smul_smul, one_div_mul_cancel hpos.ne', one_smul]

end MMP
