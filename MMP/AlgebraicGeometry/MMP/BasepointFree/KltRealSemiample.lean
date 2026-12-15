module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Positivity.Ample.SemiampleOver
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleNumericalInvariance
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.KltOpen
public import MMP.AlgebraicGeometry.Intersection.LinearEquivalenceNumerical
public import MMP.AlgebraicGeometry.Positivity.RelativeNefPlusAmple
public import MMP.AlgebraicGeometry.Singularities.RationalKltPerturbationAmple
public import MMP.AlgebraicGeometry.Positivity.Big.BigAmplePlusEffective
public import MMP.AlgebraicGeometry.MMP.BasepointFree.RealBasepointFree
public import MMP.AlgebraicGeometry.MMP.ConeTheorem.RelativeConeTheoremFinite
public import MMP.AlgebraicGeometry.Positivity.Kleiman.RelativeReal
public import MMP.AlgebraicGeometry.Positivity.FreeDivisorSteinFactorization
public import MMP.AlgebraicGeometry.MMP.Contraction.CurveFactorization
public import MMP.AlgebraicGeometry.MMP.Fourfold.ElementaryAlgebra
public import MMP.AlgebraicGeometry.MMP.Abundance.FiniteRepresentationGeneration
public import MMP.AlgebraicGeometry.MMP.Fourfold.RelativeCurveFormDegree
public import MMP.AlgebraicGeometry.Intersection.CartierCurveDegree
public import MMP.AlgebraicGeometry.Singularities.KollarMoriDiscrepancyReal

/-!
# Semiampleness of relatively nef `ℝ`-divisors on klt pairs

Let `X` and `U` be normal complex projective varieties, `π : X ⟶ U` a projective morphism, `K` a
canonical divisor of `X` and `Δ` an `ℝ`-divisor on `X` such that the pair `(X, Δ)` is Kawamata
log terminal. Let `D` be an `ℝ`-Cartier divisor on `X` that is nef over `U`, and suppose that for
some real number `a > 0` the divisor `a • D - (K + Δ)` is nef and big over `U`. Then `D` is
semiample over `U`.

## Main results

* `Flips.IsKawamataLogTerminal.isSemiampleOver`: if `(X, Δ)` is klt, `D` is nef over `U`
  and `a • D - (K + Δ)` is nef and big over `U` for some `a > 0`, then `D` is semiample over `U`.

## Implementation notes

The varieties `X` and `U` are schemes in `Scheme.{0}` with structure morphisms
`sX : X ⟶ Spec ℂ` and `sU : U ⟶ Spec ℂ`, and the projectivity of `π` is the hypothesis
`Mori.IsProjectiveSetting ℂ sX sU π`. The klt condition `Flips.IsKawamataLogTerminal sX n K Δ`
takes the dimension `n` of `X` and the canonical divisor `K` as explicit data. Nefness over `U`
is `Flips.IsRelativelyNef`, which includes a presentation of the divisor as a real linear
combination of Cartier divisors, so it contains the `ℝ`-Cartier hypothesis on `D`. Bigness over
`U` is `Mori.RDivisor.IsBigOver` and semiampleness over `U` is `Mori.RDivisor.IsSemiampleOver`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, Theorem 3.9.1][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

section Numerics

open MMP.Fourfold

private theorem vertex_weights {q : ℕ} (α β t : Fin q → ℝ)
    (h : ∀ i, α i < β i ∧ α i ≤ t i ∧ t i ≤ β i) :
    ∃ w : (Fin q → Bool) → ℝ, (∀ ε, 0 ≤ w ε) ∧ ∑ ε, w ε = 1 ∧
      ∀ i, ∑ ε, w ε * (if ε i then β i else α i) = t i := by
  classical
  set lam : Fin q → ℝ := fun i => (β i - t i) / (β i - α i) with hlam
  have hl0 : ∀ i, 0 ≤ lam i := fun i =>
    div_nonneg (by linarith [(h i).2.2]) (by linarith [(h i).1])
  have hl1 : ∀ i, 0 ≤ 1 - lam i := fun i => by
    have : lam i ≤ 1 := by
      rw [hlam]; dsimp only
      rw [div_le_one (by linarith [(h i).1])]; linarith [(h i).2.1]
    linarith
  let f : Fin q → Bool → ℝ := fun i b => if b then 1 - lam i else lam i
  have hf0 : ∀ i b, 0 ≤ f i b := fun i b => by cases b <;> simp [f, hl0, hl1]
  have hfs : ∀ i, ∑ b : Bool, f i b = 1 := fun i => by simp [f, Fintype.sum_bool]
  refine ⟨fun ε => ∏ i, f i (ε i), fun ε => Finset.prod_nonneg fun i _ => hf0 i _, ?_,
    fun i => ?_⟩
  · have := Finset.prod_univ_sum (fun i => (Finset.univ : Finset Bool)) f
    rw [Fintype.piFinset_univ] at this
    simp only [hfs, Finset.prod_const_one] at this
    exact this.symm
  · let g : Fin q → Bool → ℝ := fun k b =>
      if k = i then f k b * (if b then β i else α i) else f k b
    have h1 : ∀ ε : Fin q → Bool,
        (∏ k, f k (ε k)) * (if ε i then β i else α i) = ∏ k, g k (ε k) := by
      intro ε
      rw [← Finset.mul_prod_erase Finset.univ (fun k => f k (ε k)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun k => g k (ε k)) (Finset.mem_univ i)]
      have : ∏ k ∈ Finset.univ.erase i, g k (ε k) = ∏ k ∈ Finset.univ.erase i, f k (ε k) :=
        Finset.prod_congr rfl fun k hk => by simp [g, Finset.ne_of_mem_erase hk]
      rw [this]; simp [g]; ring_nf
    simp_rw [h1]
    have := Finset.prod_univ_sum (fun i => (Finset.univ : Finset Bool)) g
    rw [Fintype.piFinset_univ] at this
    rw [← this]
    rw [← Finset.mul_prod_erase Finset.univ (fun k => ∑ b : Bool, g k b) (Finset.mem_univ i)]
    have h2 : ∏ k ∈ Finset.univ.erase i, ∑ b : Bool, g k b = 1 := by
      refine Finset.prod_eq_one fun k hk => ?_
      have := hfs k
      simp only [g, if_neg (Finset.ne_of_mem_erase hk)]
      exact this
    rw [h2, mul_one]
    simp only [g, if_true, Fintype.sum_bool, f, Bool.false_eq_true, if_false]
    simp only [hlam]
    have : β i - α i ≠ 0 := by linarith [(h i).1]
    field_simp
    ring

/-- A point of a rational polyhedron is a convex combination of rational points of the polyhedron
lying in the smallest rational affine subspace through it. -/
private theorem exists_rat_convex_combination {r : ℕ} {N : Set (Fin r → ℝ)}
    (hN : IsRationalPolyhedron N) {d : Fin r → ℝ} (hd : d ∈ N) :
    ∃ (q : ℕ) (w : (Fin q → Bool) → ℝ) (c : (Fin q → Bool) → Fin r → ℚ),
      (∀ ε, 0 ≤ w ε) ∧ ∑ ε, w ε = 1 ∧
      (∀ ε, (fun j => (c ε j : ℝ)) ∈ N ∩ (rationalAffineHull d : Set (Fin r → ℝ))) ∧
      ∀ j, ∑ ε, w ε * (c ε j : ℝ) = d j := by
  obtain ⟨-, Q, ⟨q, p, e, a, b, -, hab, rfl⟩, hQN, hdQ, -⟩ := rational_hull_neighborhood hN hd
  have hdQ' := intrinsicInterior_subset hdQ
  obtain ⟨s, hs, hsd⟩ := hdQ'
  obtain ⟨w, hw0, hw1, hwv⟩ := vertex_weights (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) s
    (fun i => ⟨by exact_mod_cast hab i, (hs i).1, (hs i).2⟩)
  let v : (Fin q → Bool) → Fin q → ℚ := fun ε i => if ε i then b i else a i
  have hv : ∀ ε i, ((v ε i : ℚ) : ℝ) = if ε i then (b i : ℝ) else (a i : ℝ) := fun ε i => by
    cases h : ε i <;> simp [v, h]
  let c : (Fin q → Bool) → Fin r → ℚ := fun ε j => p j + ∑ i, v ε i * e i j
  have hc : ∀ ε j, (c ε j : ℝ) = p j + ∑ i, (v ε i : ℝ) * e i j := fun ε j => by
    simp [c]
  refine ⟨q, w, c, hw0, hw1, fun ε => ?_, fun j => ?_⟩
  · refine hQN ⟨fun i => (v ε i : ℝ), fun i => ?_, ?_⟩
    · show (a i : ℝ) ≤ (v ε i : ℝ) ∧ (v ε i : ℝ) ≤ (b i : ℝ)
      rw [hv]; cases ε i <;> simp [(hab i).le]
    · funext j; exact hc ε j
  · simp_rw [hc, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul, Finset.mul_sum]
    rw [hsd]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [← mul_assoc, ← Finset.sum_mul, hv]
    rw [hwv]

/-- The linear-algebra core of the passage from a real nef divisor to nearby rational ones with
the same zero face. -/
private theorem face_core {V : Type*} [AddCommGroup V] [Module ℝ V] {s : ℕ}
    (φ : Fin s → V →ₗ[ℝ] ℝ) (d : Fin s → ℝ) (P : V →ₗ[ℝ] ℝ) {ι : Type*} [Fintype ι]
    (g : ι → V) (N : Set V)
    (hdec : ∀ z ∈ N, ∃ z0 ∈ N, 0 ≤ P z0 ∧ ∃ a : ι → ℝ, (∀ j, 0 ≤ a j) ∧
      z = z0 + ∑ j, a j • g j)
    {δ : ℝ} (hδ : 0 < δ)
    (hpos : ∀ c : Fin s → ℝ, (∀ i, |c i - d i| < δ) → ∀ z ∈ N, z ≠ 0 →
      0 < ∑ i, c i * φ i z - P z)
    (hnef : ∀ j, 0 ≤ ∑ i, d i * φ i (g j)) :
    ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ ∧ ∀ c : Fin s → ℝ, (∀ i, |c i - d i| < δ') →
      (∀ j, ∑ i, d i * φ i (g j) = 0 → ∑ i, c i * φ i (g j) = 0) →
      ∀ z ∈ N, 0 ≤ ∑ i, c i * φ i z ∧
        (∑ i, c i * φ i z = 0 ↔ ∑ i, d i * φ i z = 0) := by
  classical
  have hev : ∀ᶠ c in nhds d, ∀ j, 0 < ∑ i, d i * φ i (g j) → 0 < ∑ i, c i * φ i (g j) := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : 0 < ∑ i, d i * φ i (g j)
    · have hc : Continuous fun c : Fin s → ℝ => ∑ i, c i * φ i (g j) := by fun_prop
      exact (hc.continuousAt.eventually (lt_mem_nhds hj)).mono fun c hc _ => hc
    · exact Filter.Eventually.of_forall fun c h => absurd h hj
  obtain ⟨ε, hε, hεball⟩ := Metric.eventually_nhds_iff.1 hev
  have key : ∀ e : Fin s → ℝ, (∀ i, |e i - d i| < δ) →
      (∀ j, 0 ≤ ∑ i, e i * φ i (g j)) → ∀ (z0 : V), z0 ∈ N → 0 ≤ P z0 →
      ∀ a : ι → ℝ, (∀ j, 0 ≤ a j) →
      0 ≤ ∑ i, e i * φ i (z0 + ∑ j, a j • g j) ∧
        (∑ i, e i * φ i (z0 + ∑ j, a j • g j) = 0 ↔
          z0 = 0 ∧ ∀ j, a j * ∑ i, e i * φ i (g j) = 0) := by
    intro e he hegj z0 hz0 hP a ha
    have hlin : ∑ i, e i * φ i (z0 + ∑ j, a j • g j) =
        ∑ i, e i * φ i z0 + ∑ j, a j * ∑ i, e i * φ i (g j) := by
      simp only [map_add, map_sum, map_smul, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    have h0 : 0 ≤ ∑ i, e i * φ i z0 ∧ (∑ i, e i * φ i z0 = 0 ↔ z0 = 0) := by
      by_cases hz : z0 = 0
      · subst hz; simp
      · have := hpos e he z0 hz0 hz
        exact ⟨by linarith, ⟨fun h => by linarith, fun h => absurd h hz⟩⟩
    have hterm : ∀ j ∈ Finset.univ, 0 ≤ a j * ∑ i, e i * φ i (g j) :=
      fun j _ => mul_nonneg (ha j) (hegj j)
    rw [hlin]
    refine ⟨add_nonneg h0.1 (Finset.sum_nonneg hterm), ?_⟩
    rw [← h0.2]
    constructor
    · intro h
      have h1 := Finset.sum_nonneg hterm
      have h2 : ∑ i, e i * φ i z0 = 0 := by linarith [h0.1]
      refine ⟨h2, ?_⟩
      have h3 : ∑ j, a j * ∑ i, e i * φ i (g j) = 0 := by linarith
      exact fun j => (Finset.sum_eq_zero_iff_of_nonneg hterm).1 h3 j (Finset.mem_univ j)
    · rintro ⟨h2, h3⟩
      rw [h2, Finset.sum_eq_zero fun j _ => h3 j, add_zero]
  refine ⟨min ε δ, lt_min hε hδ, min_le_right _ _, fun c hc hz z hzN => ?_⟩
  have hcδ : ∀ i, |c i - d i| < δ := fun i => (hc i).trans_le (min_le_right _ _)
  have hcε : dist c d < ε := by
    rw [dist_pi_lt_iff hε]
    intro i
    rw [Real.dist_eq]
    exact (hc i).trans_le (min_le_left _ _)
  have hc_pos := hεball hcε
  have hdδ : ∀ i, |d i - d i| < δ := fun i => by simpa using hδ
  have hcg : ∀ j, 0 ≤ ∑ i, c i * φ i (g j) := fun j => by
    rcases (hnef j).lt_or_eq with h | h
    · exact (hc_pos j h).le
    · rw [hz j h.symm]
  have hiff : ∀ j, ∑ i, c i * φ i (g j) = 0 ↔ ∑ i, d i * φ i (g j) = 0 := fun j => by
    refine ⟨fun h => ?_, hz j⟩
    by_contra hne
    have := hc_pos j (lt_of_le_of_ne (hnef j) (Ne.symm hne))
    linarith
  obtain ⟨z0, hz0, hP, a, ha, rfl⟩ := hdec z hzN
  obtain ⟨k1, k2⟩ := key c hcδ hcg z0 hz0 hP a ha
  obtain ⟨l1, l2⟩ := key d hdδ hnef z0 hz0 hP a ha
  refine ⟨k1, ?_⟩
  rw [k2, l2]
  refine and_congr_right fun _ => forall_congr' fun j => ?_
  rw [mul_eq_zero, mul_eq_zero, hiff j]

/-- Restricting a finitely supported nonnegative weight to its positive part. -/
private theorem reindex_pos {α : Type*} [Fintype α] (w : α → ℝ) (hw0 : ∀ a, 0 ≤ w a) :
    ∃ (N : ℕ) (f : Fin N → α), (∀ i, 0 < w (f i)) ∧
      ∀ g : α → ℝ, ∑ a, w a * g a = ∑ i, w (f i) * g (f i) := by
  classical
  let T : Finset α := Finset.univ.filter fun a => 0 < w a
  let e : T ≃ Fin T.card := T.equivFin
  refine ⟨T.card, fun i => (e.symm i).1, fun i => ?_, fun g => ?_⟩
  · exact (Finset.mem_filter.mp (e.symm i).2).2
  · have h1 : ∑ a, w a * g a = ∑ a ∈ T, w a * g a := by
      refine (Finset.sum_subset (Finset.subset_univ T) (fun a _ ha => ?_)).symm
      have : ¬ 0 < w a := fun h => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)
      have h0 : w a = 0 := le_antisymm (not_lt.mp this) (hw0 a)
      rw [h0, zero_mul]
    rw [h1, ← Finset.sum_coe_sort T, ← e.symm.sum_comp]

/-- A common denominator of finitely many rational numbers. -/
private theorem exists_common_den {N s : ℕ} (c : Fin N → Fin s → ℚ) :
    ∃ m : ℕ, 0 < m ∧ ∃ z : Fin N → Fin s → ℤ, ∀ e i, (m : ℚ) * c e i = z e i := by
  classical
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ, m = ∏ p : Fin N × Fin s, (c p.1 p.2).den := ⟨_, rfl⟩
  have hm : 0 < m := by
    rw [hmdef]; exact Finset.prod_pos fun p _ => (c p.1 p.2).den_pos
  refine ⟨m, hm, fun e i => (m / (c e i).den : ℕ) * (c e i).num, fun e i => ?_⟩
  obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem (fun p : Fin N × Fin s => (c p.1 p.2).den)
    (Finset.mem_univ (e, i))
  rw [← hmdef] at ht
  have ht' : (m : ℚ) = (c e i).den * t := by exact_mod_cast ht
  have hdiv : m / (c e i).den = t := by
    rw [ht]; exact Nat.mul_div_cancel_left _ (c e i).den_pos
  show (m : ℚ) * c e i = (((m / (c e i).den : ℕ) : ℤ) * (c e i).num : ℤ)
  rw [hdiv]
  push_cast
  calc (m : ℚ) * c e i = t * ((c e i) * (c e i).den) := by rw [ht']; ring
    _ = t * (c e i).num := by rw [Rat.mul_den_eq_num]

end Numerics

section Forms

attribute [-instance] AlgebraicGeometry.IsVariety.toIsIntegral

variable {k : Type} [Field k] {X Y : Scheme.{0}} (sY : Y ⟶ Spec (.of k)) (f : Y ⟶ X)

/-- Linear forms on `N₁(Y/X)` which agree on the classes of the contracted curves are equal. -/
private theorem linearMap_ext_relativeClass'
    {φ ψ : RelativeNumericalCurveClasses sY f →ₗ[ℝ] ℝ}
    (h : ∀ (C : ProperCurve sY) (hC : C.IsContractedBy f),
      φ (C.relativeClass f hC) = ψ (C.relativeClass f hC)) : φ = ψ := by
  have hsp : relativeOneCycles sY f = Submodule.span ℝ
      ((fun C => Finsupp.single C (1 : ℝ)) '' {C : ProperCurve sY | C.IsContractedBy f}) := by
    rw [relativeOneCycles, Finsupp.supported_eq_span_single]
  have key : ∀ (x : OneCycle ℝ sY) (hx : x ∈ Submodule.span ℝ
      ((fun C => Finsupp.single C (1 : ℝ)) '' {C : ProperCurve sY | C.IsContractedBy f})),
      φ (relativeNumericalClass sY f ⟨x, hsp ▸ hx⟩) =
        ψ (relativeNumericalClass sY f ⟨x, hsp ▸ hx⟩) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨C, hC, rfl⟩ := hx
      exact h C hC
    | zero =>
      have : (⟨0, hsp ▸ Submodule.zero_mem _⟩ : relativeOneCycles sY f) = 0 := rfl
      rw [this, map_zero, map_zero, map_zero]
    | add x y hx hy ihx ihy =>
      have : (⟨x + y, hsp ▸ Submodule.add_mem _ hx hy⟩ : relativeOneCycles sY f) =
          ⟨x, hsp ▸ hx⟩ + ⟨y, hsp ▸ hy⟩ := rfl
      rw [this, map_add, map_add, map_add, ihx, ihy]
    | smul c x hx ih =>
      have : (⟨c • x, hsp ▸ Submodule.smul_mem _ c hx⟩ : relativeOneCycles sY f) =
          c • ⟨x, hsp ▸ hx⟩ := rfl
      rw [this, map_smul, map_smul, map_smul, ih]
  refine Submodule.linearMap_qext _ (LinearMap.ext fun Z => ?_)
  obtain ⟨Z, hZ⟩ := Z
  exact key Z (hsp ▸ hZ)

variable [QuasiCompact sY] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]

/-- The linear form `z ↦ (z · M)` on `N₁(Y/X)` of a Cartier divisor `M`, through `𝒪_Y(M)`. -/
private noncomputable def degFun' (M : Divisor Y) (hM : M.IsCartier) :
    RelativeNumericalCurveClasses sY f →ₗ[ℝ] ℝ :=
  haveI := QuasiCompact.compactSpace_of_compactSpace sY
  haveI := hM.isInvertibleModule_divisorialSheaf
  RelativeNumericalCurveClasses.degree sY f M.divisorialSheaf

/-- On the class of a contracted curve `C`, the form of `M` is `deg_C 𝒪_Y(M)`. -/
private theorem degFun'_relativeClass (M : Divisor Y) (hM : M.IsCartier) (C : ProperCurve sY)
    (hC : C.IsContractedBy f) :
    degFun' sY f M hM (C.relativeClass f hC) = (M.degreeOn k sY C.ι C.dim_le hM : ℝ) := by
  have := QuasiCompact.compactSpace_of_compactSpace sY
  have := hM.isInvertibleModule_divisorialSheaf
  exact OneCycle.degree_cycle ℝ _ C

/-- The linear form `z ↦ (z · ∑ⱼ rⱼ Lⱼ)` of a presentation. -/
private noncomputable def presFun' {m : ℕ} (r : Fin m → ℝ) (L : Fin m → Divisor Y)
    (hL : ∀ j, (L j).IsCartier) : RelativeNumericalCurveClasses sY f →ₗ[ℝ] ℝ :=
  ∑ j, r j • degFun' sY f (L j) (hL j)

/-- For a presentation `D = ∑ⱼ rⱼ Lⱼ`, the number `∑ⱼ rⱼ deg_C 𝒪_Y(Lⱼ)` is a value of `D · C`. -/
private theorem isRIntersectionNumber_sum_degreeOn' (D : RDivisor Y) {m : ℕ} (r : Fin m → ℝ)
    (L : Fin m → Divisor Y) (hL : ∀ j, (L j).IsCartier)
    (hD : D = ∑ j, r j • Divisor.toRDivisor (L j)) (C : ProperCurve sY) :
    IsRIntersectionNumber k sY D r L C (∑ j, r j * (L j).degreeOn k sY C.ι C.dim_le (hL j)) :=
  ⟨hL, fun j => (L j).degreeOn k sY C.ι C.dim_le (hL j), hD,
    fun j => (isCartierIntersectionNumber_iff_eq_degreeOn C (L j) (hL j) _).2 rfl, rfl⟩

/-- On the class of a contracted curve `C`, the form of `∑ⱼ rⱼ Lⱼ` is `∑ⱼ rⱼ deg_C 𝒪_Y(Lⱼ)`. -/
private theorem presFun'_relativeClass {m : ℕ} (r : Fin m → ℝ) (L : Fin m → Divisor Y)
    (hL : ∀ j, (L j).IsCartier) (C : ProperCurve sY) (hC : C.IsContractedBy f) :
    presFun' sY f r L hL (C.relativeClass f hC) =
      ∑ j, r j * ((L j).degreeOn k sY C.ι C.dim_le (hL j) : ℝ) := by
  simp [presFun', degFun'_relativeClass]

/-- Two presentations of the same `ℝ`-divisor give the same linear form on `N₁(Y/X)`. -/
private theorem presFun'_eq_of_eq {m m' : ℕ} (r : Fin m → ℝ) (L : Fin m → Divisor Y)
    (hL : ∀ j, (L j).IsCartier) (r' : Fin m' → ℝ) (L' : Fin m' → Divisor Y)
    (hL' : ∀ j, (L' j).IsCartier)
    (h : ∑ j, r j • Divisor.toRDivisor (L j) = ∑ j, r' j • Divisor.toRDivisor (L' j)) :
    presFun' sY f r L hL = presFun' sY f r' L' hL' := by
  refine linearMap_ext_relativeClass' sY f fun C hC => ?_
  rw [presFun'_relativeClass, presFun'_relativeClass]
  exact (IsRIntersectionNumber.eq_and_linear k sY C).1 _ r L r' L' _ _
    (isRIntersectionNumber_sum_degreeOn' sY _ r L hL rfl C)
    (isRIntersectionNumber_sum_degreeOn' sY _ r' L' hL' h C)

/-- If `𝒪_Y(W) ≅ 𝒪_Y(E)` and `W` is `f`-ample, then `𝒪_Y(E)` is `f`-ample. -/
private theorem isRelativelyAmple_sheaf_of_iso' {W : Divisor Y}
    (hW : IsRelativelyAmpleCartier f W) {E : Y.CartierDivisor}
    (e : W.divisorialSheaf ≅ MMP.CartierDivisor.sheaf E) :
    MMP.Mori.IsRelativelyAmple f (MMP.CartierDivisor.sheaf E) := by
  have h := hW.isRelativelyAmple
  have := hW.1.isInvertibleModule_divisorialSheaf
  intro y
  obtain ⟨V, hV, hyV, hamp⟩ := h y
  exact ⟨V, hV, hyV, (Stacks.RelativeVeryAmple.isAmple_congr _ _
    ((RingedSpaceModuleAdjunction.modulePullback (f ⁻¹ᵁ V).ι.toLRSHom.toShHom).mapIso e)).mp
      hamp⟩

/-- A Cartier divisor `W` on an integral `Y` has `𝒪_Y(W) ≅ 𝒪_Y(E)` for a Cartier divisor `E`,
whose linear form on `N₁(Y/X)` is that of `W`. -/
private theorem exists_cartierDivisor_degFun' [IsIntegral Y] (W : Divisor Y)
    (hW : W.IsCartier) :
    ∃ E : Y.CartierDivisor,
      Nonempty (W.divisorialSheaf ≅ MMP.CartierDivisor.sheaf E) ∧
      RelativeNumericalCurveClasses.intersectionNumber (KCartierDivisor.ofCartier ℝ E) =
        degFun' sY f W hW := by
  have := QuasiCompact.compactSpace_of_compactSpace sY
  have := hW.isInvertibleModule_divisorialSheaf
  obtain ⟨E, ⟨e⟩⟩ := MMP.Fourfold.exists_nonempty_iso_cartierDivisor_sheaf W.divisorialSheaf
  refine ⟨E, ⟨e⟩, linearMap_ext_relativeClass' sY f fun C hC => ?_⟩
  rw [degFun'_relativeClass]
  change (C.cycle ℝ).intersectionNumber (KCartierDivisor.ofCartier ℝ E) = _
  rw [OneCycle.intersectionNumber_ofCartier, OneCycle.cartierDegree, OneCycle.degree_cycle]
  exact_mod_cast (degreeOn_eq_of_iso k sY C.ι C.dim_le e).symm

variable [IsAlgClosed k] [CharZero k] (sX : X ⟶ Spec (.of k))
  [AlgebraicGeometry.IsVariety k sX] [AlgebraicGeometry.IsVariety k sY]
  (hfp : IsProjective f) (hfs : f ≫ sX = sY)

include hfp hfs in
/-- An `f`-ample Cartier divisor is positive on `NE̅(Y/X) ∖ 0`. -/
private theorem degFun'_pos_of_isRelativelyAmpleCartier {W : Divisor Y}
    (hW : IsRelativelyAmpleCartier f W) :
    ∀ z ∈ relativeClosedConeOfCurves sY f, z ≠ 0 → 0 < degFun' sY f W hW.1 z := by
  have : IsIntegral Y := (inferInstance : AlgebraicGeometry.IsVariety k sY).toIsIntegral
  obtain ⟨E, ⟨e⟩, hE⟩ := exists_cartierDivisor_degFun' sY f W hW.1
  have h := (isRelativelyAmple_cartierSheaf_iff_forall_relativeClosedConeOfCurves_pos sX sY f
    hfp hfs E).mp (isRelativelyAmple_sheaf_of_iso' f hW e)
  intro z hz hz0
  rw [← hE]
  exact h z hz hz0

include hfp hfs in
/-- Every presentation of an `f`-ample `ℝ`-divisor is positive on `NE̅(Y/X) ∖ 0`. -/
private theorem presFun'_pos_of_isRelativelyAmple {A : RDivisor Y} (hA : IsRelativelyAmple f A)
    {m : ℕ} (a : Fin m → ℝ) (M : Fin m → Divisor Y) (hM : ∀ j, (M j).IsCartier)
    (hAeq : A = ∑ j, a j • Divisor.toRDivisor (M j)) :
    ∀ z ∈ relativeClosedConeOfCurves sY f, z ≠ 0 → 0 < presFun' sY f a M hM z := by
  obtain ⟨n, r, L, hn, hr, hL, rfl⟩ := hA
  rw [presFun'_eq_of_eq sY f a M hM r L (fun j => (hL j).1) hAeq.symm]
  intro z hz hz0
  simp only [presFun', LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Finset.sum_pos (fun j _ => mul_pos (hr j)
    (degFun'_pos_of_isRelativelyAmpleCartier sY f sX hfp hfs (hL j) z hz hz0))
    Finset.univ_nonempty

end Forms

section LayerN

open MMP.Fourfold

attribute [-instance] AlgebraicGeometry.IsVariety.toIsIntegral

variable {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] [IsNormal U] {π : X ⟶ U}

private theorem ratAffineForm_single {s : ℕ} (i : Fin s) (a b : ℚ) (x : Fin s → ℝ) :
    ratAffineForm ((Pi.single i a : Fin s → ℚ), b) x = a * x i + b := by
  unfold ratAffineForm
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_apply, hj]
  · simp

/-- The set of coefficient vectors in a rational box is a rational polyhedron. -/
private theorem isRationalPolyhedron_box {s : ℕ} (lo hi : Fin s → ℚ) :
    IsRationalPolyhedron {c : Fin s → ℝ | ∀ i, (lo i : ℝ) ≤ c i ∧ c i ≤ hi i} := by
  classical
  refine ⟨∅, Finset.univ.image (fun i => ((Pi.single i 1 : Fin s → ℚ), -lo i)) ∪
    Finset.univ.image (fun i => ((Pi.single i (-1) : Fin s → ℚ), hi i)), ?_⟩
  ext c
  simp only [Set.mem_setOf_eq, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, true_and,
    Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro h f hf
    rcases hf with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [ratAffineForm_single]
      push_cast
      linarith [(h i).1]
    · rw [ratAffineForm_single]
      push_cast
      linarith [(h i).2]
  · intro h i
    have h1 := h _ (Or.inl ⟨i, rfl⟩)
    have h2 := h _ (Or.inr ⟨i, rfl⟩)
    rw [ratAffineForm_single] at h1 h2
    push_cast at h1 h2
    constructor <;> linarith

/-- The form of `K + Δ` plus the form of the ample part is the form of the whole divisor. -/
private theorem form_identity {K : Divisor X} {Δ : QDivisor X}
    (hKΔ : (Divisor.toQDivisor K + Δ).IsQCartier) {s m : ℕ} (d : Fin s → ℝ)
    (L : Fin s → Divisor X) (hL : ∀ i, (L i).IsCartier) (h : Fin m → ℝ) (H : Fin m → Divisor X)
    (hH : ∀ l, (H l).IsCartier)
    (hD : ∑ i, d i • Divisor.toRDivisor (L i) - (Divisor.toRDivisor K + QDivisor.toRDivisor Δ) =
      ∑ l, h l • Divisor.toRDivisor (H l))
    (z : RelativeNumericalCurveClasses sX π) :
    QDivisor.relativeCurveForm sX π (Divisor.toQDivisor K + Δ) hKΔ z +
        ∑ l, h l * degFun' sX π (H l) (hH l) z =
      ∑ i, d i * degFun' sX π (L i) (hL i) z := by
  classical
  haveI : QuasiCompact sX := inferInstance
  have hψ := MMP.Fourfold.QDivisor.relativeCurveForm_apply (sX := sX) π
    (Divisor.toQDivisor K + Δ) hKΔ z
  have hD' := MMP.Mori.QDivisor.toRDivisor_eq_smul_cartierIndexSMul
    (Divisor.toQDivisor K + Δ) hKΔ
  set Mq := (Divisor.toQDivisor K + Δ).cartierIndexSMul hKΔ with hMq
  have hMc : (Mq : Divisor X).IsCartier := Divisor.mem_cartierSubgroup.mp Mq.2
  set m' : ℕ := (Divisor.toQDivisor K + Δ).cartierIndex hKΔ
  let c₁ : Option (Fin m) → ℝ := fun o => o.elim (1 / (m' : ℝ)) h
  let M₁ : Option (Fin m) → Divisor X := fun o => o.elim (Mq : Divisor X) H
  have hM₁ : ∀ o, (M₁ o).IsCartier := fun o => by
    cases o
    · exact hMc
    · exact hH _
  have h12 : ∑ o, c₁ o • Divisor.toRDivisor (M₁ o) = ∑ i, d i • Divisor.toRDivisor (L i) := by
    rw [Fintype.sum_option]
    simp only [c₁, M₁, Option.elim_none, Option.elim_some]
    rw [← hD', ← hD]
    simp only [map_add, QDivisor.toRDivisor_toQDivisor]
    abel
  have key := MMP.Mori.RelativeNumericalCurveClasses.sum_mul_cartierDegree_eq_of_sum_smul_eq π z
    c₁ M₁ hM₁ d L hL h12
  rw [Fintype.sum_option] at key
  simp only [c₁, M₁, Option.elim_none, Option.elim_some] at key
  rw [hψ]
  exact key

/-- **Nearby rational nef divisors with the same zero face.** Let `D' = ∑ dᵢ Lᵢ` be nef over `U`
with `D' - (K + Δ)` ample over `U`, for a klt pair `(X, Δ)` with `Δ ≥ 0` rational. Then `d` is a
convex combination of rational vectors `c e` such that `∑ cᵢ Lᵢ - (K + Δ)` is ample over `U` and
`∑ cᵢ Lᵢ` is nonnegative on every curve contracted by `π`, and vanishes on exactly those curves
on which `D'` does. -/
private theorem exists_rat_nef_decomposition
    (hπ : IsProjectiveSetting ℂ sX sU π) {n : ℕ} {K : Divisor X} {Δ : QDivisor X}
    (hklt : IsKltPair sX n K Δ) (hΔ0 : 0 ≤ Δ) {s : ℕ} (d : Fin s → ℝ) (L : Fin s → Divisor X)
    (hL : ∀ i, (L i).IsCartier)
    (hnef : ∀ C : ProperCurve sX, C.IsContractedBy π → ∀ x : ℝ,
      IsRIntersectionNumber ℂ sX (∑ i, d i • Divisor.toRDivisor (L i)) d L C x → 0 ≤ x)
    (hA : IsRelativelyAmple π (∑ i, d i • Divisor.toRDivisor (L i) -
      (Divisor.toRDivisor K + QDivisor.toRDivisor Δ))) :
    ∃ (q : ℕ) (w : (Fin q → Bool) → ℝ) (c : (Fin q → Bool) → Fin s → ℚ),
      (∀ e, 0 ≤ w e) ∧ ∑ e, w e = 1 ∧ (∀ j, ∑ e, w e * (c e j : ℝ) = d j) ∧
      ∀ e, IsRelativelyAmple π (∑ i, (c e i : ℝ) • Divisor.toRDivisor (L i) -
          (Divisor.toRDivisor K + QDivisor.toRDivisor Δ)) ∧
        ∀ C : ProperCurve sX, C.IsContractedBy π →
          0 ≤ ∑ i, (c e i : ℝ) * ((L i).degreeOn ℂ sX C.ι C.dim_le (hL i) : ℝ) ∧
          (∑ i, (c e i : ℝ) * ((L i).degreeOn ℂ sX C.ι C.dim_le (hL i) : ℝ) = 0 ↔
            ∑ i, d i * ((L i).degreeOn ℂ sX C.ι C.dim_le (hL i) : ℝ) = 0) := by
  classical
  haveI := hπ.isAlgClosed
  haveI := hπ.charZero
  have hXp : MMP.Mori.IsProjectiveVariety ℂ sX := hπ.isProjectiveVariety_source
  have hUp : MMP.Mori.IsProjectiveVariety ℂ sU := hπ.isProjectiveVariety_target
  have hcomp : π ≫ sU = sX := hπ.comp_eq
  haveI : AlgebraicGeometry.IsVariety ℂ sX := hXp.toIsVariety
  haveI : AlgebraicGeometry.IsVariety ℂ sU := hUp.toIsVariety
  haveI : QuasiCompact sX := inferInstance
  have hfp : IsProjective π := hXp.isProjective_of_comp_eq hcomp
  haveI : IsProper π := hfp.isProper
  have hXn : IsNormalVariety ℂ sX := ⟨inferInstance, inferInstance⟩
  have hUn : IsNormalVariety ℂ sU := ⟨inferInstance, inferInstance⟩
  have hKΔ : (Divisor.toQDivisor K + Δ).IsQCartier := hklt.1.2.2
  have hcart : ∀ i, IsCartierCombination (Divisor.toRDivisor (L i)) := fun i =>
    ⟨1, fun _ => 1, fun _ => L i, fun _ => hL i, by simp; rfl⟩
  -- the perturbation radius for `H` itself
  obtain ⟨δ₀, hδ₀, hpert₀⟩ := exists_pos_isRelativelyAmple_add_sum_smul ℂ sX sU hXn hUn π hcomp hA
    (fun i => Divisor.toRDivisor (L i)) hcart
  -- the presentation of the ample divisor
  have hA' := hA
  obtain ⟨m, h, H, hm, hh, hHa, hHeq⟩ := hA'
  let i₀ : Fin m := ⟨0, hm⟩
  set ε : ℝ := h i₀ / 2 with hεdef
  have hε : 0 < ε := by have := hh i₀; positivity
  let h' : Fin m → ℝ := fun l => if l = i₀ then ε else h l
  have hh' : ∀ l, 0 < h' l := fun l => by
    by_cases hl : l = i₀
    · simp [h', hl, hε]
    · simp [h', hl, hh l]
  have hA0 : IsRelativelyAmple π (∑ l, h' l • Divisor.toRDivisor (H l)) :=
    ⟨m, h', H, hm, hh', hHa, rfl⟩
  obtain ⟨δ₁, hδ₁, hpert₁⟩ := exists_pos_isRelativelyAmple_add_sum_smul ℂ sX sU hXn hUn π hcomp hA0
    (fun i => Divisor.toRDivisor (L i)) hcart
  have hsplit : ∑ l, h l • Divisor.toRDivisor (H l) =
      ∑ l, h' l • Divisor.toRDivisor (H l) + ε • Divisor.toRDivisor (H i₀) := by
    have h1 : ∀ l, h l • Divisor.toRDivisor (H l) = h' l • Divisor.toRDivisor (H l) +
        (if l = i₀ then ε • Divisor.toRDivisor (H i₀) else 0) := by
      intro l
      by_cases hl : l = i₀
      · subst hl
        simp only [h', if_true]
        rw [← add_smul]
        congr 1
        rw [hεdef]; ring
      · simp [h', hl]
    rw [Finset.sum_congr rfl fun l _ => h1 l, Finset.sum_add_distrib]
    simp
  -- the cone theorem
  obtain ⟨ι, hfin, C, hC, -, -, heq⟩ :=
    IsKltPair.exists_relativeClosedConeOfCurves_eq_add_hull_of_isRelativelyAmple sU π hcomp hklt
      hΔ0 hε (hHa i₀).1 ((Divisor.isRelativelyAmple_iff π _ _).2
        (IsRelativelyAmpleCartier.isRelativelyAmple (hHa i₀)))
  haveI := Fintype.ofFinite ι
  -- the linear forms
  let φ : Fin s → RelativeNumericalCurveClasses sX π →ₗ[ℝ] ℝ := fun i => degFun' sX π (L i) (hL i)
  let ψ := QDivisor.relativeCurveForm sX π (Divisor.toQDivisor K + Δ) hKΔ
  let P : RelativeNumericalCurveClasses sX π →ₗ[ℝ] ℝ := ψ + ε • degFun' sX π (H i₀) (hHa i₀).1
  have hform : ∀ z, ψ z + ∑ l, h l * degFun' sX π (H l) (hHa l).1 z =
      ∑ i, d i * φ i z := fun z =>
    form_identity hKΔ d L hL h H (fun l => (hHa l).1) hHeq z
  have hP : ∀ z, ∑ i, d i * φ i z - P z = ∑ l, h' l * degFun' sX π (H l) (hHa l).1 z := by
    intro z
    have h1 := hform z
    have h2 : ∑ l, h l * degFun' sX π (H l) (hHa l).1 z =
        ∑ l, h' l * degFun' sX π (H l) (hHa l).1 z + ε * degFun' sX π (H i₀) (hHa i₀).1 z := by
      have : ∀ l, h l * degFun' sX π (H l) (hHa l).1 z = h' l * degFun' sX π (H l) (hHa l).1 z +
          (if l = i₀ then ε * degFun' sX π (H i₀) (hHa i₀).1 z else 0) := by
        intro l
        by_cases hl : l = i₀
        · subst hl
          simp only [h', if_true]
          rw [← add_mul, hεdef]; ring
        · simp [h', hl]
      rw [Finset.sum_congr rfl fun l _ => this l, Finset.sum_add_distrib]
      simp
    simp only [P, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    linarith
  set δ : ℝ := min δ₀ δ₁ with hδdef
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  let N : Set (RelativeNumericalCurveClasses sX π) :=
    (relativeClosedConeOfCurves sX π : Set (RelativeNumericalCurveClasses sX π))
  let g : ι → RelativeNumericalCurveClasses sX π := fun j => (C j).relativeClass π (hC j)
  have hdec : ∀ z ∈ N, ∃ z0 ∈ N, 0 ≤ P z0 ∧ ∃ a : ι → ℝ, (∀ j, 0 ≤ a j) ∧
      z = z0 + ∑ j, a j • g j := by
    intro z hz
    have hz' : z ∈ (relativeClosedConeOfCurves sX π : Set (RelativeNumericalCurveClasses sX π)) :=
      hz
    rw [heq] at hz'
    obtain ⟨a, ha, b, hb, rfl⟩ := hz'
    have hb' : b ∈ PointedCone.hull ℝ (Set.range g) := hb
    unfold PointedCone.hull at hb'
    rw [Submodule.mem_span_range_iff_exists_fun] at hb'
    obtain ⟨c, hc⟩ := hb'
    refine ⟨a, ha.1, ?_, fun j => (c j : ℝ), fun j => (c j).2, ?_⟩
    · simp only [P, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      exact ha.2
    · rw [← hc]
      congr 1
  have hpos : ∀ c : Fin s → ℝ, (∀ i, |c i - d i| < δ) → ∀ z ∈ N, z ≠ 0 →
      0 < ∑ i, c i * φ i z - P z := by
    intro c hc z hz hz0
    have hamp := hpert₁ (fun i => c i - d i) (fun i => (hc i).trans_le (min_le_right _ _))
    have hM' : ∀ j, (Fin.append H L j).IsCartier := fun j =>
      Fin.addCases (motive := fun j => (Fin.append H L j).IsCartier)
        (fun i => by simpa using (hHa i).1) (fun i => by simpa using hL i) j
    have hAeq : ∑ l, h' l • Divisor.toRDivisor (H l) +
        ∑ i, (c i - d i) • Divisor.toRDivisor (L i) =
        ∑ j, (Fin.append h' (fun i => c i - d i)) j • Divisor.toRDivisor (Fin.append H L j) := by
      rw [Fin.sum_univ_add]
      simp
    have hpp := presFun'_pos_of_isRelativelyAmple sX π sU hfp hcomp hamp
      (Fin.append h' (fun i => c i - d i)) (Fin.append H L) hM' hAeq z hz hz0
    simp only [presFun', LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.add_apply,
      smul_eq_mul, Fin.sum_univ_add, Fin.append_left, Fin.append_right] at hpp
    have hc' : ∑ i, c i * φ i z = ∑ i, d i * φ i z + ∑ i, (c i - d i) * φ i z := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have := hP z
    simp only [φ] at hc' this ⊢
    linarith
  have hnef' : ∀ j, 0 ≤ ∑ i, d i * φ i (g j) := by
    intro j
    have := hnef (C j) (hC j) _
      (isRIntersectionNumber_sum_degreeOn' sX _ d L hL rfl (C j))
    simpa [φ, g, degFun'_relativeClass] using this
  obtain ⟨δ', hδ', hδ'δ, hcore⟩ := face_core φ d P g N hdec hδ hpos hnef'
  -- the rational polyhedron
  have h1 : ∀ i, ∃ q : ℚ, d i - δ' < q ∧ (q : ℝ) < d i := fun i => exists_rat_btwn (by linarith)
  have h2 : ∀ i, ∃ q : ℚ, d i < q ∧ (q : ℝ) < d i + δ' := fun i => exists_rat_btwn (by linarith)
  choose lo hlo using h1
  choose hi hhi using h2
  have hNd : d ∈ {c : Fin s → ℝ | ∀ i, (lo i : ℝ) ≤ c i ∧ c i ≤ hi i} := fun i =>
    ⟨(hlo i).2.le, (hhi i).1.le⟩
  obtain ⟨q, w, c, hw0, hw1, hcmem, hwc⟩ :=
    exists_rat_convex_combination (isRationalPolyhedron_box lo hi) hNd
  refine ⟨q, w, c, hw0, hw1, hwc, fun e => ?_⟩
  obtain ⟨hbox, hhull⟩ := hcmem e
  have hclose : ∀ i, |(c e i : ℝ) - d i| < δ' := fun i => by
    rw [abs_lt]
    constructor <;> linarith [(hlo i).1, (hbox i).1, (hhi i).2, (hbox i).2]
  refine ⟨?_, fun Cc hCc => ?_⟩
  · have := hpert₀ (fun i => (c e i : ℝ) - d i)
      (fun i => (hclose i).trans_le (hδ'δ.trans (min_le_left _ _)))
    convert this using 1
    simp only [sub_smul, Finset.sum_sub_distrib]
    abel
  · have hz : Cc.relativeClass π hCc ∈ N := by
      show Cc.relativeClass π hCc ∈
        (relativeClosedConeOfCurves sX π : Set (RelativeNumericalCurveClasses sX π))
      rw [coe_relativeClosedConeOfCurves]
      exact subset_closure (relativeClass_mem_relativeConeOfCurves hCc)
    have hzero : ∀ j, ∑ i, d i * φ i (g j) = 0 → ∑ i, (c e i : ℝ) * φ i (g j) = 0 := by
      intro j hj
      let f : (Fin s → ℚ) × ℚ :=
        (fun i => (((L i).degreeOn ℂ sX (C j).ι (C j).dim_le (hL i) : ℤ) : ℚ), 0)
      have hf : ∀ x : Fin s → ℝ, ratAffineForm f x =
          ∑ i, (((L i).degreeOn ℂ sX (C j).ι (C j).dim_le (hL i) : ℤ) : ℝ) * x i := by
        intro x
        simp only [ratAffineForm, f, Rat.cast_intCast, Rat.cast_zero, add_zero]
      have hfd : ratAffineForm f d = 0 := by
        rw [hf]
        simp only [φ, g, degFun'_relativeClass] at hj
        rw [← hj]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      have := hhull f hfd
      rw [hf] at this
      simp only [φ, g, degFun'_relativeClass]
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    obtain ⟨k1, k2⟩ := hcore (fun i => (c e i : ℝ)) hclose hzero _ hz
    simp only [φ, degFun'_relativeClass] at k1 k2
    exact ⟨k1, k2⟩

end LayerN

section Models

attribute [-instance] AlgebraicGeometry.IsVariety.toIsIntegral

variable {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] {π : X ⟶ U}

/-- The projection of `ℙ(G) = Proj_Z(Sym G)` is proper when `G` is quasi-coherent of finite
type. -/
private theorem isProper_relativeProj_toBase' {Z : Scheme.{0}} (G : Z.Modules)
    [G.IsQuasicoherent] [G.IsFiniteType] :
    IsProper (Stacks.AlgebraicGeometry.RelativeProj.relativeProj
      (Stacks.SymGraded.schemeSheafGradedAlgebra G
        (Stacks.SymGraded.isQuasicoherentPieces_of_isQuasicoherent G))).toBase := by
  have h := Stacks.RelativeProj.isProper_projectiveBundleToBase_of_isFiniteType Z G
  rw [← Stacks.RelativeProj.bundlePresentationIso_inv_comp_toBase G] at h
  exact (MorphismProperty.cancel_left_of_respectsIso @IsProper _ _).mp h

private theorem exists_steinFactor_over {P : Scheme.{0}} (E : X.CartierDivisor)
    (hX : AlgebraicGeometry.IsVariety ℂ sX)
    (πP : P ⟶ U) [IsProper πP] [LocallyOfFiniteType sU] (Φ : X ⟶ P) [IsProper Φ]
    (hΦ : Φ ≫ πP = π) (hπ : π ≫ sU = sX)
    (hall : ∀ (YL : Scheme.{0}) (ρ : X ⟶ YL) (τ : YL ⟶ P),
      Stacks.SteinFactorization.IsSteinFactorization Φ ρ τ →
        MMP.Mori.IsNormalVariety ℂ (τ ≫ πP ≫ sU) ∧ (∀ V : YL.Opens, IsIso (ρ.app V)) ∧
          IsFinite τ ∧
          ∃ (_ : IsLocallyNoetherian YL) (_ : IsNormal YL) (_ : CompactSpace YL)
            (A : MMP.Mori.Divisor YL), MMP.Flips.IsRelativelyAmpleCartier (τ ≫ πP) A ∧
            Nonempty (MMP.CartierDivisor.sheaf E ≅
              (Scheme.Modules.pullback ρ).obj A.divisorialSheaf)) :
    ∃ (Z : Scheme.{0}) (_ : IsLocallyNoetherian Z) (_ : IsNormal Z) (_ : CompactSpace Z)
      (sZ : Z ⟶ Spec (.of ℂ)) (c : X ⟶ Z) (ψ : Z ⟶ U) (_ : MMP.Mori.IsNormalVariety ℂ sZ)
      (_ : c ≫ ψ = π) (_ : ψ ≫ sU = sZ) (_ : IsProper ψ) (_ : IsProper c) (_ : Surjective c)
      (_ : IsIso c.c) (_ : ∀ V : Z.Opens, IsIso (c.app V)) (A : MMP.Mori.Divisor Z),
      MMP.Flips.IsRelativelyAmpleCartier ψ A ∧
        Nonempty (MMP.CartierDivisor.sheaf E ≅
          (Scheme.Modules.pullback c).obj A.divisorialSheaf) := by
  have hf : Φ ≫ πP ≫ sU = sX := by rw [← Category.assoc, hΦ, hπ]
  obtain ⟨Z, c, τ, ⟨hSt⟩, hcp, hcs, hcapp, -, hτ, -, -, -, -, -⟩ :=
    MMP.Resolution.Bridges.exists_steinFactorization_of_isVariety sX (πP ≫ sU) Φ hf
  obtain ⟨hZn, -, -, i1, i2, i3, A, hA, hMA⟩ := hall Z c τ hSt
  have hψ : c ≫ τ ≫ πP = π := by rw [← Category.assoc, hSt.comp, hΦ]
  haveI := hτ
  exact ⟨Z, i1, i2, i3, τ ≫ πP ≫ sU, c, τ ≫ πP, hZn, hψ, by simp, inferInstance, hcp, hcs,
    hSt.structureSheaf, hcapp, A, hA, hMA⟩

/-- **The Stein model of a relatively free Cartier divisor.** -/
private theorem exists_steinModel (hπ : IsProjectiveSetting ℂ sX sU π)
    (E : X.CartierDivisor) (hfree : IsRelativelyFreeCartier π E) :
    ∃ (Z : Scheme.{0}) (_ : IsLocallyNoetherian Z) (_ : IsNormal Z) (_ : CompactSpace Z)
      (sZ : Z ⟶ Spec (.of ℂ)) (c : X ⟶ Z) (ψ : Z ⟶ U) (_ : MMP.Mori.IsNormalVariety ℂ sZ)
      (_ : c ≫ ψ = π) (_ : ψ ≫ sU = sZ) (_ : IsProper ψ) (_ : IsProper c) (_ : Surjective c)
      (_ : IsIso c.c) (_ : ∀ V : Z.Opens, IsIso (c.app V)) (A : MMP.Mori.Divisor Z),
      MMP.Flips.IsRelativelyAmpleCartier ψ A ∧
        Nonempty (MMP.CartierDivisor.sheaf E ≅
          (Scheme.Modules.pullback c).obj A.divisorialSheaf) := by
  have hXp : MMP.Mori.IsProjectiveVariety ℂ sX := hπ.isProjectiveVariety_source
  have hUp : MMP.Mori.IsProjectiveVariety ℂ sU := hπ.isProjectiveVariety_target
  have hcomp : π ≫ sU = sX := hπ.comp_eq
  have hXv : AlgebraicGeometry.IsVariety ℂ sX := hXp.toIsVariety
  have hUv : AlgebraicGeometry.IsVariety ℂ sU := hUp.toIsVariety
  haveI : IsProper π := (haveI := hUv; hXp.isProjective_of_comp_eq hcomp).isProper
  haveI : LocallyOfFiniteType sU := hUv.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian sU
  have hXn : MMP.Mori.IsNormalVariety ℂ sX := ⟨hXv, inferInstance⟩
  have key := IsRelativelyFreeCartier.steinFactor_isRelativelyAmpleCartier sX sU hXn hUv π hcomp E
    hfree
  dsimp only at key
  obtain ⟨⟨Φ, hΦ, e, hdef⟩, hall⟩ := key
  obtain ⟨hΦp, hall⟩ := hall Φ hΦ e hdef
  haveI : ((Scheme.Modules.pushforward π).obj (MMP.CartierDivisor.sheaf E)).IsQuasicoherent :=
    ProperCoherentFiniteType.isQuasicoherent_pushforward π _ inferInstance
  haveI : ((Scheme.Modules.pushforward π).obj (MMP.CartierDivisor.sheaf E)).IsFiniteType :=
    (AlgebraicGeometry.ProperCoherenceWitness.isCoherent_pushforward π
      (MMP.CartierDivisor.sheaf E)).isFiniteType
  haveI := isProper_relativeProj_toBase'
    ((Scheme.Modules.pushforward π).obj (MMP.CartierDivisor.sheaf E))
  exact exists_steinFactor_over E hXv _ Φ hΦ hcomp fun YL ρ τ hSt => by
    obtain ⟨h1, h2, h3, i1, i2, i3, A, hA, -, hM⟩ := hall YL ρ τ hSt
    exact ⟨h1, h2, h3, i1, i2, i3, A, hA, hM⟩

/-- **The curves contracted by a Stein model.** Let `c : X ⟶ Z` with `ψ : Z ⟶ U`, `c ≫ ψ = π`, be
a contraction with a `ψ`-ample Cartier divisor `A` on the projective variety `Z`, and `L` a Cartier
divisor with `𝒪_X(L) ≅ c^* 𝒪_Z(A)`. A curve contracted by `π` is contracted by `c` if and only if
its `L`-degree vanishes. -/
private theorem isContractedBy_iff_degreeOn_eq_zero {Z : Scheme.{0}} [IsLocallyNoetherian Z]
    [IsNormal Z] [CompactSpace Z] {sZ : Z ⟶ Spec (.of ℂ)} {c : X ⟶ Z} {ψ : Z ⟶ U}
    (hZp : MMP.Mori.IsProjectiveVariety ℂ sZ) (hcψ : c ≫ ψ = π) [IsProper c]
    (hcomp : c ≫ sZ = sX) {A : MMP.Mori.Divisor Z}
    (hA : MMP.Flips.IsRelativelyAmpleCartier ψ A) (M : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    (e : M ≅ (Scheme.Modules.pullback c).obj A.divisorialSheaf)
    (C : ProperCurve sX) (hC : C.IsContractedBy π) :
    C.IsContractedBy c ↔ C.degree ℂ M = 0 := by
  haveI : QuasiCompact sX := inferInstance
  haveI := hZp.toIsVariety
  haveI := hA.1.isInvertibleModule_divisorialSheaf
  haveI := QuasiCompact.compactSpace_of_compactSpace sX
  have hdeg : C.degree ℂ M = C.degree ℂ ((Scheme.Modules.pullback c).obj A.divisorialSheaf) :=
    degreeOn_eq_of_iso ℂ sX C.ι C.dim_le e
  rw [hdeg]
  constructor
  · intro hc
    exact C.degree_pullback_eq_zero_of_isContractedBy c hcomp hc A.divisorialSheaf
  · intro h0
    by_contra hnc
    obtain ⟨H, hHinv, hHamp⟩ := MMP.ProgramBaseChange.exists_isAmple_of_isProjectiveVariety hZp
    have h1 : C.degree ℂ ((Scheme.Modules.pullback c).obj H) ≠ 0 := fun h =>
      hnc (MMP.ProgramBaseChange.isContractedBy_of_degree_pullback_eq_zero c hcomp H hHamp C h)
    rw [C.degree_pullback c hcomp H] at h1
    by_cases hP : IsProperCurve sZ (c C.point)
    · have hTc : (⟨c C.point, hP⟩ : ProperCurve sZ).IsContractedBy ψ := by
        intro x hx
        have hx' : x ∈ c '' closure ({C.point} : Set X) := by
          rw [← IsClosedMap.closure_image_eq_of_continuous c.isClosedMap c.continuous]
          simpa using hx
        obtain ⟨y, hy, rfl⟩ := hx'
        change ψ (c y) = ψ (c C.point)
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hcψ]
        exact hC y hy
      have hpos := MMP.Threefold.Resolution.degreeOn_pos_of_isRelativelyAmple_of_isContractedBy
        (sX := sZ) ψ A.divisorialSheaf (IsRelativelyAmpleCartier.isRelativelyAmple hA)
        ⟨c C.point, hP⟩ hTc
      have hres := MMP.ProgramBaseChange.residueFieldDegree_pos_of_not_isContractedBy c hcomp C hnc
      rw [C.degree_pullback c hcomp A.divisorialSheaf, dif_pos hP] at h0
      have : (0 : ℤ) < (residueFieldDegree c C.point : ℤ) *
          (⟨c C.point, hP⟩ : ProperCurve sZ).degree ℂ A.divisorialSheaf :=
        mul_pos (by exact_mod_cast hres) hpos
      omega
    · rw [dif_neg hP] at h1
      exact h1 rfl

/-- A projective contraction over `U` is a projective variety. -/
private theorem isProjectiveVariety_of_model (hπ : IsProjectiveSetting ℂ sX sU π)
    {Z : Scheme.{0}} [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z]
    {sZ : Z ⟶ Spec (.of ℂ)} {ψ : Z ⟶ U} (hZ : MMP.Mori.IsNormalVariety ℂ sZ)
    (hψs : ψ ≫ sU = sZ) [IsProper ψ] {A : MMP.Mori.Divisor Z}
    (hA : MMP.Flips.IsRelativelyAmpleCartier ψ A) :
    MMP.Mori.IsProjectiveVariety ℂ sZ := by
  haveI := hA.1.isInvertibleModule_divisorialSheaf
  haveI : LocallyOfFiniteType sU := hπ.isProjectiveVariety_target.toIsVariety.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian sU
  haveI : QuasiCompact sU := hπ.isProjectiveVariety_target.toIsVariety.toQuasiCompact
  haveI : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace sU
  haveI : AlgebraicGeometry.IsNoetherian U := (isNoetherian_iff U).mpr ⟨inferInstance, inferInstance⟩
  have hψp : IsProjective ψ := MMP.isProjective_of_isProper_of_isRelativelyAmple ψ
    A.divisorialSheaf (IsRelativelyAmpleCartier.isRelativelyAmple hA)
  refine (isProjectiveVariety_iff_isProjective' ℂ sZ).2 ⟨hZ.1, ?_⟩
  rw [← hψs]
  exact IsProjective.comp hψp (hπ.isProjectiveVariety_target.isProjective.isProjective)

/-- Two contractions over `U` of the same curves are isomorphic over `U`. -/
private theorem exists_isIso_of_models (hπ : IsProjectiveSetting ℂ sX sU π)
    {Z₁ Z₂ : Scheme.{0}} {sZ₁ : Z₁ ⟶ Spec (.of ℂ)} {sZ₂ : Z₂ ⟶ Spec (.of ℂ)}
    {c₁ : X ⟶ Z₁} {c₂ : X ⟶ Z₂} {ψ₁ : Z₁ ⟶ U} {ψ₂ : Z₂ ⟶ U}
    (hZ₁ : MMP.Mori.IsProjectiveVariety ℂ sZ₁) (hZ₂ : MMP.Mori.IsProjectiveVariety ℂ sZ₂)
    (hc₁ : c₁ ≫ ψ₁ = π) (hc₂ : c₂ ≫ ψ₂ = π) (hs₁ : ψ₁ ≫ sU = sZ₁) (hs₂ : ψ₂ ≫ sU = sZ₂)
    [IsProper c₁] [IsProper c₂] [Surjective c₁] [Surjective c₂] [IsIso c₁.c] [IsIso c₂.c]
    (hcurves : ∀ C : ProperCurve sX, C.IsContractedBy π →
      (C.IsContractedBy c₁ ↔ C.IsContractedBy c₂)) :
    ∃ h : Z₁ ⟶ Z₂, IsIso h ∧ c₁ ≫ h = c₂ ∧ h ≫ ψ₂ = ψ₁ := by
  have hXp : MMP.Mori.IsProjectiveVariety ℂ sX := hπ.isProjectiveVariety_source
  have hUp : MMP.Mori.IsProjectiveVariety ℂ sU := hπ.isProjectiveVariety_target
  have hcomp : π ≫ sU = sX := hπ.comp_eq
  haveI : AlgebraicGeometry.IsProjectiveVariety ℂ sX := hXp
  haveI : AlgebraicGeometry.IsQuasiProjectiveVariety ℂ sX :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sX
  have hcs₁ : c₁ ≫ sZ₁ = sX := by rw [← hs₁, ← Category.assoc, hc₁, hcomp]
  have hcs₂ : c₂ ≫ sZ₂ = sX := by rw [← hs₂, ← Category.assoc, hc₂, hcomp]
  haveI : AlgebraicGeometry.IsVariety ℂ sZ₁ := hZ₁.toIsVariety
  haveI : AlgebraicGeometry.IsVariety ℂ sZ₂ := hZ₂.toIsVariety
  have hq₁ : IsProjectiveMorphism c₁ :=
    MMP.isProjectiveMorphism_of_isProper_of_isQuasiProjectiveVariety sX sZ₁ c₁ hcs₁
  have hq₂ : IsProjectiveMorphism c₂ :=
    MMP.isProjectiveMorphism_of_isProper_of_isQuasiProjectiveVariety sX sZ₂ c₂ hcs₂
  have hπc : ∀ (Z : Scheme.{0}) (c : X ⟶ Z) (ψ : Z ⟶ U), c ≫ ψ = π →
      ∀ C : ProperCurve sX, C.IsContractedBy c → C.IsContractedBy π := by
    intro Z c ψ hψ C hC x hx
    rw [← hψ, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hC x hx]
  obtain ⟨h, hh, -⟩ := existsUnique_comp_eq_of_isContractedBy hXp hZ₁ hZ₂ hq₁ hcs₁ hcs₂
    fun C hC => (hcurves C (hπc _ c₁ ψ₁ hc₁ C hC)).1 hC
  obtain ⟨h', hh', -⟩ := existsUnique_comp_eq_of_isContractedBy hXp hZ₂ hZ₁ hq₂ hcs₂ hcs₁
    fun C hC => (hcurves C (hπc _ c₂ ψ₂ hc₂ C hC)).2 hC
  obtain ⟨g₁, -, hg₁⟩ := existsUnique_comp_eq_of_isContractedBy hXp hZ₁ hZ₁ hq₁ hcs₁ hcs₁
    fun C hC => hC
  obtain ⟨g₂, -, hg₂⟩ := existsUnique_comp_eq_of_isContractedBy hXp hZ₂ hZ₂ hq₂ hcs₂ hcs₂
    fun C hC => hC
  have e1 : h ≫ h' = 𝟙 Z₁ := by
    have a1 := hg₁ (h ≫ h') (by show c₁ ≫ (h ≫ h') = c₁; rw [← Category.assoc, hh, hh'])
    have a2 := hg₁ (𝟙 Z₁) (by show c₁ ≫ 𝟙 Z₁ = c₁; simp)
    exact a1.trans a2.symm
  have e2 : h' ≫ h = 𝟙 Z₂ := by
    have a1 := hg₂ (h' ≫ h) (by show c₂ ≫ (h' ≫ h) = c₂; rw [← Category.assoc, hh', hh])
    have a2 := hg₂ (𝟙 Z₂) (by show c₂ ≫ 𝟙 Z₂ = c₂; simp)
    exact a1.trans a2.symm
  haveI : IsIso h := ⟨h', e1, e2⟩
  haveI : IsIntegral Z₁ := hZ₁.toIsIntegral
  haveI : IsDominant c₁ := inferInstance
  haveI : IsSeparated sU := hUp.toIsVariety.toIsSeparated
  have hs : h ≫ sZ₂ = sZ₁ := by
    refine ext_of_isDominant (ι := c₁) ?_
    rw [← Category.assoc, hh, hcs₂, hcs₁]
  refine ⟨h, inferInstance, hh, ?_⟩
  refine ext_of_isDominant_of_isSeparated sU (by rw [Category.assoc, hs₂, hs, hs₁]) c₁ ?_
  rw [← Category.assoc, hh, hc₂, hc₁]

/-- If `T` on `P` is ample over every affine open of `Z` (via `π`) and `τ` is affine, then a
Cartier divisor `A` with `𝒪(A) ≅ τ^* T` is ample relative to `τ ≫ π`. -/
private theorem isRelativelyAmpleCartier_of_iso_pullback {YL P Z : Scheme.{0}}
    [IsLocallyNoetherian YL] [IsNormal YL] [CompactSpace YL]
    (τ : YL ⟶ P) [IsAffineHom τ] (π : P ⟶ Z) (T : P.Modules)
    [Stacks.Ample.IsInvertibleModule P T]
    (hT : ∀ U : Z.Opens, IsAffineOpen U →
      Stacks.Ample.IsAmple (π ⁻¹ᵁ U).toScheme
        (Stacks.AmpleLocallyClosed.pullbackModule (π ⁻¹ᵁ U).ι T))
    (A : MMP.Mori.Divisor YL) (hA : A.IsCartier)
    (eA : A.divisorialSheaf ≅ (Scheme.Modules.pullback τ).obj T) :
    MMP.Flips.IsRelativelyAmpleCartier (τ ≫ π) A := by
  refine ⟨hA, fun U hU => ?_⟩
  haveI := hA.isInvertibleModule_divisorialSheaf
  have h1 := Stacks.AmplePullback.isAmple_modulePullback_of_isAffineHom (τ ∣_ (π ⁻¹ᵁ U))
    (Stacks.AmpleLocallyClosed.pullbackModule (π ⁻¹ᵁ U).ι T) (hT U hU)
  have e : Stacks.AmpleLocallyClosed.pullbackModule (τ ∣_ (π ⁻¹ᵁ U))
      (Stacks.AmpleLocallyClosed.pullbackModule (π ⁻¹ᵁ U).ι T) ≅
      Stacks.AmpleLocallyClosed.pullbackModule (τ ⁻¹ᵁ (π ⁻¹ᵁ U)).ι A.divisorialSheaf :=
    (Scheme.Modules.pullbackComp (τ ∣_ (π ⁻¹ᵁ U)) (π ⁻¹ᵁ U).ι).app T ≪≫
      (Scheme.Modules.pullbackCongr (morphismRestrict_ι τ (π ⁻¹ᵁ U))).app T ≪≫
      ((Scheme.Modules.pullbackComp (τ ⁻¹ᵁ (π ⁻¹ᵁ U)).ι τ).app T).symm ≪≫
      (Scheme.Modules.pullback (τ ⁻¹ᵁ (π ⁻¹ᵁ U)).ι).mapIso eA.symm
  exact (Stacks.RelativeVeryAmple.isAmple_congr _ _ e).mp h1

/-- **Descent of a free divisor with the same contracted curves.** Let `c : X ⟶ Z` be a
contraction over `U` onto a projective variety. A relatively free Cartier divisor `E` on `X` which
vanishes on exactly the curves contracted by `c` among those contracted by `π` is the pull-back of
a Cartier divisor on `Z` ample over `U`. -/
private theorem exists_descent (hπ : IsProjectiveSetting ℂ sX sU π)
    {Z : Scheme.{0}} [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z]
    {sZ : Z ⟶ Spec (.of ℂ)} {c : X ⟶ Z} {ψ : Z ⟶ U}
    (hZp : MMP.Mori.IsProjectiveVariety ℂ sZ) (hc : c ≫ ψ = π) (hs : ψ ≫ sU = sZ)
    [IsProper c] [Surjective c] [IsIso c.c]
    (E : X.CartierDivisor) (hfree : IsRelativelyFreeCartier π E)
    (hcurves : ∀ C : ProperCurve sX, C.IsContractedBy π →
      (C.IsContractedBy c ↔ C.degree ℂ (MMP.CartierDivisor.sheaf E) = 0)) :
    ∃ A₂ : MMP.Mori.Divisor Z, MMP.Flips.IsRelativelyAmpleCartier ψ A₂ ∧
      Nonempty (MMP.CartierDivisor.sheaf E ≅ (Scheme.Modules.pullback c).obj A₂.divisorialSheaf) := by
  obtain ⟨Z₂, i1, i2, i3, sZ₂, c₂, ψ₂, hZ₂, hc₂, hs₂, hp₂, hcp₂, hcs₂, hcc₂, hcapp₂, A, hA,
    ⟨e⟩⟩ := exists_steinModel hπ E hfree
  have hZ₂p := isProjectiveVariety_of_model hπ hZ₂ hs₂ hA
  have hcomp₂ : c₂ ≫ sZ₂ = sX := by rw [← hs₂, ← Category.assoc, hc₂, hπ.comp_eq]
  haveI := hA.1.isInvertibleModule_divisorialSheaf
  have hcurves₂ : ∀ C : ProperCurve sX, C.IsContractedBy π →
      (C.IsContractedBy c ↔ C.IsContractedBy c₂) := fun C hC =>
    (hcurves C hC).trans
      (isContractedBy_iff_degreeOn_eq_zero hZ₂p hc₂ hcomp₂ hA _ e C hC).symm
  obtain ⟨h, hiso, hhc, hhψ⟩ := exists_isIso_of_models hπ hZp hZ₂p hc hc₂ hs hs₂ hcurves₂
  haveI : IsIntegral Z := hZp.toIsIntegral
  have hinv := MMP.Mori.isInvertible_pullback_obj h A.divisorialSheaf
  obtain ⟨A₂, hA₂c, ⟨eA₂⟩⟩ := exists_isCartier_divisorialSheaf_iso_of_isInvertible
    ((Scheme.Modules.pullback h).obj A.divisorialSheaf)
  refine ⟨A₂, ?_, ⟨?_⟩⟩
  · have := isRelativelyAmpleCartier_of_iso_pullback h ψ₂ A.divisorialSheaf
      (fun V hV => hA.2 V hV) A₂ hA₂c eA₂
    rwa [hhψ] at this
  · refine e ≪≫ (Scheme.Modules.pullbackCongr hhc.symm).app _ ≪≫
      ((Scheme.Modules.pullbackComp c h).app _).symm ≪≫
      (Scheme.Modules.pullback c).mapIso eA₂.symm

end Models

section Assembly

attribute [-instance] AlgebraicGeometry.IsVariety.toIsIntegral

variable {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] {π : X ⟶ U}

/-- A real combination of Cartier divisors which is nonnegative on every curve contracted by `π`
is nef over `U`. -/
private theorem isRelativelyNef_sum {s : ℕ} (r : Fin s → ℝ) (L : Fin s → Divisor X)
    (hL : ∀ i, (L i).IsCartier)
    (h : ∀ C : ProperCurve sX, C.IsContractedBy π →
      0 ≤ ∑ i, r i * ((L i).degreeOn ℂ sX C.ι C.dim_le (hL i) : ℝ)) :
    IsRelativelyNef ℂ sX π (∑ i, r i • Divisor.toRDivisor (L i)) := by
  haveI : QuasiCompact sX := inferInstance
  refine ⟨s, r, L, hL, rfl, fun C hC x hx => ?_⟩
  have := (IsRIntersectionNumber.eq_and_linear ℂ sX C).1 _ r L r L x _ hx
    (isRIntersectionNumber_sum_degreeOn' sX _ r L hL rfl C)
  rw [this]
  exact h C hC

/-- The degree of the Cartier divisor `b • ∑ zᵢ Lᵢ` on a proper curve. -/
private theorem degreeOn_smul_sum {s : ℕ} (b : ℕ) (z : Fin s → ℤ) (L : Fin s → Divisor X)
    (hL : ∀ i, (L i).IsCartier) (hW : (((b : ℤ) • ∑ i, z i • L i : Divisor X)).IsCartier)
    (C : ProperCurve sX) :
    (((b : ℤ) • ∑ i, z i • L i : Divisor X).degreeOn ℂ sX C.ι C.dim_le hW : ℝ) =
      b * ∑ i, (z i : ℝ) * ((L i).degreeOn ℂ sX C.ι C.dim_le (hL i) : ℝ) := by
  haveI : QuasiCompact sX := inferInstance
  set W : Divisor X := (b : ℤ) • ∑ i, z i • L i with hWdef
  have hR : Divisor.toRDivisor W = ∑ i, ((b : ℝ) * z i) • Divisor.toRDivisor (L i) := by
    rw [hWdef]
    simp only [map_zsmul, map_sum, Int.cast_smul_eq_zsmul ℝ, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Int.cast_smul_eq_zsmul ℝ]
    push_cast
    rfl
  have h1 := isRIntersectionNumber_sum_degreeOn' sX (Divisor.toRDivisor W) (fun _ : Fin 1 => (1 : ℝ))
    (fun _ => W) (fun _ => hW) (by simp) C
  have h2 := isRIntersectionNumber_sum_degreeOn' sX (Divisor.toRDivisor W)
    (fun i => (b : ℝ) * z i) L hL hR C
  have := (IsRIntersectionNumber.eq_and_linear ℂ sX C).1 _ _ _ _ _ _ _ h1 h2
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul] at this
  rw [this, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The counit of `f^* ⊣ f_*` is an epimorphism at `G` once it is one at an isomorphic `F`. -/
private theorem epi_counit_of_iso' {Z : Scheme.{0}} (f : X ⟶ Z) {F G : X.Modules} (e : F ≅ G)
    (h : Epi ((Scheme.Modules.pullbackPushforwardAdjunction f).counit.app F)) :
    Epi ((Scheme.Modules.pullbackPushforwardAdjunction f).counit.app G) := by
  have hn := (Scheme.Modules.pullbackPushforwardAdjunction f).counit.naturality e.inv
  simp only [Functor.id_map] at hn
  have : (Scheme.Modules.pullbackPushforwardAdjunction f).counit.app G =
      (Scheme.Modules.pushforward f ⋙ Scheme.Modules.pullback f).map e.inv ≫
        (Scheme.Modules.pullbackPushforwardAdjunction f).counit.app F ≫ e.hom := by
    rw [← Category.assoc, hn, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [this]
  infer_instance

/-- A relatively free Cartier divisor is a relatively free `Scheme.CartierDivisor`. -/
private theorem exists_cartierDivisor_free {W : Divisor X} (hW : W.IsCartier)
    (hfree : MMP.Fourfold.IsRelativelyFreeDivisor π W) :
    ∃ E : X.CartierDivisor, Nonempty (W.divisorialSheaf ≅ MMP.CartierDivisor.sheaf E) ∧
      IsRelativelyFreeCartier π E := by
  haveI := hW.isInvertibleModule_divisorialSheaf
  obtain ⟨E, ⟨e⟩⟩ := MMP.Fourfold.exists_nonempty_iso_cartierDivisor_sheaf W.divisorialSheaf
  exact ⟨E, ⟨e⟩, epi_counit_of_iso' π e hfree⟩

/-- **Semiampleness from a rational decomposition.** Let `D' = ∑ dᵢ Lᵢ` and suppose `d` is a
convex combination `∑ w_e c_e` of rational vectors such that each `∑ cᵢ Lᵢ - (K + Δ)` is ample
over `U`, each `∑ cᵢ Lᵢ` is nef over `U`, and `∑ cᵢ Lᵢ` and `D'` vanish on the same curves
contracted by `π`. Then `D'` is semiample over `U`. -/
private theorem isSemiampleOver_of_rat_decomposition
    (hπ : IsProjectiveSetting ℂ sX sU π) [IsNormal U] (hGP : IsGrothendieckProjective π)
    {n : ℕ} {K : Divisor X} {Δ : QDivisor X}
    (hklt : IsKawamataLogTerminal sX n K (QDivisor.toRDivisor Δ)) {s : ℕ} (d : Fin s → ℝ)
    (L : Fin s → Divisor X) (hL : ∀ i, (L i).IsCartier) {N : ℕ} (w : Fin N → ℝ)
    (hw : ∀ e, 0 < w e) (hw1 : ∑ e, w e = 1) (c : Fin N → Fin s → ℚ)
    (hwc : ∀ j, ∑ e, w e * (c e j : ℝ) = d j)
    (hamp : ∀ e, IsRelativelyAmple π (∑ i, (c e i : ℝ) • Divisor.toRDivisor (L i) -
      (Divisor.toRDivisor K + QDivisor.toRDivisor Δ)))
    (hcur : ∀ e, ∀ C : ProperCurve sX, C.IsContractedBy π →
      0 ≤ ∑ i, (c e i : ℝ) * ((L i).degreeOn ℂ sX C.ι C.dim_le (hL i) : ℝ) ∧
        (∑ i, (c e i : ℝ) * ((L i).degreeOn ℂ sX C.ι C.dim_le (hL i) : ℝ) = 0 ↔
          ∑ i, d i * ((L i).degreeOn ℂ sX C.ι C.dim_le (hL i) : ℝ) = 0)) :
    RDivisor.IsSemiampleOver π (∑ i, d i • Divisor.toRDivisor (L i)) := by
  classical
  haveI := hπ.isAlgClosed
  haveI := hπ.charZero
  have hXp : MMP.Mori.IsProjectiveVariety ℂ sX := hπ.isProjectiveVariety_source
  have hUp : MMP.Mori.IsProjectiveVariety ℂ sU := hπ.isProjectiveVariety_target
  have hcomp : π ≫ sU = sX := hπ.comp_eq
  haveI : AlgebraicGeometry.IsVariety ℂ sX := hXp.toIsVariety
  haveI : AlgebraicGeometry.IsVariety ℂ sU := hUp.toIsVariety
  haveI : QuasiCompact sX := inferInstance
  haveI : IsProper π := (hXp.isProjective_of_comp_eq hcomp).isProper
  have hUn : MMP.Mori.IsNormalVariety ℂ sU := ⟨inferInstance, inferInstance⟩
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp at hw1
    · exact h
  let e₀ : Fin N := ⟨0, hN⟩
  -- clearing denominators
  obtain ⟨m, hm, z, hz⟩ := exists_common_den c
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hzR : ∀ e i, (m : ℝ) * (c e i : ℝ) = (z e i : ℝ) := fun e i => by
    have := hz e i
    exact_mod_cast this
  let M : Fin N → Divisor X := fun e => ∑ i, z e i • L i
  have hMc : ∀ e, (M e).IsCartier := fun e =>
    Divisor.mem_cartierSubgroup.mp (AddSubgroup.sum_mem _ fun i _ =>
      AddSubgroup.zsmul_mem _ (Divisor.mem_cartierSubgroup.mpr (hL i)) _)
  have hMR : ∀ e, Divisor.toRDivisor (M e) =
      (m : ℝ) • ∑ i, (c e i : ℝ) • Divisor.toRDivisor (L i) := fun e => by
    simp only [M, map_sum, map_zsmul, Int.cast_smul_eq_zsmul ℝ, Finset.smul_sum, smul_smul, hzR]
  have hMR' : ∀ e, Divisor.toRDivisor (M e) = ∑ i, (z e i : ℝ) • Divisor.toRDivisor (L i) :=
    fun e => by
      simp only [M, map_sum, map_zsmul, Int.cast_smul_eq_zsmul ℝ]
  -- nefness and ampleness of `M e`
  have hnefM : ∀ e, IsRelativelyNef ℂ sX π (Divisor.toRDivisor (M e)) := by
    intro e
    rw [hMR']
    refine isRelativelyNef_sum _ L hL fun C hC => ?_
    have e1 : ∑ i, (z e i : ℝ) * ((L i).degreeOn ℂ sX C.ι C.dim_le (hL i) : ℝ) =
        m * ∑ i, (c e i : ℝ) * ((L i).degreeOn ℂ sX C.ι C.dim_le (hL i) : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [← hzR]; ring
    rw [e1]
    exact mul_nonneg (Nat.cast_nonneg m) (hcur e C hC).1
  have hampM : ∀ e, IsRelativelyAmple π (Divisor.toRDivisor (M e) -
      (Divisor.toRDivisor K + QDivisor.toRDivisor Δ)) := by
    intro e
    have hn : IsRelativelyNef ℂ sX π
        (∑ i, (((m : ℝ) - 1) * (c e i : ℝ)) • Divisor.toRDivisor (L i)) := by
      refine isRelativelyNef_sum _ L hL fun C hC => ?_
      have e1 : ∑ i, ((m : ℝ) - 1) * (c e i : ℝ) *
          ((L i).degreeOn ℂ sX C.ι C.dim_le (hL i) : ℝ) =
          ((m : ℝ) - 1) * ∑ i, (c e i : ℝ) * ((L i).degreeOn ℂ sX C.ι C.dim_le (hL i) : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e1]
      exact mul_nonneg (by linarith) (hcur e C hC).1
    have h := IsRelativelyNef.isRelativelyAmple_add_of_isGrothendieckProjective hUn hGP hcomp hn
      (hamp e)
    have hS : ∑ i, (((m : ℝ) - 1) * (c e i : ℝ)) • Divisor.toRDivisor (L i) =
        ((m : ℝ) - 1) • ∑ i, (c e i : ℝ) • Divisor.toRDivisor (L i) := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_smul]
    rw [hS] at h
    convert h using 1
    rw [hMR e]
    module
  -- relatively free multiples
  have hbfd : ∀ e, ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b →
      MMP.Fourfold.IsRelativelyFreeDivisor π ((b : ℤ) • M e) := fun e =>
    IsKawamataLogTerminal.exists_forall_ge_isRelativelyFreeDivisor hπ hklt (hMc e) (hnefM e)
      (hampM e)
  choose b₀ hb₀ using hbfd
  obtain ⟨b, hbdef⟩ : ∃ b : ℕ, b = Finset.univ.sup b₀ + 1 := ⟨_, rfl⟩
  have hb : 0 < b := by rw [hbdef]; exact Nat.succ_pos _
  have hbe : ∀ e, b₀ e ≤ b := fun e => by
    rw [hbdef]; exact (Finset.le_sup (f := b₀) (Finset.mem_univ e)).trans (Nat.le_succ _)
  let Lw : Fin N → Divisor X := fun e => (b : ℤ) • M e
  have hLwc : ∀ e, (Lw e).IsCartier := fun e => (hMc e).zsmul _
  choose E hEiso hEfree using fun e =>
    exists_cartierDivisor_free (hLwc e) (hb₀ e b (hbe e))
  have hbm : (0 : ℝ) < b * m := by positivity
  have hdegE : ∀ e, ∀ C : ProperCurve sX, ((C.degree ℂ (MMP.CartierDivisor.sheaf (E e)) : ℤ) : ℝ) =
      b * m * ∑ i, (c e i : ℝ) * ((L i).degreeOn ℂ sX C.ι C.dim_le (hL i) : ℝ) := by
    intro e C
    haveI := (hLwc e).isInvertibleModule_divisorialSheaf
    haveI := QuasiCompact.compactSpace_of_compactSpace sX
    have h1 : C.degree ℂ (MMP.CartierDivisor.sheaf (E e)) =
        (Lw e).degreeOn ℂ sX C.ι C.dim_le (hLwc e) :=
      (degreeOn_eq_of_iso ℂ sX C.ι C.dim_le (hEiso e).some).symm
    rw [h1]
    have h2 := degreeOn_smul_sum b (z e) L hL (hLwc e) C
    refine h2.trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← hzR]; ring
  have hzero : ∀ e, ∀ C : ProperCurve sX, C.IsContractedBy π →
      (C.degree ℂ (MMP.CartierDivisor.sheaf (E e)) = 0 ↔
        ∑ i, d i * ((L i).degreeOn ℂ sX C.ι C.dim_le (hL i) : ℝ) = 0) := by
    intro e C hC
    rw [← (hcur e C hC).2, ← Int.cast_eq_zero (α := ℝ), hdegE e C]
    constructor
    · intro h
      exact (mul_eq_zero.mp h).resolve_left hbm.ne'
    · intro h
      rw [h, mul_zero]
  -- the reference model
  obtain ⟨Z, i1, i2, i3, sZ, cZ, ψ, hZ, hcψ, hψs, hψp, hcp, hcs, hcc, hcapp, A₀, hA₀, ⟨e₀iso⟩⟩ :=
    exists_steinModel hπ (E e₀) (hEfree e₀)
  haveI := hψp
  haveI := hcp
  haveI := hcs
  haveI := hcc
  have hZp := isProjectiveVariety_of_model hπ hZ hψs hA₀
  have hcompZ : cZ ≫ sZ = sX := by rw [← hψs, ← Category.assoc, hcψ, hcomp]
  have hcurvesZ : ∀ e, ∀ C : ProperCurve sX, C.IsContractedBy π →
      (C.IsContractedBy cZ ↔ C.degree ℂ (MMP.CartierDivisor.sheaf (E e)) = 0) := by
    intro e C hC
    haveI := hA₀.1.isInvertibleModule_divisorialSheaf
    rw [isContractedBy_iff_degreeOn_eq_zero hZp hcψ hcompZ hA₀ _ e₀iso C hC, hzero e₀ C hC,
      hzero e C hC]
  choose A hA using fun e => exists_descent hπ hZp hcψ hψs (E e) (hEfree e) (hcurvesZ e)
  have hAamp : ∀ e, MMP.Flips.IsRelativelyAmpleCartier ψ (A e) := fun e => (hA e).1
  have hAiso := fun e => (hA e).2
  have hAc : ∀ e, (A e).IsCartier := fun e => (hAamp e).1
  have hdom : IsDominant cZ := inferInstance
  have hB : ∀ e, ∀ Y : irreducibleComponents X,
      cZ (componentGenericPoint X Y) ∉ (A e).supp := fun e =>
    MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant cZ (A e)
  let A' : Fin N → Divisor X := fun e => (A e).pullback (hAc e) (hB e)
  let r : Fin N → ℝ := fun e => w e / ((b : ℝ) * m)
  have hr : ∀ e, 0 < r e := fun e => div_pos (hw e) hbm
  -- the principal divisors
  have hlin : ∀ e, (Lw e).LinearlyEquivalent (A' e) := fun e => by
    exact linearlyEquivalent_of_divisorialSheaf_iso ((hEiso e).some ≪≫ (hAiso e).some ≪≫
      (Divisor.nonempty_divisorialSheaf_pullback_iso (hAc e) cZ (hB e)).some.symm)
  choose φ hφ using hlin
  -- the divisor `D'`
  have hD' : ∑ i, d i • Divisor.toRDivisor (L i) = ∑ e, r e • Divisor.toRDivisor (Lw e) := by
    have h1 : ∀ e, r e • Divisor.toRDivisor (Lw e) =
        w e • ∑ i, (c e i : ℝ) • Divisor.toRDivisor (L i) := by
      intro e
      have : Divisor.toRDivisor (Lw e) =
          ((b : ℝ) * m) • ∑ i, (c e i : ℝ) • Divisor.toRDivisor (L i) := by
        show Divisor.toRDivisor ((b : ℤ) • M e) = _
        rw [map_zsmul, hMR e, ← Int.cast_smul_eq_zsmul ℝ, smul_smul]
        congr 1
      rw [this, smul_smul]
      congr 1
      simp only [r]
      field_simp
    simp only [h1]
    have h2 : ∀ i, d i • Divisor.toRDivisor (L i) =
        ∑ e, (w e * (c e i : ℝ)) • Divisor.toRDivisor (L i) := fun i => by
      rw [← Finset.sum_smul, hwc]
    simp only [h2, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
  refine ⟨Z, i1, i3, i2, ψ, cZ, ∑ e, r e • Divisor.toRDivisor (A e),
    ∑ e, r e • Divisor.toRDivisor (A' e), hψp, hdom, hcψ, ?_, ?_, ?_⟩
  · exact ⟨N, r, A, hN, hr, hAamp, rfl⟩
  · exact ⟨N, r, A, A', hAc, rfl, fun e => ⟨hB e, Divisor.isPullback_pullback (hAc e) (hB e)⟩, rfl⟩
  · refine ⟨N, 0, r, φ, Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, ?_⟩
    rw [hD']
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, ← Finset.sum_sub_distrib,
      ← smul_sub, ← map_sub]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hφ e]

/-- A positive multiple of a divisor semiample over `U` is semiample over `U`. -/
private theorem isSemiampleOver_of_smul {D : RDivisor X} {a : ℝ} (ha : 0 < a)
    (h : RDivisor.IsSemiampleOver π (a • D)) : RDivisor.IsSemiampleOver π D := by
  obtain ⟨Y, i1, i2, i3, ψ, f, H, G, hψ, hf, hfπ, hamp, hpb, hlin⟩ := h
  have hai : 0 < a⁻¹ := inv_pos.mpr ha
  refine ⟨Y, i1, i2, i3, ψ, f, a⁻¹ • H, a⁻¹ • G, hψ, hf, hfπ, ?_, ?_, ?_⟩
  · obtain ⟨m, r, L, hm, hr, hL, rfl⟩ := hamp
    exact ⟨m, fun j => a⁻¹ * r j, L, hm, fun j => mul_pos hai (hr j), hL, by
      rw [Finset.smul_sum]; simp [smul_smul]⟩
  · obtain ⟨m, r, L, L', hLc, hD, hpb', hG⟩ := hpb
    refine ⟨m, fun j => a⁻¹ * r j, L, L', hLc, ?_, hpb', ?_⟩
    · rw [hD, Finset.smul_sum]; simp [smul_smul]
    · rw [hG, Finset.smul_sum]; simp [smul_smul]
  · obtain ⟨k, l, r, φ, s, L, hL, heq⟩ := hlin
    refine ⟨k, l, fun i => a⁻¹ * r i, φ, fun j => a⁻¹ * s j, L, hL, ?_⟩
    have h1 : D - a⁻¹ • G = a⁻¹ • (a • D - G) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
    rw [h1, heq, smul_add, Finset.smul_sum, Finset.smul_sum]
    simp [smul_smul]

/-- A nonnegative multiple of a divisor nef over `U` is nef over `U`. -/
private theorem isRelativelyNef_smul' {D : RDivisor X} (hD : IsRelativelyNef ℂ sX π D) {c : ℝ}
    (hc : 0 ≤ c) : IsRelativelyNef ℂ sX π (c • D) := by
  haveI : QuasiCompact sX := inferInstance
  obtain ⟨m, r, L, hL, hDeq, hnef⟩ := hD
  refine ⟨m, fun j => c * r j, L, hL, by rw [hDeq, Finset.smul_sum]; simp [smul_smul], ?_⟩
  intro C hC x hx
  have h1 := isRIntersectionNumber_sum_degreeOn' sX D r L hL hDeq C
  have h0 := hnef C hC _ h1
  have h2 := isRIntersectionNumber_sum_degreeOn' sX (c • D) (fun j => c * r j) L hL
    (by rw [hDeq, Finset.smul_sum]; simp [smul_smul]) C
  have := (IsRIntersectionNumber.eq_and_linear ℂ sX C).1 _ _ _ _ _ _ _ hx h2
  rw [this]
  have e1 : ∑ j, c * r j * ((L j).degreeOn ℂ sX C.ι C.dim_le (hL j) : ℝ) =
      c * ∑ j, r j * ((L j).degreeOn ℂ sX C.ι C.dim_le (hL j) : ℝ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e1]
  exact mul_nonneg hc h0

/-- A positive multiple of a divisor ample over `U` is ample over `U`. -/
private theorem isRelativelyAmple_smul'' {Y Z : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormal Y]
    [CompactSpace Y] {f : Y ⟶ Z} {A : RDivisor Y} (hA : IsRelativelyAmple f A) {c : ℝ}
    (hc : 0 < c) : IsRelativelyAmple f (c • A) := by
  obtain ⟨m, r, L, hm, hr, hL, rfl⟩ := hA
  exact ⟨m, fun j => c * r j, L, hm, fun j => mul_pos hc (hr j), hL, by
    rw [Finset.smul_sum]; simp [smul_smul]⟩

/-- The difference of two `ℝ`-Cartier divisors is `ℝ`-Cartier. -/
private theorem isCartierCombination_sub' {A B : RDivisor X} (hA : IsCartierCombination A)
    (hB : IsCartierCombination B) : IsCartierCombination (A - B) := by
  obtain ⟨m, r, L, hL, rfl⟩ := hA
  obtain ⟨m', r', L', hL', rfl⟩ := hB
  refine ⟨m + m', Fin.append r (fun j => -r' j), Fin.append L L', fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL j
    · simpa using hL' j
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, sub_eq_add_neg, neg_smul,
      Finset.sum_neg_distrib]

/-- **Step 1: reduction to a rational klt boundary.** Under the hypotheses of the basepoint-free
theorem there is an effective `ℚ`-divisor `Δ'` with `(X, Δ')` klt, `K + Δ'` `ℚ`-Cartier and
`aD - (K + Δ')` ample over `U`. -/
private theorem exists_rational_klt_ample (hπ : IsProjectiveSetting ℂ sX sU π) [IsNormal U]
    (hGP : IsGrothendieckProjective π) {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
    (hΔ : IsKawamataLogTerminal sX n K Δ) {D : RDivisor X} {a : ℝ}
    (hN : IsRelativelyNef ℂ sX π (a • D - (Divisor.toRDivisor K + Δ)))
    (hB : RDivisor.IsBigOver π (a • D - (Divisor.toRDivisor K + Δ))) :
    ∃ Δ' : QDivisor X, Δ'.IsEffective ∧ (Divisor.toQDivisor K + Δ').IsQCartier ∧
      IsKawamataLogTerminal sX n K (QDivisor.toRDivisor Δ') ∧
      IsRelativelyAmple π (a • D - (Divisor.toRDivisor K + QDivisor.toRDivisor Δ')) := by
  classical
  haveI := hπ.isAlgClosed
  haveI := hπ.charZero
  have hXp : MMP.Mori.IsProjectiveVariety ℂ sX := hπ.isProjectiveVariety_source
  have hUp : MMP.Mori.IsProjectiveVariety ℂ sU := hπ.isProjectiveVariety_target
  have hcomp : π ≫ sU = sX := hπ.comp_eq
  haveI : AlgebraicGeometry.IsVariety ℂ sX := hXp.toIsVariety
  haveI : AlgebraicGeometry.IsVariety ℂ sU := hUp.toIsVariety
  haveI : QuasiCompact sX := inferInstance
  haveI : IsProper π := (hXp.isProjective_of_comp_eq hcomp).isProper
  have hUn : MMP.Mori.IsNormalVariety ℂ sU := ⟨inferInstance, inferInstance⟩
  set Nd : RDivisor X := a • D - (Divisor.toRDivisor K + Δ) with hNd
  -- ample plus effective
  obtain ⟨A, hAq, hAamp, B, hB0, hlin⟩ :=
    RDivisor.IsBigOver.exists_isRelativelyAmple_add_nonneg (sX := sX) (sU := sU) hXp.toIsVariety
      (IsProjectiveVariety.isQuasiProjectiveVariety ℂ sU) hcomp hB
  have hlin' : RDivisor.RLinearlyEquivalentOver π (Nd - B) (QDivisor.toRDivisor A) := by
    obtain ⟨k, l, r, φ, s, L, hL, h⟩ := hlin
    exact ⟨k, l, r, φ, s, L, hL, by rw [← h]; abel⟩
  -- `B` is `ℝ`-Cartier
  have hNc : IsCartierCombination Nd := by
    obtain ⟨m, r, L, hL, hD, -⟩ := hN
    exact ⟨m, r, L, hL, by rw [hD]; rfl⟩
  have hAc := hAq.isCartierCombination_toRDivisor
  have hdiffc : IsCartierCombination (Nd - (QDivisor.toRDivisor A + B)) := by
    obtain ⟨⟨p, s, M, hM, hP⟩, -, -⟩ := hlin.isWeilNumericallyEquivalentOver (k := ℂ) (sX := sX)
    exact ⟨p, s, M, hM, by rw [hP]⟩
  have hBc : IsCartierCombination B := by
    have := isCartierCombination_sub' (isCartierCombination_sub' hNc hAc) hdiffc
    convert this using 1
    abel
  -- klt is open
  obtain ⟨t₀, ht₀, hkltt⟩ := hΔ.exists_pos_forall_isKawamataLogTerminal_add_smul
    (DivisorWithCoeffs.isEffective_iff_nonneg.2 hB0) hBc
  set ε : ℝ := min t₀ (1 / 2) with hεdef
  have hε0 : 0 < ε := lt_min ht₀ (by norm_num)
  have hε1 : ε ≤ 1 / 2 := min_le_right _ _
  have hkltε : IsKawamataLogTerminal sX n K (Δ + ε • B) :=
    hkltt ε ⟨hε0.le, min_le_left _ _⟩
  -- `N - B` is ample
  have hNBamp : IsRelativelyAmple π (Nd - B) :=
    IsRelativelyAmple.of_isWeilNumericallyEquivalentOver hXp hUp hcomp hAamp
      hlin'.isWeilNumericallyEquivalentOver
  have hNnef : IsRelativelyNef ℂ sX π ((1 - ε) • Nd) := isRelativelyNef_smul' hN (by linarith)
  have hamp1 : IsRelativelyAmple π (a • D - (Divisor.toRDivisor K + (Δ + ε • B))) := by
    have h := IsRelativelyNef.isRelativelyAmple_add_of_isGrothendieckProjective hUn hGP hcomp
      hNnef (isRelativelyAmple_smul'' hNBamp hε0)
    convert h using 1
    rw [hNd]
    module
  -- rational perturbation
  obtain ⟨B', hB'0, -, hKB', hkltB', hampB'⟩ :=
    exists_isKawamataLogTerminal_toRDivisor_isRelativelyAmple_add_sub sX sU hUn π hcomp n K
      hkltε hamp1
  refine ⟨B', hB'0, hKB', hkltB', ?_⟩
  convert hampB' using 1
  module

/-- **The semiample form for a rational klt boundary.** -/
private theorem isSemiampleOver_of_isKltPair (hπ : IsProjectiveSetting ℂ sX sU π) [IsNormal U]
    (hGP : IsGrothendieckProjective π) {n : ℕ} {K : Divisor X} {Δ : QDivisor X}
    (hΔ0 : 0 ≤ Δ) (hkltF : IsKawamataLogTerminal sX n K (QDivisor.toRDivisor Δ))
    (hkltM : IsKltPair sX n K Δ) {D' : RDivisor X} (hnef : IsRelativelyNef ℂ sX π D')
    (hamp : IsRelativelyAmple π (D' - (Divisor.toRDivisor K + QDivisor.toRDivisor Δ))) :
    RDivisor.IsSemiampleOver π D' := by
  classical
  obtain ⟨s, d, L, hL, hD', hnefp⟩ := hnef
  subst hD'
  obtain ⟨q, w, c, hw0, hw1, hwc, hall⟩ :=
    exists_rat_nef_decomposition hπ hkltM hΔ0 d L hL hnefp hamp
  obtain ⟨N, f, hpos, hsum⟩ := reindex_pos w hw0
  refine isSemiampleOver_of_rat_decomposition hπ hGP hkltF d L hL (N := N) (fun e => w (f e))
    hpos ?_ (fun e => c (f e)) ?_ (fun e => (hall (f e)).1) (fun e => (hall (f e)).2)
  · have := hsum (fun _ => 1)
    simp only [mul_one] at this
    rw [← this]
    exact hw1
  · intro j
    have := hsum (fun a => (c a j : ℝ))
    rw [← this]
    exact hwc j

end Assembly

/-- **Basepoint-free theorem, semiample form.** Let `π : X ⟶ U` be a morphism of normal complex
projective varieties, `(X, Δ)` a klt pair with canonical divisor `K`, `D` an `ℝ`-Cartier divisor
nef over `U`, and `a > 0` with `a • D - (K + Δ)` nef and big over `U`. Then `D` is semiample
over `U`. -/
@[mmp "thm_bcv_base_point_free"]
public theorem IsKawamataLogTerminal.isSemiampleOver
    {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] [IsNormal U] {π : X ⟶ U}
    (hπ : IsProjectiveSetting ℂ sX sU π) {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
    (hΔ : IsKawamataLogTerminal sX n K Δ) {D : RDivisor X}
    (hD : IsRelativelyNef ℂ sX π D) {a : ℝ} (ha : 0 < a)
    (hN : IsRelativelyNef ℂ sX π (a • D - (Divisor.toRDivisor K + Δ)))
    (hB : RDivisor.IsBigOver π (a • D - (Divisor.toRDivisor K + Δ))) :
    RDivisor.IsSemiampleOver π D := by
  classical
  have hGP : IsGrothendieckProjective π := hB.1
  obtain ⟨Δ', hΔ'0, hKΔ', hkltΔ', hampΔ'⟩ := exists_rational_klt_ample hπ hGP hΔ hN hB
  obtain ⟨hlv, hK, -, -⟩ := id hΔ
  have hXn : MMP.Mori.IsNormalVariety ℂ sX := hlv.isNormalVariety
  haveI := hπ.isAlgClosed
  haveI := hπ.charZero
  haveI : PerfectField ℂ := inferInstance
  have hkltM : IsKltPair sX n K Δ' :=
    (MMP.Fourfold.isKawamataLogTerminal_iff_isKltPair sX n K Δ' hXn hK hkltΔ'.1.isBoundary
      hKΔ').1 hkltΔ'
  have hsemi := isSemiampleOver_of_isKltPair hπ hGP (DivisorWithCoeffs.isEffective_iff_nonneg.1 hΔ'0)
    hkltΔ' hkltM (isRelativelyNef_smul' hD ha.le) hampΔ'
  exact isSemiampleOver_of_smul ha hsemi

end MMP.Flips
