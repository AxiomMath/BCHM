module
public import MMP.Analysis.Convex.Fan.WeaklySemistable.Defs
public import MMP.Analysis.Convex.RationalCone.GeneratedByRays
public import MMP.Analysis.Convex.RationalCone.FiniteRays
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Ring.Lemmas

/-!
# Slices of a weakly semistable cone

Let `(σ, φ : N → ℤ^k)` be a weakly semistable cone and `w ∈ ℕ^k`. The slice
`σ ∩ φ_ℝ⁻¹(w)` of `σ` over `w` is a lattice polytope: it is the convex hull of a non-empty finite
set `S_w` of lattice points of `σ` lying over `w`. Writing `V_j` for the primitive ray generators
`v_ρ` with `φ(v_ρ) = e_j`, one can take `S_w` to be the set of sums `∑ j, w_j v_j` with
`v_j ∈ V_j`, and the slice is the Minkowski sum `∑ j, w_j conv(V_j)`.

## Main results

* `PointedCone.IsWeaklySemistable.exists_finset_convexHull_eq_inter_preimage`: for a weakly
  semistable cone `(σ, φ)` with `σ` salient and rational polyhedral and `w : ι → ℕ`, there is a
  non-empty finset `S ⊆ N` of lattice points of `σ` with `φ v = w` for `v ∈ S`, whose convex hull
  in `𝕜 ⊗[ℤ] N` is `σ ∩ φ_𝕜⁻¹(w)`.

## Implementation notes

`N` is a finite free `ℤ`-module paired perfectly with `M` by `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ`, `N_ℝ` is the
base change `𝕜 ⊗[ℤ] N` for a linearly ordered field `𝕜`, and `ℤ^k` is `ι → ℤ`. The map `φ_ℝ` is
the base change `φ.baseChange 𝕜 : 𝕜 ⊗[ℤ] N →ₗ[𝕜] 𝕜 ⊗[ℤ] (ι → ℤ)`, and the point `w ∈ ℕ^k` of
`ℝ^k` is `1 ⊗ₜ w`. A lattice point `v ∈ N ∩ σ` is a `v : N` with `1 ⊗ₜ v ∈ σ`. A cone is strictly
convex and rational polyhedral, which is recorded by the hypotheses
`PointedCone.IsRationalPolyhedral σ` and salience of `σ`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open TensorProduct

public section

namespace MMP

/-- The set of primitive generators of the rays of `σ`. -/
private def primGen {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup M] [AddCommGroup N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ)
    (σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) : Set N :=
  {v | ∃ ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N), PointedCone.IsRayOf p ρ σ ∧
        TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun k : ℕ => k • v) ∧
        ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v}}

private lemma finite_primGen {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient) :
    (primGen p σ).Finite := by
  have hR := PointedCone.IsRationalPolyhedral.finite_setOf_isRayOf hσ p
  refine (hR.biUnion (t := fun ρ => {v : N |
    TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun k : ℕ => k • v) ∧
      ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v}}) ?_).subset ?_
  · intro ρ hρ
    refine Set.Subsingleton.finite (fun a ha b hb => ?_)
    exact (PointedCone.IsRayOf.existsUnique_primitive_generator (p := p) hσ hσs hρ).unique ha hb
  · exact fun v ⟨ρ, hρ, h1, h2⟩ => Set.mem_iUnion₂.mpr ⟨ρ, hρ, h1, h2⟩

private lemma single_one_inj {ι : Type*} [DecidableEq ι] {j j' : ι}
    (h : (Pi.single j 1 : ι → ℤ) = Pi.single j' 1) : j = j' := by
  by_contra hne
  have := congrFun h j
  simp [hne] at this

/-- The `j`-th coordinate on `𝕜 ⊗[ℤ] (ι → ℤ)`. -/
private noncomputable def coordBC (𝕜 : Type*) {ι : Type*} [Field 𝕜] (j : ι) :
    𝕜 ⊗[ℤ] (ι → ℤ) →ₗ[𝕜] 𝕜 :=
  (TensorProduct.AlgebraTensorModule.rid ℤ 𝕜 𝕜).toLinearMap ∘ₗ
    (LinearMap.proj j : (ι → ℤ) →ₗ[ℤ] ℤ).baseChange 𝕜

private lemma coordBC_tmul {𝕜 ι : Type*} [Field 𝕜] (j : ι) (c : 𝕜) (f : ι → ℤ) :
    coordBC 𝕜 j (c ⊗ₜ[ℤ] f) = (f j : ℤ) • c := by
  simp [coordBC]

private lemma exists_nonneg_sum_of_mem_hull {𝕜 V N : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup V] [Module 𝕜 V] (g : N → V) (T : Finset N) {u : V}
    (hu : u ∈ _root_.PointedCone.hull 𝕜 (g '' (T : Set N))) :
    ∃ lam : N → 𝕜, (∀ v, 0 ≤ lam v) ∧ u = ∑ v ∈ T, lam v • g v := by
  classical
  refine Submodule.span_induction
    (p := fun x _ => ∃ lam : N → 𝕜, (∀ v, 0 ≤ lam v) ∧ x = ∑ v ∈ T, lam v • g v) ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨a, ha, rfl⟩
    have ha' : a ∈ T := ha
    refine ⟨fun v => if v = a then 1 else 0, fun v => by dsimp only; split_ifs <;> simp, ?_⟩
    simp [ite_smul, Finset.sum_ite_eq', ha']
  · exact ⟨0, fun _ => le_rfl, by simp⟩
  · rintro x y - - ⟨l1, h1, e1⟩ ⟨l2, h2, e2⟩
    exact ⟨l1 + l2, fun v => add_nonneg (h1 v) (h2 v),
      by simp [e1, e2, add_smul, Finset.sum_add_distrib]⟩
  · rintro c x - ⟨l, h, e⟩
    refine ⟨fun v => (c : 𝕜) * l v, fun v => mul_nonneg c.2 (h v), ?_⟩
    change (c : 𝕜) • x = _
    rw [e, Finset.smul_sum]
    simp [smul_smul]

private lemma sum_smul_mem_convexHull {𝕜 V ι : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup V] [Module 𝕜 V] [Fintype ι] (T : ι → Set V)
    (a : ι → 𝕜) (c : ι → V) (hc : ∀ j, c j ∈ convexHull 𝕜 (T j)) :
    ∑ j, a j • c j ∈
      convexHull 𝕜 ((fun f : ι → V => ∑ j, a j • f j) '' Set.pi Set.univ T) := by
  let L : (ι → V) →ₗ[𝕜] V := ∑ j, a j • LinearMap.proj j
  have hL : ∀ f, L f = ∑ j, a j • f j := by intro f; simp [L]
  have : (fun f : ι → V => ∑ j, a j • f j) = L := funext fun f => (hL f).symm
  rw [this, ← LinearMap.image_convexHull, convexHull_pi]
  exact ⟨c, fun j _ => hc j, hL c⟩

private lemma finite_of_forall_exists_single {N ι : Type*} [AddCommGroup N] [DecidableEq ι]
    {φ : N →ₗ[ℤ] (ι → ℤ)} {G : Set N} (hG : G.Finite)
    (h : ∀ j : ι, ∃ v ∈ G, φ v = Pi.single j 1) : Finite ι := by
  choose V hV hφV using h
  have hinj : Function.Injective (fun j => (⟨V j, hV j⟩ : G)) := fun j j' h =>
    single_one_inj ((hφV j).symm.trans ((congrArg φ (congrArg Subtype.val h)).trans (hφV j')))
  haveI := hG.to_subtype
  exact Finite.of_injective _ hinj

private lemma tmul_sum_nsmul {𝕜 N ι : Type*} [Field 𝕜] [AddCommGroup N] [Fintype ι]
    (w : ι → ℕ) (f : ι → N) :
    (1 : 𝕜) ⊗ₜ[ℤ] (∑ j, w j • f j) = ∑ j, w j • ((1 : 𝕜) ⊗ₜ[ℤ] f j) := by
  simp [TensorProduct.tmul_sum, TensorProduct.tmul_smul]

private lemma tmul_sum_nsmul_mem_fibre {𝕜 N ι : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup N] [Fintype ι] [DecidableEq ι]
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} {φ : N →ₗ[ℤ] (ι → ℤ)} (w : ι → ℕ) (f : ι → N)
    (hσ : ∀ j, (1 : 𝕜) ⊗ₜ[ℤ] f j ∈ σ) (hφ : ∀ j, φ (f j) = Pi.single j 1) :
    (1 : 𝕜) ⊗ₜ[ℤ] (∑ j, w j • f j) ∈ σ ∧ φ (∑ j, w j • f j) = fun j => (w j : ℤ) := by
  refine ⟨?_, ?_⟩
  · rw [tmul_sum_nsmul]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_of_tower_mem _ _ (hσ j)
  · rw [map_sum]
    funext k
    simp only [map_nsmul, Finset.sum_apply]
    rw [Finset.sum_eq_single k]
    · rw [hφ k]
      simp
    · intro j _ hjk
      rw [hφ j]
      simp [hjk.symm]
    · simp

private lemma sum_eq_sum_fibres {N ι V : Type*} [AddCommGroup N] [AddCommMonoid V] [Fintype ι]
    [DecidableEq ι] {φ : N →ₗ[ℤ] (ι → ℤ)} {Gf : Finset N} {Vf : ι → Finset N}
    (hG : ∀ v ∈ Gf, ∃ j : ι, φ v = Pi.single j 1)
    (hVf : ∀ j v, v ∈ Vf j ↔ v ∈ Gf ∧ φ v = Pi.single j 1) (F : N → V) :
    ∑ v ∈ Gf, F v = ∑ j, ∑ v ∈ Vf j, F v := by
  classical
  have hfil : ∀ j, Vf j = Gf.filter (fun v => φ v = Pi.single j 1) := fun j => by
    ext v
    rw [hVf, Finset.mem_filter]
  simp only [hfil, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv => ?_
  obtain ⟨j', hj'⟩ := hG v hv
  rw [Finset.sum_eq_single j']
  · simp [hj']
  · intro j _ hne
    have : ¬ φ v = Pi.single j 1 := fun e => hne (single_one_inj (hj'.symm.trans e)).symm
    simp [this]
  · simp

private lemma sum_fibre_eq {𝕜 N ι : Type*} [Field 𝕜] [AddCommGroup N] [Fintype ι] [DecidableEq ι]
    {φ : N →ₗ[ℤ] (ι → ℤ)} {Gf : Finset N} {Vf : ι → Finset N}
    (hG : ∀ v ∈ Gf, ∃ j : ι, φ v = Pi.single j 1)
    (hVf : ∀ j v, v ∈ Vf j ↔ v ∈ Gf ∧ φ v = Pi.single j 1)
    {lam : N → 𝕜} {u : 𝕜 ⊗[ℤ] N} (hulam : u = ∑ v ∈ Gf, lam v • ((1 : 𝕜) ⊗ₜ[ℤ] v))
    (w : ι → ℕ) (hu : φ.baseChange 𝕜 u = (1 : 𝕜) ⊗ₜ[ℤ] (fun j => (w j : ℤ))) (j : ι) :
    ∑ v ∈ Vf j, lam v = (w j : 𝕜) := by
  classical
  have h1 : coordBC 𝕜 j (φ.baseChange 𝕜 u) = (w j : 𝕜) := by
    rw [hu, coordBC_tmul]
    simp
  have hfil : Vf j = Gf.filter (fun v => φ v = Pi.single j 1) := by
    ext v
    rw [hVf, Finset.mem_filter]
  have h2 : coordBC 𝕜 j (φ.baseChange 𝕜 u) = ∑ v ∈ Vf j, lam v := by
    rw [hulam, map_sum, map_sum]
    simp only [map_smul, LinearMap.baseChange_tmul, coordBC_tmul]
    rw [hfil, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v hv => ?_
    obtain ⟨j', hj'⟩ := hG v hv
    rw [hj']
    by_cases h : j = j'
    · subst h
      simp
    · have : (Pi.single j' 1 : ι → ℤ) ≠ Pi.single j 1 := fun e => h (single_one_inj e).symm
      simp [h, this]
  rw [← h2, h1]

private lemma exists_smul_mem_convexHull_of_sum_eq {𝕜 V N : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup V] [Module 𝕜 V] (g : N → V) {T : Finset N}
    (hT : T.Nonempty) {lam : N → 𝕜} (hlam : ∀ v, 0 ≤ lam v) {a : 𝕜} (ha : 0 ≤ a)
    (h : ∑ v ∈ T, lam v = a) :
    ∃ c ∈ convexHull 𝕜 (g '' (T : Set N)), a • c = ∑ v ∈ T, lam v • g v := by
  by_cases hw : a = 0
  · have h0 : ∀ v ∈ T, lam v = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => hlam v)).mp (h.trans hw)
    obtain ⟨v0, hv0⟩ := hT
    refine ⟨g v0, subset_convexHull 𝕜 _ ⟨v0, hv0, rfl⟩, ?_⟩
    rw [hw, zero_smul]
    exact (Finset.sum_eq_zero fun v hv => by rw [h0 v hv, zero_smul]).symm
  · have hwpos : 0 < a := lt_of_le_of_ne ha (Ne.symm hw)
    refine ⟨∑ v ∈ T, (lam v / a) • g v, ?_, ?_⟩
    · refine (convex_convexHull 𝕜 _).sum_mem
        (fun v _ => div_nonneg (hlam v) hwpos.le) ?_
        (fun v hv => subset_convexHull 𝕜 _ ⟨v, hv, rfl⟩)
      rw [← Finset.sum_div, h, div_self hw]
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [smul_smul]
      congr 1
      field_simp

private lemma mem_convexHull_image_of_mem_hull {𝕜 N ι : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup N] [DecidableEq N] [Fintype ι] [DecidableEq ι]
    {φ : N →ₗ[ℤ] (ι → ℤ)} {Gf : Finset N} {Vf : ι → Finset N}
    (hG : ∀ v ∈ Gf, ∃ j : ι, φ v = Pi.single j 1)
    (hVf : ∀ j v, v ∈ Vf j ↔ v ∈ Gf ∧ φ v = Pi.single j 1) (hVne : ∀ j, (Vf j).Nonempty)
    (w : ι → ℕ) {u : 𝕜 ⊗[ℤ] N}
    (hσ : u ∈ _root_.PointedCone.hull 𝕜 ((fun v : N => (1 : 𝕜) ⊗ₜ[ℤ] v) '' (Gf : Set N)))
    (hu : φ.baseChange 𝕜 u = (1 : 𝕜) ⊗ₜ[ℤ] (fun j => (w j : ℤ))) :
    u ∈ convexHull 𝕜 ((fun v : N => (1 : 𝕜) ⊗ₜ[ℤ] v) ''
      (↑((Fintype.piFinset Vf).image fun f : ι → N => ∑ j, w j • f j) : Set N)) := by
  obtain ⟨lam, hlam0, hulam⟩ :=
    exists_nonneg_sum_of_mem_hull (fun v : N => (1 : 𝕜) ⊗ₜ[ℤ] v) Gf hσ
  choose c hcmem hceq using fun j => exists_smul_mem_convexHull_of_sum_eq
    (fun v : N => (1 : 𝕜) ⊗ₜ[ℤ] v) (hVne j) hlam0 (Nat.cast_nonneg _)
    (sum_fibre_eq hG hVf hulam w hu j)
  have hmem := sum_smul_mem_convexHull
    (fun j => (fun v : N => (1 : 𝕜) ⊗ₜ[ℤ] v) '' (Vf j : Set N)) (fun j => (w j : 𝕜)) c hcmem
  have hu_eq : u = ∑ j, (w j : 𝕜) • c j :=
    hulam.trans <|
      (sum_eq_sum_fibres hG hVf fun v => lam v • ((1 : 𝕜) ⊗ₜ[ℤ] v)).trans
        (Finset.sum_congr rfl fun j _ => (hceq j).symm)
  rw [hu_eq]
  refine convexHull_mono ?_ hmem
  rintro _ ⟨f, hf, rfl⟩
  have : ∀ j, ∃ x ∈ (Vf j : Set N), (1 : 𝕜) ⊗ₜ[ℤ] x = f j := fun j => hf j (Set.mem_univ j)
  choose x hx hxf using this
  refine ⟨∑ j, w j • x j, Finset.mem_coe.mpr (Finset.mem_image.mpr
    ⟨x, Fintype.mem_piFinset.mpr hx, rfl⟩), ?_⟩
  change (1 : 𝕜) ⊗ₜ[ℤ] (∑ j, w j • x j) = ∑ j, (w j : 𝕜) • f j
  rw [tmul_sum_nsmul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hxf j, Nat.cast_smul_eq_nsmul]

/-- **Slices of a ws cone.** Let `(σ, φ)` be a weakly semistable cone with `σ ⊆ 𝕜 ⊗[ℤ] N` salient
and rational polyhedral, and let `w : ι → ℕ`. Then there is a non-empty finite set `S` of lattice
points `v ∈ N` with `1 ⊗ₜ v ∈ σ` and `φ v = w`, whose convex hull is the slice
`σ ∩ φ_𝕜⁻¹(w)`. -/
@[mmp "lem_tsr_ws_fibre_polytope"]
public theorem PointedCone.IsWeaklySemistable.exists_finset_convexHull_eq_inter_preimage
    {𝕜 M N ι : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup M]
    [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] [DecidableEq ι]
    {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} [p.IsPerfPair] {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    {φ : N →ₗ[ℤ] (ι → ℤ)} (hws : PointedCone.IsWeaklySemistable p σ φ)
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    (w : ι → ℕ) :
    ∃ S : Finset N, S.Nonempty ∧
      (∀ v ∈ S, (1 : 𝕜) ⊗ₜ[ℤ] v ∈ σ ∧ φ v = fun j => (w j : ℤ)) ∧
      convexHull 𝕜 ((fun v : N => (1 : 𝕜) ⊗ₜ[ℤ] v) '' (S : Set N)) =
        (σ : Set (𝕜 ⊗[ℤ] N)) ∩
          φ.baseChange 𝕜 ⁻¹' {(1 : 𝕜) ⊗ₜ[ℤ] (fun j => (w j : ℤ))} := by
  classical
  have hGfin := finite_primGen p hσ hσs
  have hG_j : ∀ v ∈ primGen p σ, ∃ j : ι, φ v = Pi.single j 1 :=
    fun v ⟨ρ, hρ, h1, h2⟩ => hws.2 ρ hρ v h1 h2
  have hj_G : ∀ j : ι, ∃ v ∈ primGen p σ, φ v = Pi.single j 1 := by
    intro j
    obtain ⟨ρ, v, hρ, h1, h2, m, hm, hφ⟩ := hws.1.2 j
    refine ⟨v, ⟨ρ, hρ, h1, h2⟩, ?_⟩
    obtain ⟨j', hj'⟩ := hws.2 ρ hρ v h1 h2
    have hjj : j' = j := by
      by_contra hne
      have := congrFun (hφ.symm.trans hj') j'
      simp [hne] at this
    rw [hj', hjj]
  haveI : Finite ι := finite_of_forall_exists_single hGfin hj_G
  haveI := Fintype.ofFinite ι
  have hσeq : σ = _root_.PointedCone.hull 𝕜
      ((fun v : N => (1 : 𝕜) ⊗ₜ[ℤ] v) '' (primGen p σ)) :=
    PointedCone.IsRationalPolyhedral.eq_hull_primitive_generators p hσ hσs
  have hmemσ : ∀ v ∈ primGen p σ, (1 : 𝕜) ⊗ₜ[ℤ] v ∈ σ := by
    intro v hv
    have : (1 : 𝕜) ⊗ₜ[ℤ] v ∈ _root_.PointedCone.hull 𝕜
        ((fun v : N => (1 : 𝕜) ⊗ₜ[ℤ] v) '' (primGen p σ)) := Submodule.subset_span ⟨v, hv, rfl⟩
    rwa [← hσeq] at this
  obtain ⟨Gf, hGf⟩ : ∃ Gf : Finset N, ∀ v, v ∈ Gf ↔ v ∈ primGen p σ :=
    ⟨hGfin.toFinset, fun v => Set.Finite.mem_toFinset hGfin⟩
  obtain ⟨Vf, hVf⟩ : ∃ Vf : ι → Finset N, ∀ j v, v ∈ Vf j ↔ v ∈ Gf ∧ φ v = Pi.single j 1 :=
    ⟨fun j => Gf.filter (fun v => φ v = Pi.single j 1), fun j v => by simp⟩
  have hVne : ∀ j, (Vf j).Nonempty := fun j => by
    obtain ⟨v, hv, hφ⟩ := hj_G j
    exact ⟨v, (hVf j v).mpr ⟨(hGf v).mpr hv, hφ⟩⟩
  let S : Finset N := (Fintype.piFinset Vf).image (fun f : ι → N => ∑ j, w j • f j)
  have hS : ∀ v ∈ S, (1 : 𝕜) ⊗ₜ[ℤ] v ∈ σ ∧ φ v = fun j => (w j : ℤ) := by
    intro v hv
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hv
    have hf' : ∀ j, f j ∈ Vf j := Fintype.mem_piFinset.mp hf
    exact tmul_sum_nsmul_mem_fibre w f
      (fun j => hmemσ _ ((hGf _).mp ((hVf j _).mp (hf' j)).1)) fun j => ((hVf j _).mp (hf' j)).2
  refine ⟨S, (Fintype.piFinset_nonempty.mpr hVne).image _, hS, Set.Subset.antisymm ?_ ?_⟩
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨h1, h2⟩ := hS v hv
      refine ⟨h1, ?_⟩
      change φ.baseChange 𝕜 ((1 : 𝕜) ⊗ₜ[ℤ] v) = _
      rw [LinearMap.baseChange_tmul, h2]
    · exact ((σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).convex).inter
        ((convex_singleton _).linear_preimage (φ.baseChange 𝕜))
  · rintro u ⟨huσ, hu⟩
    have hcoe : (Gf : Set N) = primGen p σ := Set.ext hGf
    have huσ' : u ∈ σ := huσ
    rw [hσeq, ← hcoe] at huσ'
    exact mem_convexHull_image_of_mem_hull (fun v hv => hG_j v ((hGf v).mp hv)) hVf hVne w huσ' hu

end MMP

end
