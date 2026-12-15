module
public import Mathlib
public import MMP.Attr
public import MMP.Analysis.Convex.RationalCone.Ray
public import MMP.Analysis.Convex.Fan.WeaklySemistable.Vertical
public import MMP.LinearAlgebra.SaturatedSublattice

/-!
# Verticality of a cone in a sublattice cut out by dual coordinates

Let `N` be a lattice, `σ ⊆ N_ℝ` a cone, `φ : N → ℤ^k` a homomorphism, `u₁, …, u_k` a basis of
`ℤ^k` with dual basis `u₁*, …, u_k*` and `r ≤ k`. Suppose that for every ray `ρ` of `σ` the
primitive generator `v_ρ` satisfies `φ(v_ρ) = m_ρ u_{l(ρ)}` for some `l(ρ) ≤ r` and an integer
`m_ρ > 0`, and that every `l ≤ r` is `l(ρ)` for some ray `ρ`. Let
`N₁ = {n ∈ N : ⟨u_l*, φ(n)⟩ = 0 for r < l}` and `φ₁ : N₁ → ℤ^r`, `n ↦ (⟨u_l*, φ(n)⟩)_{l ≤ r}`.
Then the generators `v_ρ` lie in `N₁`, `σ` lies in `(N₁)_ℝ`, and the pair `(σ ⊆ (N₁)_ℝ, φ₁)` is
vertical, each ray `ρ` corresponding to the index `l(ρ)`.

## Main results

* `PointedCone.isVertical_of_map_subtype_baseChange_eq`: the pair `(σ ⊆ (N₁)_ℝ, φ₁)` is vertical.

## Implementation notes

* The indices `l ≤ r` are `Fin r`, embedded in `Fin k` by `Fin.castLE`, and `⟨u_l*, φ(n)⟩` is
  `u.dualBasis l (φ n)`. The lattice `N₁` and the homomorphism `φ₁` are arguments characterised
  by hypotheses.
* The cone `σ`, regarded in `(N₁)_ℝ`, is a pointed cone `σ₁ ⊆ ℝ ⊗[ℤ] N₁` whose image in
  `ℝ ⊗[ℤ] N` under the real extension of the inclusion `N₁ ⊆ N` is `σ`. Since `ℝ` is flat over
  `ℤ`, this real extension is injective, so `σ₁` is determined by `σ`.
* Faces are exposed faces and rays are `PointedCone.IsRayOf` for the evaluation pairing of
  `Module.Dual ℤ N`; the primitive generator `v` of a ray `ρ` is described as in
  `PointedCone.IsVertical`, by `ρ ∩ N = ℕ v` and `ρ = ℝ_{≥0} v`.
* Verticality (`PointedCone.IsVertical`) is a condition on the rays alone. The inclusion
  `φ_ℝ(σ) ⊆ cone(u₁, …, u_r)`, and the requirement that `σ` be rational polyhedral and strictly
  convex, enter neither the argument nor the conclusion, and are not assumed.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open TensorProduct

namespace MMP

private theorem pair_comp {N : Type*} [AddCommGroup N] (N₁ : Submodule ℤ N)
    (y : ℝ ⊗[ℤ] N₁) (m : ℝ ⊗[ℤ] Module.Dual ℤ N) :
    pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N).flip
        (N₁.subtype.baseChange ℝ y) m =
      pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ N₁ →ₗ[ℤ] Module.Dual ℤ N₁).flip y
        ((N₁.subtype.dualMap).baseChange ℝ m) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul a x =>
    induction m using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul c f => simp [mul_comm]

private theorem inj_base {N : Type*} [AddCommGroup N] (N₁ : Submodule ℤ N) :
    Function.Injective (N₁.subtype.baseChange ℝ) :=
  Module.Flat.lTensor_preserves_injective_linearMap _ N₁.injective_subtype

private theorem tf_quot {N ι : Type*} [AddCommGroup N] (g : N →ₗ[ℤ] (ι → ℤ)) :
    Module.IsTorsionFree ℤ (N ⧸ LinearMap.ker g) := by
  refine ⟨fun r hr => ?_⟩
  have hr0 : r ≠ 0 := isRegular_iff_ne_zero.1 hr
  intro x y hxy
  induction x using Submodule.Quotient.induction_on with | _ x =>
  induction y using Submodule.Quotient.induction_on with | _ y =>
  have h : (Submodule.Quotient.mk (r • x - r • y) : N ⧸ LinearMap.ker g) = 0 := by
    simpa [sub_eq_zero] using hxy
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker] at h
  have : r • (g (x - y)) = 0 := by simpa [smul_sub] using h
  have h2 : g (x - y) = 0 := by
    rcases smul_eq_zero.1 this with h | h
    · exact absurd h hr0
    · exact h
  have : x - y ∈ LinearMap.ker g := h2
  rw [← sub_eq_zero]
  rw [← Submodule.Quotient.mk_sub]
  exact (Submodule.Quotient.mk_eq_zero _).2 this

private theorem exists_retraction {N ι : Type*} [AddCommGroup N] [Module.Finite ℤ N]
    (g : N →ₗ[ℤ] (ι → ℤ)) :
    ∃ π : N →ₗ[ℤ] LinearMap.ker g, π ∘ₗ (LinearMap.ker g).subtype = LinearMap.id := by
  haveI := tf_quot g
  haveI : Module.Free ℤ (N ⧸ LinearMap.ker g) := Module.free_of_finite_type_torsion_free'
  obtain ⟨h, hh⟩ := Module.projective_lifting_property (LinearMap.ker g).mkQ LinearMap.id
    (LinearMap.ker g).mkQ_surjective
  have key : ∀ n, n - h ((LinearMap.ker g).mkQ n) ∈ LinearMap.ker g := by
    intro n
    have := LinearMap.congr_fun hh ((LinearMap.ker g).mkQ n)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, this, sub_self]
  refine ⟨LinearMap.codRestrict _ (LinearMap.id - h ∘ₗ (LinearMap.ker g).mkQ) key, ?_⟩
  ext n
  have h0 : (Submodule.Quotient.mk (n : N) : N ⧸ LinearMap.ker g) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 n.2
  simp [h0]

private theorem dual_retract {N : Type*} [AddCommGroup N] (N₁ : Submodule ℤ N) (π : N →ₗ[ℤ] N₁)
    (hπ : π ∘ₗ N₁.subtype = LinearMap.id) (m₁ : ℝ ⊗[ℤ] Module.Dual ℤ N₁) :
    (N₁.subtype.dualMap).baseChange ℝ ((π.dualMap).baseChange ℝ m₁) = m₁ := by
  induction m₁ using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul c f =>
    simp only [LinearMap.baseChange_tmul]
    congr 1
    ext x
    simp [LinearMap.dualMap_apply]
    have := LinearMap.congr_fun hπ x
    simp at this
    rw [this]

private theorem isRayOf_map_iff {N : Type*} [AddCommGroup N] (N₁ : Submodule ℤ N)
    (π : N →ₗ[ℤ] N₁)
    (hπ : π ∘ₗ N₁.subtype = LinearMap.id) (σ₁ ρ₁ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N₁)) :
    PointedCone.IsRayOf (LinearMap.id : Module.Dual ℤ N₁ →ₗ[ℤ] Module.Dual ℤ N₁) ρ₁ σ₁ ↔
    PointedCone.IsRayOf (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
      (ρ₁.map (N₁.subtype.baseChange ℝ)) (σ₁.map (N₁.subtype.baseChange ℝ)) := by
  have hinj := inj_base N₁
  have hD := dual_retract N₁ π hπ
  have hspan : Module.finrank ℝ (Submodule.span ℝ (ρ₁ : Set (ℝ ⊗[ℤ] N₁))) =
      Module.finrank ℝ (Submodule.span ℝ
        ((ρ₁.map (N₁.subtype.baseChange ℝ) : _root_.PointedCone ℝ _) : Set (ℝ ⊗[ℤ] N))) := by
    rw [PointedCone.coe_map, ← Submodule.map_span]
    exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _)
  unfold PointedCone.IsRayOf PointedCone.IsExposedFaceOf
  rw [hspan]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨m₁, hm₁, h⟩
    refine ⟨(π.dualMap).baseChange ℝ m₁, ?_, ?_⟩
    · rw [PointedCone.mem_dual]
      intro x hx
      obtain ⟨y, hy, rfl⟩ := PointedCone.mem_map.1 hx
      rw [pair_comp, hD]
      exact PointedCone.mem_dual.1 hm₁ hy
    · ext x
      constructor
      · intro hx
        obtain ⟨y, hy, rfl⟩ := PointedCone.mem_map.1 hx
        have h1 : y ∈ (ρ₁ : Set (ℝ ⊗[ℤ] N₁)) := hy
        rw [h] at h1
        obtain ⟨hyσ, hy0⟩ := h1
        exact ⟨PointedCone.mem_map.2 ⟨y, hyσ, rfl⟩,
          by rw [Set.mem_setOf_eq, pair_comp, hD]; exact hy0⟩
      · rintro ⟨hx, hx0⟩
        obtain ⟨y, hy, rfl⟩ := PointedCone.mem_map.1 hx
        rw [Set.mem_setOf_eq, pair_comp, hD] at hx0
        have h1 : y ∈ (ρ₁ : Set (ℝ ⊗[ℤ] N₁)) := by rw [h]; exact ⟨hy, hx0⟩
        exact PointedCone.mem_map.2 ⟨y, h1, rfl⟩
  · rintro ⟨m, hm, h⟩
    refine ⟨(N₁.subtype.dualMap).baseChange ℝ m, ?_, ?_⟩
    · rw [PointedCone.mem_dual]
      intro y hy
      rw [← pair_comp]
      exact PointedCone.mem_dual.1 hm (PointedCone.mem_map.2 ⟨y, hy, rfl⟩)
    · ext y
      constructor
      · intro hy
        have h1 : (N₁.subtype.baseChange ℝ) y ∈
            ((ρ₁.map (N₁.subtype.baseChange ℝ) : _root_.PointedCone ℝ _) :
              Set (ℝ ⊗[ℤ] N)) :=
          PointedCone.mem_map.2 ⟨y, hy, rfl⟩
        rw [h] at h1
        obtain ⟨hs, h0⟩ := h1
        obtain ⟨y', hy', e⟩ := PointedCone.mem_map.1 hs
        have := hinj e
        subst this
        exact ⟨hy', by rw [Set.mem_setOf_eq, ← pair_comp]; exact h0⟩
      · rintro ⟨hy, h0⟩
        have h1 : (N₁.subtype.baseChange ℝ) y ∈
            ((ρ₁.map (N₁.subtype.baseChange ℝ) : _root_.PointedCone ℝ _) :
              Set (ℝ ⊗[ℤ] N)) := by
          rw [h]
          exact ⟨PointedCone.mem_map.2 ⟨y, hy, rfl⟩,
            by rw [Set.mem_setOf_eq, pair_comp]; exact h0⟩
        obtain ⟨y', hy', e⟩ := PointedCone.mem_map.1 h1
        have := hinj e
        subst this
        exact hy'

private theorem map_hull_single {N : Type*} [AddCommGroup N] (N₁ : Submodule ℤ N) (v : N₁) :
    (PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] v}).map (N₁.subtype.baseChange ℝ) =
      PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] (v : N)} := by
  ext y
  rw [PointedCone.mem_map, PointedCone.mem_hull_singleton]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨r, hr, rfl⟩ := PointedCone.mem_hull_singleton.1 hx
    exact ⟨r, hr, by simp⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r • (1 : ℝ) ⊗ₜ[ℤ] v, PointedCone.mem_hull_singleton.2 ⟨r, hr, rfl⟩, by simp⟩

private theorem pre_map {N : Type*} [AddCommGroup N] (N₁ : Submodule ℤ N)
    [Module.IsTorsionFree ℤ (N ⧸ N₁)] (v : N₁)
    (h : TensorProduct.mk ℤ ℝ N₁ 1 ⁻¹'
      ((PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] v} : _root_.PointedCone ℝ _) : Set (ℝ ⊗[ℤ] N₁)) =
      Set.range (fun n : ℕ => n • v)) :
    TensorProduct.mk ℤ ℝ N 1 ⁻¹'
      (((PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] v}).map (N₁.subtype.baseChange ℝ) :
        _root_.PointedCone ℝ _) : Set (ℝ ⊗[ℤ] N)) =
      Set.range (fun n : ℕ => n • (v : N)) := by
  have hinj := inj_base N₁
  have hsat := comap_baseChange_real_eq_of_isTorsionFree_quotient N₁
  ext n
  constructor
  · intro hn
    obtain ⟨x, hx, hxn⟩ := PointedCone.mem_map.1 hn
    have h1 : (1 : ℝ) ⊗ₜ[ℤ] n ∈ N₁.baseChange ℝ := ⟨x, hxn⟩
    have h2 : n ∈ N₁ := by
      rw [← hsat]; exact h1
    have h3 : (1 : ℝ) ⊗ₜ[ℤ] (⟨n, h2⟩ : N₁) ∈
        ((PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] v} : _root_.PointedCone ℝ _) :
          Set (ℝ ⊗[ℤ] N₁)) := by
      have : x = (1 : ℝ) ⊗ₜ[ℤ] (⟨n, h2⟩ : N₁) := hinj (by simpa using hxn)
      rw [← this]; exact hx
    have h4 : (⟨n, h2⟩ : N₁) ∈ Set.range (fun n : ℕ => n • v) := by
      rw [← h]; exact h3
    obtain ⟨c, hc⟩ := h4
    exact ⟨c, by simpa using congrArg Subtype.val hc⟩
  · rintro ⟨c, rfl⟩
    have : (c • v : N₁) ∈ Set.range (fun n : ℕ => n • v) := ⟨c, rfl⟩
    rw [← h] at this
    exact PointedCone.mem_map.2 ⟨_, this, by simp⟩

private theorem pre_of_map {N : Type*} [AddCommGroup N] (N₁ : Submodule ℤ N) (v : N₁)
    (h : TensorProduct.mk ℤ ℝ N 1 ⁻¹'
      (((PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] v}).map (N₁.subtype.baseChange ℝ) :
        _root_.PointedCone ℝ _) : Set (ℝ ⊗[ℤ] N)) =
      Set.range (fun n : ℕ => n • (v : N))) :
    TensorProduct.mk ℤ ℝ N₁ 1 ⁻¹'
      ((PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] v} : _root_.PointedCone ℝ _) : Set (ℝ ⊗[ℤ] N₁)) =
      Set.range (fun n : ℕ => n • v) := by
  ext n
  constructor
  · intro hn
    have : (↑n : N) ∈ Set.range (fun n : ℕ => n • (v : N)) := by
      rw [← h]
      exact PointedCone.mem_map.2 ⟨_, hn, by simp⟩
    obtain ⟨c, hc⟩ := this
    exact ⟨c, Subtype.ext (by simpa using hc)⟩
  · rintro ⟨c, rfl⟩
    exact PointedCone.mem_hull_singleton.2 ⟨c, by positivity, by simp [Nat.cast_smul_eq_nsmul]⟩

private theorem dual_smul_basis {k r : ℕ} (hr : r ≤ k) (u : Module.Basis (Fin k) ℤ (Fin k → ℤ))
    (m : ℤ) (j : Fin r) (l : Fin k) :
    u.dualBasis l (m • u (Fin.castLE hr j)) = if Fin.castLE hr j = l then m else 0 := by
  rw [Module.Basis.coe_dualBasis, map_smul]
  by_cases h : Fin.castLE hr j = l
  · subst h; simp
  · simp [h, Module.Basis.coord_apply, Finsupp.single_apply, Ne.symm h]

/-- Let `u` be a basis of `ℤ^k`, `r ≤ k`, and `φ : N → ℤ^k` such that the primitive generator
`v_ρ` of every ray `ρ` of `σ ⊆ N_ℝ` satisfies `φ(v_ρ) = m_ρ u_{l(ρ)}` with `l(ρ) ≤ r` and
`m_ρ > 0`, every `l ≤ r` being some `l(ρ)`. Let `N₁ = {n : ⟨u_l*, φ n⟩ = 0 for r < l}` and
`φ₁ = (⟨u_l*, φ⟩)_{l ≤ r} : N₁ → ℤ^r`. Then `σ`, regarded as a cone `σ₁` in `(N₁)_ℝ`, forms with
`φ₁` a vertical pair. -/
@[mmp "lem_tsr_ak_upstairs_chart_vertical_pair"]
public theorem PointedCone.isVertical_of_map_subtype_baseChange_eq
    {N : Type*} [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    {k r : ℕ} (hr : r ≤ k) (u : Module.Basis (Fin k) ℤ (Fin k → ℤ))
    (σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) (φ : N →ₗ[ℤ] (Fin k → ℤ))
    (hray : ∀ ρ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N),
      PointedCone.IsRayOf (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) ρ σ →
      ∀ v : N, TensorProduct.mk ℤ ℝ N 1 ⁻¹' (ρ : Set (ℝ ⊗[ℤ] N)) =
          Set.range (fun n : ℕ => n • v) →
        ρ = _root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] v} →
        ∃ (l : Fin r) (m : ℤ), 0 < m ∧ φ v = m • u (Fin.castLE hr l))
    (hcover : ∀ l : Fin r, ∃ (ρ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) (v : N),
      PointedCone.IsRayOf (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) ρ σ ∧
      TensorProduct.mk ℤ ℝ N 1 ⁻¹' (ρ : Set (ℝ ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v) ∧
      ρ = _root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] v} ∧
      ∃ m : ℤ, 0 < m ∧ φ v = m • u (Fin.castLE hr l))
    (N₁ : Submodule ℤ N) (hN₁ : ∀ n, n ∈ N₁ ↔ ∀ l : Fin k, r ≤ (l : ℕ) → u.dualBasis l (φ n) = 0)
    (φ₁ : N₁ →ₗ[ℤ] (Fin r → ℤ)) (hφ₁ : ∀ n l, φ₁ n l = u.dualBasis (Fin.castLE hr l) (φ n))
    (σ₁ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N₁)) (hσ₁ : σ₁.map (N₁.subtype.baseChange ℝ) = σ) :
    PointedCone.IsVertical (LinearMap.id : Module.Dual ℤ N₁ →ₗ[ℤ] Module.Dual ℤ N₁) σ₁ φ₁ := by
  classical
  let g : N →ₗ[ℤ] (Fin k → ℤ) :=
    LinearMap.pi fun l => if r ≤ (l : ℕ) then (u.coord l) ∘ₗ φ else 0
  have hker : N₁ = LinearMap.ker g := by
    ext n
    rw [hN₁, LinearMap.mem_ker]
    constructor
    · intro h
      funext l
      by_cases hl : r ≤ (l : ℕ)
      · simpa [g, hl] using h l hl
      · simp [g, hl]
    · intro h l hl
      have := congrFun h l
      simpa [g, hl] using this
  obtain ⟨π, hπ⟩ : ∃ π : N →ₗ[ℤ] N₁, π ∘ₗ N₁.subtype = LinearMap.id := by
    subst hker
    exact exists_retraction g
  haveI : Module.IsTorsionFree ℤ (N ⧸ N₁) := by
    rw [hker]; exact tf_quot g
  have hray' := isRayOf_map_iff N₁ π hπ σ₁
  have hφ1 : ∀ (v : N₁) (l : Fin r) (m : ℤ), φ (v : N) = m • u (Fin.castLE hr l) →
      φ₁ v = Pi.single l m := by
    intro v l m h
    funext l'
    rw [hφ₁, h, dual_smul_basis]
    by_cases hl : l' = l
    · subst hl; simp
    · simp [hl, Pi.single_apply, Fin.castLE_inj, Ne.symm hl]
  refine ⟨?_, ?_⟩
  · intro ρ₁ hρ₁ v₁ hpre hhull
    subst hhull
    have hρ : PointedCone.IsRayOf (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
        ((PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] v₁}).map (N₁.subtype.baseChange ℝ)) σ := by
      rw [← hσ₁]; exact (hray' _).1 hρ₁
    obtain ⟨l, m, hm, hφv⟩ := hray _ hρ (v₁ : N) (pre_map N₁ v₁ hpre) (map_hull_single N₁ v₁)
    exact ⟨l, m, hm, hφ1 v₁ l m hφv⟩
  · intro j
    obtain ⟨ρ, v, hρ, hpre, hhull, m, hm, hφv⟩ := hcover j
    have hv : v ∈ N₁ := by
      rw [hN₁]
      intro l hl
      rw [hφv, dual_smul_basis]
      have : Fin.castLE hr j ≠ l := by
        intro h
        have := j.2
        rw [← h] at hl
        simp at hl
        omega
      simp [this]
    have hm' : (PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] (⟨v, hv⟩ : N₁)}).map
        (N₁.subtype.baseChange ℝ) = ρ := by
      rw [map_hull_single]; exact hhull.symm
    refine ⟨PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] (⟨v, hv⟩ : N₁)}, ⟨v, hv⟩, ?_, ?_, rfl, m, hm,
      hφ1 ⟨v, hv⟩ j m hφv⟩
    · rw [hray']
      rw [hm', hσ₁]; exact hρ
    · apply pre_of_map
      rw [hm']; exact hpre

end MMP
