module
public import Mathlib
public import MMP.Attr
public import MMP.Analysis.Convex.Fan.WeaklySemistable.Vertical
public import MMP.Analysis.Convex.Fan.WeaklySemistable.Defs

/-!
# Vertical cones become weakly semistable on a sublattice

Let `N` be a lattice, `σ ⊆ N_ℝ` a cone and `φ : N → ℤ^k` a homomorphism such that `(σ, φ)` is
vertical, with `φ(v_ρ) = m_ρ e_{j(ρ)}` for the primitive generator `v_ρ` of each ray `ρ ∈ σ(1)`.
Let `m_1, …, m_k` be positive integers with `m_ρ ∣ m_{j(ρ)}` for every ray `ρ`, and let
`N^♭ = {n ∈ N : m_j ∣ ⟨e_j^*, φ(n)⟩ for all j}`, with `φ^♭ : N^♭ → ℤ^k`,
`n ↦ (⟨e_j^*, φ(n)⟩ / m_j)_j`. Then `(σ ⊆ N^♭_ℝ, φ^♭)` is a weakly semistable cone: the primitive
generator of `ρ` in `N^♭` is `(m_{j(ρ)} / m_ρ) v_ρ`, and `φ^♭` sends it to `e_{j(ρ)}`.

## Main results

* `PointedCone.IsVertical.isWeaklySemistable_comap_subtype`: the pair `(σ, φ^♭)`, with `σ` viewed
  in `N^♭_ℝ`, is weakly semistable.

## Implementation notes

The sublattice `N^♭` is any submodule `Nb` of `N` with `n ∈ Nb ↔ ∀ j, m j ∣ φ n j`, and `φ^♭` is
any homomorphism `Nb → ℤ^k` with `m j * φ^♭ n j = φ n j`; both are determined by these
conditions. Since `N^♭` has finite index in `N`, the base change of the inclusion
`ℝ ⊗ N^♭ → ℝ ⊗ N` is an isomorphism, and `σ` regarded as a cone in `N^♭_ℝ` is the preimage
`PointedCone.comap` of `σ` under it. Faces and rays of cones in `N_ℝ` and `N^♭_ℝ` are taken with
respect to the dual lattices `Module.Dual ℤ N` and `Module.Dual ℤ N^♭`.

`PointedCone.IsVertical.isWeaklySemistable_comap_subtype` requires neither
`φ_ℝ(σ) ⊆ ℝ^k_{≥0}` nor surjectivity of `φ ⊗ ℚ`.

## References

* D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*, Invent. Math. 139
  (2000), 241–273, §5.
-/

open TensorProduct

@[expose] public section

namespace MMP

private lemma finite_of_forall_exists_single {N ι : Type*} [AddCommGroup N] [Module.Finite ℤ N]
    [DecidableEq ι] {φ : N →ₗ[ℤ] (ι → ℤ)}
    (h : ∀ j : ι, ∃ v : N, ∃ a : ℤ, 0 < a ∧ φ v = Pi.single j a) : Finite ι := by
  choose v a ha hv using h
  have : LinearIndependent ℤ v := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have h1 := congrArg (fun x => φ x i) hg
    simp only [map_sum, map_zsmul, hv, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
      smul_eq_mul, map_zero, Pi.zero_apply] at h1
    simp [Finset.sum_ite_eq, hi] at h1
    rcases h1 with h1 | h1
    · exact h1
    · exact absurd h1 (ha i).ne'
  exact this.finite

/-- Multiplication by `D` as a map from a lattice into a sublattice containing `D • N`. -/
private def scaleHom {N : Type*} [AddCommGroup N] (Nb : Submodule ℤ N) (D : ℕ)
    (hDN : ∀ n : N, D • n ∈ Nb) : N →ₗ[ℤ] Nb :=
  LinearMap.codRestrict Nb ((D : ℤ) • LinearMap.id) (fun n => by simpa using hDN n)

private lemma coe_scaleHom {N : Type*} [AddCommGroup N] (Nb : Submodule ℤ N) (D : ℕ)
    (hDN : ∀ n : N, D • n ∈ Nb) (n : N) : (scaleHom Nb D hDN n : N) = D • n := by
  simp [scaleHom]

private lemma scaleHom_coe {N : Type*} [AddCommGroup N] (Nb : Submodule ℤ N) (D : ℕ)
    (hDN : ∀ n : N, D • n ∈ Nb) (n : Nb) : scaleHom Nb D hDN (n : N) = D • n := by
  apply Subtype.ext
  simp [scaleHom]

/-- The base change of the inclusion of a finite-index sublattice. -/
private noncomputable def incEquiv {N : Type*} [AddCommGroup N] (Nb : Submodule ℤ N) (D : ℕ)
    (hD : 0 < D) (hDN : ∀ n : N, D • n ∈ Nb) : ℝ ⊗[ℤ] Nb ≃ₗ[ℝ] ℝ ⊗[ℤ] N :=
  LinearEquiv.ofLinear (Nb.subtype.baseChange ℝ) ((D : ℝ)⁻¹ • (scaleHom Nb D hDN).baseChange ℝ)
    (by
      apply TensorProduct.AlgebraTensorModule.ext
      intro x n
      have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
      have := coe_scaleHom Nb D hDN n
      simp [this, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hD'] )
    (by
      apply TensorProduct.AlgebraTensorModule.ext
      intro x n
      have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
      simp [scaleHom_coe, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hD'])

/-- Compatibility of the real pairings with the restriction of dual vectors to a sublattice. -/
private lemma pairing_baseChange_subtype {N : Type*} [AddCommGroup N] (Nb : Submodule ℤ N)
    (x : ℝ ⊗[ℤ] Nb) (m : ℝ ⊗[ℤ] Module.Dual ℤ N) :
    MMP.pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N).flip
        (Nb.subtype.baseChange ℝ x) m =
      MMP.pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ Nb →ₗ[ℤ] Module.Dual ℤ Nb).flip x
        ((Nb.subtype.dualMap).baseChange ℝ m) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul a n =>
    induction m using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b f => simp

/-- Every real dual vector of a finite-index sublattice is the restriction of a real dual vector.
-/
private lemma exists_baseChange_dualMap_subtype {N : Type*} [AddCommGroup N]
    (Nb : Submodule ℤ N) (D : ℕ) (hD : 0 < D) (hDN : ∀ n : N, D • n ∈ Nb)
    (m' : ℝ ⊗[ℤ] Module.Dual ℤ Nb) :
    ∃ m : ℝ ⊗[ℤ] Module.Dual ℤ N, (Nb.subtype.dualMap).baseChange ℝ m = m' := by
  refine ⟨((D : ℝ)⁻¹ • (scaleHom Nb D hDN).dualMap.baseChange ℝ) m', ?_⟩
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hcomp : ((Nb.subtype.dualMap).baseChange ℝ) ∘ₗ
      ((D : ℝ)⁻¹ • (scaleHom Nb D hDN).dualMap.baseChange ℝ) =
      (LinearMap.id : ℝ ⊗[ℤ] Module.Dual ℤ Nb →ₗ[ℝ] ℝ ⊗[ℤ] Module.Dual ℤ Nb) := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro b f
    have h1 : Nb.subtype.dualMap ((scaleHom Nb D hDN).dualMap f) = D • f := by
      ext n
      simp [scaleHom_coe]
    simp [h1, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hD']
  simpa using LinearMap.congr_fun hcomp m'

/-- The rank of the span of a cone is unchanged by a linear equivalence. -/
private lemma finrank_span_comap {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] (f : V ≃ₗ[ℝ] W) (C : _root_.PointedCone ℝ W) :
    Module.finrank ℝ (Submodule.span ℝ
      ((_root_.PointedCone.comap (f : V →ₗ[ℝ] W) C : _root_.PointedCone ℝ V) : Set V)) =
    Module.finrank ℝ (Submodule.span ℝ (C : Set W)) := by
  have h1 : ((_root_.PointedCone.comap (f : V →ₗ[ℝ] W) C : _root_.PointedCone ℝ V) : Set V) =
      f.symm '' (C : Set W) := by
    rw [_root_.PointedCone.coe_comap]
    ext x
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · intro hx; exact ⟨f x, hx, by simp⟩
    · rintro ⟨y, hy, rfl⟩; simpa using hy
  have h2 : Submodule.span ℝ (f.symm '' (C : Set W)) =
      (Submodule.span ℝ (C : Set W)).map (f.symm : W →ₗ[ℝ] V) := by
    rw [Submodule.map_span]; rfl
  rw [h1, h2]
  exact LinearEquiv.finrank_map_eq f.symm _

/-- A ray of `σ` pulls back to a ray of the cone `σ` regarded in the base change of a
sublattice. -/
private lemma isRayOf_comap {N : Type*} [AddCommGroup N] (Nb : Submodule ℤ N)
    (e : ℝ ⊗[ℤ] Nb ≃ₗ[ℝ] ℝ ⊗[ℤ] N) (he : ∀ x, e x = Nb.subtype.baseChange ℝ x)
    {σ ρ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)}
    (h : PointedCone.IsRayOf (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) ρ σ) :
    PointedCone.IsRayOf (LinearMap.id : Module.Dual ℤ Nb →ₗ[ℤ] Module.Dual ℤ Nb)
      (ρ.comap (e : ℝ ⊗[ℤ] Nb →ₗ[ℝ] ℝ ⊗[ℤ] N)) (σ.comap (e : ℝ ⊗[ℤ] Nb →ₗ[ℝ] ℝ ⊗[ℤ] N)) := by
  obtain ⟨⟨m, hm, hρ⟩, hrank⟩ := h
  refine ⟨⟨(Nb.subtype.dualMap).baseChange ℝ m, ?_, ?_⟩, ?_⟩
  · rw [PointedCone.mem_dual]
    intro x hx
    have hx' : e x ∈ σ := hx
    have := PointedCone.mem_dual.mp hm hx'
    rwa [he, pairing_baseChange_subtype] at this
  · ext x
    have hx : x ∈ (ρ.comap (e : ℝ ⊗[ℤ] Nb →ₗ[ℝ] ℝ ⊗[ℤ] N) : Set _) ↔ e x ∈ (ρ : Set _) := Iff.rfl
    have hx2 : x ∈ (σ.comap (e : ℝ ⊗[ℤ] Nb →ₗ[ℝ] ℝ ⊗[ℤ] N) : Set _) ↔ e x ∈ (σ : Set _) := Iff.rfl
    rw [hx, hρ, Set.mem_inter_iff, Set.mem_inter_iff, hx2, Set.mem_setOf_eq, Set.mem_setOf_eq,
      he, pairing_baseChange_subtype]
  · rw [finrank_span_comap]
    exact hrank

/-- A ray of `σ` in the base change of a finite-index sublattice is a ray of `σ` itself. -/
private lemma isRayOf_of_comap {N : Type*} [AddCommGroup N] (Nb : Submodule ℤ N)
    (e : ℝ ⊗[ℤ] Nb ≃ₗ[ℝ] ℝ ⊗[ℤ] N) (he : ∀ x, e x = Nb.subtype.baseChange ℝ x)
    (hlift : ∀ m' : ℝ ⊗[ℤ] Module.Dual ℤ Nb, ∃ m : ℝ ⊗[ℤ] Module.Dual ℤ N,
      (Nb.subtype.dualMap).baseChange ℝ m = m')
    {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)} {ρ' : _root_.PointedCone ℝ (ℝ ⊗[ℤ] Nb)}
    (h : PointedCone.IsRayOf (LinearMap.id : Module.Dual ℤ Nb →ₗ[ℤ] Module.Dual ℤ Nb) ρ'
      (σ.comap (e : ℝ ⊗[ℤ] Nb →ₗ[ℝ] ℝ ⊗[ℤ] N))) :
    PointedCone.IsRayOf (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
      (ρ'.comap (e.symm : ℝ ⊗[ℤ] N →ₗ[ℝ] ℝ ⊗[ℤ] Nb)) σ := by
  obtain ⟨⟨m', hm', hρ⟩, hrank⟩ := h
  obtain ⟨m, rfl⟩ := hlift m'
  refine ⟨⟨m, ?_, ?_⟩, ?_⟩
  · rw [PointedCone.mem_dual]
    intro u hu
    have hu' : e (e.symm u) ∈ σ := by simpa using hu
    have := PointedCone.mem_dual.mp hm'
      (show e.symm u ∈ σ.comap (e : ℝ ⊗[ℤ] Nb →ₗ[ℝ] ℝ ⊗[ℤ] N) from hu')
    have h2 := pairing_baseChange_subtype Nb (e.symm u) m
    rw [← he, LinearEquiv.apply_symm_apply] at h2
    rw [h2]
    exact this
  · ext u
    have hx : u ∈ (ρ'.comap (e.symm : ℝ ⊗[ℤ] N →ₗ[ℝ] ℝ ⊗[ℤ] Nb) : Set _) ↔
        e.symm u ∈ (ρ' : Set _) := Iff.rfl
    have hx2 : e.symm u ∈ (σ.comap (e : ℝ ⊗[ℤ] Nb →ₗ[ℝ] ℝ ⊗[ℤ] N) : Set _) ↔
        e (e.symm u) ∈ (σ : Set _) := Iff.rfl
    have h2 := pairing_baseChange_subtype Nb (e.symm u) m
    rw [← he, LinearEquiv.apply_symm_apply] at h2
    rw [hx, hρ, Set.mem_inter_iff, Set.mem_inter_iff, hx2, Set.mem_setOf_eq, Set.mem_setOf_eq,
      LinearEquiv.apply_symm_apply, h2]
  · rw [finrank_span_comap]
    exact hrank

private lemma tmul_one_repr {𝕜 N : Type*} [Field 𝕜] [AddCommGroup N] {ι : Type*}
    (b : Module.Basis ι ℤ N) (n : N) (j : ι) :
    (b.baseChange 𝕜).repr ((1 : 𝕜) ⊗ₜ[ℤ] n) j = ((b.repr n j : ℤ) : 𝕜) := by
  rw [Module.Basis.baseChange_repr_tmul]
  simp

private lemma eq_zero_of_tmul_one_eq_zero {𝕜 N : Type*} [Field 𝕜] [CharZero 𝕜] [AddCommGroup N]
    [Module.Free ℤ N] {n : N} (h : (1 : 𝕜) ⊗ₜ[ℤ] n = 0) : n = 0 := by
  let b := Module.Free.chooseBasis ℤ N
  have : ∀ j, b.repr n j = 0 := by
    intro j
    have := congrArg (fun x => (b.baseChange 𝕜).repr x j) h
    simp only [tmul_one_repr, map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
    exact_mod_cast this
  apply b.repr.injective
  ext j
  simp [this j]

private lemma exists_primitive_of_ne_zero {𝕜 N : Type*} [Field 𝕜] [CharZero 𝕜] [AddCommGroup N]
    [Module.Free ℤ N] (s : N) (hs : s ≠ 0) :
    ∃ (v : N) (k : ℤ), 0 < k ∧ s = k • v ∧
      ∀ n : N, (∃ c : 𝕜, (1 : 𝕜) ⊗ₜ[ℤ] n = c • ((1 : 𝕜) ⊗ₜ[ℤ] s)) → ∃ j : ℤ, n = j • v := by
  let b := Module.Free.chooseBasis ℤ N
  obtain ⟨i, hi⟩ : ∃ i, b.repr s i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hs
    apply b.repr.injective
    ext j
    simp [hcon j]
  let G : Submodule ℤ N :=
    Submodule.comap (TensorProduct.mk ℤ 𝕜 N 1)
      ((Submodule.span 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] s}).restrictScalars ℤ)
  have hG : ∀ n, n ∈ G ↔ ∃ c : 𝕜, (1 : 𝕜) ⊗ₜ[ℤ] n = c • ((1 : 𝕜) ⊗ₜ[ℤ] s) := by
    intro n
    show (1 : 𝕜) ⊗ₜ[ℤ] n ∈ (Submodule.span 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] s}).restrictScalars ℤ ↔ _
    rw [Submodule.restrictScalars_mem, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, hc⟩; exact ⟨c, hc.symm⟩
    · rintro ⟨c, hc⟩; exact ⟨c, hc.symm⟩
  have hinj : ∀ g ∈ G, b.repr g i = 0 → g = 0 := by
    intro g hg h0
    obtain ⟨c, hc⟩ := (hG g).mp hg
    have h1 := congrArg (fun x => (b.baseChange 𝕜).repr x i) hc
    simp only [tmul_one_repr, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, h0,
      Int.cast_zero] at h1
    have hsi : ((b.repr s i : ℤ) : 𝕜) ≠ 0 := by exact_mod_cast hi
    have hc0 : c = 0 := by
      rcases mul_eq_zero.mp h1.symm with h | h
      · exact h
      · exact absurd h hsi
    rw [hc0, zero_smul] at hc
    exact eq_zero_of_tmul_one_eq_zero (𝕜 := 𝕜) hc
  let I : Submodule ℤ ℤ := G.map (b.coord i)
  obtain ⟨g0, hg0G, hg0⟩ : ∃ g0 ∈ G, b.coord i g0 = Submodule.IsPrincipal.generator I :=
    Submodule.mem_map.mp (Submodule.IsPrincipal.generator_mem I)
  have hmul : ∀ n ∈ G, ∃ j : ℤ, n = j • g0 := by
    intro n hn
    have : b.coord i n ∈ I := Submodule.mem_map_of_mem hn
    obtain ⟨j, hj⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).mp this
    refine ⟨j, ?_⟩
    have hd : n - j • g0 = 0 := by
      apply hinj _ (G.sub_mem hn (G.smul_mem j hg0G))
      have : b.coord i (n - j • g0) = 0 := by
        rw [map_sub, map_zsmul, hj, hg0]; simp
      simpa using this
    exact sub_eq_zero.mp hd
  have hsG : s ∈ G := (hG s).mpr ⟨1, by simp⟩
  obtain ⟨k0, hk0⟩ := hmul s hsG
  have hk0ne : k0 ≠ 0 := by
    rintro rfl
    exact hs (by simpa using hk0)
  rcases lt_or_gt_of_ne hk0ne with hneg | hpos
  · refine ⟨-g0, -k0, by omega, by simpa using hk0, ?_⟩
    intro n hn
    obtain ⟨j, hj⟩ := hmul n ((hG n).mpr hn)
    exact ⟨-j, by simp [hj]⟩
  · refine ⟨g0, k0, hpos, hk0, ?_⟩
    intro n hn
    exact hmul n ((hG n).mpr hn)

/-- The primitive generator of the ray through a nonzero lattice point. -/
private lemma exists_primitive_hull {N : Type*} [AddCommGroup N] [Module.Free ℤ N] (v : N)
    (hv : v ≠ 0) :
    ∃ (w : N) (g : ℤ), 0 < g ∧ v = g • w ∧
      TensorProduct.mk ℤ ℝ N 1 ⁻¹' (_root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] v} :
        _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) = Set.range (fun k : ℕ => k • w) ∧
      (_root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] v} : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) =
        _root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] w} := by
  obtain ⟨w, g, hg, hvw, hw⟩ := exists_primitive_of_ne_zero (𝕜 := ℝ) v hv
  have hwne : w ≠ 0 := by
    rintro rfl
    simp at hvw
    exact hv hvw
  have hιw : (1 : ℝ) ⊗ₜ[ℤ] w ≠ 0 := fun h => hwne (eq_zero_of_tmul_one_eq_zero h)
  have hgw : ((1 : ℝ) ⊗ₜ[ℤ] v) = (g : ℝ) • ((1 : ℝ) ⊗ₜ[ℤ] w) := by
    rw [hvw, TensorProduct.tmul_smul, Int.cast_smul_eq_zsmul]
  have hgpos : (0 : ℝ) < g := by exact_mod_cast hg
  have hhull : (_root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] v} : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) =
        _root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] w} := by
    ext x
    rw [PointedCone.mem_hull_singleton, PointedCone.mem_hull_singleton]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨r * g, mul_nonneg hr hgpos.le, by rw [hgw, smul_smul]⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨r / g, div_nonneg hr hgpos.le, by rw [hgw, smul_smul, div_mul_cancel₀ _ hgpos.ne']⟩
  refine ⟨w, g, hg, hvw, ?_, hhull⟩
  rw [hhull]
  ext n
  constructor
  · intro hn
    have hn' : (1 : ℝ) ⊗ₜ[ℤ] n ∈ _root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] w} := hn
    obtain ⟨r, hr, hrn⟩ := PointedCone.mem_hull_singleton.mp hn'
    obtain ⟨j, hj⟩ := hw n ⟨r / g, by
      rw [hgw, smul_smul, div_mul_cancel₀ _ hgpos.ne', hrn]⟩
    have hjr : ((j : ℤ) : ℝ) = r := by
      apply smul_left_injective ℝ hιw
      simp only
      rw [hrn, hj, TensorProduct.tmul_smul, Int.cast_smul_eq_zsmul]
    have hj0 : 0 ≤ j := by
      have : (0 : ℝ) ≤ (j : ℝ) := hjr ▸ hr
      exact_mod_cast this
    refine ⟨j.toNat, ?_⟩
    simp only
    rw [← natCast_zsmul, Int.toNat_of_nonneg hj0, hj]
  · rintro ⟨a, rfl⟩
    show (1 : ℝ) ⊗ₜ[ℤ] (a • w) ∈ _root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] w}
    rw [PointedCone.mem_hull_singleton]
    exact ⟨a, Nat.cast_nonneg a, by rw [TensorProduct.tmul_smul, Nat.cast_smul_eq_nsmul]⟩

private lemma equiv_tmul {N : Type*} [AddCommGroup N] (Nb : Submodule ℤ N)
    (e : ℝ ⊗[ℤ] Nb ≃ₗ[ℝ] ℝ ⊗[ℤ] N) (he : ∀ x, e x = Nb.subtype.baseChange ℝ x) (n : Nb) :
    e ((1 : ℝ) ⊗ₜ[ℤ] n) = (1 : ℝ) ⊗ₜ[ℤ] (n : N) := by
  rw [he]; simp

/-- If `w` is the primitive generator of a ray and `c • w` generates the lattice points of the ray
lying in a sublattice, then `c • w` is the primitive generator of the ray in the sublattice. -/
private lemma primGen_comap {N : Type*} [AddCommGroup N] (Nb : Submodule ℤ N)
    (e : ℝ ⊗[ℤ] Nb ≃ₗ[ℝ] ℝ ⊗[ℤ] N) (he : ∀ x, e x = Nb.subtype.baseChange ℝ x)
    {ρ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)} {w : N}
    (hw1 : TensorProduct.mk ℤ ℝ N 1 ⁻¹' (ρ : Set (ℝ ⊗[ℤ] N)) = Set.range (fun k : ℕ => k • w))
    (hw2 : ρ = _root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] w})
    (c : ℕ) (hc : 0 < c) (hcw : c • w ∈ Nb) (hcond : ∀ k : ℕ, k • w ∈ Nb → c ∣ k) :
    TensorProduct.mk ℤ ℝ Nb 1 ⁻¹'
        ((ρ.comap (e : ℝ ⊗[ℤ] Nb →ₗ[ℝ] ℝ ⊗[ℤ] N) : _root_.PointedCone ℝ (ℝ ⊗[ℤ] Nb)) :
          Set (ℝ ⊗[ℤ] Nb)) =
      Set.range (fun k : ℕ => k • (⟨c • w, hcw⟩ : Nb)) ∧
    ρ.comap (e : ℝ ⊗[ℤ] Nb →ₗ[ℝ] ℝ ⊗[ℤ] N) =
      _root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] (⟨c • w, hcw⟩ : Nb)} := by
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  constructor
  · ext n
    constructor
    · intro hn
      have hn' : e ((1 : ℝ) ⊗ₜ[ℤ] n) ∈ ρ := hn
      rw [equiv_tmul Nb e he] at hn'
      have hn'' : (n : N) ∈ TensorProduct.mk ℤ ℝ N 1 ⁻¹' (ρ : Set (ℝ ⊗[ℤ] N)) := hn'
      rw [hw1] at hn''
      obtain ⟨k, hk⟩ := hn''
      simp only at hk
      have hkNb : k • w ∈ Nb := hk ▸ n.2
      obtain ⟨l, rfl⟩ := hcond k hkNb
      refine ⟨l, ?_⟩
      apply Subtype.ext
      rw [← hk, mul_comm, mul_smul]
      rfl
    · rintro ⟨l, rfl⟩
      show e ((1 : ℝ) ⊗ₜ[ℤ] (l • (⟨c • w, hcw⟩ : Nb))) ∈ ρ
      rw [equiv_tmul Nb e he]
      have : ((l • (⟨c • w, hcw⟩ : Nb) : Nb) : N) ∈ Set.range (fun k : ℕ => k • w) :=
        ⟨l * c, by simp [mul_smul]⟩
      rw [← hw1] at this
      exact this
  · ext x
    have hx : x ∈ ρ.comap (e : ℝ ⊗[ℤ] Nb →ₗ[ℝ] ℝ ⊗[ℤ] N) ↔ e x ∈ ρ := Iff.rfl
    rw [hx, hw2, PointedCone.mem_hull_singleton, PointedCone.mem_hull_singleton]
    have h1 : e ((1 : ℝ) ⊗ₜ[ℤ] (⟨c • w, hcw⟩ : Nb)) = (c : ℝ) • ((1 : ℝ) ⊗ₜ[ℤ] w) := by
      rw [equiv_tmul Nb e he]
      simp [TensorProduct.tmul_smul, Nat.cast_smul_eq_nsmul]
    constructor
    · rintro ⟨r, hr, hrx⟩
      refine ⟨r / c, div_nonneg hr (Nat.cast_nonneg c), ?_⟩
      apply e.injective
      rw [map_smul, h1, smul_smul, div_mul_cancel₀ _ hcR, hrx]
    · rintro ⟨r, hr, rfl⟩
      refine ⟨r * c, mul_nonneg hr (Nat.cast_nonneg c), ?_⟩
      rw [map_smul, h1, smul_smul]

private lemma zsmul_single {ι : Type*} [DecidableEq ι] (g a : ℤ) (j : ι) :
    g • (Pi.single j a : ι → ℤ) = Pi.single j (g * a) := by
  ext i
  by_cases h : i = j <;> simp [h, Pi.single_apply]

private lemma eq_single_one {ι : Type*} [DecidableEq ι] (m : ι → ℤ) (hm : ∀ j, 0 < m j) (j : ι)
    (x y : ι → ℤ) (h : ∀ i, m i * x i = y i) (hy : y = Pi.single j (m j)) :
    x = Pi.single j 1 := by
  funext i
  have h1 := h i
  rw [hy] at h1
  by_cases hij : i = j
  · subst hij
    simp only [Pi.single_eq_same] at h1 ⊢
    exact mul_left_cancel₀ (hm i).ne' (by rw [h1, mul_one])
  · simp only [Pi.single_apply, hij, if_false] at h1 ⊢
    rcases mul_eq_zero.mp h1 with h0 | h0
    · exact absurd h0 (hm i).ne'
    · exact h0

private lemma dvd_of_mul_dvd_mul {a b g : ℤ} (ha : 0 < a) (h : a * b ∣ g * a) : b ∣ g := by
  rw [mul_comm g a] at h
  exact (mul_dvd_mul_iff_left ha.ne').mp h

/-- Let `(σ, φ)` be vertical with `φ(v_ρ) = m_ρ e_{j(ρ)}`, and let `m j > 0` be integers with
`m_ρ ∣ m_{j(ρ)}` for every ray `ρ` of `σ`. On the sublattice `N^♭ = {n : ∀ j, m j ∣ φ n j}`,
with `φ^♭ n = (φ n j / m j)_j`, the cone `σ ⊆ N^♭_ℝ` and `φ^♭` form a weakly semistable cone. -/
@[mmp "lem_tsr_vertical_cone_reduced"]
public theorem PointedCone.IsVertical.isWeaklySemistable_comap_subtype {N ι : Type*}
    [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] [DecidableEq ι]
    {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)} {φ : N →ₗ[ℤ] (ι → ℤ)}
    (hσ : PointedCone.IsVertical (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ φ)
    (m : ι → ℤ) (hm : ∀ j, 0 < m j)
    (hdvd : ∀ ρ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N),
      PointedCone.IsRayOf (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) ρ σ →
      ∀ v : N, TensorProduct.mk ℤ ℝ N 1 ⁻¹' (ρ : Set (ℝ ⊗[ℤ] N)) =
          Set.range (fun k : ℕ => k • v) →
        ρ = _root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] v} →
        ∀ (j : ι) (a : ℤ), φ v = Pi.single j a → a ∣ m j)
    (Nb : Submodule ℤ N) (hNb : ∀ n : N, n ∈ Nb ↔ ∀ j, m j ∣ φ n j)
    (φb : Nb →ₗ[ℤ] (ι → ℤ)) (hφb : ∀ (n : Nb) (j : ι), m j * φb n j = φ n j) :
    PointedCone.IsWeaklySemistable (LinearMap.id : Module.Dual ℤ Nb →ₗ[ℤ] Module.Dual ℤ Nb)
      (σ.comap (Nb.subtype.baseChange ℝ)) φb := by
  classical
  have hfin : Finite ι := finite_of_forall_exists_single (φ := φ) (fun j => by
    obtain ⟨ρ, v, -, -, -, a, ha, hv⟩ := hσ.2 j
    exact ⟨v, a, ha, hv⟩)
  haveI := Fintype.ofFinite ι
  set D : ℕ := ∏ j, (m j).toNat with hDdef
  have hdvdD : ∀ j, m j ∣ (D : ℤ) := by
    intro j
    have h1 : (m j).toNat ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have h2 := Int.natCast_dvd_natCast.mpr h1
    rwa [Int.toNat_of_nonneg (hm j).le] at h2
  have hD : 0 < D := Finset.prod_pos (fun j _ => by have := hm j; omega)
  have hDN : ∀ n : N, D • n ∈ Nb := by
    intro n
    rw [hNb]
    intro j
    rw [map_nsmul]
    simp only [Pi.smul_apply, nsmul_eq_mul]
    exact Dvd.dvd.mul_right (hdvdD j) _
  let e := incEquiv Nb D hD hDN
  have he : ∀ x, e x = Nb.subtype.baseChange ℝ x := fun x => rfl
  have hcoe : (e : ℝ ⊗[ℤ] Nb →ₗ[ℝ] ℝ ⊗[ℤ] N) = Nb.subtype.baseChange ℝ := LinearMap.ext he
  rw [← hcoe]
  have hlift := exists_baseChange_dualMap_subtype Nb D hD hDN
  have K2 : ∀ j : ι, ∃ (ρ' : _root_.PointedCone ℝ (ℝ ⊗[ℤ] Nb)) (v' : Nb),
      PointedCone.IsRayOf (LinearMap.id : Module.Dual ℤ Nb →ₗ[ℤ] Module.Dual ℤ Nb) ρ'
        (σ.comap (e : ℝ ⊗[ℤ] Nb →ₗ[ℝ] ℝ ⊗[ℤ] N)) ∧
      TensorProduct.mk ℤ ℝ Nb 1 ⁻¹' (ρ' : Set (ℝ ⊗[ℤ] Nb)) =
        Set.range (fun k : ℕ => k • v') ∧
      ρ' = _root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] v'} ∧
      ∃ m' : ℤ, 0 < m' ∧ φb v' = Pi.single j m' := by
    intro j
    obtain ⟨ρ, v, hρ, h1, h2, a, ha, hv⟩ := hσ.2 j
    obtain ⟨b, hb⟩ := hdvd ρ hρ v h1 h2 j a hv
    have hbpos : 0 < b := by
      have := hm j
      rw [hb] at this
      by_contra hneg
      push Not at hneg
      nlinarith
    set c : ℕ := b.toNat with hcdef
    have hcb : (c : ℤ) = b := Int.toNat_of_nonneg hbpos.le
    have hc : 0 < c := by omega
    have hφcv : φ (c • v) = Pi.single j (m j) := by
      rw [map_nsmul, hv, ← natCast_zsmul, zsmul_single, hcb, hb, mul_comm]
    have hcvNb : c • v ∈ Nb := by
      rw [hNb]
      intro i
      rw [hφcv]
      by_cases hij : i = j
      · subst hij; simp
      · simp [Pi.single_apply, hij]
    have hcond : ∀ k : ℕ, k • v ∈ Nb → c ∣ k := by
      intro k hk
      rw [hNb] at hk
      have h3 := hk j
      rw [map_nsmul, hv, ← natCast_zsmul, zsmul_single] at h3
      simp only [Pi.single_eq_same] at h3
      rw [hb] at h3
      have h4 : b ∣ (k : ℤ) := dvd_of_mul_dvd_mul ha h3
      rw [← hcb] at h4
      exact_mod_cast h4
    obtain ⟨hl1, hl2⟩ := primGen_comap Nb e he h1 h2 c hc hcvNb hcond
    refine ⟨ρ.comap (e : ℝ ⊗[ℤ] Nb →ₗ[ℝ] ℝ ⊗[ℤ] N), ⟨c • v, hcvNb⟩,
      isRayOf_comap Nb e he hρ, hl1, hl2, 1, one_pos, ?_⟩
    exact eq_single_one m hm j _ _ (fun i => hφb ⟨c • v, hcvNb⟩ i) hφcv
  have K1 : ∀ ρ' : _root_.PointedCone ℝ (ℝ ⊗[ℤ] Nb),
      PointedCone.IsRayOf (LinearMap.id : Module.Dual ℤ Nb →ₗ[ℤ] Module.Dual ℤ Nb) ρ'
        (σ.comap (e : ℝ ⊗[ℤ] Nb →ₗ[ℝ] ℝ ⊗[ℤ] N)) →
      ∀ v' : Nb, TensorProduct.mk ℤ ℝ Nb 1 ⁻¹' (ρ' : Set (ℝ ⊗[ℤ] Nb)) =
        Set.range (fun k : ℕ => k • v') →
      ρ' = _root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] v'} →
      ∃ j : ι, φb v' = Pi.single j 1 := by
    intro ρ' hρ' v' h1 h2
    have hρ := isRayOf_of_comap Nb e he hlift hρ'
    set ρ := ρ'.comap (e.symm : ℝ ⊗[ℤ] N →ₗ[ℝ] ℝ ⊗[ℤ] Nb) with hρdef
    have hv0 : (v' : N) ≠ 0 := by
      intro h0
      have h0' : v' = 0 := Subtype.ext h0
      subst h0'
      have hbot : Submodule.span ℝ (ρ' : Set (ℝ ⊗[ℤ] Nb)) = ⊥ := by
        rw [Submodule.span_eq_bot]
        intro x hx
        have hx' : x ∈ _root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] (0 : Nb)} := h2 ▸ hx
        obtain ⟨r, hr, rfl⟩ := PointedCone.mem_hull_singleton.mp hx'
        simp
      have := hρ'.2
      rw [hbot] at this
      simp at this
    have hsym : e.symm ((1 : ℝ) ⊗ₜ[ℤ] (v' : N)) = (1 : ℝ) ⊗ₜ[ℤ] v' :=
      e.symm_apply_eq.mpr (equiv_tmul Nb e he v').symm
    have hρhull : ρ = _root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] (v' : N)} := by
      ext x
      have hx : x ∈ ρ ↔ e.symm x ∈ ρ' := Iff.rfl
      rw [hx, h2, PointedCone.mem_hull_singleton, PointedCone.mem_hull_singleton]
      constructor
      · rintro ⟨r, hr, hrx⟩
        refine ⟨r, hr, ?_⟩
        apply e.symm.injective
        rw [map_smul, hsym, hrx]
      · rintro ⟨r, hr, rfl⟩
        exact ⟨r, hr, by rw [map_smul, hsym]⟩
    obtain ⟨w, g, hg, hvw, hw1, hw2⟩ := exists_primitive_hull (v' : N) hv0
    rw [← hρhull] at hw1 hw2
    obtain ⟨j, a, ha, hφw⟩ := hσ.1 ρ hρ w hw1 hw2
    obtain ⟨b, hb⟩ := hdvd ρ hρ w hw1 hw2 j a hφw
    have hbpos : 0 < b := by
      have := hm j
      rw [hb] at this
      by_contra hneg
      push Not at hneg
      nlinarith
    have hwne : w ≠ 0 := by
      rintro rfl
      simp at hvw
      exact hv0 (by simpa using hvw)
    have hv'Nb := (hNb v').mp v'.2 j
    rw [hvw, map_zsmul, hφw, zsmul_single] at hv'Nb
    simp only [Pi.single_eq_same] at hv'Nb
    rw [hb] at hv'Nb
    have hbg : b ∣ g := dvd_of_mul_dvd_mul ha hv'Nb
    have hφu : φ (b • w) = Pi.single j (m j) := by
      rw [map_zsmul, hφw, zsmul_single, hb, mul_comm]
    have huNb : b • w ∈ Nb := by
      rw [hNb]
      intro i
      rw [hφu]
      by_cases hij : i = j
      · subst hij; simp
      · simp [Pi.single_apply, hij]
    have hu'mem : (1 : ℝ) ⊗ₜ[ℤ] (⟨b • w, huNb⟩ : Nb) ∈ ρ' := by
      have h5 : (1 : ℝ) ⊗ₜ[ℤ] (b • w) ∈ ρ := by
        rw [hw2, PointedCone.mem_hull_singleton]
        refine ⟨(b : ℝ), by exact_mod_cast hbpos.le, ?_⟩
        rw [TensorProduct.tmul_smul, Int.cast_smul_eq_zsmul]
      have h6 : e.symm ((1 : ℝ) ⊗ₜ[ℤ] (b • w)) ∈ ρ' := h5
      have h7 : e.symm ((1 : ℝ) ⊗ₜ[ℤ] (b • w)) = (1 : ℝ) ⊗ₜ[ℤ] (⟨b • w, huNb⟩ : Nb) :=
        e.symm_apply_eq.mpr (equiv_tmul Nb e he ⟨b • w, huNb⟩).symm
      rwa [h7] at h6
    have h8 : (⟨b • w, huNb⟩ : Nb) ∈ TensorProduct.mk ℤ ℝ Nb 1 ⁻¹' (ρ' : Set (ℝ ⊗[ℤ] Nb)) :=
      hu'mem
    rw [h1] at h8
    obtain ⟨k, hk⟩ := h8
    have hk' : ((k • v' : Nb) : N) = b • w := congrArg Subtype.val hk
    have hk'' : (k : ℤ) • (v' : N) = b • w := by
      rw [natCast_zsmul]; exact hk'
    rw [hvw, smul_smul] at hk''
    have hkb : (k : ℤ) * g = b := smul_left_injective ℤ hwne hk''
    have hgb : g ∣ b := ⟨k, by rw [← hkb]; ring⟩
    have hbg' : b = g := Int.dvd_antisymm hbpos.le hg.le hbg hgb
    have hφv : φ (v' : N) = Pi.single j (m j) := by
      rw [hvw, map_zsmul, hφw, zsmul_single, ← hbg', hb, mul_comm]
    exact ⟨j, eq_single_one m hm j _ _ (fun i => hφb v' i) hφv⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro ρ' hρ' v' h1 h2
    obtain ⟨j, hj⟩ := K1 ρ' hρ' v' h1 h2
    exact ⟨j, 1, one_pos, hj⟩
  · intro j
    obtain ⟨ρ', v', hr, h1, h2, m', hm', hj⟩ := K2 j
    exact ⟨ρ', v', hr, h1, h2, m', hm', hj⟩
  · exact K1

end MMP

end
