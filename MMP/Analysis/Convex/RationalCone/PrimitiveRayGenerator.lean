module
public import MMP.Analysis.Convex.RationalCone.Ray
public import MMP.Analysis.Convex.RationalCone.SupportingFace
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# The primitive generator of a ray

Let `N` be a lattice, `N_ℝ = ℝ ⊗[ℤ] N`, and `σ ⊆ N_ℝ` a strictly convex rational polyhedral cone.
Every ray `ρ` of `σ` has a unique *primitive generator*: an element `v_ρ ∈ N` such that the lattice
points of `ρ` are exactly the multiples `k v_ρ` with `k ∈ ℕ`, and `ρ = ℝ_{≥0} v_ρ`.

## Main results

* `PointedCone.IsRayOf.existsUnique_primitive_generator`: a ray of a strictly convex rational
  polyhedral cone has exactly one primitive generator.

## Implementation notes

The lattice `N` is a free `ℤ`-module, and `N_ℝ` is generalized to the base change `𝕜 ⊗[ℤ] N` for
an arbitrary linearly ordered field `𝕜`. The lattice point `v ∈ N` is `1 ⊗ₜ v`, so the lattice
points of `ρ` are the preimage of `ρ` under `TensorProduct.mk ℤ 𝕜 N 1`, and `ℝ_{≥0} v` is
`PointedCone.hull 𝕜 {1 ⊗ₜ v}`. Rays are `PointedCone.IsRayOf p ρ σ` for an arbitrary pairing
`p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ`, and `σ` satisfies `PointedCone.IsRationalPolyhedral`; no perfectness or
finiteness of `p` is needed. Freeness of `N` cannot be dropped: torsion in `N`, or a
non-finitely-generated torsion-free group such as `ℚ`, makes the lattice points of a ray fail to be
of the form `ℕ v`.

## References

* D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*, §1.2
* W. Fulton, *Introduction to Toric Varieties*, §1.2
-/

open TensorProduct

public section

namespace MMP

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

/-- If `b.repr · i` is injective on a submodule `G` of a lattice, then `G` is cyclic. -/
lemma exists_forall_eq_zsmul_of_repr_injOn {N ι : Type*} [AddCommGroup N] (b : Module.Basis ι ℤ N)
    (i : ι) (G : Submodule ℤ N) (hinj : ∀ g ∈ G, b.repr g i = 0 → g = 0) :
    ∃ g0 ∈ G, ∀ n ∈ G, ∃ j : ℤ, n = j • g0 := by
  let I : Submodule ℤ ℤ := G.map (b.coord i)
  obtain ⟨g0, hg0G, hg0⟩ : ∃ g0 ∈ G, b.coord i g0 = Submodule.IsPrincipal.generator I :=
    Submodule.mem_map.mp (Submodule.IsPrincipal.generator_mem I)
  refine ⟨g0, hg0G, fun n hn => ?_⟩
  have : b.coord i n ∈ I := Submodule.mem_map_of_mem hn
  obtain ⟨j, hj⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).mp this
  refine ⟨j, ?_⟩
  have hd : n - j • g0 = 0 := by
    apply hinj _ (G.sub_mem hn (G.smul_mem j hg0G))
    have : b.coord i (n - j • g0) = 0 := by
      rw [map_sub, map_zsmul, hj, hg0]; simp
    simpa using this
  exact sub_eq_zero.mp hd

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
    exact exists_congr fun c => eq_comm
  have hinj : ∀ g ∈ G, b.repr g i = 0 → g = 0 := by
    intro g hg h0
    obtain ⟨c, hc⟩ := (hG g).mp hg
    have h1 := congrArg (fun x => (b.baseChange 𝕜).repr x i) hc
    simp only [tmul_one_repr, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, h0,
      Int.cast_zero] at h1
    have hsi : ((b.repr s i : ℤ) : 𝕜) ≠ 0 := by exact_mod_cast hi
    have hc0 : c = 0 := (mul_eq_zero.mp h1.symm).resolve_right hsi
    rw [hc0, zero_smul] at hc
    exact eq_zero_of_tmul_one_eq_zero (𝕜 := 𝕜) hc
  obtain ⟨g0, hg0G, hmul⟩ := exists_forall_eq_zsmul_of_repr_injOn b i G hinj
  have hsG : s ∈ G := (hG s).mpr ⟨1, by simp⟩
  obtain ⟨k0, hk0⟩ := hmul s hsG
  have hk0ne : k0 ≠ 0 := by
    rintro rfl
    exact hs (by simpa using hk0)
  rcases lt_or_gt_of_ne hk0ne with hneg | hpos
  · refine ⟨-g0, -k0, by omega, by simpa using hk0, fun n hn => ?_⟩
    obtain ⟨j, hj⟩ := hmul n ((hG n).mpr hn)
    exact ⟨-j, by simp [hj]⟩
  · exact ⟨g0, k0, hpos, hk0, fun n hn => hmul n ((hG n).mpr hn)⟩

/-- A ray of a rational polyhedral cone `σ` is contained in `σ` and contains a nonzero lattice
point. -/
lemma PointedCone.IsRayOf.exists_tmul_mem_ne_zero {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N]
    {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} {σ ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (hρ : PointedCone.IsRayOf p ρ σ) :
    (∀ x ∈ ρ, x ∈ σ) ∧ ∃ s : N, (1 : 𝕜) ⊗ₜ[ℤ] s ∈ ρ ∧ (1 : 𝕜) ⊗ₜ[ℤ] s ≠ 0 := by
  classical
  obtain ⟨S, hS⟩ := hσ
  obtain ⟨⟨m, hm, hρm⟩, hrank⟩ := hρ
  subst hS
  have hnn : ∀ x ∈ _root_.PointedCone.hull 𝕜 ((fun l : N => (1 : 𝕜) ⊗ₜ[ℤ] l) '' (S : Set N)),
      0 ≤ (pairingBaseChange 𝕜 p.flip).flip m x := fun x hx => PointedCone.mem_dual.mp hm hx
  have hρeq : (ρ : Set (𝕜 ⊗[ℤ] N)) = (_root_.PointedCone.hull 𝕜
      {u ∈ (fun l : N => (1 : 𝕜) ⊗ₜ[ℤ] l) '' (S : Set N) |
        (pairingBaseChange 𝕜 p.flip).flip m u = 0} : Set (𝕜 ⊗[ℤ] N)) := by
    rw [hρm, ← PointedCone.hull_inter_ker_eq_hull _ _ hnn]
    rfl
  refine ⟨fun x hx => ?_, ?_⟩
  · have hx' : x ∈ (ρ : Set (𝕜 ⊗[ℤ] N)) := hx
    rw [hρm] at hx'
    exact hx'.1
  · by_contra hcon
    push Not at hcon
    have hbot : ∀ x ∈ (ρ : Set (𝕜 ⊗[ℤ] N)), x = 0 := by
      intro x hx
      rw [hρeq] at hx
      obtain ⟨c, hcS, hc0, rfl⟩ := PointedCone.mem_hull_set.mp hx
      apply Finset.sum_eq_zero
      intro u hu
      obtain ⟨⟨s, _, rfl⟩, _⟩ := hcS hu
      have hmemρ : (1 : 𝕜) ⊗ₜ[ℤ] s ∈ ρ := by
        have : (1 : 𝕜) ⊗ₜ[ℤ] s ∈ (ρ : Set (𝕜 ⊗[ℤ] N)) := by
          rw [hρeq]; exact PointedCone.subset_hull (hcS hu)
        exact this
      show c ((1 : 𝕜) ⊗ₜ[ℤ] s) • ((1 : 𝕜) ⊗ₜ[ℤ] s) = 0
      rw [hcon s hmemρ, smul_zero]
    have hspan : Submodule.span 𝕜 (ρ : Set (𝕜 ⊗[ℤ] N)) = ⊥ :=
      Submodule.span_eq_bot.mpr (fun x hx => hbot x hx)
    rw [hspan] at hrank
    simp at hrank

/-- If `1 ⊗ₜ s` is a nonzero lattice point of a cone `ρ ⊆ σ` with `σ` strictly convex and `ρ` of
rank one, then `ρ` is the set of nonnegative multiples of `1 ⊗ₜ v` whenever `s = k • v`,
`0 < k`. -/
lemma PointedCone.IsRayOf.mem_iff_exists_nonneg_smul_tmul {𝕜 N : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup N] {σ ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient) (hρσ : ∀ x ∈ ρ, x ∈ σ) {s v : N} {k : 𝕜}
    (hkpos : 0 < k) (hsρ : (1 : 𝕜) ⊗ₜ[ℤ] s ∈ ρ) (hs0 : (1 : 𝕜) ⊗ₜ[ℤ] s ≠ 0)
    (hkk : (1 : 𝕜) ⊗ₜ[ℤ] s = k • ((1 : 𝕜) ⊗ₜ[ℤ] v))
    (hspan : ∀ x ∈ ρ, ∃ c : 𝕜, c • ((1 : 𝕜) ⊗ₜ[ℤ] s) = x) (x : 𝕜 ⊗[ℤ] N) :
    x ∈ ρ ↔ ∃ r : 𝕜, 0 ≤ r ∧ r • ((1 : 𝕜) ⊗ₜ[ℤ] v) = x := by
  have hsmul : ∀ (r : 𝕜), 0 ≤ r → ∀ x ∈ ρ, r • x ∈ ρ := by
    intro r hr x hx
    exact ρ.smul_mem hr hx
  have hnonneg : ∀ c : 𝕜, c • ((1 : 𝕜) ⊗ₜ[ℤ] s) ∈ ρ → 0 ≤ c := by
    intro c hc
    by_contra hneg
    push Not at hneg
    have h1 : (-c⁻¹) • (c • ((1 : 𝕜) ⊗ₜ[ℤ] s)) ∈ ρ :=
      hsmul _ (by simpa using inv_nonpos.mpr hneg.le) _ hc
    have h2 : (-c⁻¹) • (c • ((1 : 𝕜) ⊗ₜ[ℤ] s)) = -((1 : 𝕜) ⊗ₜ[ℤ] s) := by
      rw [smul_smul, neg_mul, inv_mul_cancel₀ hneg.ne, neg_smul, one_smul]
    rw [h2] at h1
    exact hσs _ (hρσ _ hsρ) hs0 (hρσ _ h1)
  constructor
  · intro hx
    obtain ⟨c, hc⟩ := hspan x hx
    have hc0 : 0 ≤ c := hnonneg c (hc ▸ hx)
    refine ⟨c * k, mul_nonneg hc0 hkpos.le, ?_⟩
    rw [← hc, hkk, smul_smul]
  · rintro ⟨r, hr, rfl⟩
    have : r • ((1 : 𝕜) ⊗ₜ[ℤ] v) = (r / k) • ((1 : 𝕜) ⊗ₜ[ℤ] s) := by
      rw [hkk, smul_smul, div_mul_cancel₀ _ hkpos.ne']
    rw [this]
    exact hsmul _ (div_nonneg hr hkpos.le) _ hsρ

/-- The lattice points of a cone `ρ` that is the set of nonnegative multiples of `1 ⊗ₜ v` are the
natural multiples of `v`, provided every lattice point of `ρ` is an integer multiple of `v`. -/
lemma PointedCone.IsRayOf.preimage_tmul_eq_range_nsmul {𝕜 N : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup N] {ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} {v : N}
    (hιv : (1 : 𝕜) ⊗ₜ[ℤ] v ≠ 0)
    (hρchar : ∀ x, x ∈ ρ ↔ ∃ r : 𝕜, 0 ≤ r ∧ r • ((1 : 𝕜) ⊗ₜ[ℤ] v) = x)
    (hv : ∀ n : N, (1 : 𝕜) ⊗ₜ[ℤ] n ∈ ρ → ∃ j : ℤ, n = j • v) :
    TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun k : ℕ => k • v) := by
  ext n
  constructor
  · intro hn
    have hn' : (1 : 𝕜) ⊗ₜ[ℤ] n ∈ ρ := hn
    obtain ⟨r, hr, hrn⟩ := (hρchar _).mp hn'
    obtain ⟨j, hj⟩ := hv n hn'
    have hjr : ((j : ℤ) : 𝕜) = r := by
      apply smul_left_injective 𝕜 hιv
      simp only
      rw [hrn, hj, TensorProduct.tmul_smul, Int.cast_smul_eq_zsmul]
    have hj0 : 0 ≤ j := by
      have : (0 : 𝕜) ≤ (j : 𝕜) := hjr ▸ hr
      exact_mod_cast this
    refine ⟨j.toNat, ?_⟩
    simp only
    rw [← natCast_zsmul, Int.toNat_of_nonneg hj0, hj]
  · rintro ⟨a, rfl⟩
    show (1 : 𝕜) ⊗ₜ[ℤ] (a • v) ∈ ρ
    rw [TensorProduct.tmul_smul, ← Nat.cast_smul_eq_nsmul 𝕜]
    exact (hρchar _).mpr ⟨(a : 𝕜), Nat.cast_nonneg a, rfl⟩

/-- A nonzero element of a free `ℤ`-module is determined by the set of its natural multiples. -/
lemma eq_of_range_nsmul_eq {N : Type*} [AddCommGroup N] [Module.Free ℤ N] {v v' : N} (hv : v ≠ 0)
    (h : Set.range (fun k : ℕ => k • v) = Set.range (fun k : ℕ => k • v')) : v = v' := by
  have hvmem : v ∈ Set.range (fun k : ℕ => k • v') := by
    rw [← h]
    exact ⟨1, one_smul ℕ v⟩
  have hv'mem : v' ∈ Set.range (fun k : ℕ => k • v) := by
    rw [h]
    exact ⟨1, one_smul ℕ v'⟩
  obtain ⟨a, (ha : a • v' = v)⟩ := hvmem
  obtain ⟨b, (hb : b • v = v')⟩ := hv'mem
  have h1 : (a * b) • v = (1 : ℕ) • v := by
    rw [mul_smul, hb, ha, one_smul]
  have h2 : ((a * b : ℕ) : ℤ) = ((1 : ℕ) : ℤ) := by
    apply smul_left_injective ℤ hv
    simpa only [natCast_zsmul] using h1
  have hab : a * b = 1 := by exact_mod_cast h2
  have ha1 : a = 1 := Nat.eq_one_of_mul_eq_one_right hab
  rw [ha1, one_smul] at ha
  exact ha.symm

/-- A ray `ρ` of a strictly convex rational polyhedral cone `σ ⊆ 𝕜 ⊗[ℤ] N` has a unique primitive
generator: exactly one lattice point `v ∈ N` whose natural multiples are the lattice points of `ρ`
and which spans `ρ` as a cone. -/
@[mmp "lem_tsr_cone_ray_generator"]
public theorem PointedCone.IsRayOf.existsUnique_primitive_generator {𝕜 M N : Type*} [Field 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} {σ ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    (hρ : PointedCone.IsRayOf p ρ σ) :
    ∃! v : N, TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun k : ℕ => k • v) ∧
      ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} := by
  obtain ⟨hρσ, s, hsρ, hs0⟩ := PointedCone.IsRayOf.exists_tmul_mem_ne_zero hσ hρ
  obtain ⟨-, hrank⟩ := hρ
  have hsne : s ≠ 0 := by
    rintro rfl
    simp at hs0
  obtain ⟨v, k, hk, hsv, hv⟩ := exists_primitive_of_ne_zero (𝕜 := 𝕜) s hsne
  have hvne : v ≠ 0 := by
    rintro rfl
    simp at hsv
    exact hsne hsv
  have hιv : (1 : 𝕜) ⊗ₜ[ℤ] v ≠ 0 := fun h => hvne (eq_zero_of_tmul_one_eq_zero h)
  have hkk : ((1 : 𝕜) ⊗ₜ[ℤ] s) = (k : 𝕜) • ((1 : 𝕜) ⊗ₜ[ℤ] v) := by
    rw [hsv, TensorProduct.tmul_smul, Int.cast_smul_eq_zsmul]
  have hspan : ∀ x ∈ ρ, ∃ c : 𝕜, c • ((1 : 𝕜) ⊗ₜ[ℤ] s) = x := by
    intro x hx
    have hmem : (1 : 𝕜) ⊗ₜ[ℤ] s ∈ Submodule.span 𝕜 (ρ : Set (𝕜 ⊗[ℤ] N)) :=
      Submodule.subset_span hsρ
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (K := 𝕜)
      (⟨(1 : 𝕜) ⊗ₜ[ℤ] s, hmem⟩ : Submodule.span 𝕜 (ρ : Set (𝕜 ⊗[ℤ] N)))
      (by simpa using hs0)).mp hrank ⟨x, Submodule.subset_span hx⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  have hρchar := PointedCone.IsRayOf.mem_iff_exists_nonneg_smul_tmul hσs hρσ
    (by exact_mod_cast hk : (0 : 𝕜) < k) hsρ hs0 hkk hspan
  have hlat := PointedCone.IsRayOf.preimage_tmul_eq_range_nsmul hιv hρchar fun n hn => by
    obtain ⟨c, hc⟩ := hspan _ hn
    exact hv n ⟨c, hc.symm⟩
  refine ⟨v, ⟨hlat, ?_⟩, fun v' ⟨hlat', _⟩ =>
    (eq_of_range_nsmul_eq hvne (hlat.symm.trans hlat')).symm⟩
  ext x
  rw [hρchar, PointedCone.mem_hull_singleton]

end MMP

end
