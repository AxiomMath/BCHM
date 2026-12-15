module
public import Mathlib
public import MMP.Attr
public import MMP.Analysis.Convex.RationalCone.Ray
public import MMP.Analysis.Convex.RationalCone.SimplicialCone
public import MMP.Analysis.Convex.RationalCone.FaceGenerators

/-!
# Primitive ray generators of a cone on linearly independent lattice points

Let `w₁, …, w_q ∈ N` be lattice points that are linearly independent, with `ℝ_{≥0} wᵢ ∩ N = ℕ wᵢ`
for each `i`, and let `τ = cone(w₁, …, w_q)`. Then the rays of `τ` are the cones `ℝ_{≥0} wᵢ`, and
the primitive generator of `ℝ_{≥0} wᵢ` is `wᵢ`. So the set of primitive ray generators of `τ` is
`{v_ρ : ρ ∈ τ(1)} = {w₁, …, w_q}`.

## Main results

* `PointedCone.setOf_primitive_generator_hull_range_eq_range`: the set of primitive generators
  of the rays of `cone(1 ⊗ₜ w₁, …, 1 ⊗ₜ w_q)` is `Set.range w`.

## Implementation notes

The real numbers are replaced by a linearly ordered field `𝕜`, the lattice `N` by a free abelian
group of finite rank, and its dual lattice by an abelian group `M` paired perfectly with `N` by
`p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ`; the pairing defines the faces, hence the rays, of `τ`. The family
`w₁, …, w_q` is a map `w : ι → N` from a finite type, and `τ` is
`PointedCone.hull 𝕜 (Set.range fun i => 1 ⊗ₜ w i)`. Linear independence is asked of the images
`1 ⊗ₜ wᵢ` over `𝕜`; this is equivalent to linear independence of the `wᵢ` over `ℤ`, since `𝕜` has
characteristic zero and is therefore flat over `ℤ`. The condition `ℝ_{≥0} wᵢ ∩ N = ℕ wᵢ` says
that the preimage of `cone(1 ⊗ₜ wᵢ)` under `n ↦ 1 ⊗ₜ n` is the set of natural multiples of `wᵢ`.

The primitive generator of a ray `ρ` is not a choice function: `v ∈ N` is the primitive generator
of `ρ` when `TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' ρ = Set.range (fun k : ℕ => k • v)` and
`ρ = PointedCone.hull 𝕜 {1 ⊗ₜ v}`. The set `{v_ρ : ρ ∈ τ(1)}` is the set of `v` that are the
primitive generator of some ray `ρ` of `τ`.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §1.2, §11.1
-/

open TensorProduct

public section

namespace MMP

private lemma exists_pairingBaseChange_eq {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair]
    (f : Module.Dual 𝕜 (𝕜 ⊗[ℤ] N)) :
    ∃ m : 𝕜 ⊗[ℤ] M, ∀ u, pairingBaseChange 𝕜 p.flip u m = f u := by
  classical
  let b := Module.Free.chooseBasis ℤ N
  letI : Fintype (Module.Free.ChooseBasisIndex ℤ N) :=
    Fintype.ofFinite (Module.Free.ChooseBasisIndex ℤ N)
  have hsurj := (LinearMap.IsPerfPair.bijective_left p).2
  choose mk hmk using fun k => hsurj (b.coord k)
  refine ⟨∑ k, f ((1 : 𝕜) ⊗ₜ[ℤ] b k) • ((1 : 𝕜) ⊗ₜ[ℤ] mk k), ?_⟩
  have key : (pairingBaseChange 𝕜 p.flip).flip
      (∑ k, f ((1 : 𝕜) ⊗ₜ[ℤ] b k) • ((1 : 𝕜) ⊗ₜ[ℤ] mk k)) = f := by
    refine (Module.Basis.baseChange 𝕜 b).ext fun l => ?_
    simp [hmk, Module.Basis.coord_apply, Finset.sum_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
  exact LinearMap.congr_fun key

private lemma exists_dual_apply_eq {𝕜 V ι : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    {v : ι → V} (hv : LinearIndependent 𝕜 v) (c : ι → 𝕜) :
    ∃ f : Module.Dual 𝕜 V, ∀ j, f (v j) = c j := by
  obtain ⟨g, hg⟩ := LinearMap.exists_extend hv.repr
  refine ⟨Finsupp.linearCombination 𝕜 c ∘ₗ g, fun j => ?_⟩
  have h1 := congrArg (fun F => F ⟨v j, Submodule.subset_span ⟨j, rfl⟩⟩) hg
  simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h1
  have h2 : hv.repr ⟨v j, Submodule.subset_span ⟨j, rfl⟩⟩ = Finsupp.single j 1 :=
    hv.repr_eq_single j _ rfl
  simp [h1, h2]

private lemma exists_pairingBaseChange_tmul_eq {𝕜 M N ι : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] {w : ι → N}
    (hw : LinearIndependent 𝕜 fun i => (1 : 𝕜) ⊗ₜ[ℤ] w i) (c : ι → 𝕜) :
    ∃ m : 𝕜 ⊗[ℤ] M, ∀ j, pairingBaseChange 𝕜 p.flip ((1 : 𝕜) ⊗ₜ[ℤ] w j) m = c j := by
  obtain ⟨f, hf⟩ := exists_dual_apply_eq hw c
  obtain ⟨m, hm⟩ := exists_pairingBaseChange_eq (𝕜 := 𝕜) p f
  exact ⟨m, fun j => (hm _).trans (hf j)⟩

private lemma nonneg_of_mem_hull {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup V] [Module 𝕜 V] (S : Set V) (ℓ : V →ₗ[𝕜] 𝕜)
    (h : ∀ x ∈ S, 0 ≤ ℓ x) : ∀ x ∈ _root_.PointedCone.hull 𝕜 S, 0 ≤ ℓ x := by
  intro x hx
  obtain ⟨c, hcS, hc0, rfl⟩ := _root_.PointedCone.mem_hull_set.mp hx
  simp only [Finsupp.sum, map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_nonneg fun m hm => mul_nonneg (hc0 m) (h m (hcS hm))

private lemma span_hull_eq' {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup V] [Module 𝕜 V] (s : Set V) :
    Submodule.span 𝕜 ((_root_.PointedCone.hull 𝕜 s : _root_.PointedCone 𝕜 V) : Set V) =
      Submodule.span 𝕜 s :=
  le_antisymm
    (Submodule.span_le.mpr fun _ hx => Submodule.span_le_restrictScalars (Nonneg 𝕜) 𝕜 s hx)
    (Submodule.span_mono Submodule.subset_span)

private lemma inter_perp_eq {𝕜 M N ι : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ)
    (w : ι → N) {m : 𝕜 ⊗[ℤ] M}
    (hm : m ∈ dualConeBaseChange 𝕜 p.flip
      ((_root_.PointedCone.hull 𝕜 (Set.range fun i => (1 : 𝕜) ⊗ₜ[ℤ] w i) :
        _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) : Set (𝕜 ⊗[ℤ] N))) :
    ((_root_.PointedCone.hull 𝕜 (Set.range fun i => (1 : 𝕜) ⊗ₜ[ℤ] w i) :
        _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) : Set (𝕜 ⊗[ℤ] N)) ∩
        {u | pairingBaseChange 𝕜 p.flip u m = 0} =
      ((_root_.PointedCone.hull 𝕜 ((fun j => (1 : 𝕜) ⊗ₜ[ℤ] w j) ''
        {j | pairingBaseChange 𝕜 p.flip ((1 : 𝕜) ⊗ₜ[ℤ] w j) m = 0}) :
        _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) : Set (𝕜 ⊗[ℤ] N)) := by
  have hr : (Set.range fun i => (1 : 𝕜) ⊗ₜ[ℤ] w i) =
      (fun n => (1 : 𝕜) ⊗ₜ[ℤ] n) '' Set.range w :=
    (Set.range_comp (fun n => (1 : 𝕜) ⊗ₜ[ℤ] n) w)
  rw [hr] at hm ⊢
  rw [PointedCone.hull_image_tmul_inter_perp_eq_hull p (Set.range w) hm]
  congr 2
  ext u
  constructor
  · rintro ⟨n, ⟨⟨j, rfl⟩, hj⟩, rfl⟩
    exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨w j, ⟨⟨j, rfl⟩, hj⟩, rfl⟩

private lemma mem_dual_of_nonneg {𝕜 M N ι : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ)
    (w : ι → N) {m : 𝕜 ⊗[ℤ] M}
    (h : ∀ j, 0 ≤ pairingBaseChange 𝕜 p.flip ((1 : 𝕜) ⊗ₜ[ℤ] w j) m) :
    m ∈ dualConeBaseChange 𝕜 p.flip
      ((_root_.PointedCone.hull 𝕜 (Set.range fun i => (1 : 𝕜) ⊗ₜ[ℤ] w i) :
        _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) : Set (𝕜 ⊗[ℤ] N)) := by
  rw [_root_.PointedCone.mem_dual]
  exact nonneg_of_mem_hull (Set.range fun i => (1 : 𝕜) ⊗ₜ[ℤ] w i)
    ((pairingBaseChange 𝕜 p.flip).flip m)
    (by rintro _ ⟨j, rfl⟩; exact h j)

private lemma eq_of_finrank_span_image_eq_one {𝕜 V ι : Type*} [Field 𝕜] [AddCommGroup V]
    [Module 𝕜 V] {v : ι → V} (hv : LinearIndependent 𝕜 v) {J : Set ι}
    (hfr : Module.finrank 𝕜 (Submodule.span 𝕜 (v '' J)) = 1) {j j' : ι}
    (hj : j ∈ J) (hj' : j' ∈ J) : j' = j := by
  by_contra hne
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero'
    (⟨v j, Submodule.subset_span ⟨j, hj, rfl⟩⟩ : Submodule.span 𝕜 (v '' J))
    (by simpa using hv.ne_zero j)).1 hfr ⟨v j', Submodule.subset_span ⟨j', hj', rfl⟩⟩
  have hc' : c • v j = v j' := congrArg Subtype.val hc
  have h0 := linearIndependent_iff.1 hv (Finsupp.single j' 1 - Finsupp.single j c)
    (by simp [Finsupp.linearCombination_single, hc'])
  have h1 := congrArg (fun l => l j') h0
  simp [Finsupp.single_apply, Ne.symm hne] at h1

private lemma eq_of_preimage_hull_eq_range_nsmul {𝕜 N : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup N] {u v : N} (hu : (1 : 𝕜) ⊗ₜ[ℤ] u ≠ 0)
    {ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hρ : ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] u})
    (hsat : TensorProduct.mk ℤ 𝕜 N 1 ⁻¹'
      ((_root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] u} : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) :
        Set (𝕜 ⊗[ℤ] N)) = Set.range (fun k : ℕ => k • u))
    (hpre : TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) =
      Set.range (fun k : ℕ => k • v)) :
    u = v := by
  have hv1 : v ∈ Set.range (fun k : ℕ => k • u) := by
    have : v ∈ TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) := by
      rw [hpre]; exact ⟨1, one_smul _ _⟩
    rw [hρ] at this
    rw [← hsat]; exact this
  obtain ⟨k, hk⟩ := hv1
  have hv2 : u ∈ Set.range (fun k' : ℕ => k' • v) := by
    rw [← hpre]
    show (1 : 𝕜) ⊗ₜ[ℤ] u ∈ (ρ : Set (𝕜 ⊗[ℤ] N))
    rw [hρ]; exact _root_.PointedCone.subset_hull rfl
  obtain ⟨k', hk'⟩ := hv2
  have hkk : k' * k = 1 := by
    have h3 : (k' * k) • u = u := by
      show (k' * k) • u = u
      rw [mul_smul]
      simp only at hk hk'
      rw [hk, hk']
    have h4 : ((k' * k : ℕ) : 𝕜) • ((1 : 𝕜) ⊗ₜ[ℤ] u) = (1 : 𝕜) ⊗ₜ[ℤ] u := by
      have e : (1 : 𝕜) ⊗ₜ[ℤ] ((k' * k) • u) = (k' * k) • ((1 : 𝕜) ⊗ₜ[ℤ] u) :=
        map_nsmul (TensorProduct.mk ℤ 𝕜 N 1) _ _
      rw [Nat.cast_smul_eq_nsmul 𝕜, ← e, h3]
    have h5 : ((k' * k : ℕ) : 𝕜) = 1 :=
      smul_left_injective 𝕜 hu (h4.trans (one_smul 𝕜 _).symm)
    exact_mod_cast h5
  have hk1 : k = 1 := (mul_eq_one.1 hkk).2
  simp only at hk
  rw [← hk, hk1, one_smul]

/-- Let `w : ι → N` be a finite family of lattice points whose images `1 ⊗ₜ wᵢ` in `𝕜 ⊗[ℤ] N` are
linearly independent, and such that the lattice points of each `cone(1 ⊗ₜ wᵢ)` are the natural
multiples of `wᵢ`. Then the primitive generators of the rays of `τ = cone(1 ⊗ₜ w₁, …, 1 ⊗ₜ w_q)`
are exactly the `wᵢ`: `{v_ρ : ρ ∈ τ(1)} = {w₁, …, w_q}`. -/
@[mmp "lem_tsr_res_simplicial_rays"]
public theorem PointedCone.setOf_primitive_generator_hull_range_eq_range
    {𝕜 M N ι : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] [Finite ι] {w : ι → N}
    (hw : LinearIndependent 𝕜 fun i => (1 : 𝕜) ⊗ₜ[ℤ] w i)
    (hsat : ∀ i, TensorProduct.mk ℤ 𝕜 N 1 ⁻¹'
      ((_root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] w i} : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) :
        Set (𝕜 ⊗[ℤ] N)) = Set.range (fun k : ℕ => k • w i)) :
    {v : N | ∃ ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N),
      PointedCone.IsRayOf p ρ (_root_.PointedCone.hull 𝕜 (Set.range fun i => (1 : 𝕜) ⊗ₜ[ℤ] w i)) ∧
        TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun k : ℕ => k • v) ∧
        ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v}} = Set.range w := by
  classical
  ext v
  constructor
  · rintro ⟨ρ, ⟨⟨m, hm, hρ⟩, hfr⟩, hpre, -⟩
    set J : Set ι := {j | pairingBaseChange 𝕜 p.flip ((1 : 𝕜) ⊗ₜ[ℤ] w j) m = 0} with hJ
    have hρ2 : ρ = _root_.PointedCone.hull 𝕜 ((fun j => (1 : 𝕜) ⊗ₜ[ℤ] w j) '' J) :=
      SetLike.coe_injective (hρ.trans (inter_perp_eq p w hm))
    have hspan : Submodule.span 𝕜 (ρ : Set (𝕜 ⊗[ℤ] N)) =
        Submodule.span 𝕜 ((fun j => (1 : 𝕜) ⊗ₜ[ℤ] w j) '' J) := by
      rw [hρ2, span_hull_eq']
    rw [hspan] at hfr
    have hJne : ∃ j, j ∈ J := by
      by_contra h
      have : J = ∅ := Set.eq_empty_of_forall_notMem fun j hj => h ⟨j, hj⟩
      rw [this, Set.image_empty, Submodule.span_empty, finrank_bot] at hfr
      exact absurd hfr (by norm_num)
    obtain ⟨j, hj⟩ := hJne
    have hTj0 : (1 : 𝕜) ⊗ₜ[ℤ] w j ≠ 0 := hw.ne_zero j
    have hρj : ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] w j} := by
      have : J = {j} := Set.eq_singleton_iff_unique_mem.2
        ⟨hj, fun j' hj' => eq_of_finrank_span_image_eq_one hw hfr hj hj'⟩
      rw [hρ2, this, Set.image_singleton]
    exact ⟨j, eq_of_preimage_hull_eq_range_nsmul hTj0 hρj (hsat j) hpre⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨m, hm⟩ := exists_pairingBaseChange_tmul_eq p hw
      (fun j => if j = i then (0 : 𝕜) else 1)
    have hmd := mem_dual_of_nonneg p w (m := m)
      (fun j => by rw [hm]; split_ifs <;> simp)
    have hJ : {j | pairingBaseChange 𝕜 p.flip ((1 : 𝕜) ⊗ₜ[ℤ] w j) m = 0} = {i} := by
      ext j
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, hm]
      split_ifs with h <;> simp [h]
    have hface : ((_root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] w i} :
          _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) : Set (𝕜 ⊗[ℤ] N)) =
        ((_root_.PointedCone.hull 𝕜 (Set.range fun i => (1 : 𝕜) ⊗ₜ[ℤ] w i) :
          _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) : Set (𝕜 ⊗[ℤ] N)) ∩
          {u | pairingBaseChange 𝕜 p.flip u m = 0} := by
      rw [inter_perp_eq p w hmd, hJ, Set.image_singleton]
    refine ⟨_root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] w i}, ⟨⟨m, hmd, hface⟩, ?_⟩, hsat i, rfl⟩
    rw [span_hull_eq', finrank_span_singleton (hw.ne_zero i)]

end MMP

end
