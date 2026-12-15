module
public import MMP.Analysis.Convex.Fan.HyperplaneArrangementRefinement
public import MMP.Analysis.Convex.RationalCone.MultiplicityExchange
public import MMP.Analysis.Convex.Fan.PullingSimplicialRefinement
public import MMP.Analysis.Convex.RationalCone.SmoothOfMultiplicityOne
public import MMP.Analysis.Convex.RationalCone.MultiplicityNeZero
public import MMP.Analysis.Convex.RationalCone.ParallelepipedLatticePoint

/-!
# Smooth projective refinements

Let `σ` be a salient rational polyhedral cone in `𝕜 ⊗[ℤ] N` and let `l : ι → M` be a finite
family of lattice points of the dual lattice. Then there is a finite nonempty set `A` of points of
the toric monoid `toricMonoid 𝕜 p σ` whose linearity subdivision `linearitySubdivision 𝕜 p σ A hA`
is smooth and is compatible with the hyperplane arrangement defined by the `l j`: each of its cones
lies on one side of every hyperplane `⟨l j, ·⟩ = 0`.

## Main results

* `PointedCone.IsRationalPolyhedral.exists_linearitySubdivision_isSmooth`: for a salient rational
  polyhedral cone `σ ⊆ 𝕜 ⊗[ℤ] N` and a finite family `l : ι → M`, there is a nonempty finite
  `A ⊆ toricMonoid 𝕜 p σ` such that every cone of `linearitySubdivision 𝕜 p σ A hA` is smooth
  (`PointedCone.IsSmooth`) and, for every `j`, lies in `{u | 0 ≤ ⟨l j, u⟩}` or in
  `{u | ⟨l j, u⟩ ≤ 0}`.

## Implementation notes

The lattice `N` is a finite free `ℤ`-module paired perfectly with `M` by
`p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ`, and `N_ℝ` is generalized to the base change `𝕜 ⊗[ℤ] N` for a linearly
ordered field `𝕜`. The pairing `⟨l, u⟩` of `l ∈ M` with `u ∈ 𝕜 ⊗[ℤ] N` is
`pairingBaseChange 𝕜 p (1 ⊗ₜ l) u`. The forms `l j` are indexed by an arbitrary finite type `ι`,
possibly empty. A smooth fan is one all of whose cones are smooth, as in `IsFan`; that the
linearity subdivision is a fan with support `σ` is
`PointedCone.IsRationalPolyhedral.isFan_linearitySubdivision_and_biUnion_eq`. The perfect pairing
and the freeness and finiteness of `N` are needed: for `M = 0` the toric monoid is `{0}` and the
linearity subdivision is the set of faces of `σ`, which is not smooth in general.

## References

* [G. Kempf, F. Knudsen, D. Mumford, B. Saint-Donat, *Toroidal Embeddings I*][KKMS73], §I.2,
  Theorem 11
-/

open TensorProduct

public section

namespace MMP

section Helpers

/-- The vectors `w i` are lattice points whose images in `𝕜 ⊗[ℤ] N` are linearly independent and
which are primitive on their rays. -/
private def PrimFamily (𝕜 : Type*) {N ι : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup N] (w : ι → N) : Prop :=
  LinearIndependent 𝕜 (fun i => (1 : 𝕜) ⊗ₜ[ℤ] w i) ∧
    ∀ i, TensorProduct.mk ℤ 𝕜 N 1 ⁻¹'
      ((_root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] w i} : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) :
        Set (𝕜 ⊗[ℤ] N)) = Set.range (fun k : ℕ => k • w i)

private lemma span_hull_eq' {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup V] [Module 𝕜 V] (s : Set V) :
    Submodule.span 𝕜 ((_root_.PointedCone.hull 𝕜 s : _root_.PointedCone 𝕜 V) : Set V) =
      Submodule.span 𝕜 s :=
  le_antisymm
    (Submodule.span_le.mpr fun x hx => Submodule.span_le_restrictScalars (Nonneg 𝕜) 𝕜 s hx)
    (Submodule.span_mono Submodule.subset_span)

private lemma salient_hull' {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup V] [Module 𝕜 V] {s : Set V} (hs : s.Finite)
    (hli : LinearIndepOn 𝕜 id s) :
    ((_root_.PointedCone.hull 𝕜 s : _root_.PointedCone 𝕜 V) : ConvexCone 𝕜 V).Salient := by
  classical
  intro x hx hx0 hnx
  have hst : (hs.toFinset : Set V) = s := hs.coe_toFinset
  have hx' : x ∈ Submodule.span (Nonneg 𝕜) (hs.toFinset : Set V) := by rw [hst]; exact hx
  have hnx' : -x ∈ Submodule.span (Nonneg 𝕜) (hs.toFinset : Set V) := by rw [hst]; exact hnx
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp hx'
  obtain ⟨g, -, hg⟩ := Submodule.mem_span_finset.mp hnx'
  have hf' : ∑ a ∈ hs.toFinset, (f a : 𝕜) • a = x := hf
  have hg' : ∑ a ∈ hs.toFinset, (g a : 𝕜) • a = -x := hg
  have hsum : ∑ a ∈ hs.toFinset, ((f a : 𝕜) + (g a : 𝕜)) • (id a) = 0 := by
    simp only [add_smul, Finset.sum_add_distrib, id]
    rw [hf', hg', add_neg_cancel]
  have hzero := linearIndepOn_iff'.mp hli hs.toFinset (fun a => (f a : 𝕜) + (g a : 𝕜))
    (by rw [hst]) hsum
  apply hx0
  rw [← hf']
  refine Finset.sum_eq_zero fun a ha => ?_
  have h1 := hzero a ha
  have h2 : (f a : 𝕜) = 0 := le_antisymm (by linarith [(g a).2]) (f a).2
  rw [h2, zero_smul]

/-- A vector `x` of the cone on a finite linearly independent set `s` that spans a face cut out
by a linear form nonnegative on the cone is a positive multiple of an element of `s`. -/
private lemma exists_smul_of_face' {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup V] [Module 𝕜 V] {s : Set V} (hs : s.Finite) (hli : LinearIndepOn 𝕜 id s)
    (f : V →ₗ[𝕜] 𝕜) (hf : ∀ y ∈ _root_.PointedCone.hull 𝕜 s, 0 ≤ f y) {x : V}
    (hx : x ∈ _root_.PointedCone.hull 𝕜 s) (hx0 : x ≠ 0)
    (hface : ∀ y ∈ _root_.PointedCone.hull 𝕜 s, f y = 0 →
      y ∈ _root_.PointedCone.hull 𝕜 {x}) (hfx : f x = 0) :
    ∃ j ∈ s, ∃ c : 𝕜, 0 < c ∧ x = c • j := by
  classical
  have hst : (hs.toFinset : Set V) = s := hs.coe_toFinset
  have hx' : x ∈ Submodule.span (Nonneg 𝕜) (hs.toFinset : Set V) := by rw [hst]; exact hx
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp hx'
  have hc' : ∑ a ∈ hs.toFinset, (c a : 𝕜) • a = x := hc
  have hfa : ∀ a ∈ hs.toFinset, 0 ≤ f a := fun a ha =>
    hf a (_root_.PointedCone.subset_hull (by simpa using ha))
  have hsum : ∑ a ∈ hs.toFinset, (c a : 𝕜) * f a = 0 := by
    calc ∑ a ∈ hs.toFinset, (c a : 𝕜) * f a = f x := by
          rw [← hc', map_sum]
          exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul]
      _ = 0 := hfx
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a ha => mul_nonneg (c a).2 (hfa a ha))).mp hsum
  obtain ⟨a0, ha0, hca0⟩ : ∃ a0 ∈ hs.toFinset, (c a0 : 𝕜) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hx0 (hc'.symm.trans (Finset.sum_eq_zero fun a ha => by rw [hcon a ha, zero_smul]))
  have hfa0 : ∀ a ∈ hs.toFinset, (c a : 𝕜) ≠ 0 → f a = 0 := fun a ha h =>
    (mul_eq_zero.mp (hzero a ha)).resolve_left h
  have hmul : ∀ a ∈ hs.toFinset, (c a : 𝕜) ≠ 0 → ∃ t : 𝕜, 0 < t ∧ a = t • x := by
    intro a ha hca
    have has : a ∈ s := by simpa using ha
    have h1 : a ∈ _root_.PointedCone.hull 𝕜 {x} :=
      hface a (_root_.PointedCone.subset_hull has) (hfa0 a ha hca)
    obtain ⟨t, ht, hta⟩ := _root_.PointedCone.mem_hull_singleton.mp h1
    refine ⟨t, lt_of_le_of_ne ht ?_, hta.symm⟩
    rintro rfl
    exact hli.ne_zero has (by simpa using hta.symm)
  have huniq : ∀ a ∈ hs.toFinset, (c a : 𝕜) ≠ 0 → a = a0 := by
    intro a ha hca
    by_contra hne
    obtain ⟨t, ht, hta⟩ := hmul a ha hca
    obtain ⟨t0, ht0, hta0⟩ := hmul a0 ha0 hca0
    have hrel : a = (t / t0) • a0 := by
      rw [hta0, smul_smul, div_mul_cancel₀ _ ht0.ne', hta]
    have := linearIndepOn_iff'.mp hli {a, a0} (fun b => if b = a then 1 else -(t / t0))
      (by
        intro b hb
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hb
        rcases hb with rfl | rfl
        · simpa using ha
        · simpa using ha0)
      (by
        rw [Finset.sum_pair hne]
        have hne' : a0 ≠ a := Ne.symm hne
        simp only [id, ↓reduceIte, hne']
        rw [one_smul, neg_smul, ← hrel, add_neg_cancel]) a (by simp)
    simp at this
  have hx_eq : x = (c a0 : 𝕜) • a0 := by
    rw [← hc']
    refine (Finset.sum_eq_single a0 ?_ ?_).trans rfl
    · intro b hb hb0
      by_contra hcb
      exact hb0 (huniq b hb (fun h => hcb (by rw [h, zero_smul])))
    · exact fun h => (h ha0).elim
  exact ⟨a0, by simpa using ha0, c a0, lt_of_le_of_ne (c a0).2 (Ne.symm hca0), hx_eq⟩

/-- A primitive ray generator of the cone on a finite linearly independent set `s` is a positive
multiple of an element of `s`. -/
private lemma exists_smul_of_isRayOf {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair]
    {τ ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} {s : Set (𝕜 ⊗[ℤ] N)} (hsfin : s.Finite)
    (hli : LinearIndepOn 𝕜 id s) (hhull : _root_.PointedCone.hull 𝕜 s = τ)
    (hray : PointedCone.IsRayOf p ρ τ) {v : N}
    (hρ : ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v}) :
    ∃ j ∈ s, ∃ c : 𝕜, 0 < c ∧ (1 : 𝕜) ⊗ₜ[ℤ] v = c • j := by
  obtain ⟨⟨m, hm, hρeq⟩, hfin⟩ := hray
  let f : 𝕜 ⊗[ℤ] N →ₗ[𝕜] 𝕜 := (pairingBaseChange 𝕜 p.flip).flip m
  have hf : ∀ y ∈ _root_.PointedCone.hull 𝕜 s, 0 ≤ f y := by
    intro y hy
    rw [hhull] at hy
    exact PointedCone.mem_dual.mp hm hy
  have hxρ : (1 : 𝕜) ⊗ₜ[ℤ] v ∈ (ρ : Set (𝕜 ⊗[ℤ] N)) := by
    rw [hρ]
    exact _root_.PointedCone.subset_hull rfl
  rw [hρeq] at hxρ
  obtain ⟨hxτ, hxf⟩ := hxρ
  have hx0 : (1 : 𝕜) ⊗ₜ[ℤ] v ≠ 0 := by
    intro h0
    have : Submodule.span 𝕜 (ρ : Set (𝕜 ⊗[ℤ] N)) = ⊥ := by
      rw [Submodule.span_eq_bot]
      intro y hy
      rw [hρ, SetLike.mem_coe, PointedCone.mem_hull_singleton] at hy
      obtain ⟨r, -, rfl⟩ := hy
      simp [h0]
    rw [this] at hfin
    simp at hfin
  refine exists_smul_of_face' hsfin hli f hf (by rw [hhull]; exact hxτ) hx0 ?_ hxf
  intro y hy hfy
  rw [hhull] at hy
  have : y ∈ (ρ : Set (𝕜 ⊗[ℤ] N)) := by rw [hρeq]; exact ⟨hy, hfy⟩
  rw [hρ] at this
  exact this

/-- Two nonzero lattice points, each a natural multiple of the other, are equal. -/
private lemma eq_of_exists_nsmul_eq {N : Type*} [AddCommGroup N] [Module.Free ℤ N] {v v' : N}
    (hv : v ≠ 0) (h : ∃ k : ℕ, v' = k • v) (h' : ∃ k : ℕ, v = k • v') : v = v' := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨k', hk'⟩ := h'
  have h1 : v = (k' * k) • v := by
    calc v = k' • v' := hk'
      _ = (k' * k) • v := by rw [hk, smul_smul]
  have h2 : (((k' * k : ℕ) : ℤ)) • v = (1 : ℤ) • v := by
    rw [one_smul, natCast_zsmul]
    exact h1.symm
  have h3 := smul_left_injective ℤ hv h2
  have h4 : k' * k = 1 := by exact_mod_cast h3
  rw [hk, Nat.dvd_one.mp (Dvd.intro_left k' h4), one_smul]

/-- A finite set `G` of lattice points that are primitive on their rays and whose images in
`𝕜 ⊗[ℤ] N` are linearly independent is enumerated by a `PrimFamily`. -/
private lemma exists_primFamily_of_finite {𝕜 N : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup N] {G : Set N} [Finite G]
    (h2 : LinearIndependent 𝕜 fun g : G => (1 : 𝕜) ⊗ₜ[ℤ] (g : N))
    (hGprim : ∀ g ∈ G, TensorProduct.mk ℤ 𝕜 N 1 ⁻¹'
      ((_root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] g} : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) :
        Set (𝕜 ⊗[ℤ] N)) = Set.range (fun k : ℕ => k • g)) :
    ∃ (n : ℕ) (w : Fin n → N), PrimFamily 𝕜 w ∧
      (Set.range fun i => (1 : 𝕜) ⊗ₜ[ℤ] w i) = (fun v : N => (1 : 𝕜) ⊗ₜ[ℤ] v) '' G := by
  let e : Fin (Nat.card G) ≃ G := (Finite.equivFin G).symm
  refine ⟨Nat.card G, fun i => (e i : N), ⟨h2.comp e e.injective, fun i => ?_⟩, ?_⟩
  · exact hGprim _ (e i).2
  · ext y
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨(e i : N), (e i).2, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨e.symm ⟨v, hv⟩, by rw [Equiv.apply_symm_apply]⟩

/-- If the images in `𝕜 ⊗[ℤ] N` of the points of `G` are nonzero multiples of an injectively chosen
family of elements of a finite linearly independent set, then `G` is finite and its images are
linearly independent. -/
private lemma finite_and_linearIndependent_tmul {𝕜 N : Type*} [Field 𝕜] [AddCommGroup N]
    {G : Set N} {s : Set (𝕜 ⊗[ℤ] N)} (hsfin : s.Finite)
    (hli : LinearIndependent 𝕜 fun x : s => (x : 𝕜 ⊗[ℤ] N)) {j : N → 𝕜 ⊗[ℤ] N} {c : N → 𝕜}
    (hjs : ∀ v ∈ G, j v ∈ s) (hc : ∀ v ∈ G, c v ≠ 0)
    (hxc : ∀ v ∈ G, (1 : 𝕜) ⊗ₜ[ℤ] v = c v • j v)
    (hinj : ∀ v ∈ G, ∀ v' ∈ G, j v = j v' → v = v') :
    Finite G ∧ LinearIndependent 𝕜 fun g : G => (1 : 𝕜) ⊗ₜ[ℤ] (g : N) := by
  let J : G → s := fun g => ⟨j g, hjs g g.2⟩
  have hJinj : Function.Injective J := fun a b h =>
    Subtype.ext (hinj a a.2 b b.2 (congrArg Subtype.val h))
  have : Finite s := hsfin.to_subtype
  have h1 : LinearIndependent 𝕜 (fun g : G => ((J g : s) : 𝕜 ⊗[ℤ] N)) := hli.comp J hJinj
  refine ⟨Finite.of_injective J hJinj, ?_⟩
  have := h1.units_smul (fun g : G => Units.mk0 (c g) (hc g g.2))
  convert this using 1
  funext g
  exact hxc g g.2

/-- A simplicial rational polyhedral cone is the cone on a finite family of lattice points that
are primitive on their rays and linearly independent. -/
private lemma exists_primFamily {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] {τ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hτ : PointedCone.IsRationalPolyhedral τ) (hτs : τ.IsSimplicial) :
    ∃ (n : ℕ) (w : Fin n → N), PrimFamily 𝕜 w ∧
      τ = _root_.PointedCone.hull 𝕜 (Set.range fun i => (1 : 𝕜) ⊗ₜ[ℤ] w i) := by
  classical
  obtain ⟨s, hsfin, hli, hhull⟩ := hτs
  have hsal : (τ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient := by
    rw [← hhull]; exact salient_hull' hsfin hli
  have hgen := PointedCone.IsRationalPolyhedral.eq_hull_primitive_generators p hτ hsal
  obtain ⟨G, hGdef⟩ : ∃ G : Set N, G = {v : N | ∃ ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N),
      PointedCone.IsRayOf p ρ τ ∧
        TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun k : ℕ => k • v) ∧
        ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v}} := ⟨_, rfl⟩
  have hgen' : τ = _root_.PointedCone.hull 𝕜 ((fun v : N => (1 : 𝕜) ⊗ₜ[ℤ] v) '' G) := by
    rw [hGdef]; exact hgen
  have hex : ∀ v ∈ G, ∃ j ∈ s, ∃ c : 𝕜, 0 < c ∧ (1 : 𝕜) ⊗ₜ[ℤ] v = c • j := by
    intro v hv
    rw [hGdef] at hv
    obtain ⟨ρ, hray, -, hρ⟩ := hv
    exact exists_smul_of_isRayOf p hsfin hli hhull hray hρ
  choose! j hjs c hc hxc using hex
  have hj0 : ∀ v ∈ G, v ≠ 0 := by
    intro v hv hv0
    have h1 := hxc v hv
    have h0 : (1 : 𝕜) ⊗ₜ[ℤ] v = 0 := by rw [hv0, TensorProduct.tmul_zero]
    rw [h0] at h1
    rcases smul_eq_zero.mp h1.symm with h | h
    · exact (hc v hv).ne' h
    · exact hli.ne_zero (hjs v hv) h
  have hkey : ∀ v ∈ G, ∀ v' ∈ G, j v = j v' → ∃ k : ℕ, v' = k • v := by
    intro v hv v' hv' hjj
    have hv_ := hv
    rw [hGdef] at hv_
    obtain ⟨ρ, -, hlat, hρ⟩ := hv_
    have hmem : (1 : 𝕜) ⊗ₜ[ℤ] v' ∈ ρ := by
      rw [hρ, PointedCone.mem_hull_singleton]
      refine ⟨c v' / c v, (div_pos (hc v' hv') (hc v hv)).le, ?_⟩
      rw [hxc v hv, hxc v' hv', hjj, smul_smul, div_mul_cancel₀ _ (hc v hv).ne']
    have : v' ∈ TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) := hmem
    rw [hlat] at this
    obtain ⟨k, hk⟩ := this
    exact ⟨k, hk.symm⟩
  have hinj : ∀ v ∈ G, ∀ v' ∈ G, j v = j v' → v = v' := fun v hv v' hv' hjj =>
    eq_of_exists_nsmul_eq (hj0 v hv) (hkey v hv v' hv' hjj) (hkey v' hv' v hv hjj.symm)
  obtain ⟨hFin, h2⟩ := finite_and_linearIndependent_tmul hsfin hli hjs
    (fun v hv => (hc v hv).ne') hxc hinj
  have := hFin
  have hGprim : ∀ g ∈ G, TensorProduct.mk ℤ 𝕜 N 1 ⁻¹'
      ((_root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] g} : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) :
        Set (𝕜 ⊗[ℤ] N)) = Set.range (fun k : ℕ => k • g) := by
    intro g hg
    rw [hGdef] at hg
    obtain ⟨ρ, -, hlat, rfl⟩ := hg
    exact hlat
  obtain ⟨n, w, hw, hrange⟩ := exists_primFamily_of_finite h2 hGprim
  exact ⟨n, w, hw, by rw [hgen', hrange]⟩

/-- If the images `1 ⊗ₜ w i` are linearly independent, the subgroup generated by a subfamily
`w ∘ f` is the intersection of the subgroup generated by `w` with the lattice points lying in the
span of the subfamily. -/
lemma closure_range_comp_eq_inf_comap {𝕜 N ι ι' : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup N] [Finite ι] [Finite ι'] {w : ι → N}
    (hw : LinearIndependent 𝕜 fun i => (1 : 𝕜) ⊗ₜ[ℤ] w i) {f : ι' → ι}
    (hf : Function.Injective f) :
    AddSubgroup.closure (Set.range fun i => w (f i)) =
      AddSubgroup.closure (Set.range w) ⊓
        (Submodule.span 𝕜 (Set.range fun i => (1 : 𝕜) ⊗ₜ[ℤ] w (f i))).toAddSubgroup.comap
          (TensorProduct.mk ℤ 𝕜 N 1).toAddMonoidHom := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype ι'
  apply le_antisymm
  · refine le_inf ?_ ?_
    · exact AddSubgroup.closure_mono (by rintro _ ⟨i, rfl⟩; exact ⟨f i, rfl⟩)
    · refine (AddSubgroup.closure_le _).mpr ?_
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i, rfl⟩
  · rintro x ⟨hxH, hxL⟩
    have hx1 : x ∈ Submodule.span ℤ (Set.range w) := by
      rw [← AddSubgroup.toIntSubmodule_closure]
      exact hxH
    obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx1
    have hx2 : (1 : 𝕜) ⊗ₜ[ℤ] x ∈
        Submodule.span 𝕜 (Set.range fun i => (1 : 𝕜) ⊗ₜ[ℤ] w (f i)) := hxL
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp hx2
    set d' : ι → 𝕜 := Function.extend f d 0 with hd'
    have hd'f : ∀ i, d' (f i) = d i := fun i => hf.extend_apply d 0 i
    have hd'0 : ∀ i, i ∉ Set.range f → d' i = 0 := fun i hi => by
      rw [hd', Function.extend_apply' _ _ _ (by simpa using hi)]
      rfl
    have h1 : ∑ i, (d' i) • ((1 : 𝕜) ⊗ₜ[ℤ] w i) = (1 : 𝕜) ⊗ₜ[ℤ] x := by
      rw [← hd]
      symm
      refine Fintype.sum_of_injective f hf _ _ ?_ ?_
      · intro i hi
        rw [hd'0 i hi, zero_smul]
      · intro i
        rw [hd'f]
    have h2 : ∑ i, ((z i : ℤ) : 𝕜) • ((1 : 𝕜) ⊗ₜ[ℤ] w i) = (1 : 𝕜) ⊗ₜ[ℤ] x := by
      rw [← hz, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Int.cast_smul_eq_zsmul, TensorProduct.tmul_smul]
    have h3 : ∀ i, ((z i : ℤ) : 𝕜) = d' i := by
      have := Fintype.linearIndependent_iff.mp hw (fun i => ((z i : ℤ) : 𝕜) - d' i) (by
        simp only [sub_smul, Finset.sum_sub_distrib, h1, h2, sub_self])
      exact fun i => sub_eq_zero.mp (this i)
    have h4 : ∀ i, i ∉ Set.range f → z i = 0 := by
      intro i hi
      have := h3 i
      rw [hd'0 i hi] at this
      exact_mod_cast this
    rw [← hz]
    have h5 : ∑ i, z i • w i = ∑ i', z (f i') • w (f i') :=
      (Fintype.sum_of_injective f hf (fun i' => z (f i') • w (f i'))
        (fun i => z i • w i) (fun i hi => by rw [h4 i hi, zero_smul]) (fun i' => rfl)).symm
    rw [h5]
    refine AddSubgroup.sum_mem _ fun i' _ => AddSubgroup.zsmul_mem _ ?_ _
    exact AddSubgroup.subset_closure ⟨i', rfl⟩

/-- The multiplicity of the cone on a subfamily of a primitive independent family is at most the
multiplicity of the cone on the whole family. -/
private lemma multiplicity_hull_comp_le {𝕜 M N ι ι' : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] [Finite ι] [Finite ι']
    {w : ι → N} (hw : PrimFamily 𝕜 w) {f : ι' → ι} (hf : Function.Injective f) :
    PointedCone.multiplicity p (_root_.PointedCone.hull 𝕜
        (Set.range fun i => (1 : 𝕜) ⊗ₜ[ℤ] w (f i))) ≤
      PointedCone.multiplicity p (_root_.PointedCone.hull 𝕜
        (Set.range fun i => (1 : 𝕜) ⊗ₜ[ℤ] w i)) := by
  classical
  have hwT : PrimFamily 𝕜 (w ∘ f) := ⟨hw.1.comp f hf, fun i => hw.2 (f i)⟩
  have hgenT := PointedCone.setOf_primitive_generator_hull_range_eq_range p hwT.1 hwT.2
  have hgen := PointedCone.setOf_primitive_generator_hull_range_eq_range p hw.1 hw.2
  have hne := PointedCone.IsRationalPolyhedral.multiplicity_ne_zero p
    (PointedCone.isRationalPolyhedral_and_salient_hull_range_of_linearIndependent hw.1).1
    (PointedCone.isSimplicial_hull_range_of_linearIndependent hw.1)
  unfold PointedCone.multiplicity at hne ⊢
  simp only [Function.comp_def] at hgenT
  rw [hgenT, hgen] at *
  rw [span_hull_eq', span_hull_eq'] at *
  set H : AddSubgroup N := AddSubgroup.closure (Set.range w)
  set HT : AddSubgroup N := AddSubgroup.closure (Set.range fun i => w (f i))
  set L : AddSubgroup N :=
    (Submodule.span 𝕜 (Set.range fun i => (1 : 𝕜) ⊗ₜ[ℤ] w i)).toAddSubgroup.comap
      (TensorProduct.mk ℤ 𝕜 N 1).toAddMonoidHom
  set LT : AddSubgroup N :=
    (Submodule.span 𝕜 (Set.range fun i => (1 : 𝕜) ⊗ₜ[ℤ] w (f i))).toAddSubgroup.comap
      (TensorProduct.mk ℤ 𝕜 N 1).toAddMonoidHom
  have hLTL : LT ≤ L := by
    intro x hx
    refine Submodule.span_mono ?_ hx
    rintro _ ⟨i, rfl⟩
    exact ⟨f i, rfl⟩
  have hkey : HT = H ⊓ LT := closure_range_comp_eq_inf_comap hw.1 hf
  rw [hkey, AddSubgroup.inf_relIndex_right]
  exact AddSubgroup.relIndex_le_of_le_right hLTL hne

/-- A generator of `τ` lying in `τ ∩ κ`, where `τ ∩ κ` is a face of the cone `κ`, is a generator
of `κ`. -/
private lemma mem_range_of_mem_inf {𝕜 M N ι ι' : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] [Finite ι] [Finite ι']
    {u : ι' → N} (hu : PrimFamily 𝕜 u) {w : ι → N} (hw : PrimFamily 𝕜 w)
    {τ κ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hτ : τ = _root_.PointedCone.hull 𝕜 (Set.range fun i => (1 : 𝕜) ⊗ₜ[ℤ] w i))
    (hκ : κ = _root_.PointedCone.hull 𝕜 (Set.range fun j => (1 : 𝕜) ⊗ₜ[ℤ] u j))
    (hκrp : PointedCone.IsRationalPolyhedral κ) (hKκ : PointedCone.IsExposedFaceOf p (τ ⊓ κ) κ)
    {y : N} (hy : y ∈ Set.range w) (hyK : (1 : 𝕜) ⊗ₜ[ℤ] y ∈ τ ⊓ κ) : y ∈ Set.range u := by
  have hsetτ := PointedCone.setOf_primitive_generator_hull_range_eq_range p hw.1 hw.2
  have hsetκ := PointedCone.setOf_primitive_generator_hull_range_eq_range p hu.1 hu.2
  rw [← hτ] at hsetτ
  rw [← hκ] at hsetκ
  rw [← hsetτ] at hy
  obtain ⟨ρ, hρray, hρpre, hρhull⟩ := hy
  have hρK : ρ ≤ τ ⊓ κ := by
    rw [hρhull]
    refine Submodule.span_le.mpr ?_
    rintro z (rfl : z = _)
    exact hyK
  have hKle : τ ⊓ κ ≤ τ := inf_le_left
  obtain ⟨mρ, hmρ, hρset⟩ := hρray.1
  have hρK' : PointedCone.IsExposedFaceOf p ρ (τ ⊓ κ) := by
    refine ⟨mρ, ?_, ?_⟩
    · exact PointedCone.mem_dual.mpr fun z hz => PointedCone.mem_dual.mp hmρ (hKle hz)
    · ext z
      exact ⟨fun hz => ⟨hρK hz, ((Set.ext_iff.mp hρset z).mp hz).2⟩,
        fun ⟨hz, hz₂⟩ => (Set.ext_iff.mp hρset z).mpr ⟨hKle hz, hz₂⟩⟩
  rw [← hsetκ]
  exact ⟨ρ, ⟨PointedCone.IsExposedFaceOf.trans hρK' hKκ hκrp, hρray.2⟩, hρpre, hρhull⟩

/-- If `x ∈ τ ∩ κ` is a nonnegative combination of the generators of `τ`, then every generator
of `τ` occurring in `x` is a generator of `κ`: `τ ∩ κ` is a face of both. -/
private lemma gen_mem_range_of_mem_inter {𝕜 M N ι ι' : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] [Fintype ι] [Finite ι']
    {S : Set (_root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N))} (hS : IsFan p S)
    {u : ι' → N} (hu : PrimFamily 𝕜 u) {w : ι → N} (hw : PrimFamily 𝕜 w)
    (hκ : _root_.PointedCone.hull 𝕜 (Set.range fun j => (1 : 𝕜) ⊗ₜ[ℤ] u j) ∈ S)
    (hτ : _root_.PointedCone.hull 𝕜 (Set.range fun i => (1 : 𝕜) ⊗ₜ[ℤ] w i) ∈ S)
    {b : ι → 𝕜} (hb : ∀ i, 0 ≤ b i) {x : 𝕜 ⊗[ℤ] N}
    (hxb : x = ∑ i, b i • ((1 : 𝕜) ⊗ₜ[ℤ] w i))
    (hxκ : x ∈ _root_.PointedCone.hull 𝕜 (Set.range fun j => (1 : 𝕜) ⊗ₜ[ℤ] u j))
    {i : ι} (hbi : b i ≠ 0) : ∃ j, w i = u j := by
  classical
  set κ := _root_.PointedCone.hull 𝕜 (Set.range fun j => (1 : 𝕜) ⊗ₜ[ℤ] u j) with hκdef
  set τ := _root_.PointedCone.hull 𝕜 (Set.range fun i => (1 : 𝕜) ⊗ₜ[ℤ] w i) with hτdef
  have hKτ : PointedCone.IsExposedFaceOf p (τ ⊓ κ) τ := hS.isExposedFaceOf_inf_left τ hτ κ hκ
  have hKκ : PointedCone.IsExposedFaceOf p (τ ⊓ κ) κ := hS.isExposedFaceOf_inf_right τ hτ κ hκ
  have hxτ : x ∈ τ := by
    rw [hxb]
    refine Submodule.sum_mem _ fun i _ => ?_
    exact Submodule.smul_mem _ (⟨b i, hb i⟩ : Nonneg 𝕜) (_root_.PointedCone.subset_hull ⟨i, rfl⟩)
  have hxK : x ∈ τ ⊓ κ := Submodule.mem_inf.mpr ⟨hxτ, hxκ⟩
  obtain ⟨m', hm', hK'⟩ := hKτ
  have hx0 : pairingBaseChange 𝕜 p.flip x m' = 0 := by
    have : x ∈ ((τ ⊓ κ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) : Set (𝕜 ⊗[ℤ] N)) := hxK
    rw [hK'] at this
    exact this.2
  have hnn : ∀ i, 0 ≤ pairingBaseChange 𝕜 p.flip ((1 : 𝕜) ⊗ₜ[ℤ] w i) m' := fun i =>
    PointedCone.mem_dual.mp hm' (_root_.PointedCone.subset_hull ⟨i, rfl⟩)
  have hsum : ∑ i, b i * pairingBaseChange 𝕜 p.flip ((1 : 𝕜) ⊗ₜ[ℤ] w i) m' = 0 := by
    rw [← hx0, hxb]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (hb i) (hnn i))).mp hsum i (Finset.mem_univ i)
  have hpi : pairingBaseChange 𝕜 p.flip ((1 : 𝕜) ⊗ₜ[ℤ] w i) m' = 0 :=
    (mul_eq_zero.mp hzero).resolve_left hbi
  have hwiK : (1 : 𝕜) ⊗ₜ[ℤ] w i ∈ τ ⊓ κ := by
    have : (1 : 𝕜) ⊗ₜ[ℤ] w i ∈ ((τ ⊓ κ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) : Set (𝕜 ⊗[ℤ] N)) := by
      rw [hK']
      exact ⟨_root_.PointedCone.subset_hull ⟨i, rfl⟩, hpi⟩
    exact this
  obtain ⟨j, hj⟩ :=
    mem_range_of_mem_inf p hu hw rfl rfl (hS.isRationalPolyhedral κ hκ) hKκ ⟨i, rfl⟩ hwiK
  exact ⟨j, hj.symm⟩

/-- A vector `x` of two cones of a fan, spanned by primitive independent lattice points, has
coefficients `< 1` in the generators of the second cone as soon as they are `< 1` in the first. -/
private lemma coeff_lt_one {𝕜 M N ι ι' : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] [Fintype ι] [Fintype ι']
    {S : Set (_root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N))} (hS : IsFan p S)
    {u : ι' → N} (hu : PrimFamily 𝕜 u) {w : ι → N} (hw : PrimFamily 𝕜 w)
    (hκ : _root_.PointedCone.hull 𝕜 (Set.range fun j => (1 : 𝕜) ⊗ₜ[ℤ] u j) ∈ S)
    (hτ : _root_.PointedCone.hull 𝕜 (Set.range fun i => (1 : 𝕜) ⊗ₜ[ℤ] w i) ∈ S)
    {b : ι → 𝕜} (hb : ∀ i, 0 ≤ b i) {α : ι' → 𝕜} (hα : ∀ j, α j < 1) {x : 𝕜 ⊗[ℤ] N}
    (hxb : x = ∑ i, b i • ((1 : 𝕜) ⊗ₜ[ℤ] w i))
    (hxα : x = ∑ j, α j • ((1 : 𝕜) ⊗ₜ[ℤ] u j))
    (hxκ : x ∈ _root_.PointedCone.hull 𝕜 (Set.range fun j => (1 : 𝕜) ⊗ₜ[ℤ] u j)) (i₀ : ι) :
    b i₀ < 1 := by
  classical
  by_cases hbi : b i₀ = 0
  · simp [hbi]
  obtain ⟨j₀, hj₀⟩ := gen_mem_range_of_mem_inter p hS hu hw hκ hτ hb hxb hxκ hbi
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
    (Finsupp.linearCombination 𝕜 fun j => (1 : 𝕜) ⊗ₜ[ℤ] u j) (LinearMap.ker_eq_bot.mpr hu.1)
  let f : 𝕜 ⊗[ℤ] N →ₗ[𝕜] 𝕜 := (Finsupp.lapply j₀) ∘ₗ g
  have hf : ∀ j, f ((1 : 𝕜) ⊗ₜ[ℤ] u j) = if j = j₀ then 1 else 0 := by
    intro j
    have h1 := LinearMap.congr_fun hg (Finsupp.single j 1)
    rw [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul] at h1
    simp only [f, LinearMap.comp_apply, h1, Finsupp.lapply_apply, LinearMap.id_apply,
      Finsupp.single_apply]
  have hfx : f x = α j₀ := by
    rw [hxα, map_sum]
    simp only [map_smul, hf, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ j₀ α]
    simp
  have hterm : ∀ i, 0 ≤ b i * f ((1 : 𝕜) ⊗ₜ[ℤ] w i) := by
    intro i
    by_cases hbi' : b i = 0
    · simp [hbi']
    · obtain ⟨j, hj⟩ := gen_mem_range_of_mem_inter p hS hu hw hκ hτ hb hxb hxκ hbi'
      rw [hj, hf]
      split_ifs <;> simp [hb i]
  have hsum : f x = ∑ i, b i * f ((1 : 𝕜) ⊗ₜ[ℤ] w i) := by
    rw [hxb, map_sum]
    simp only [map_smul, smul_eq_mul]
  have hle : b i₀ * f ((1 : 𝕜) ⊗ₜ[ℤ] w i₀) ≤ f x := by
    rw [hsum]
    exact Finset.single_le_sum (fun i _ => hterm i) (Finset.mem_univ i₀)
  rw [hj₀, hf, hfx] at hle
  simp only [ite_true, mul_one] at hle
  exact lt_of_le_of_lt hle (hα j₀)

/-- An exposed face of the cone on the lattice points `w i` is the cone on those `w i` at which
the exposing functional vanishes. -/
lemma exists_coe_eq_hull_of_isExposedFaceOf {𝕜 M N ι : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ)
    {w : ι → N} {F : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hF : PointedCone.IsExposedFaceOf p F
      (_root_.PointedCone.hull 𝕜 (Set.range fun i => (1 : 𝕜) ⊗ₜ[ℤ] w i))) :
    ∃ m : 𝕜 ⊗[ℤ] M, (F : Set (𝕜 ⊗[ℤ] N)) = (_root_.PointedCone.hull 𝕜
      ((fun n : N => (1 : 𝕜) ⊗ₜ[ℤ] n) ''
        {n ∈ Set.range w | pairingBaseChange 𝕜 p.flip ((1 : 𝕜) ⊗ₜ[ℤ] n) m = 0}) :
          Set (𝕜 ⊗[ℤ] N)) := by
  obtain ⟨m, hm, hFset⟩ := hF
  have himg : (fun n : N => (1 : 𝕜) ⊗ₜ[ℤ] n) '' Set.range w =
      Set.range fun i => (1 : 𝕜) ⊗ₜ[ℤ] w i := (Set.range_comp _ _).symm
  have hm' : m ∈ dualConeBaseChange 𝕜 p.flip
      (_root_.PointedCone.hull 𝕜 ((fun n : N => (1 : 𝕜) ⊗ₜ[ℤ] n) '' Set.range w) :
        Set (𝕜 ⊗[ℤ] N)) := by
    rw [himg]
    exact hm
  have hgen := PointedCone.hull_image_tmul_inter_perp_eq_hull p (Set.range w) hm'
  rw [himg] at hgen
  exact ⟨m, hFset.trans hgen⟩

/-- The cone spanned by `1 ⊗ₜ v` and a face `F` of the cone on the `w i` is the cone on the family
obtained from `w` by replacing `w i₀` with `v`, restricted to `i₀` and the `i` with `w i ∈ F`. -/
private lemma hull_insert_eq_hull_update {𝕜 N ι : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup N] {w g : ι → N} {v : N} {i₀ : ι}
    {F : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} {P : N → Prop}
    (hFcar : (F : Set (𝕜 ⊗[ℤ] N)) = (_root_.PointedCone.hull 𝕜
      ((fun n : N => (1 : 𝕜) ⊗ₜ[ℤ] n) '' {n ∈ Set.range w | P n}) : Set (𝕜 ⊗[ℤ] N)))
    (hwF : ∀ i, P (w i) → (1 : 𝕜) ⊗ₜ[ℤ] w i ∈ F) (hgi₀ : g i₀ = v)
    (hgne : ∀ i, i ≠ i₀ → g i = w i) (hi₀ : ¬ P (w i₀)) {T : Set ι}
    (hT : T = insert i₀ {i | P (w i)}) :
    _root_.PointedCone.hull 𝕜 (insert ((1 : 𝕜) ⊗ₜ[ℤ] v) (F : Set (𝕜 ⊗[ℤ] N))) =
      _root_.PointedCone.hull 𝕜 (Set.range fun i : T => (1 : 𝕜) ⊗ₜ[ℤ] g (i : ι)) := by
  subst hT
  have hFK : (F : Set (𝕜 ⊗[ℤ] N)) ⊆ (_root_.PointedCone.hull 𝕜
      (Set.range fun i : (insert i₀ {i | P (w i)} : Set ι) => (1 : 𝕜) ⊗ₜ[ℤ] g (i : ι)) :
        Set (𝕜 ⊗[ℤ] N)) := by
    rw [hFcar]
    refine SetLike.coe_subset_coe.mpr ?_
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨⟨i, rfl⟩, hi⟩, rfl⟩
    have hine : i ≠ i₀ := fun h => hi₀ (by rw [← h]; exact hi)
    exact _root_.PointedCone.subset_hull
      ⟨⟨i, Set.mem_insert_of_mem _ hi⟩, by simp [hgne i hine]⟩
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro x (rfl | hx)
    · exact _root_.PointedCone.subset_hull ⟨⟨i₀, Set.mem_insert _ _⟩, by simp [hgi₀]⟩
    · exact hFK hx
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    rcases hi with rfl | hi
    · simp only [hgi₀]
      exact _root_.PointedCone.subset_hull (Set.mem_insert _ _)
    · have hine : i ≠ i₀ := fun h => hi₀ (by rw [← h]; exact hi)
      simp only [hgne i hine]
      exact _root_.PointedCone.subset_hull (Set.mem_insert_of_mem _ (hwF i hi))

/-- Replacing the `i₀`-th member of a primitive independent family by a primitive point `v` with
`1 ⊗ₜ v` a combination of the family with nonzero coefficient at `i₀` gives a primitive independent
family. -/
private lemma primFamily_update {𝕜 N ι : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup N] [Fintype ι] [DecidableEq ι] {w : ι → N}
    (hw : PrimFamily 𝕜 w) {v : N}
    (hvsat : TensorProduct.mk ℤ 𝕜 N 1 ⁻¹'
      ((_root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) :
        Set (𝕜 ⊗[ℤ] N)) = Set.range (fun k : ℕ => k • v))
    {b : ι → 𝕜} (hxb : (1 : 𝕜) ⊗ₜ[ℤ] v = ∑ i, b i • ((1 : 𝕜) ⊗ₜ[ℤ] w i)) {i₀ : ι}
    (hb : b i₀ ≠ 0) : PrimFamily 𝕜 (Function.update w i₀ v) := by
  refine ⟨?_, fun i => ?_⟩
  · have hupd : (fun i => (1 : 𝕜) ⊗ₜ[ℤ] Function.update w i₀ v i) =
        Function.update (fun i => (1 : 𝕜) ⊗ₜ[ℤ] w i) i₀ ((1 : 𝕜) ⊗ₜ[ℤ] v) := by
      funext i
      by_cases h : i = i₀
      · subst h
        simp
      · simp [Function.update_of_ne h]
    rw [hupd]
    exact MMP.Toric.linearIndependent_update_of_sum_smul hw.1 hxb hb
  · by_cases h : i = i₀
    · subst h
      have : Function.update w i v i = v := by simp
      rw [this]
      exact hvsat
    · have : Function.update w i₀ v i = w i := by simp [Function.update_of_ne h]
      rw [this]
      exact hw.2 i

/-- If `A = b * B` in `𝕜` with `b < 1` and `B ≠ 0`, then `A < B`. -/
lemma lt_of_natCast_eq_mul {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {A B : ℕ} {b : 𝕜} (hB : B ≠ 0) (hb : b < 1) (h : (A : 𝕜) = b * B) : A < B := by
  have hpos : (0 : 𝕜) < B := by exact_mod_cast Nat.pos_of_ne_zero hB
  have : (A : 𝕜) < B := by
    rw [h]
    nlinarith
  exact_mod_cast this

/-- If a point `v` of a cone `κ` of a fan has coefficients `< 1` in the primitive generators of
`κ`, then the cone on `v` and a face `F` of a cone `τ'` containing `v` is simplicial and has
smaller multiplicity than `τ'`. -/
private lemma isSimplicial_and_multiplicity_lt_hull_insert {𝕜 M N ι : Type*} [Field 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] [Fintype ι]
    {S : Set (_root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N))} (hS : IsFan p S)
    (hsimp : ∀ τ ∈ S, τ.IsSimplicial) {u : ι → N} (hu : PrimFamily 𝕜 u)
    (hκ : _root_.PointedCone.hull 𝕜 (Set.range fun j => (1 : 𝕜) ⊗ₜ[ℤ] u j) ∈ S) {v : N}
    (hvsat : TensorProduct.mk ℤ 𝕜 N 1 ⁻¹'
      ((_root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) :
        Set (𝕜 ⊗[ℤ] N)) = Set.range (fun k : ℕ => k • v))
    {α : ι → 𝕜} (hxα : (1 : 𝕜) ⊗ₜ[ℤ] v = ∑ j, α j • ((1 : 𝕜) ⊗ₜ[ℤ] u j))
    (hα : ∀ j, α j < 1)
    (hvκ : (1 : 𝕜) ⊗ₜ[ℤ] v ∈ _root_.PointedCone.hull 𝕜 (Set.range fun j => (1 : 𝕜) ⊗ₜ[ℤ] u j))
    {F τ' : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hF : F ∈ S) (hvF : (1 : 𝕜) ⊗ₜ[ℤ] v ∉ F)
    (hτ' : τ' ∈ S) (hvτ' : (1 : 𝕜) ⊗ₜ[ℤ] v ∈ τ') (hFτ' : F ≤ τ') :
    (_root_.PointedCone.hull 𝕜 (insert ((1 : 𝕜) ⊗ₜ[ℤ] v) (F : Set (𝕜 ⊗[ℤ] N)))).IsSimplicial ∧
      PointedCone.multiplicity p
          (_root_.PointedCone.hull 𝕜 (insert ((1 : 𝕜) ⊗ₜ[ℤ] v) (F : Set (𝕜 ⊗[ℤ] N)))) <
        PointedCone.multiplicity p τ' := by
  classical
  have hτrp := hS.isRationalPolyhedral τ' hτ'
  have hτs := hsimp τ' hτ'
  obtain ⟨q, w, hw, hτeq⟩ := exists_primFamily p hτrp hτs
  subst hτeq
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (Nonneg 𝕜)).mp hvτ'
  set b : Fin q → 𝕜 := fun i => (c i : 𝕜)
  have hb0 : ∀ i, 0 ≤ b i := fun i => (c i).2
  have hxb : (1 : 𝕜) ⊗ₜ[ℤ] v = ∑ i, b i • ((1 : 𝕜) ⊗ₜ[ℤ] w i) := hc.symm
  have hb1 : ∀ i, b i < 1 := coeff_lt_one p hS hu hw hκ hτ' hb0 hα hxb hxα hvκ
  obtain ⟨mF, hFcar⟩ :=
    exists_coe_eq_hull_of_isExposedFaceOf p (hS.isExposedFaceOf_of_le hF hτ' hFτ')
  set TF : Set (Fin q) := {i | pairingBaseChange 𝕜 p.flip ((1 : 𝕜) ⊗ₜ[ℤ] w i) mF = 0}
  have hwF : ∀ i ∈ TF, (1 : 𝕜) ⊗ₜ[ℤ] w i ∈ F := by
    intro i hi
    have : (1 : 𝕜) ⊗ₜ[ℤ] w i ∈ (F : Set (𝕜 ⊗[ℤ] N)) := by
      rw [hFcar]
      exact _root_.PointedCone.subset_hull ⟨w i, ⟨⟨i, rfl⟩, hi⟩, rfl⟩
    exact this
  obtain ⟨i₀, hi₀T, hi₀b⟩ : ∃ i₀, i₀ ∉ TF ∧ b i₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hvF
    rw [hxb]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : b i = 0
    · rw [hi, zero_smul]
      exact F.zero_mem
    · exact Submodule.smul_mem _ (⟨b i, hb0 i⟩ : Nonneg 𝕜)
        (hwF i (by_contra fun h => hi (hcon i h)))
  set g : Fin q → N := Function.update w i₀ v with hgdef
  have hgprim : PrimFamily 𝕜 g := primFamily_update hw hvsat hxb hi₀b
  have hgi₀ : g i₀ = v := by simp [hgdef]
  have hgne : ∀ i, i ≠ i₀ → g i = w i := fun i h => by simp [hgdef, Function.update_of_ne h]
  obtain ⟨-, hdrop⟩ := PointedCone.isSimplicial_and_multiplicity_hull_range_update p hw.1 hw.2
    hvsat hxb (lt_of_le_of_ne (hb0 i₀) (Ne.symm hi₀b))
  set T' : Set (Fin q) := insert i₀ TF with hT'
  rw [hull_insert_eq_hull_update hFcar hwF hgi₀ hgne hi₀T hT']
  have : Fintype T' := Fintype.ofFinite T'
  have hli' : LinearIndependent 𝕜 fun i : T' => (1 : 𝕜) ⊗ₜ[ℤ] g (i : Fin q) :=
    hgprim.1.comp Subtype.val Subtype.val_injective
  refine ⟨PointedCone.isSimplicial_hull_range_of_linearIndependent hli', ?_⟩
  exact lt_of_le_of_lt
    (multiplicity_hull_comp_le p hgprim (f := (Subtype.val : T' → Fin q)) Subtype.val_injective)
    (lt_of_natCast_eq_mul (PointedCone.IsRationalPolyhedral.multiplicity_ne_zero p hτrp hτs)
      (hb1 i₀) hdrop)

/-- A simplicial cone `κ` of a fan with multiplicity `> 1` contains a lattice point
`v` such that the star subdivision at `v` replaces each cone containing `v` by simplicial cones of
strictly smaller multiplicity. -/
private lemma exists_star_apex {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] {S : Set (_root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N))}
    (hS : IsFan p S) (hsimp : ∀ τ ∈ S, τ.IsSimplicial) {κ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hκ : κ ∈ S) (hmult : 1 < PointedCone.multiplicity p κ) :
    ∃ v : N, v ≠ 0 ∧ (1 : 𝕜) ⊗ₜ[ℤ] v ∈ κ ∧
      ∀ F ∈ S, (1 : 𝕜) ⊗ₜ[ℤ] v ∉ F → ∀ τ' ∈ S, (1 : 𝕜) ⊗ₜ[ℤ] v ∈ τ' → F ≤ τ' →
        (_root_.PointedCone.hull 𝕜 (insert ((1 : 𝕜) ⊗ₜ[ℤ] v) (F : Set (𝕜 ⊗[ℤ] N)))).IsSimplicial ∧
          PointedCone.multiplicity p
              (_root_.PointedCone.hull 𝕜 (insert ((1 : 𝕜) ⊗ₜ[ℤ] v) (F : Set (𝕜 ⊗[ℤ] N)))) <
            PointedCone.multiplicity p τ' := by
  classical
  have hκrp := hS.isRationalPolyhedral κ hκ
  have hκs := hsimp κ hκ
  obtain ⟨v, hv0, hvsat, a, hasupp, ha, hva⟩ :=
    PointedCone.IsRationalPolyhedral.exists_primitive_mem_parallelepiped p hκrp hκs hmult
  obtain ⟨n, u, hu, hκeq⟩ := exists_primFamily p hκrp hκs
  subst hκeq
  have hsetκ := PointedCone.setOf_primitive_generator_hull_range_eq_range p hu.1 hu.2
  rw [hsetκ] at hasupp
  have huinj : Function.Injective u :=
    Function.Injective.of_comp (f := fun x : N => (1 : 𝕜) ⊗ₜ[ℤ] x) hu.1.injective
  set α : Fin n → 𝕜 := fun j => a (u j)
  have hxα : (1 : 𝕜) ⊗ₜ[ℤ] v = ∑ j, α j • ((1 : 𝕜) ⊗ₜ[ℤ] u j) := by
    rw [hva, Finsupp.linearCombination_apply, Finsupp.sum]
    have himg : ∑ j, α j • ((1 : 𝕜) ⊗ₜ[ℤ] u j) =
        ∑ g ∈ Finset.univ.image u, a g • ((1 : 𝕜) ⊗ₜ[ℤ] g) := by
      rw [Finset.sum_image (fun x _ y _ h => huinj h)]
    rw [himg]
    refine Finset.sum_subset (fun g hg => ?_) (fun g _ hg => ?_)
    · obtain ⟨j, hj⟩ := hasupp (Finset.mem_coe.mpr hg)
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
    · rw [Finsupp.notMem_support_iff.mp hg, zero_smul]
  have hvκ : (1 : 𝕜) ⊗ₜ[ℤ] v ∈
      _root_.PointedCone.hull 𝕜 (Set.range fun j => (1 : 𝕜) ⊗ₜ[ℤ] u j) := by
    rw [hxα]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (⟨α j, (ha (u j)).1⟩ : Nonneg 𝕜)
      (_root_.PointedCone.subset_hull ⟨j, rfl⟩)
  exact ⟨v, hv0, hvκ, fun F hF hvF τ' hτ' hvτ' hFτ' =>
    isSimplicial_and_multiplicity_lt_hull_insert p hS hsimp hu hκ hvsat hxα
      (fun j => (ha (u j)).2) hvκ hF hvF hτ' hvτ' hFτ'⟩

/-- If a statistic `μ` is at most `m` on the cones of `S` and strictly drops on each new cone of
the star subdivision of `S` at a point `v` of a cone `κ` with `μ κ = m`, then the star subdivision
has fewer cones with `μ = m` than `S`. -/
lemma ncard_starSubdivision_lt {𝕜 V : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [IsOrderedRing 𝕜]
    [AddCommMonoid V] [Module 𝕜 V] {S : Set (_root_.PointedCone 𝕜 V)} {v : V}
    (μ : _root_.PointedCone 𝕜 V → ℕ) {m : ℕ} (hfin : {τ | τ ∈ S ∧ μ τ = m}.Finite)
    (hle : ∀ τ ∈ S, μ τ ≤ m)
    (hnew : ∀ F ∈ S, v ∉ F → ∀ τ' ∈ S, v ∈ τ' → F ≤ τ' →
      μ (_root_.PointedCone.hull 𝕜 (insert v (F : Set V))) < μ τ')
    {κ : _root_.PointedCone 𝕜 V} (hκ : κ ∈ S) (hκm : μ κ = m) (hvκ : v ∈ κ) :
    {τ | τ ∈ starSubdivision S v ∧ μ τ = m}.ncard < {τ | τ ∈ S ∧ μ τ = m}.ncard := by
  refine Set.ncard_lt_ncard ?_ hfin
  refine Set.ssubset_iff_of_subset ?_ |>.mpr ⟨κ, ⟨hκ, hκm⟩, ?_⟩
  · rintro τ ⟨hτ, hτm⟩
    rcases hτ with ⟨hτS, -⟩ | ⟨F, hF, hvF, ⟨τ', hτ', hvτ', hFτ'⟩, rfl⟩
    · exact ⟨hτS, hτm⟩
    · have := hnew F hF hvF τ' hτ' hvτ' hFτ'
      have := hle τ' hτ'
      omega
  · rintro ⟨hκ', -⟩
    rcases hκ' with ⟨-, hvκ'⟩ | ⟨F, hF, hvF, ⟨τ', hτ', hvτ', hFτ'⟩, hκeq⟩
    · exact hvκ' hvκ
    · have h1 := hnew F hF hvF τ' hτ' hvτ' hFτ'
      have h2 := hle τ' hτ'
      rw [← hκeq] at h1
      omega

/-- Every projective simplicial subdivision whose cones have multiplicity at most `m`, with at
most `c` cones of multiplicity `m`, has a smooth projective refinement. -/
private lemma exists_smooth_refinement_aux {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair]
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient) (m : ℕ) :
    ∀ (c : ℕ) (S : Set (_root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N))), IsProjectiveSubdivision p σ S →
      (∀ τ ∈ S, τ.IsSimplicial) → (∀ τ ∈ S, PointedCone.multiplicity p τ ≤ m) →
      {τ | τ ∈ S ∧ PointedCone.multiplicity p τ = m}.ncard ≤ c →
      ∃ S' : Set (_root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)), IsProjectiveSubdivision p σ S' ∧
        (∀ τ ∈ S', PointedCone.IsSmooth τ) ∧ ∀ τ' ∈ S', ∃ τ ∈ S, τ' ≤ τ := by
  classical
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ihc =>
  intro S hS hsimp hle hcard
  have hne0 : ∀ τ ∈ S, PointedCone.multiplicity p τ ≠ 0 := fun τ hτ =>
    PointedCone.IsRationalPolyhedral.multiplicity_ne_zero p (hS.isFan.isRationalPolyhedral τ hτ)
      (hsimp τ hτ)
  by_cases hone : ∀ τ ∈ S, PointedCone.multiplicity p τ = 1
  · exact ⟨S, hS, fun τ hτ => PointedCone.IsRationalPolyhedral.isSmooth_of_multiplicity_eq_one p
      (hS.isFan.isRationalPolyhedral τ hτ) (hsimp τ hτ) (hone τ hτ), fun τ hτ => ⟨τ, hτ, le_rfl⟩⟩
  push Not at hone
  obtain ⟨τ₁, hτ₁, hne1⟩ := hone
  have hm2 : 2 ≤ m := by
    have := hle τ₁ hτ₁
    have := hne0 τ₁ hτ₁
    omega
  by_cases hex : ∃ κ ∈ S, PointedCone.multiplicity p κ = m
  · obtain ⟨κ, hκ, hκm⟩ := hex
    obtain ⟨v, hv0, hvκ, hnew⟩ := exists_star_apex p hS.isFan hsimp hκ (by omega)
    have hvσ : (1 : 𝕜) ⊗ₜ[ℤ] v ∈ σ := by
      have : (1 : 𝕜) ⊗ₜ[ℤ] v ∈ ⋃ τ ∈ S, (τ : Set (𝕜 ⊗[ℤ] N)) := Set.mem_biUnion hκ hvκ
      rw [hS.iUnion_eq] at this
      exact this
    have hS' := hS.starSubdivision hσ hσs hv0 hvσ
    have hsimp' : ∀ τ ∈ starSubdivision S ((1 : 𝕜) ⊗ₜ[ℤ] v), τ.IsSimplicial := by
      rintro τ (⟨hτS, -⟩ | ⟨F, hF, hvF, ⟨τ', hτ', hvτ', hFτ'⟩, rfl⟩)
      · exact hsimp τ hτS
      · exact (hnew F hF hvF τ' hτ' hvτ' hFτ').1
    have hle' : ∀ τ ∈ starSubdivision S ((1 : 𝕜) ⊗ₜ[ℤ] v), PointedCone.multiplicity p τ ≤ m := by
      rintro τ (⟨hτS, -⟩ | ⟨F, hF, hvF, ⟨τ', hτ', hvτ', hFτ'⟩, rfl⟩)
      · exact hle τ hτS
      · exact ((hnew F hF hvF τ' hτ' hvτ' hFτ').2).le.trans (hle τ' hτ')
    have hfinS : {τ | τ ∈ S ∧ PointedCone.multiplicity p τ = m}.Finite :=
      hS.isFan.finite.subset fun τ hτ => hτ.1
    have hlt := ncard_starSubdivision_lt (PointedCone.multiplicity p) hfinS hle
      (fun F hF hvF τ' hτ' hvτ' hFτ' => (hnew F hF hvF τ' hτ' hvτ' hFτ').2) hκ hκm hvκ
    obtain ⟨S'', hS'', hsm, href⟩ := ihc _ (lt_of_lt_of_le hlt hcard) _ hS' hsimp' hle' le_rfl
    refine ⟨S'', hS'', hsm, fun τ'' hτ'' => ?_⟩
    obtain ⟨τ₂, hτ₂, h₂⟩ := href τ'' hτ''
    obtain ⟨τ₃, hτ₃, h₃⟩ := exists_le_of_mem_starSubdivision hτ₂
    exact ⟨τ₃, hτ₃, h₂.trans h₃⟩
  · push Not at hex
    exact ihm (m - 1) (by omega) _ S hS hsimp
      (fun τ hτ => by
        have := hle τ hτ
        have := hex τ hτ
        omega) le_rfl

end Helpers

/-- **Smooth projective refinements** (KKMS I.2, Theorem 11). Let `σ` be a salient rational
polyhedral cone in `𝕜 ⊗[ℤ] N` and `l : ι → M` a finite family of lattice points of the dual
lattice. Then there is a finite nonempty `A ⊆ toricMonoid 𝕜 p σ` such that every cone of
`linearitySubdivision 𝕜 p σ A hA` is smooth and lies, for each `j`, on one side of the hyperplane
`⟨l j, ·⟩ = 0`. -/
@[mmp "thm_tsr_smooth_projective_refinement"]
public theorem PointedCone.IsRationalPolyhedral.exists_linearitySubdivision_isSmooth
    {𝕜 M N ι : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] [Finite ι]
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient) (l : ι → M) :
    ∃ (A : Finset M) (hA : A.Nonempty), (A : Set M) ⊆ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) ∧
      (∀ τ ∈ linearitySubdivision 𝕜 p σ A hA, PointedCone.IsSmooth τ) ∧
      ∀ τ ∈ linearitySubdivision 𝕜 p σ A hA, ∀ j,
        (∀ u ∈ τ, 0 ≤ pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[ℤ] l j) u) ∨
          (∀ u ∈ τ, pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[ℤ] l j) u ≤ 0) := by
  classical
  obtain ⟨A₀, hA₀, hsub₀, hside⟩ :=
    PointedCone.IsRationalPolyhedral.exists_linearitySubdivision_nonneg_or_nonpos p hσ hσs l
  obtain ⟨hfan₀, hunion₀⟩ :=
    PointedCone.IsRationalPolyhedral.isFan_linearitySubdivision_and_biUnion_eq p hσ hσs A₀ hA₀
  have hS₀ : IsProjectiveSubdivision p σ (linearitySubdivision 𝕜 p σ A₀ hA₀) :=
    ⟨hfan₀, hunion₀, A₀, hA₀, hsub₀, rfl⟩
  obtain ⟨S₁, hS₁, hsimp₁, href₁⟩ := hS₀.exists_isSimplicial_refinement hσ hσs
  have hfin := hS₁.isFan.finite
  have hle : ∀ τ ∈ S₁, PointedCone.multiplicity p τ ≤
      hfin.toFinset.sup (PointedCone.multiplicity p) := fun τ hτ =>
    Finset.le_sup (f := PointedCone.multiplicity p) (hfin.mem_toFinset.mpr hτ)
  obtain ⟨S₂, hS₂, hsm, href₂⟩ := exists_smooth_refinement_aux p hσ hσs
    (hfin.toFinset.sup (PointedCone.multiplicity p)) _ S₁ hS₁ hsimp₁ hle le_rfl
  obtain ⟨A, hA, hsubA, hSeq⟩ := hS₂.exists_eq_linearitySubdivision
  refine ⟨A, hA, hsubA, ?_, ?_⟩
  · rw [← hSeq]
    exact hsm
  · rw [← hSeq]
    intro τ hτ j
    obtain ⟨τ₁, hτ₁, hle₁⟩ := href₂ τ hτ
    obtain ⟨τ₀, hτ₀, hle₀⟩ := href₁ τ₁ hτ₁
    exact (hside τ₀ hτ₀ j).imp (fun h u hu => h u (hle₀ (hle₁ hu)))
      fun h u hu => h u (hle₀ (hle₁ hu))

end MMP

end
