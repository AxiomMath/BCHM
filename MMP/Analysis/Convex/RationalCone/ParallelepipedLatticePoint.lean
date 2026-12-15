module
public import MMP.Analysis.Convex.RationalCone.Multiplicity
public import MMP.Analysis.Convex.RationalCone.GeneratedByRays
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Geometry.Convex.Cone.Simplicial
public import Mathlib.Order.CompletePartialOrder

/-!
# A lattice point in the fundamental parallelepiped

Let `N` be a lattice and `τ` a simplicial rational polyhedral cone in `𝕜 ⊗[ℤ] N` with
primitive ray generators `v₁, …, v_r`. If the multiplicity `PointedCone.multiplicity` of `τ`
exceeds `1`, there is a nonzero lattice point `v ∈ N` that is primitive on its ray,
`𝕜≥0 v ∩ N = ℕ v`, and lies in the half-open fundamental parallelepiped of the `vᵢ`:
`v = ∑ aᵢ vᵢ` with `0 ≤ aᵢ < 1` for all `i`.

## Main results

* `PointedCone.IsRationalPolyhedral.exists_primitive_mem_parallelepiped`: a simplicial
  rational polyhedral cone `τ ⊆ 𝕜 ⊗[ℤ] N` of multiplicity `> 1` contains a nonzero primitive
  lattice point `v` with `1 ⊗ₜ v = ∑ aᵢ (1 ⊗ₜ vᵢ)`, `0 ≤ aᵢ < 1`, where the `vᵢ` are the
  primitive ray generators of `τ`.

## Implementation notes

The lattice `N` with its dual lattice `M` is encoded as a perfect pairing
`p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ` with `N` finite and free, and `ℝ` is replaced by an arbitrary linearly
ordered field `𝕜`; no floor function on `𝕜` is needed, since the coefficients of a lattice point
of `span τ` in the `vᵢ` are rational. A simplicial cone is a rational polyhedral cone that is
simplicial in the sense of `PointedCone.IsSimplicial`; it is then salient.

The primitive ray generators of `τ` are the set of `u ∈ N` such that some ray `ρ` of `τ`
(`PointedCone.IsRayOf p ρ τ`) satisfies `ρ = PointedCone.hull 𝕜 {1 ⊗ₜ u}` and has the multiples
`k • u`, `k : ℕ`, as its lattice points; this is the generator set used in
`PointedCone.multiplicity`. The coefficients `aᵢ` form a finitely supported function
`a : N →₀ 𝕜` supported on this set, and `∑ aᵢ vᵢ` is `Finsupp.linearCombination`. Primitivity of
`v` on its ray, `𝕜≥0 v ∩ N = ℕ v`, is the same condition on the half-line
`PointedCone.hull 𝕜 {1 ⊗ₜ v}`.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §11.1
* [G. Kempf, F. Knudsen, D. Mumford, B. Saint-Donat, *Toroidal Embeddings I*][KKMS73], §I.2
-/

open TensorProduct

public section

namespace MMP

section Helpers

variable {𝕜 N : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup N]

private lemma salient_hull_of_linearIndepOn' {V : Type*} [AddCommGroup V] [Module 𝕜 V] {s : Set V}
    (hs : s.Finite) (hli : LinearIndepOn 𝕜 id s) :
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

private lemma span_hull_eq' {V : Type*} [AddCommGroup V] [Module 𝕜 V] (s : Set V) :
    Submodule.span 𝕜 ((_root_.PointedCone.hull 𝕜 s : _root_.PointedCone 𝕜 V) : Set V) =
      Submodule.span 𝕜 s := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono Submodule.subset_span)
  intro x hx
  exact Submodule.span_le_restrictScalars (Nonneg 𝕜) 𝕜 s hx

private lemma exists_rat_projection : ∃ R : 𝕜 ⊗[ℤ] N →ₗ[ℤ] 𝕜 ⊗[ℤ] N, ∃ r : 𝕜 → ℚ, r 0 = 0 ∧
    (∀ u : N, R ((1:𝕜) ⊗ₜ[ℤ] u) = (1:𝕜) ⊗ₜ[ℤ] u) ∧
    ∀ (c : 𝕜) (u : N), R (c ⊗ₜ[ℤ] u) = ((r c : ℚ) : 𝕜) ⊗ₜ[ℤ] u := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ 𝕜) (by
    rw [LinearMap.ker_eq_bot]; exact (algebraMap ℚ 𝕜).injective)
  have hr : g 1 = 1 := by
    have := congrArg (fun f => f 1) hg
    simpa using this
  let ψ : 𝕜 →ₗ[ℤ] 𝕜 := (Algebra.linearMap ℚ 𝕜).restrictScalars ℤ ∘ₗ g.restrictScalars ℤ
  have hR : ∀ c u, (TensorProduct.map ψ (LinearMap.id : N →ₗ[ℤ] N)) (c ⊗ₜ[ℤ] u) =
      ((g c : ℚ) : 𝕜) ⊗ₜ[ℤ] u := fun c u => by
    rw [TensorProduct.map_tmul]; rfl
  refine ⟨TensorProduct.map ψ LinearMap.id, g, map_zero g, fun u => ?_, hR⟩
  exact (hR 1 u).trans (by rw [hr, Rat.cast_one])

private lemma tmul_one_ne_zero [Module.Free ℤ N] {y : N} (hy : y ≠ 0) : (1:𝕜) ⊗ₜ[ℤ] y ≠ 0 := by
  have hli : LinearIndependent ℤ (fun _ : Unit => y) := by
    rw [linearIndependent_unique_iff]; exact hy
  have := Module.Flat.linearIndependent_one_tmul (S := 𝕜) hli
  rw [linearIndependent_unique_iff] at this
  exact this

private lemma tmul_one_injective [Module.Free ℤ N] {a b : N}
    (h : (1:𝕜) ⊗ₜ[ℤ] a = (1:𝕜) ⊗ₜ[ℤ] b) : a = b := by
  by_contra hab
  apply tmul_one_ne_zero (𝕜 := 𝕜) (sub_ne_zero.mpr hab)
  rw [TensorProduct.tmul_sub, h, sub_self]

private lemma smul_one_tmul (c : 𝕜) (u : N) : c • ((1:𝕜) ⊗ₜ[ℤ] u) = c ⊗ₜ[ℤ] u := by
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- Coefficients of a lattice point in a family of lattice points may be taken rational. -/
private lemma exists_rat_coeff (l : N →₀ 𝕜) (y : N)
    (h : l.sum (fun u c => c • ((1:𝕜) ⊗ₜ[ℤ] u)) = (1:𝕜) ⊗ₜ[ℤ] y) :
    ∃ q : N →₀ ℚ, q.support ⊆ l.support ∧
      q.sum (fun u t => (t : 𝕜) • ((1:𝕜) ⊗ₜ[ℤ] u)) = (1:𝕜) ⊗ₜ[ℤ] y := by
  obtain ⟨R, r, hr0, hR1, hR⟩ := exists_rat_projection (𝕜 := 𝕜) (N := N)
  refine ⟨l.mapRange r hr0, Finsupp.support_mapRange, ?_⟩
  have h1 := congrArg R h
  rw [map_finsuppSum, hR1] at h1
  rw [← h1, Finsupp.sum_mapRange_index (fun a => by simp)]
  refine Finsupp.sum_congr fun u _ => ?_
  rw [smul_one_tmul, smul_one_tmul, hR]

private lemma rat_of_tmul_eq_smul (c : 𝕜) {n w : N} (hw : (1:𝕜) ⊗ₜ[ℤ] w ≠ 0)
    (h : (1:𝕜) ⊗ₜ[ℤ] n = c • ((1:𝕜) ⊗ₜ[ℤ] w)) : ∃ ρ : ℚ, c = (ρ : 𝕜) := by
  obtain ⟨R, r, hr0, hR1, hR⟩ := exists_rat_projection (𝕜 := 𝕜) (N := N)
  refine ⟨r c, ?_⟩
  have h1 := congrArg R h
  rw [smul_one_tmul, hR1, hR] at h1
  rw [smul_one_tmul] at h
  have e1 : c • ((1:𝕜) ⊗ₜ[ℤ] w) = (1:𝕜) ⊗ₜ[ℤ] n := by rw [smul_one_tmul]; exact h.symm
  have e2 : ((r c : ℚ) : 𝕜) • ((1:𝕜) ⊗ₜ[ℤ] w) = (1:𝕜) ⊗ₜ[ℤ] n := by
    rw [smul_one_tmul]; exact h1.symm
  have h2 : (c - (r c : 𝕜)) • ((1:𝕜) ⊗ₜ[ℤ] w) = 0 := by
    rw [sub_smul, e1, e2, sub_self]
  rcases smul_eq_zero.mp h2 with h3 | h3
  · exact sub_eq_zero.mp h3
  · exact absurd h3 hw

private lemma bddAbove_dvd [Module.Free ℤ N] {x : N} (hx : x ≠ 0) :
    BddAbove {k : ℕ | ∃ w : N, k • w = x} := by
  let b := Module.Free.chooseBasis ℤ N
  obtain ⟨i, hi⟩ : ∃ i, b.repr x i ≠ 0 := by
    by_contra! hcon
    exact hx (b.repr.injective (by ext i; simpa using hcon i))
  refine ⟨(b.repr x i).natAbs, ?_⟩
  rintro k ⟨w, rfl⟩
  have h1 : b.repr (k • w) i = (k : ℤ) * b.repr w i := by
    simp
  have h2 : (k : ℤ) ∣ b.repr (k • w) i := ⟨_, h1⟩
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hi) (Int.natCast_dvd.mp h2)

/-- A nonzero lattice point is a positive multiple `k • w` of a lattice point `w` which is
primitive on its ray. -/
private lemma exists_primitive_divisor [Module.Free ℤ N] {x : N} (hx : x ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ ∃ w : N, k • w = x ∧ ∀ (n : N) (c : 𝕜), 0 ≤ c →
      (1:𝕜) ⊗ₜ[ℤ] n = c • ((1:𝕜) ⊗ₜ[ℤ] w) → ∃ m : ℕ, m • w = n := by
  set S : Set ℕ := {k | ∃ w : N, k • w = x} with hS
  have hS1 : (1:ℕ) ∈ S := ⟨x, one_smul _ _⟩
  have hbdd : BddAbove S := bddAbove_dvd hx
  obtain ⟨w, hw⟩ := Nat.sSup_mem ⟨1, hS1⟩ hbdd
  set k := sSup S with hk
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [smul_zero] at hw
    exact hx hw.symm
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, zero_smul] at hw
      exact absurd hw.symm hx
    · exact h
  refine ⟨k, hkpos, w, hw, ?_⟩
  intro n c hc h
  obtain ⟨ρ, rfl⟩ := rat_of_tmul_eq_smul c (tmul_one_ne_zero hw0) h
  have hρ : 0 ≤ ρ := by exact_mod_cast hc
  have h1 : ((ρ.den : ℤ) • n) = ρ.num • w := by
    apply tmul_one_injective (𝕜 := 𝕜)
    rw [TensorProduct.tmul_smul, TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul 𝕜,
      ← Int.cast_smul_eq_zsmul 𝕜, h, smul_smul]
    congr 1
    exact_mod_cast Rat.den_mul_eq_num ρ
  have hcop : IsCoprime ρ.num (ρ.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd] using ρ.reduced
  obtain ⟨s, t, hst⟩ := hcop
  have h2 : w = (ρ.den : ℤ) • (s • n + t • w) := by
    calc w = (s * ρ.num + t * ρ.den) • w := by rw [hst, one_smul]
      _ = s • (ρ.num • w) + (t * ρ.den) • w := by rw [add_smul, mul_smul]
      _ = _ := by
        rw [← h1, smul_add, smul_comm (ρ.den : ℤ) s n, mul_comm t, mul_smul,
          smul_comm (ρ.den : ℤ) t w]
  have hden : ρ.den = 1 := by
    have hmem : k * ρ.den ∈ S := by
      refine ⟨s • n + t • w, ?_⟩
      have h3 : ρ.den • (s • n + t • w) = w := by
        rw [← natCast_zsmul]; exact h2.symm
      rw [mul_smul, h3]; exact hw
    have hle := le_csSup hbdd hmem
    have := ρ.den_pos
    by_contra hne
    have : 2 ≤ ρ.den := by omega
    nlinarith
  rw [hden] at h1
  have hnum : 0 ≤ ρ.num := Rat.num_nonneg.mpr hρ
  refine ⟨ρ.num.toNat, ?_⟩
  rw [← natCast_zsmul, Int.toNat_of_nonneg hnum]
  simpa using h1.symm

/-- If `w` is primitive on its ray, the lattice points of the half-line through `w` are `ℕ w`. -/
private lemma preimage_hull_singleton_eq_range_nsmul {w : N}
    (hprim : ∀ (n : N) (c : 𝕜), 0 ≤ c →
      (1:𝕜) ⊗ₜ[ℤ] n = c • ((1:𝕜) ⊗ₜ[ℤ] w) → ∃ m : ℕ, m • w = n) :
    TensorProduct.mk ℤ 𝕜 N 1 ⁻¹'
        ((_root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] w} : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) :
          Set (𝕜 ⊗[ℤ] N)) = Set.range (fun k : ℕ => k • w) := by
  ext n
  simp only [Set.mem_preimage, SetLike.mem_coe, TensorProduct.mk_apply, Set.mem_range]
  refine ⟨fun hn => ?_, ?_⟩
  · obtain ⟨c, hc, hcn⟩ := PointedCone.mem_hull_singleton.mp hn
    exact hprim n c hc hcn.symm
  · rintro ⟨m, rfl⟩
    refine PointedCone.mem_hull_singleton.mpr ⟨(m : 𝕜), Nat.cast_nonneg _, ?_⟩
    rw [TensorProduct.tmul_smul, Nat.cast_smul_eq_nsmul]

/-- A lattice point of the span of `G` which is not in the subgroup generated by `G` yields a
nonzero lattice point whose coefficients in `G` are fractional parts of rational numbers. -/
private lemma exists_ne_zero_fract_combination [Module.Free ℤ N] (G : Set N)
    (W : Submodule 𝕜 (𝕜 ⊗[ℤ] N))
    (hW : W = Submodule.span 𝕜 ((fun v : N => (1 : 𝕜) ⊗ₜ[ℤ] v) '' G))
    (hne : ¬ (W.toAddSubgroup.comap (TensorProduct.mk ℤ 𝕜 N 1).toAddMonoidHom ≤
      AddSubgroup.closure G)) :
    ∃ y : N, y ≠ 0 ∧ ∃ q : N →₀ ℚ, (∀ u ∈ q.support, u ∈ G) ∧
      (1 : 𝕜) ⊗ₜ[ℤ] y = q.sum (fun u t => ((Int.fract t : ℚ) : 𝕜) • ((1 : 𝕜) ⊗ₜ[ℤ] u)) := by
  classical
  rw [SetLike.not_le_iff_exists] at hne
  obtain ⟨x, hxK, hxH⟩ := hne
  have hxW : (1 : 𝕜) ⊗ₜ[ℤ] x ∈ Submodule.span 𝕜 ((fun v : N => (1 : 𝕜) ⊗ₜ[ℤ] v) '' G) := by
    rw [← hW]; exact hxK
  obtain ⟨l, hlsupp, hl⟩ := (Finsupp.mem_span_image_iff_linearCombination 𝕜).mp hxW
  have hl' : l.sum (fun u c => c • ((1 : 𝕜) ⊗ₜ[ℤ] u)) = (1 : 𝕜) ⊗ₜ[ℤ] x := by
    rw [← hl, Finsupp.linearCombination_apply]
  obtain ⟨q, hqsupp, hq⟩ := exists_rat_coeff l x hl'
  have hqG : ∀ u ∈ q.support, u ∈ G := fun u hu => hlsupp (hqsupp hu)
  set T : N := q.sum (fun u t => ⌊t⌋ • u) with hT
  have hTH : T ∈ AddSubgroup.closure G :=
    AddSubgroup.sum_mem _ fun u hu =>
      AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (hqG u hu)) _
  have hx'0 : x - T ≠ 0 := fun h => hxH (by
    have : x = T := sub_eq_zero.mp h
    rw [this]; exact hTH)
  have hφT : (1 : 𝕜) ⊗ₜ[ℤ] T =
      q.sum (fun u t => ((⌊t⌋ : ℤ) : 𝕜) • ((1 : 𝕜) ⊗ₜ[ℤ] u)) := by
    have := map_finsuppSum (TensorProduct.mk ℤ 𝕜 N 1) q (fun u t => ⌊t⌋ • u)
    simp only [TensorProduct.mk_apply] at this
    rw [hT, this]
    refine Finsupp.sum_congr fun u _ => ?_
    rw [TensorProduct.tmul_smul, Int.cast_smul_eq_zsmul]
  refine ⟨x - T, hx'0, q, hqG, ?_⟩
  rw [TensorProduct.tmul_sub, ← hq, hφT, ← Finsupp.sum_sub]
  refine Finsupp.sum_congr fun u _ => ?_
  rw [← sub_smul]
  congr 1
  simp only [Int.fract, Rat.cast_sub, Rat.cast_intCast]

end Helpers

/-- A simplicial rational polyhedral cone `τ ⊆ 𝕜 ⊗[ℤ] N` of multiplicity
`PointedCone.multiplicity p τ > 1`, where `N` is a lattice paired perfectly with its dual lattice
`M` by `p`, contains a nonzero lattice point `v` with `𝕜≥0 v ∩ N = ℕ v` in the half-open
fundamental parallelepiped of its primitive ray generators `vᵢ`: `1 ⊗ₜ v = ∑ aᵢ (1 ⊗ₜ vᵢ)` with
`0 ≤ aᵢ < 1`. -/
@[mmp "lem_tsr_res_parallelepiped_point"]
public theorem PointedCone.IsRationalPolyhedral.exists_primitive_mem_parallelepiped
    {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] {τ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hτ : PointedCone.IsRationalPolyhedral τ) (hτs : τ.IsSimplicial)
    (hmult : 1 < PointedCone.multiplicity p τ) :
    ∃ v : N, v ≠ 0 ∧
      TensorProduct.mk ℤ 𝕜 N 1 ⁻¹'
          ((_root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) :
            Set (𝕜 ⊗[ℤ] N)) = Set.range (fun k : ℕ => k • v) ∧
      ∃ a : N →₀ 𝕜,
        (a.support : Set N) ⊆ {u | ∃ ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N),
          PointedCone.IsRayOf p ρ τ ∧
            TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun k : ℕ => k • u) ∧
            ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] u}} ∧
        (∀ u, 0 ≤ a u ∧ a u < 1) ∧
        (1 : 𝕜) ⊗ₜ[ℤ] v = Finsupp.linearCombination 𝕜 (fun u : N => (1 : 𝕜) ⊗ₜ[ℤ] u) a := by
  classical
  obtain ⟨s, hsfin, hli, hhull⟩ := hτs
  have hsal : (τ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient := by
    rw [← hhull]; exact salient_hull_of_linearIndepOn' hsfin hli
  have hgen := PointedCone.IsRationalPolyhedral.eq_hull_primitive_generators p hτ hsal
  set G : Set N := {v : N | ∃ ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N),
      PointedCone.IsRayOf p ρ τ ∧
        TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun k : ℕ => k • v) ∧
        ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v}}
  have hW : Submodule.span 𝕜 (τ : Set (𝕜 ⊗[ℤ] N)) =
      Submodule.span 𝕜 ((fun v : N => (1 : 𝕜) ⊗ₜ[ℤ] v) '' G) := by
    conv_lhs => rw [hgen]
    exact span_hull_eq' _
  have hrel : 1 < (AddSubgroup.closure G).relIndex
      ((Submodule.span 𝕜 (τ : Set (𝕜 ⊗[ℤ] N))).toAddSubgroup.comap
        (TensorProduct.mk ℤ 𝕜 N 1).toAddMonoidHom) := hmult
  have hne : ¬ ((Submodule.span 𝕜 (τ : Set (𝕜 ⊗[ℤ] N))).toAddSubgroup.comap
        (TensorProduct.mk ℤ 𝕜 N 1).toAddMonoidHom ≤ AddSubgroup.closure G) := fun hle => by
    have := AddSubgroup.relIndex_eq_one.mpr hle
    omega
  obtain ⟨y, hy, q, hqG, hφ⟩ := exists_ne_zero_fract_combination G _ hW hne
  obtain ⟨k, hkpos, w, hkw, hprim⟩ := exists_primitive_divisor (𝕜 := 𝕜) hy
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [smul_zero] at hkw
    exact hy hkw.symm
  have hk𝕜 : (0 : 𝕜) < k := by exact_mod_cast hkpos
  refine ⟨w, hw0, preimage_hull_singleton_eq_range_nsmul hprim,
    q.mapRange (fun t => ((Int.fract t : ℚ) : 𝕜) / k) (by simp),
    fun u hu => hqG u (Finsupp.support_mapRange hu), fun u => ?_, ?_⟩
  · rw [Finsupp.mapRange_apply]
    refine ⟨div_nonneg (Rat.cast_nonneg.mpr (Int.fract_nonneg _)) hk𝕜.le, ?_⟩
    rw [div_lt_one hk𝕜]
    have h1 : ((Int.fract (q u) : ℚ) : 𝕜) < 1 := by exact_mod_cast Int.fract_lt_one (q u)
    have h2 : (1 : 𝕜) ≤ k := by exact_mod_cast hkpos
    exact lt_of_lt_of_le h1 h2
  · have h1 : (k : 𝕜) • ((1 : 𝕜) ⊗ₜ[ℤ] w) =
        q.sum (fun u t => ((Int.fract t : ℚ) : 𝕜) • ((1 : 𝕜) ⊗ₜ[ℤ] u)) := by
      rw [← hφ, ← hkw, TensorProduct.tmul_smul, Nat.cast_smul_eq_nsmul]
    rw [Finsupp.linearCombination_apply,
      Finsupp.sum_mapRange_index
        (h := fun (u : N) (c : 𝕜) => c • ((1 : 𝕜) ⊗ₜ[ℤ] u)) (fun a => zero_smul _ _)]
    calc (1 : 𝕜) ⊗ₜ[ℤ] w = (k : 𝕜)⁻¹ • ((k : 𝕜) • ((1 : 𝕜) ⊗ₜ[ℤ] w)) := by
          rw [smul_smul, inv_mul_cancel₀ hk𝕜.ne', one_smul]
      _ = _ := by
          rw [h1, Finsupp.smul_sum]
          refine Finsupp.sum_congr fun u _ => ?_
          rw [smul_smul, div_eq_inv_mul]

end MMP

end
