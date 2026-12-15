module
public import MMP.Attr
public import MMP.Analysis.Convex.RationalCone.Saturation
public import MMP.Analysis.Convex.RationalCone.ToricMonoid
public import MMP.Analysis.Convex.RationalCone.Caratheodory
public import MMP.Analysis.Convex.RationalCone.Duality
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int

/-!
# The saturation of a finitely generated monoid is a toric monoid

Let `M` be a lattice with dual lattice `N`, and let `S ⊆ M` be a finitely generated submonoid.
Write `σ_S = S^∨ ⊆ N_ℝ` for the dual cone of `S`, viewed as a subset of `M_ℝ`. Then the
saturation `sat(S) = {m ∈ M : k • m ∈ S for some k ≥ 1}` equals the monoid
`P_{σ_S} = σ_S^∨ ∩ M` of lattice points of the dual of `σ_S`.

If `s₁, …, sₖ` generate `S` and `C = cone(s₁, …, sₖ) ⊆ M_ℝ`, then `σ_S = C^∨`, so
`σ_S^∨ = C` by duality, and the claim is `sat(S) = C ∩ M`: an integral point of `C` is a
nonnegative rational combination of linearly independent `sᵢ` (Carathéodory and Cramer's rule),
and clearing denominators puts a multiple of it in `S`.

## Main results

* `AddSubmonoid.nsmulSaturation_eq_toricMonoid`: `sat(S) = P_{σ_S}` for a finitely generated
  submonoid `S` of a lattice `M`.

## Implementation notes

The lattices are a finite free `ℤ`-module `M` and a group `N` perfectly paired with it by
`p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ`. The cone `σ_S ⊆ 𝕜 ⊗[ℤ] N` is
`dualConeBaseChange 𝕜 p (TensorProduct.mk ℤ 𝕜 M 1 '' S)`. The real numbers are replaced by an
arbitrary linearly ordered field `𝕜`.

The statement in [CLS11] also assumes that every element of `M` is a difference of two elements
of `S`. The equality `sat(S) = C ∩ M` holds without it, so it is omitted.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §1.3
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §2.1
-/

open TensorProduct

public section

namespace MMP

namespace AddSubmonoid

/-- Clearing denominators: if the coefficients `c i` are rational (equal to the casts of `q i`)
and positive, an integral vector `w` that is the combination `∑ c i • v i` of integral vectors is,
after multiplying by a positive integer `k`, a natural-number combination of the `v i`. -/
private theorem exists_nat_smul_eq_sum_of_rational {𝕜 ι κ : Type*} [Field 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] (v : κ → ι → ℤ) (I : Finset κ) (w : ι → ℤ)
    (c : κ → 𝕜) (hc : ∀ i ∈ I, 0 < c i)
    (h : ∀ j, (w j : 𝕜) = ∑ i ∈ I, c i * v i j) (q : κ → ℚ) (hq : ∀ i ∈ I, c i = (q i : 𝕜)) :
    ∃ k : ℕ, k ≠ 0 ∧ ∃ n : κ → ℕ, ∀ j, (k : ℤ) * w j = ∑ i ∈ I, (n i : ℤ) * v i j := by
  classical
  have hqpos : ∀ i ∈ I, 0 < q i := fun i hi => by
    have := hc i hi
    rw [hq i hi] at this
    exact_mod_cast this
  set k : ℕ := ∏ i ∈ I, (q i).den
  have hk0 : k ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (q i).den_nz
  have hdvd : ∀ i ∈ I, (q i).den ∣ k := fun i hi => Finset.dvd_prod_of_mem _ hi
  let n : κ → ℕ := fun i => (((k / (q i).den : ℕ) : ℤ) * (q i).num).toNat
  have hn : ∀ i ∈ I, ((n i : ℕ) : ℚ) = (k : ℚ) * q i := by
    intro i hi
    have hnum : 0 < (q i).num := Rat.num_pos.2 (hqpos i hi)
    have h0 : 0 ≤ (((k / (q i).den : ℕ) : ℤ) * (q i).num) := by positivity
    have : (((n i : ℕ) : ℤ) : ℚ) = ((((k / (q i).den : ℕ) : ℤ) * (q i).num : ℤ) : ℚ) := by
      simp only [n, Int.toNat_of_nonneg h0]
    simp only [Int.cast_mul, Int.cast_natCast] at this
    rw [this]
    obtain ⟨d, hd⟩ := hdvd i hi
    have hkd : k / (q i).den = d := by rw [hd, Nat.mul_div_cancel_left _ (q i).den_pos]
    have hkq : (k : ℚ) = (q i).den * d := by exact_mod_cast hd
    rw [hkd, hkq, ← Rat.mul_den_eq_num (q i)]
    ring
  refine ⟨k, hk0, n, fun j => ?_⟩
  apply Int.cast_injective (α := 𝕜)
  push_cast
  rw [h j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have : ((n i : ℕ) : 𝕜) = (k : 𝕜) * c i := by
    have := congrArg (fun r : ℚ => (r : 𝕜)) (hn i hi)
    simpa [hq i hi] using this
  rw [this]
  ring

/-- If an integral vector `w` is a combination `∑ c i • v i` over a field `𝕜 ⊇ ℚ` of integral
vectors `v i` that are linearly independent over `𝕜`, with positive coefficients, then some
positive multiple of `w` is a natural-number combination of the `v i`: the coefficients are
rational because they solve a linear system with integral data and a unique solution. -/
private theorem exists_nat_smul_eq_sum {𝕜 ι κ : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [Fintype ι] (v : κ → ι → ℤ) (I : Finset κ)
    (hli : LinearIndepOn 𝕜 (fun k j => (v k j : 𝕜)) (I : Set κ)) (w : ι → ℤ) (c : κ → 𝕜)
    (hc : ∀ i ∈ I, 0 < c i) (h : ∀ j, (w j : 𝕜) = ∑ i ∈ I, c i * v i j) :
    ∃ k : ℕ, k ≠ 0 ∧ ∃ n : κ → ℕ, ∀ j, (k : ℤ) * w j = ∑ i ∈ I, (n i : ℤ) * v i j := by
  classical
  let A : Matrix ι I ℚ := fun j i => (v i j : ℚ)
  have hinj : LinearMap.ker (Matrix.toLin' A) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have h1 : ∀ j, ∑ i : I, (v i j : ℚ) * x i = 0 := by
      intro j
      have := congrFun hx j
      rw [Matrix.toLin'_apply] at this
      simpa [A, Matrix.mulVec, dotProduct] using this
    have h2 : ∑ i : I, (x i : 𝕜) • (fun j => (v i j : 𝕜)) = 0 := by
      ext j
      have := congrArg (fun r : ℚ => (r : 𝕜)) (h1 j)
      simpa [Finset.sum_apply, mul_comm] using this
    have := (Fintype.linearIndependent_iff.1
      (hli : LinearIndependent 𝕜 (fun i : I => fun j => (v i j : 𝕜)))) _ h2
    funext i
    simpa using this i
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' A) hinj
  let B : Matrix I ι ℚ := LinearMap.toMatrix' ψ
  have hBA : B * A = 1 := by
    have := congrArg LinearMap.toMatrix' hψ
    rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at this
  have hBA' : ∀ i k : I, ∑ j, (B i j : 𝕜) * (v k j : 𝕜) = if i = k then 1 else 0 := by
    intro i k
    have := congrArg (fun M : Matrix I I ℚ => (M i k : 𝕜)) hBA
    simp only [Matrix.mul_apply, Matrix.one_apply] at this
    push_cast at this
    simpa [A, apply_ite] using this
  let q : κ → ℚ := fun k => if hk : k ∈ I then ∑ j, B ⟨k, hk⟩ j * w j else 0
  refine exists_nat_smul_eq_sum_of_rational v I w c hc h q fun i hi => ?_
  simp only [q, dif_pos hi]
  push_cast
  simp_rw [h, ← Finset.sum_coe_sort I, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc c i = ∑ k : I, c k * (if (⟨i, hi⟩ : I) = k then 1 else 0) := by simp
    _ = _ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hBA' ⟨i, hi⟩ k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring

/-- The dual cone of a finitely generated submonoid is the dual cone of its generators. -/
private lemma dualConeBaseChange_closure {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (T : Set M) :
    dualConeBaseChange 𝕜 p (TensorProduct.mk ℤ 𝕜 M 1 '' (_root_.AddSubmonoid.closure T : Set M)) =
      dualConeBaseChange 𝕜 p (TensorProduct.mk ℤ 𝕜 M 1 '' T) := by
  apply le_antisymm
  · intro u hu
    rw [PointedCone.mem_dual] at hu ⊢
    rintro _ ⟨t, ht, rfl⟩
    exact hu ⟨t, _root_.AddSubmonoid.subset_closure ht, rfl⟩
  · intro u hu
    rw [PointedCone.mem_dual] at hu ⊢
    rintro _ ⟨s, hs, rfl⟩
    induction hs using _root_.AddSubmonoid.closure_induction with
    | mem x hx => exact hu ⟨x, hx, rfl⟩
    | zero => simp
    | add x y _ _ hx hy =>
      have := add_nonneg hx hy
      simpa [TensorProduct.tmul_add] using this

/-- The image of the submonoid generated by `T` lies in the cone generated by the image of `T`. -/
private lemma one_tmul_mem_hull_of_mem_closure {𝕜 M : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] (T : Set M) {x : M}
    (hx : x ∈ _root_.AddSubmonoid.closure T) :
    (1 : 𝕜) ⊗ₜ[ℤ] x ∈
      _root_.PointedCone.hull 𝕜 ((fun l : M => (1 : 𝕜) ⊗ₜ[ℤ] l) '' T) := by
  induction hx using _root_.AddSubmonoid.closure_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy =>
    rw [TensorProduct.tmul_add]
    exact add_mem hx hy

/-- A cone is closed under division of a vector by a nonzero natural number. -/
private lemma mem_of_nsmul_mem {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] (C : _root_.PointedCone 𝕜 E) {k : ℕ} (hk : k ≠ 0) {x : E}
    (h : (k : 𝕜) • x ∈ C) : x ∈ C := by
  have hk0 : (k : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 hk
  have h3 := Submodule.smul_mem C
    (⟨(k : 𝕜)⁻¹, inv_nonneg.2 (Nat.cast_nonneg k)⟩ : {c : 𝕜 // 0 ≤ c}) h
  have h4 : (⟨(k : 𝕜)⁻¹, inv_nonneg.2 (Nat.cast_nonneg k)⟩ : {c : 𝕜 // 0 ≤ c}) •
      ((k : 𝕜) • x) = x := by
    change (k : 𝕜)⁻¹ • ((k : 𝕜) • x) = _
    rw [smul_smul, inv_mul_cancel₀ hk0, one_smul]
  rwa [h4] at h3

/-- A lattice point in the cone generated by `T` is a positive combination, in the coordinates of
a basis `b`, of a subfamily of `T` that is linearly independent over `𝕜`. -/
private lemma exists_linearIndepOn_pos_sum_repr {𝕜 M ι : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [Finite ι] (b : Module.Basis ι ℤ M) (T : Finset M)
    {m : M} (hm : (1 : 𝕜) ⊗ₜ[ℤ] m ∈
      _root_.PointedCone.hull 𝕜 ((fun l : M => (1 : 𝕜) ⊗ₜ[ℤ] l) '' (T : Set M))) :
    ∃ (I : Finset T) (c : T → 𝕜),
      LinearIndepOn 𝕜 (fun (k : T) (j : ι) => ((b.repr (k : M) j : ℤ) : 𝕜)) (I : Set T) ∧
      (∀ i ∈ I, 0 < c i) ∧
      ∀ j, ((b.repr m j : ℤ) : 𝕜) = ∑ i ∈ I, c i * ((b.repr (i : M) j : ℤ) : 𝕜) := by
  let u : T → 𝕜 ⊗[ℤ] M := fun t => (1 : 𝕜) ⊗ₜ[ℤ] (t : M)
  have hrange : (fun l : M => (1 : 𝕜) ⊗ₜ[ℤ] l) '' (T : Set M) = Set.range u := by
    ext x
    simp [u]
  have hm' : (1 : 𝕜) ⊗ₜ[ℤ] m ∈ _root_.PointedCone.hull 𝕜 (Set.range u) := by
    rwa [← hrange]
  obtain ⟨I, c, hli, hcpos, hsum⟩ :=
    MMP.PointedCone.exists_linearIndepOn_pos_sum_eq_of_mem_hull hm'
  let f : 𝕜 ⊗[ℤ] M ≃ₗ[𝕜] (ι → 𝕜) :=
    (b.baseChange 𝕜).repr.trans (Finsupp.linearEquivFunOnFinite 𝕜 𝕜 _)
  have hf : ∀ (x : M) j, f ((1 : 𝕜) ⊗ₜ[ℤ] x) j = ((b.repr x j : ℤ) : 𝕜) := by
    intro x j
    simp [f, Module.Basis.baseChange_repr_tmul]
  refine ⟨I, c, ?_, hcpos, fun j => ?_⟩
  · have := hli.map' f.toLinearMap (LinearEquiv.ker f)
    have e : (fun x : (I : Set T) => fun j : ι => ((b.repr ((x : T) : M) j : ℤ) : 𝕜)) =
        ⇑f.toLinearMap ∘ fun x : (I : Set T) => u x := by
      funext x j
      exact (hf _ j).symm
    rw [LinearIndepOn, e]
    exact this
  · rw [← hf m j, hsum, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, u, hf]

/-- For a finitely generated submonoid `S` of a lattice `M` perfectly paired with `N` by `p`, the
saturation of `S` is the monoid `P_{σ_S}` of lattice points of the dual of the cone
`σ_S = S^∨ ⊆ 𝕜 ⊗[ℤ] N`. -/
@[mmp "lem_tsr_saturation_dual"]
public theorem nsmulSaturation_eq_toricMonoid {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    [AddCommGroup N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] {S : _root_.AddSubmonoid M}
    (hS : S.FG) :
    nsmulSaturation S = toricMonoid 𝕜 p
      (dualConeBaseChange 𝕜 p (TensorProduct.mk ℤ 𝕜 M 1 '' (S : Set M)) :
        Set (𝕜 ⊗[ℤ] N)) := by
  classical
  obtain ⟨T0, hT0, hfin⟩ := (_root_.AddSubmonoid.fg_iff S).1 hS
  obtain ⟨T, hT⟩ : ∃ T : Finset M, _root_.AddSubmonoid.closure (T : Set M) = S :=
    ⟨hfin.toFinset, by simpa using hT0⟩
  set C : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] M) :=
    _root_.PointedCone.hull 𝕜 ((fun l : M => (1 : 𝕜) ⊗ₜ[ℤ] l) '' (T : Set M))
  have hσ : dualConeBaseChange 𝕜 p (TensorProduct.mk ℤ 𝕜 M 1 '' (S : Set M)) =
      dualConeBaseChange 𝕜 p (C : Set (𝕜 ⊗[ℤ] M)) := by
    rw [← hT, dualConeBaseChange_closure]
    unfold dualConeBaseChange
    rw [PointedCone.dual_hull]
    rfl
  have hCrat : PointedCone.IsRationalPolyhedral C := ⟨T, rfl⟩
  have hdual := PointedCone.IsRationalPolyhedral.dualConeBaseChange_dualConeBaseChange_flip
    p.flip hCrat
  rw [LinearMap.flip_flip] at hdual
  have key : ∀ m : M, m ∈ toricMonoid 𝕜 p
      (dualConeBaseChange 𝕜 p (TensorProduct.mk ℤ 𝕜 M 1 '' (S : Set M)) :
        Set (𝕜 ⊗[ℤ] N)) ↔ (1 : 𝕜) ⊗ₜ[ℤ] m ∈ C := by
    intro m
    rw [hσ]
    have : m ∈ toricMonoid 𝕜 p
        (dualConeBaseChange 𝕜 p (C : Set (𝕜 ⊗[ℤ] M)) : Set (𝕜 ⊗[ℤ] N)) ↔
        (1 : 𝕜) ⊗ₜ[ℤ] m ∈ (dualConeBaseChange 𝕜 p.flip
          (dualConeBaseChange 𝕜 p (C : Set (𝕜 ⊗[ℤ] M)) : Set (𝕜 ⊗[ℤ] N)) :
            Set (𝕜 ⊗[ℤ] M)) := Iff.rfl
    rw [this, hdual]
    rfl
  ext m
  rw [key]
  constructor
  · rintro ⟨k, hk, hkm⟩
    have h1 : (1 : 𝕜) ⊗ₜ[ℤ] (k • m) ∈ C :=
      one_tmul_mem_hull_of_mem_closure (𝕜 := 𝕜) (T : Set M) (by rwa [hT])
    have h2 : (1 : 𝕜) ⊗ₜ[ℤ] (k • m) = (k : 𝕜) • ((1 : 𝕜) ⊗ₜ[ℤ] m) := by
      rw [TensorProduct.tmul_smul, Nat.cast_smul_eq_nsmul]
    exact mem_of_nsmul_mem C hk (by rwa [h2] at h1)
  · intro hm
    let b := Module.Free.chooseBasis ℤ M
    obtain ⟨I, c, hli', hcpos, hsum'⟩ := exists_linearIndepOn_pos_sum_repr (𝕜 := 𝕜) b T hm
    obtain ⟨k, hk, n, hn⟩ := exists_nat_smul_eq_sum
      (fun (k : T) j => b.repr (k : M) j) I hli' (fun j => b.repr m j) c hcpos hsum'
    refine ⟨k, hk, ?_⟩
    have : k • m = ∑ i ∈ I, n i • (i : M) := by
      apply b.repr.injective
      ext j
      simpa [map_sum] using hn j
    rw [this, ← hT]
    exact AddSubmonoid.sum_mem _ fun i _ =>
      AddSubmonoid.nsmul_mem _ (_root_.AddSubmonoid.subset_closure i.2) _

end AddSubmonoid

end MMP

end
