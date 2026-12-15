module
public import MMP.Analysis.Convex.RationalCone.Duality
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.TotallySplit

/-!
# The dual of a strictly convex cone is full-dimensional

Let $N$ be a lattice, that is, a free abelian group of finite rank, with dual lattice
$M = \operatorname{Hom}_ℤ(N, ℤ)$, and write $N_ℝ = ℝ ⊗_ℤ N$ and $M_ℝ = ℝ ⊗_ℤ M$. If $σ ⊆ N_ℝ$ is a
strictly convex rational polyhedral cone, then its dual cone
$σ^∨ = \{m ∈ M_ℝ : ⟨m, u⟩ ≥ 0 \text{ for all } u ∈ σ\}$ spans $M_ℝ$, that is, $σ^∨$ is
full-dimensional.

## Main results

* `PointedCone.span_dualConeBaseChange_eq_top`: for a salient rational polyhedral cone
  `σ ⊆ 𝕜 ⊗[R] N`, the dual cone `σ^∨ ⊆ 𝕜 ⊗[R] M` spans `𝕜 ⊗[R] M` over `𝕜`.

## Implementation notes

The lattice `N` and its dual lattice `M` are encoded by a perfect pairing
`p : M →ₗ[R] N →ₗ[R] R` with `N` free of finite rank, whose extension to `𝕜 ⊗[R] M × 𝕜 ⊗[R] N` is
`pairingBaseChange 𝕜 p`; the dual cone of `σ ⊆ 𝕜 ⊗[R] N` is `dualConeBaseChange 𝕜 p.flip σ`.
Strict convexity is Mathlib's `ConvexCone.Salient`. The statement is given over an arbitrary
commutative ring `R` and linearly ordered field `𝕜` with an `R`-algebra structure; lattices in
real vector spaces are the case `R = ℤ`, `𝕜 = ℝ`.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §1.2
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §1.2
-/

open TensorProduct

@[expose] public section

namespace MMP

private lemma pairingBaseChange_flip {R 𝕜 M N : Type*} [CommRing R] [Field 𝕜] [Algebra R 𝕜]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (p : M →ₗ[R] N →ₗ[R] R) :
    pairingBaseChange 𝕜 p.flip = (pairingBaseChange 𝕜 p).flip := by
  apply TensorProduct.AlgebraTensorModule.curry_injective
  ext l l'
  simp

private lemma exists_pairingBaseChange_eq_of_isPerfPair {R 𝕜 M N : Type*} [CommRing R]
    [Field 𝕜] [Algebra R 𝕜] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.Free R N] [Module.Finite R N]
    (p : M →ₗ[R] N →ₗ[R] R) [p.IsPerfPair] (f : Module.Dual 𝕜 (𝕜 ⊗[R] N)) :
    ∃ m : 𝕜 ⊗[R] M, pairingBaseChange 𝕜 p m = f := by
  classical
  let b := Module.Free.chooseBasis R N
  have hs : Function.Surjective p := (LinearMap.IsPerfPair.bijective_left p).2
  choose m hm using fun i => hs (b.coord i)
  refine ⟨∑ i, (f ((1 : 𝕜) ⊗ₜ[R] b i)) ⊗ₜ[R] m i, ?_⟩
  refine LinearMap.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a l =>
    have hl : l = ∑ i, b.coord i l • b i := (b.sum_repr l).symm
    have h1 : f (a ⊗ₜ[R] l) = a * f ((1 : 𝕜) ⊗ₜ[R] l) := by
      have : a ⊗ₜ[R] l = a • ((1:𝕜) ⊗ₜ[R] l) := by simp [TensorProduct.smul_tmul']
      rw [this, map_smul, smul_eq_mul]
    have h2 : f ((1 : 𝕜) ⊗ₜ[R] l) = ∑ i, b.coord i l • f ((1 : 𝕜) ⊗ₜ[R] b i) := by
      conv_lhs => rw [hl]
      simp only [TensorProduct.tmul_sum, map_sum, TensorProduct.tmul_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← algebraMap_smul 𝕜 (b.coord i l), map_smul, algebraMap_smul]
    rw [h1, h2]
    simp [map_sum, hm, Finset.mul_sum, Finset.sum_mul, mul_comm, mul_left_comm]

/-- If `σ ⊆ 𝕜 ⊗[R] N` is a salient rational polyhedral cone and `p : M →ₗ[R] N →ₗ[R] R` is a
perfect pairing with `N` free of finite rank, then the dual cone `σ^∨ ⊆ 𝕜 ⊗[R] M` spans
`𝕜 ⊗[R] M`. For a lattice `N` with dual lattice `M`, `R = ℤ` and `𝕜 = ℝ`, this says that the dual
of a cone in `N_ℝ` spans `M_ℝ`. -/
@[mmp "lem_tsr_cone_dual_full"]
public theorem PointedCone.span_dualConeBaseChange_eq_top {R 𝕜 M N : Type*} [CommRing R]
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [Algebra R 𝕜]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.Free R N] [Module.Finite R N]
    (p : M →ₗ[R] N →ₗ[R] R) [p.IsPerfPair]
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[R] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[R] N)).Salient) :
    Submodule.span 𝕜 (dualConeBaseChange 𝕜 p.flip (σ : Set (𝕜 ⊗[R] N)) : Set (𝕜 ⊗[R] M)) =
      ⊤ := by
  classical
  by_contra hne
  obtain ⟨f, hf0, hfW⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  haveI : Module.Free R M :=
    Module.Free.of_equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm
  haveI : Module.Finite R M :=
    Module.Finite.equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm
  obtain ⟨u, hu⟩ := exists_pairingBaseChange_eq_of_isPerfPair (𝕜 := 𝕜) p.flip f
  have hflip : ∀ m x, pairingBaseChange 𝕜 p m x = pairingBaseChange 𝕜 p.flip x m := by
    intro m x
    rw [pairingBaseChange_flip]
    rfl
  have hdd := PointedCone.IsRationalPolyhedral.dualConeBaseChange_dualConeBaseChange_flip
    (𝕜 := 𝕜) p hσ
  have hu0 : ∀ m ∈ dualConeBaseChange 𝕜 p.flip (σ : Set (𝕜 ⊗[R] N)),
      pairingBaseChange 𝕜 p m u = 0 := by
    intro m hm
    rw [hflip, hu]
    exact hfW (Submodule.subset_span hm)
  have hmem : ∀ v : 𝕜 ⊗[R] N, (∀ m ∈ dualConeBaseChange 𝕜 p.flip (σ : Set (𝕜 ⊗[R] N)),
      pairingBaseChange 𝕜 p m v = 0) → v ∈ σ := by
    intro v hv
    rw [← SetLike.mem_coe] at *
    have : v ∈ dualConeBaseChange 𝕜 p
        (dualConeBaseChange 𝕜 p.flip (σ : Set (𝕜 ⊗[R] N)) : Set (𝕜 ⊗[R] M)) := by
      rw [PointedCone.mem_dual]
      intro m hm
      rw [hv m hm]
    rw [hdd] at this
    exact this
  have h1 : u ∈ σ := hmem u hu0
  have h2 : -u ∈ σ := hmem (-u) (fun m hm => by rw [map_neg, hu0 m hm, neg_zero])
  have hu_zero : u = 0 := by_contra fun hu' => hσs u h1 hu' h2
  apply hf0
  refine LinearMap.ext fun x => ?_
  have := congrArg (fun g => g x) hu
  simp only [hu_zero] at this
  simpa using this.symm

end MMP

end
