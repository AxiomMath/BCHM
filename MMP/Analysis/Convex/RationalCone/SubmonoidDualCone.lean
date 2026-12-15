module
public import MMP.Analysis.Convex.RationalCone.DualRationalPolyhedral
public import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# Dual cones of finitely generated monoids that generate a lattice

Let `N` be a lattice, let `M = Hom(N, ℤ)` be its dual lattice, write `N_ℝ = ℝ ⊗[ℤ] N`, and write
`⟨m, u⟩` for the real-bilinear extension of the evaluation pairing `M × N → ℤ`. If `S ⊆ M` is a
finitely generated submonoid such that every element of `M` is a difference `s - s'` of two
elements of `S`, then the dual cone `σ_S = {u ∈ N_ℝ : ⟨s, u⟩ ≥ 0 for all s ∈ S}` is a strictly
convex rational polyhedral cone in `N_ℝ`.

## Main results

* `AddSubmonoid.isRationalPolyhedral_dualConeBaseChange_and_salient`: for a finitely generated
  submonoid `S ⊆ M` with `S - S = M`, the dual cone `σ_S` is rational polyhedral and salient.

## Implementation notes

The lattices `N` and `M` are encoded by a perfect pairing `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ` with `N` free
of finite rank, and `N_ℝ` is generalized to `𝕜 ⊗[ℤ] N` for a linearly ordered field `𝕜`. The
submonoid `S` is mapped into `𝕜 ⊗[ℤ] M` by `m ↦ 1 ⊗ₜ m`, so `σ_S` is
`dualConeBaseChange 𝕜 p (TensorProduct.mk ℤ 𝕜 M 1 '' S)`. A strictly convex rational polyhedral
cone in `N_ℝ` is a pointed cone that is `PointedCone.IsRationalPolyhedral` and whose underlying
convex cone is `ConvexCone.Salient`.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §1.3
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §2.1
-/

open TensorProduct

public section

namespace MMP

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

/-- For a perfect pairing of a finite free lattice `N`, a vector of `𝕜 ⊗[ℤ] N` that pairs to
zero with all `1 ⊗ₜ m` vanishes. -/
private lemma eq_zero_of_forall_pairingBaseChange_tmul_eq_zero {𝕜 M N : Type*} [Field 𝕜]
    [CharZero 𝕜] [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] {u : 𝕜 ⊗[ℤ] N}
    (h : ∀ m : M, pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[ℤ] m) u = 0) : u = 0 := by
  let b := Module.Free.chooseBasis ℤ N
  apply (b.baseChange 𝕜).repr.injective
  ext i
  obtain ⟨m, hm⟩ := (LinearMap.IsPerfPair.bijective_left p).2 (b.coord i)
  have key : ∀ v : 𝕜 ⊗[ℤ] N,
      pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[ℤ] m) v = (b.baseChange 𝕜).repr v i := by
    intro v
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul c n =>
      rw [Module.Basis.baseChange_repr_tmul]
      have : p m n = b.repr n i := by rw [hm]; simp
      simp [this, mul_comm]
    | add x y hx hy => rw [map_add, map_add, hx, hy]; rfl
  rw [← key, h m]
  simp

/-- If `S ⊆ M` is a finitely generated submonoid and every element of `M` is a difference of two
elements of `S`, then its dual cone `σ_S ⊆ 𝕜 ⊗[ℤ] N` with respect to a perfect pairing
`p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ` of lattices is a cone: it is rational polyhedral and strictly convex. -/
@[mmp "lem_tsr_saturation_dual_cone"]
public theorem AddSubmonoid.isRationalPolyhedral_dualConeBaseChange_and_salient
    {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair]
    {S : _root_.AddSubmonoid M} (hS : S.FG) (hSM : ∀ m : M, ∃ s ∈ S, ∃ s' ∈ S, m = s - s') :
    PointedCone.IsRationalPolyhedral
        (dualConeBaseChange 𝕜 p (TensorProduct.mk ℤ 𝕜 M 1 '' (S : Set M))) ∧
      ((dualConeBaseChange 𝕜 p (TensorProduct.mk ℤ 𝕜 M 1 '' (S : Set M)) :
        _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient := by
  constructor
  · obtain ⟨T0, hT0, hfin⟩ := (_root_.AddSubmonoid.fg_iff S).1 hS
    obtain ⟨T, hT⟩ : ∃ T : Finset M, _root_.AddSubmonoid.closure (T : Set M) = S :=
      ⟨hfin.toFinset, by simpa using hT0⟩
    have hσ : PointedCone.IsRationalPolyhedral (R := ℤ)
        (_root_.PointedCone.hull 𝕜 ((fun l : M => (1 : 𝕜) ⊗ₜ[ℤ] l) '' (T : Set M))) := ⟨T, rfl⟩
    have heq : dualConeBaseChange 𝕜 p (TensorProduct.mk ℤ 𝕜 M 1 '' (S : Set M)) =
        dualConeBaseChange 𝕜 p
          ((_root_.PointedCone.hull 𝕜 ((fun l : M => (1 : 𝕜) ⊗ₜ[ℤ] l) '' (T : Set M)) :
            _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] M)) : Set (𝕜 ⊗[ℤ] M)) := by
      rw [← hT, dualConeBaseChange_closure]
      unfold dualConeBaseChange
      rw [PointedCone.dual_hull]
      rfl
    rw [heq]
    exact PointedCone.IsRationalPolyhedral.dualConeBaseChange hσ p
  · intro u hu hu0 hneg
    apply hu0
    apply eq_zero_of_forall_pairingBaseChange_tmul_eq_zero (𝕜 := 𝕜) p
    have hpos : ∀ s ∈ S, pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[ℤ] s) u = 0 := by
      intro s hs
      have h2 := PointedCone.mem_dual.1 hneg ⟨s, hs, rfl⟩
      simp only [map_neg] at h2
      exact le_antisymm (by simpa using h2) (PointedCone.mem_dual.1 hu ⟨s, hs, rfl⟩)
    intro m
    obtain ⟨s, hs, s', hs', rfl⟩ := hSM m
    rw [TensorProduct.tmul_sub, map_sub, LinearMap.sub_apply, hpos s hs, hpos s' hs', sub_zero]

end MMP

end
