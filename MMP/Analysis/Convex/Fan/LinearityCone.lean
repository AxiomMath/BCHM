module
public import MMP.Analysis.Convex.RationalCone.CutCone
public import MMP.Analysis.Convex.Fan.LinearityConeInequalities

/-!
# Linearity cones of rational polyhedral cones

Let `R` be a commutative semiring, `𝕜` an ordered field that is an `R`-algebra, `M` and `N`
additive groups that are `R`-modules, and `p : M →ₗ[R] N →ₗ[R] R` a pairing. For `m ∈ M` and
`u ∈ 𝕜 ⊗[R] N`, write `⟨m, u⟩` for the base-changed pairing `pairingBaseChange 𝕜 p (1 ⊗ₜ m) u`.
Let `σ ⊆ 𝕜 ⊗[R] N` be a strictly convex rational polyhedral cone, `A ⊆ M` a finite nonempty set
with order function `ψ_A(u) = min_{b ∈ A} ⟨b, u⟩` (`orderFunction`), and `a ∈ A`. The linearity
cone `σ_a = {u ∈ σ : ⟨a, u⟩ = ψ_A(u)}` is a strictly convex rational polyhedral cone: since
`a ∈ A`, one has `σ_a = σ ∩ {u : ⟨b - a, u⟩ ≥ 0 for all b ∈ A}`, which is the intersection of `σ`
with the finitely many half-spaces `⟨b - a, ·⟩ ≥ 0`, `b ∈ A`.

## Main results

* `PointedCone.IsRationalPolyhedral.exists_linearityCone`: for `a ∈ A` there is a pointed cone
  with underlying set `σ_a = {u ∈ σ : ⟨a, u⟩ = ψ_A(u)}`, and it is rational polyhedral and salient.

## Implementation notes

The linearity cone `σ_a` is described by its underlying set rather than by a definition:
`PointedCone.IsRationalPolyhedral.exists_linearityCone` asserts that some pointed cone has
underlying set `σ_a` and is rational polyhedral and strictly convex. That pointed cone is unique,
since a pointed cone is determined by its underlying set.

The set `A` is an arbitrary finite nonempty subset of `M` and need not lie in the dual cone of `σ`,
and `M` is an additive group so that the differences `b - a` make sense. The classical case of a
lattice `N` is `R = ℤ`, `𝕜 = ℝ`, `M = Module.Dual ℤ N` and `p = LinearMap.id`.

## References

* [G. Kempf, F. Knudsen, D. Mumford, B. Saint-Donat, *Toroidal Embeddings I*][KKMS73], §I.2
-/

open TensorProduct

public section

namespace MMP

/-- For a salient rational polyhedral cone `σ ⊆ 𝕜 ⊗[R] N`, a nonempty finite set `A ⊆ M` and
`a ∈ A`, the set of `u ∈ σ` with `pairingBaseChange 𝕜 p (1 ⊗ₜ a) u = orderFunction 𝕜 p A hA u` is
the carrier of a pointed cone that is rational polyhedral and salient. -/
@[mmp "lem_tsr_sub_linearity_cone"]
public theorem PointedCone.IsRationalPolyhedral.exists_linearityCone
    {R 𝕜 M N : Type*} [CommSemiring R] [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [Algebra R 𝕜] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (p : M →ₗ[R] N →ₗ[R] R) {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[R] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[R] N)).Salient)
    (A : Finset M) (hA : A.Nonempty) {a : M} (ha : a ∈ A) :
    ∃ σa : _root_.PointedCone 𝕜 (𝕜 ⊗[R] N),
      (σa : Set (𝕜 ⊗[R] N)) =
          {u | u ∈ σ ∧ pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[R] a) u = orderFunction 𝕜 p A hA u} ∧
        PointedCone.IsRationalPolyhedral σa ∧ (σa : ConvexCone 𝕜 (𝕜 ⊗[R] N)).Salient := by
  classical
  obtain ⟨h1, h2⟩ :=
    PointedCone.IsRationalPolyhedral.isRationalPolyhedral_and_salient_inf_dualConeBaseChange p hσ hσs
      (A.image fun b => b - a)
  refine ⟨_, ?_, h1, h2⟩
  rw [setOf_mem_and_pairingBaseChange_eq_orderFunction p σ A hA ha]
  ext u
  simp only [Submodule.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, Set.mem_setOf_eq,
    PointedCone.mem_dual, Set.forall_mem_image, Finset.coe_image, Set.forall_mem_image,
    Finset.mem_coe, Finset.mem_image]

end MMP

end
