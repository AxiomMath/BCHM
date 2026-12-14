module
public import MMP.Attr
public import MMP.Formalized.def_tsr_linearity_subdivision

/-!
# The linearity cones by inequalities

Let `R` be a commutative semiring, `𝕜` a linearly ordered commutative ring that is an
`R`-algebra, `M` and `N` modules over `R`, and `p : M →ₗ[R] N →ₗ[R] R` a pairing. Write `⟨m, u⟩`
for the base change `pairingBaseChange 𝕜 p m u` of `p` on `𝕜 ⊗[R] M` and `𝕜 ⊗[R] N`. For a
pointed cone `σ : PointedCone 𝕜 (𝕜 ⊗[R] N)`, a nonempty finite set `A : Finset M` with order
function `orderFunction 𝕜 p A hA`, sending `u` to `min_{b ∈ A} ⟨1 ⊗ₜ b, u⟩`, and `a ∈ A`, the
linearity cone `{u ∈ σ | ⟨1 ⊗ₜ a, u⟩ = orderFunction 𝕜 p A hA u}` is cut out of `σ` by the
finitely many linear inequalities `0 ≤ ⟨1 ⊗ₜ (b - a), u⟩`, `b ∈ A`: since `a ∈ A`,
`min_{b ∈ A} ⟨1 ⊗ₜ b, u⟩` equals `⟨1 ⊗ₜ a, u⟩` exactly when `⟨1 ⊗ₜ a, u⟩ ≤ ⟨1 ⊗ₜ b, u⟩` for every
`b ∈ A`.

## Main results

* `setOf_mem_and_pairingBaseChange_eq_orderFunction`: for `a ∈ A`, the set
  `{u ∈ σ | ⟨1 ⊗ₜ a, u⟩ = orderFunction 𝕜 p A hA u}` equals
  `σ ∩ {u | ∀ b ∈ A, 0 ≤ ⟨1 ⊗ₜ (b - a), u⟩}`.

## Implementation notes

The linearity cone is written as its underlying set, as in `linearitySubdivision`. The description
of the linearity cone by inequalities is pure order theory: it holds for any pointed cone
`σ ⊆ 𝕜 ⊗[R] N`, any pairing `p : M →ₗ[R] N →ₗ[R] R` and any nonempty finite `A ⊆ M`, without the
assumptions of [KKMS73] that `σ` is rational polyhedral and strictly convex and that `A` consists
of lattice points of the dual cone of `σ`. The scalars are a linearly ordered commutative ring `𝕜`,
and `M` is an additive group so that `b - a` makes sense for `a, b ∈ A`.

## References

* [G. Kempf, F. Knudsen, D. Mumford, B. Saint-Donat, *Toroidal Embeddings I*][KKMS73], §I.2
-/

open TensorProduct

public section

namespace MMP

/-- For `a ∈ A`, the linearity cone `{u ∈ σ | ⟨1 ⊗ₜ a, u⟩ = orderFunction 𝕜 p A hA u}` equals
`σ ∩ {u | ∀ b ∈ A, 0 ≤ ⟨1 ⊗ₜ (b - a), u⟩}`. -/
@[mmp "lem_tsr_sub_linearity_cone_description"]
public theorem setOf_mem_and_pairingBaseChange_eq_orderFunction {R 𝕜 M N : Type*}
    [CommSemiring R] [CommRing 𝕜] [LinearOrder 𝕜] [IsOrderedRing 𝕜] [Algebra R 𝕜]
    [AddCommGroup M] [Module R M] [AddCommMonoid N] [Module R N]
    (p : M →ₗ[R] N →ₗ[R] R) (σ : _root_.PointedCone 𝕜 (𝕜 ⊗[R] N)) (A : Finset M)
    (hA : A.Nonempty) {a : M} (ha : a ∈ A) :
    {u | u ∈ σ ∧ pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[R] a) u = orderFunction 𝕜 p A hA u} =
      (σ : Set (𝕜 ⊗[R] N)) ∩
        {u | ∀ b ∈ A, 0 ≤ pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[R] (b - a)) u} := by
  ext u
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff, SetLike.mem_coe, TensorProduct.tmul_sub,
    map_sub, LinearMap.sub_apply, sub_nonneg]
  refine and_congr_right fun _ => ⟨fun h b hb => h ▸ Finset.inf'_le _ hb,
    fun h => le_antisymm ?_ (Finset.inf'_le _ ha)⟩
  exact (Finset.le_inf'_iff _ _).2 h

end MMP

end
