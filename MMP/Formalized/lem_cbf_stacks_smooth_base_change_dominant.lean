module
public import Mathlib
public import MMP.Attr

/-!
# Base change of a dominant morphism along an open morphism

Let `p : V ⟶ T` be a morphism of schemes whose underlying map is open and let `α : T' ⟶ T` be
dominant. Then the projection `pullback.fst p α : V ×_T T' ⟶ V` is dominant. The image of the
projection is `p ⁻¹' (Set.range α)` (`AlgebraicGeometry.Scheme.Pullback.range_fst`), and a
non-empty open `U ⊆ V` has non-empty open image `p '' U`, which meets the dense set
`Set.range α`; so `U` meets the image of the projection.

The typical application is to a smooth `p` (more generally flat and locally of finite
presentation), which is open by `AlgebraicGeometry.Scheme.Hom.isOpenMap`.

## Main results

* `isDominant_pullbackFst_of_isOpenMap`: the base change of a dominant morphism along an open
  morphism is dominant, in the sense that the projection to the source of the open morphism is
  dominant.

## Implementation notes

The statement assumes only that `p` is an open map of underlying spaces and that `α` is
dominant. No smoothness of `p`, irreducibility of `V` or constructibility of the image of `α` is
needed, since density is tested against every non-empty open subset of `V`.

## References

* [Stacks Project, Tags 01JY, 01UA][stacks]
-/

open AlgebraicGeometry CategoryTheory Limits

namespace MMP

universe u

/-- The base change of a dominant morphism `α : T' ⟶ T` along a morphism `p : V ⟶ T` whose
underlying map is open has dominant projection `V ×_T T' ⟶ V`. -/
@[mmp "lem_cbf_stacks_smooth_base_change_dominant"]
public theorem isDominant_pullbackFst_of_isOpenMap {V T T' : Scheme.{u}} (p : V ⟶ T) (α : T' ⟶ T)
    (hp : IsOpenMap p) [IsDominant α] : IsDominant (pullback.fst p α) := by
  refine ⟨?_⟩
  rw [DenseRange, dense_iff_inter_open]
  intro U hU hne
  have hd : Dense (Set.range α) := IsDominant.denseRange (f := α)
  obtain ⟨t, ht, htr⟩ := hd.inter_open_nonempty _ (hp U hU) (hne.image p)
  obtain ⟨v, hv, rfl⟩ := ht
  refine ⟨v, hv, ?_⟩
  rw [Scheme.Pullback.range_fst]
  exact htr

end MMP
