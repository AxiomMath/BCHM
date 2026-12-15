module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.GenericFlatnessFiberDimension

/-!
# Generic flatness for morphisms of varieties

Let `f : X ⟶ Y` be a morphism of varieties over a field `k`. Then there is a non-empty open subset
`U ⊆ Y` such that the restriction `f⁻¹(U) ⟶ U` is flat.

## Main results

* `exists_nonempty_flat_morphismRestrict_of_isVariety`: generic flatness for a morphism of
  varieties.

## Implementation notes

A variety over `k` is a scheme `X` with a structure morphism `sX : X ⟶ Spec k` satisfying
`IsVariety k sX`. For varieties `X` and `Y` with structure morphisms `sX` and `sY`, a morphism of
varieties is a morphism of schemes `f : X ⟶ Y` with `f ≫ sY = sX`, and the restriction
`f⁻¹(U) ⟶ U` is `f ∣_ U`.

## References

* [The Stacks Project, Tag 052B][stacks-project]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP

/-- **Generic flatness.** If `f : X ⟶ Y` is a morphism of varieties over a field `k`, there is a
non-empty open subset `U ⊆ Y` such that `f⁻¹(U) ⟶ U` is flat. -/
@[mmp "lem_cbf_stacks_generic_flatness"]
public theorem exists_nonempty_flat_morphismRestrict_of_isVariety {k : Type*} [Field k]
    {X Y : Scheme} (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [IsVariety k sX] [IsVariety k sY] (f : X ⟶ Y) (hf : f ≫ sY = sX) :
    ∃ U : Y.Opens, (U : Set Y).Nonempty ∧ Flat (f ∣_ U) := by
  have : LocallyOfFiniteType (f ≫ sY) := hf ▸ inferInstance
  have : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f sY
  have : QuasiCompact (f ≫ sY) := hf ▸ inferInstance
  have : QuasiCompact f := QuasiCompact.of_comp f sY
  obtain ⟨U, hU, hflat, -⟩ := exists_dense_open_flat_finitePresentation_structureSheaf f
  exact ⟨U, hU.nonempty, Scheme.Hom.resLE_eq_morphismRestrict f ▸ hflat⟩

end MMP
