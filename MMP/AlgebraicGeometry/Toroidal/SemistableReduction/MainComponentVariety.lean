module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.SemistableReduction.BaseChangeMainComponent
public import MMP.AlgebraicGeometry.Divisor.Basic

/-!
# The main component of a base change is a variety

Let `f : X ⟶ B` be a morphism of varieties over a field `k`, `B₁` a variety over `k`,
`a : B₁ ⟶ B` a morphism, `η₁` the generic point of `B₁` and `pr₂ : X ×_B B₁ ⟶ B₁` the second
projection. If the fibre `pr₂⁻¹(η₁)` is irreducible, then the main component `M` of `X ×_B B₁`,
the closure of `pr₂⁻¹(η₁)` with its reduced induced structure, is a variety over `k`.

Indeed, `M` is the closure of the generic point of the irreducible fibre, so it is irreducible;
being reduced it is integral, and as a closed subscheme of `X ×_B B₁`, which is separated and of
finite type over `B₁` (a base change of `f`), it is separated and of finite type over `k`.

## Main results

* `isVariety_baseChangeMainComponent`: the main component
  `(baseChangeMainComponent f a).subscheme` is a variety over `k`.

## Implementation notes

The main component is given the structure morphism to `Spec k` through the second projection
to `B₁`. The dominance of `f` and `a` is not assumed: the irreducibility of the fibre already
makes it nonempty, and nothing else about the main component uses dominance. Nor is `a` assumed
to be a morphism over `k`, and the ground field `k` is arbitrary.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MMP

/-- **The main component is a variety.** Let `f : X ⟶ B` be a morphism of varieties over `k`
and `a : B₁ ⟶ B` a morphism from a variety over `k`. If the fibre of the projection
`X ×_B B₁ ⟶ B₁` over the generic point of `B₁` is irreducible, then the main component of
`X ×_B B₁`, with its structure morphism through `B₁`, is a variety over `k`. -/
@[mmp "lem_tzn2_main_component_variety"]
public theorem isVariety_baseChangeMainComponent {k : Type u} [Field k] {X B B₁ : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {sB : B ⟶ Spec (.of k)} {sB₁ : B₁ ⟶ Spec (.of k)}
    [Mori.IsVariety k sX] [Mori.IsVariety k sB] [Mori.IsVariety k sB₁]
    (f : X ⟶ B) (a : B₁ ⟶ B) (hf : f ≫ sB = sX)
    (hirr : IsIrreducible ((pullback.snd f a).base ⁻¹' {genericPoint B₁})) :
    Mori.IsVariety k ((baseChangeMainComponent f a).subschemeι ≫ pullback.snd f a ≫ sB₁) := by
  haveI : AlgebraicGeometry.IsVariety k sX := inferInstance
  haveI : AlgebraicGeometry.IsVariety k sB₁ := inferInstance
  haveI : IrreducibleSpace B₁ := inferInstance
  set I := baseChangeMainComponent f a with hI
  haveI : IsSeparated f := by
    haveI : IsSeparated (f ≫ sB) := by
      rw [hf]; exact (inferInstance : AlgebraicGeometry.IsVariety k sX).toIsSeparated
    exact IsSeparated.of_comp f sB
  haveI : LocallyOfFiniteType f := by
    haveI : LocallyOfFiniteType (f ≫ sB) := by
      rw [hf]; exact (inferInstance : AlgebraicGeometry.IsVariety k sX).toLocallyOfFiniteType
    exact locallyOfFiniteType_of_comp f sB
  haveI : QuasiCompact f := by
    haveI : QuasiCompact (f ≫ sB) := by
      rw [hf]; exact (inferInstance : AlgebraicGeometry.IsVariety k sX).toQuasiCompact
    haveI : QuasiSeparated sB := inferInstance
    exact QuasiCompact.of_comp f sB
  haveI : IrreducibleSpace I.subscheme := by
    have hrange : IsIrreducible (Set.range I.subschemeι) := by
      rw [Scheme.IdealSheafData.range_subschemeι, hI]
      unfold baseChangeMainComponent genericFiberMainComponent
      rw [Scheme.IdealSheafData.coe_support_vanishingIdeal, TopologicalSpace.Closeds.coe_closure]
      exact hirr.closure
    haveI : IrreducibleSpace (Set.range I.subschemeι) := Subtype.irreducibleSpace hrange
    exact Function.Surjective.irreducibleSpace
      (f := (I.subschemeι.isEmbedding.toHomeomorph).symm)
      (I.subschemeι.isEmbedding.toHomeomorph).symm.continuous
      (I.subschemeι.isEmbedding.toHomeomorph).symm.surjective
  haveI hred : IsReduced I.subscheme :=
    Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _
  haveI : IsIntegral I.subscheme :=
    (isIntegral_iff_irreducibleSpace_and_isReduced _).2 ⟨inferInstance, hred⟩
  haveI : IsSeparated (pullback.snd f a) := inferInstance
  haveI : LocallyOfFiniteType (pullback.snd f a) := inferInstance
  haveI : QuasiCompact (pullback.snd f a) := inferInstance
  haveI : IsSeparated sB₁ := (inferInstance : AlgebraicGeometry.IsVariety k sB₁).toIsSeparated
  haveI : LocallyOfFiniteType sB₁ :=
    (inferInstance : AlgebraicGeometry.IsVariety k sB₁).toLocallyOfFiniteType
  haveI : QuasiCompact sB₁ := (inferInstance : AlgebraicGeometry.IsVariety k sB₁).toQuasiCompact
  exact @AlgebraicGeometry.IsVariety.mk k _ _ _ inferInstance inferInstance inferInstance
    inferInstance

end MMP

end
