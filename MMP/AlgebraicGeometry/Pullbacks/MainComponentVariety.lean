module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Pullbacks.MainComponent
public import MMP.AlgebraicGeometry.Divisor.Basic
public import MMP.AlgebraicGeometry.Pullbacks.MainComponentIso

/-!
# The main component of a base change is a variety

Let `g : Z ⟶ B` be a dominant morphism of varieties over a field `k` and `β : B' ⟶ B` a
morphism from a variety over `k` which is an isomorphism over a dense open subset `B° ⊆ B`. Then
the main component `Z'` of `Z ×_B B'`, the reduced closure of the fibre of the projection
`Z ×_B B' ⟶ B'` over the generic point of `B'`, is again a variety over `k`.

Over `B°` the fibre product is `g⁻¹(B°)`, an integral open subscheme of `Z`, and `Z'` is its
closure; so `Z'` is irreducible, it is reduced by construction, and as a closed subscheme of
`Z ×_B B'` it is separated and of finite type over `k`.

## Main results

* `isVariety_genericFiberMainComponent`: the main component
  `(genericFiberMainComponent g β).subscheme` is a variety over `k`.

## Implementation notes

The main component is given the structure morphism to `Spec k` through the second projection
to `B'`; when `β` is a morphism over `k` this agrees with the one through the first projection
to `Z`. That `β` is a morphism over `k` is not needed for the statement: the second projection
is a base change of `g`, which is separated and of finite type because `g` is a morphism of
varieties over `k`. Nor is it assumed that `β` is birational: this follows from `β` being an
isomorphism over a dense open subset of the nonempty `B`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MMP

/-- **The main component is a variety.** Let `g : Z ⟶ B` be a dominant morphism of varieties
over `k`, `B'` a variety over `k` and `β : B' ⟶ B` a morphism which is an isomorphism over a
dense open `U ⊆ B`. Then the main component of `Z ×_B B'`, with its structure morphism through
`B'`, is a variety over `k`. -/
@[mmp "lem_tzn1_main_component_variety"]
public theorem isVariety_genericFiberMainComponent {k : Type u} [Field k] {Z B B' : Scheme.{u}}
    {sZ : Z ⟶ Spec (.of k)} {sB : B ⟶ Spec (.of k)} {sB' : B' ⟶ Spec (.of k)}
    [Mori.IsVariety k sZ] [Mori.IsVariety k sB] [Mori.IsVariety k sB']
    (g : Z ⟶ B) (β : B' ⟶ B) (hg : g ≫ sB = sZ) [IsDominant g]
    (U : B.Opens) (hU : Dense (U : Set B)) (hβU : IsIso (β ∣_ U)) :
    Mori.IsVariety k
      ((genericFiberMainComponent g β).subschemeι ≫ pullback.snd g β ≫ sB') := by
  haveI : AlgebraicGeometry.IsVariety k sZ := inferInstance
  haveI : AlgebraicGeometry.IsVariety k sB := inferInstance
  haveI : AlgebraicGeometry.IsVariety k sB' := inferInstance
  haveI : IsIntegral Z := (inferInstance : AlgebraicGeometry.IsVariety k sZ).toIsIntegral
  haveI : IsIntegral B' := (inferInstance : AlgebraicGeometry.IsVariety k sB').toIsIntegral
  haveI : IrreducibleSpace Z := inferInstance
  haveI : IrreducibleSpace B' := inferInstance
  obtain ⟨hsupp, hA, -⟩ := genericFiberMainComponent_support_and_isIso g β U hU hβU
  set I := genericFiberMainComponent g β with hI
  haveI : IsSeparated g := by
    haveI : IsSeparated (g ≫ sB) := by rw [hg]; exact (inferInstance : AlgebraicGeometry.IsVariety k sZ).toIsSeparated
    exact IsSeparated.of_comp g sB
  haveI : LocallyOfFiniteType g := by
    haveI : LocallyOfFiniteType (g ≫ sB) := by
      rw [hg]; exact (inferInstance : AlgebraicGeometry.IsVariety k sZ).toLocallyOfFiniteType
    exact locallyOfFiniteType_of_comp g sB
  haveI : QuasiCompact g := by
    haveI : QuasiCompact (g ≫ sB) := by
      rw [hg]; exact (inferInstance : AlgebraicGeometry.IsVariety k sZ).toQuasiCompact
    haveI : QuasiSeparated sB := inferInstance
    exact QuasiCompact.of_comp g sB
  set Q : (pullback g β).Opens := pullback.fst g β ⁻¹ᵁ g ⁻¹ᵁ U with hQ
  haveI : Nonempty (g ⁻¹ᵁ U) := by
    obtain ⟨z, hz⟩ := (Scheme.Hom.denseRange g).exists_mem_open U.isOpen hU.nonempty
    exact ⟨⟨z, hz⟩⟩
  haveI : IsIntegral (g ⁻¹ᵁ U).toScheme := inferInstance
  haveI : IrreducibleSpace (g ⁻¹ᵁ U).toScheme := inferInstance
  haveI : IrreducibleSpace Q.toScheme :=
    Function.Surjective.irreducibleSpace (f := inv (pullback.fst g β ∣_ g ⁻¹ᵁ U))
      (inv (pullback.fst g β ∣_ g ⁻¹ᵁ U)).continuous
      (fun a => ⟨(pullback.fst g β ∣_ g ⁻¹ᵁ U) a, by
        rw [← Scheme.Hom.comp_apply, IsIso.hom_inv_id]; rfl⟩)
  have hQirr : IsIrreducible (Q : Set ((pullback g β : Scheme.{u}) : Type u)) := by
    have := (IrreducibleSpace.isIrreducible_univ Q.toScheme).image Q.ι Q.ι.continuous.continuousOn
    rw [Set.image_univ, Scheme.Opens.range_ι] at this
    exact this
  have hirr : IsIrreducible
      ((I.support : TopologicalSpace.Closeds _) : Set ((pullback g β : Scheme.{u}) : Type u)) := by
    have hQeq : (pullback.fst g β ⁻¹ᵁ g ⁻¹ᵁ U : (pullback g β).Opens) =
        pullback.snd g β ⁻¹ᵁ β ⁻¹ᵁ U := by
      rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, pullback.condition]
    rw [← hQeq] at hsupp
    rw [hsupp, TopologicalSpace.Closeds.coe_closure]
    exact hQirr.closure
  haveI : IrreducibleSpace I.subscheme := by
    have hrange : IsIrreducible (Set.range I.subschemeι) := by
      rw [Scheme.IdealSheafData.range_subschemeι]; exact hirr
    haveI : IrreducibleSpace (Set.range I.subschemeι) := Subtype.irreducibleSpace hrange
    exact Function.Surjective.irreducibleSpace
      (f := (I.subschemeι.isEmbedding.toHomeomorph).symm)
      (I.subschemeι.isEmbedding.toHomeomorph).symm.continuous
      (I.subschemeι.isEmbedding.toHomeomorph).symm.surjective
  haveI hred : IsReduced I.subscheme :=
    Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _
  haveI : IsIntegral I.subscheme :=
    (isIntegral_iff_irreducibleSpace_and_isReduced _).2 ⟨inferInstance, hred⟩
  haveI : IsSeparated (pullback.snd g β) := inferInstance
  haveI : LocallyOfFiniteType (pullback.snd g β) := inferInstance
  haveI : QuasiCompact (pullback.snd g β) := inferInstance
  haveI : IsSeparated sB' := (inferInstance : AlgebraicGeometry.IsVariety k sB').toIsSeparated
  haveI : LocallyOfFiniteType sB' :=
    (inferInstance : AlgebraicGeometry.IsVariety k sB').toLocallyOfFiniteType
  haveI : QuasiCompact sB' := (inferInstance : AlgebraicGeometry.IsVariety k sB').toQuasiCompact
  exact @AlgebraicGeometry.IsVariety.mk k _ _ _ inferInstance inferInstance inferInstance
    inferInstance

end MMP

end
