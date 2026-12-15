module
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import MMP.Attr
public import MMP.Algebra.Category.ModuleCat.Ext.GenericBaseChange
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.FiniteExtension

/-!
# Irreducible components over a separable closure are defined over a finite subextension

Let `k` be a field, `K` a separable closure of `k` and `X` a scheme locally of finite type over
`k`. Every irreducible component `Z` of `X_K = X ×_{Spec k} Spec K` is the inverse image of an
irreducible component `T` of `X_E = X ×_{Spec k} Spec E` under the canonical projection
`X_K → X_E`, for some finite subextension `k ⊆ E ⊆ K`.

## Main results

* `exists_finite_subextension_preimage_irreducibleComponent`: every irreducible component of `X_K`
  is the inverse image of an irreducible component of `X_E` for some finite subextension
  `k ⊆ E ⊆ K`.

## Implementation notes

The theorem quantifies over the projection `p : X_K → X_E` together with the equations that
characterise it by the universal property of the fibre product: `p` commutes with the projections
to `X`, and its composite with `X_E → Spec E` equals the composite of `X_K → Spec K` with the
morphism `Spec K → Spec E` induced by the inclusion `E ⊆ K`. The subextension is an
`IntermediateField k K`, and finiteness is `FiniteDimensional k E`.

## References

* [The Stacks Project, Tag 04KZ][stacks-project]
-/

universe u

open AlgebraicGeometry CategoryTheory Limits

namespace MMP

/-- For `K` a separable closure of `k` and `X` locally of finite type over `k`, every irreducible
component `Z` of `X ×_{Spec k} Spec K` is the inverse image, under the canonical projection
`p : X ×_{Spec k} Spec K → X ×_{Spec k} Spec E`, of an irreducible component `T` of
`X ×_{Spec k} Spec E` for some finite subextension `k ⊆ E ⊆ K`. -/
@[mmp "lem_bfd_stacks_finite_subextension_components"]
public theorem exists_finite_subextension_preimage_irreducibleComponent
    {k K : Type u} [Field k] [Field K] [Algebra k K] [IsSepClosure k K]
    (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f]
    (Z : irreducibleComponents ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))))) :
    ∃ (E : IntermediateField k K) (_ : FiniteDimensional k E)
      (T : irreducibleComponents ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k E)))))
      (p : pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶
        pullback f (Spec.map (CommRingCat.ofHom (algebraMap k E)))),
      p ≫ pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k E))) =
          pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K))) ∧
        p ≫ pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k E))) =
          pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K))) ≫
            Spec.map (CommRingCat.ofHom (E.val : E →+* K)) ∧
        p ⁻¹' (T : Set _) = (Z : Set _) :=
  exists_finite_subextension_defining_component X f Z

end MMP
