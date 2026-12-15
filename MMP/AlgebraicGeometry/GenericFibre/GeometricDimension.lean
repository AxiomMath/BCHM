module
public import MMP.AlgebraicGeometry.GenericFibre.GeometricGenericFibre
public import MMP.AlgebraicGeometry.GenericFibre.SteinFieldFinite
public import MMP.AlgebraicGeometry.GenericFibre.Dimension
public import MMP.AlgebraicGeometry.Geometrically.NumericalDivisorClassesBaseChange

/-!
# The dimension of the geometric generic fibre

Let `k` be a field and `π : X ⟶ U` a dominant, universally closed morphism of integral schemes
locally of finite type over `k`, compatible with the structure morphisms `X ⟶ Spec k` and
`U ⟶ Spec k`. Let `η` be the generic point of `U`, with residue field `κ(η)` the function field
`k(U)` of `U`, let `X_η` be the fibre of `π` over `η`, `K' = Γ(X_η, 𝒪_{X_η})` the Stein field
`π.steinField` of `π`, and `ι : K' → L` a ring homomorphism into a field `L`. Write `dim` for the
Krull dimension of the underlying topological space of a scheme. Then the geometric generic fibre
`Y = X_η ×_{Spec K', ι} Spec L`, which is `π.geometricGenericFibre ι`, has dimension
`dim X - dim U`.

The field `K'` is finite over `κ(η)`, so `X_η` is locally of finite type over `K'` and its
dimension does not change under the field extension `L / K'`. The function field of `X_η` is the
function field `k(X)` of `X`, so, writing `trdeg_F E` for the transcendence degree of a field
extension `E / F`, `dim X_η = trdeg_{k(U)} k(X) = trdeg_k k(X) - trdeg_k k(U) = dim X - dim U`.

## Main results

* `Scheme.Hom.topologicalKrullDim_geometricGenericFibre_add_topologicalKrullDim`:
  `dim Y + dim U = dim X`.

## Implementation notes

Dimensions are `topologicalKrullDim`, valued in `WithBot ℕ∞`. The difference `dim X - dim U` is
written as the sum `dim Y + dim U = dim X`, which needs no truncated subtraction; for varieties
`dim X`, `dim U` and `dim Y` are natural numbers.

[BCHM] treats a surjective projective morphism `π` of normal projective complex varieties, with
`L = ℂ`. The theorem `Scheme.Hom.topologicalKrullDim_geometricGenericFibre_add_topologicalKrullDim`
holds over an arbitrary base field `k` and assumes neither normality nor projectivity: `π` need
only be dominant and universally closed, which makes `K'` a field finite over `κ(η)`. The field `L`
is arbitrary, algebraic over `ι(K')` or not, since the dimension of a scheme locally of finite type
over a field is invariant under every field extension.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Scheme.Hom

/-- **The dimension of the geometric generic fibre.** For a dominant, universally closed morphism
`π : X ⟶ U` of integral schemes locally of finite type over a field `k`, and a ring homomorphism
`ι` from the Stein field `π.steinField` into a field `L`, the geometric generic fibre
`Y = π.geometricGenericFibre ι` has dimension `dim X - dim U`, in the form
`dim Y + dim U = dim X`. -/
@[mmp "lem_bfd_geometric_generic_fibre_dimension"]
public theorem topologicalKrullDim_geometricGenericFibre_add_topologicalKrullDim
    {k : Type u} [Field k] {X U : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)}
    [IsIntegral X] [IsIntegral U] [LocallyOfFiniteType sX] [LocallyOfFiniteType sU]
    (π : X ⟶ U) [IsDominant π] [UniversallyClosed π] (hπ : π ≫ sU = sX)
    {L : Type u} [Field L] (ι : π.steinField →+* L) :
    topologicalKrullDim (π.geometricGenericFibre ι) + topologicalKrullDim U =
      topologicalKrullDim X := by
  haveI : LocallyOfFiniteType π := by
    haveI : LocallyOfFiniteType (π ≫ sU) := hπ ▸ ‹LocallyOfFiniteType sX›
    exact locallyOfFiniteType_of_comp π sU
  have hK := isField_steinField_and_finite π
  letI : Field π.steinField := hK.1.toField
  letI : Algebra π.steinField L := ι.toAlgebra
  have hlft : LocallyOfFiniteType (π.fiber (genericPoint U)).toSpecΓ := by
    have hcomp : (π.fiber (genericPoint U)).toSpecΓ ≫
        Spec.map ((Scheme.ΓSpecIso (U.residueField (genericPoint U))).inv ≫
          (π.fiberToSpecResidueField (genericPoint U)).appTop) =
        π.fiberToSpecResidueField (genericPoint U) := by
      have h := Scheme.toSpecΓ_naturality (π.fiberToSpecResidueField (genericPoint U))
      rw [← SpecMap_ΓSpecIso_hom] at h
      rw [Spec.map_comp, ← Category.assoc, ← h]
      simp [← Spec.map_comp]
    haveI : LocallyOfFiniteType (π.fiberToSpecResidueField (genericPoint U)) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @LocallyOfFiniteType)
        (IsPullback.of_hasPullback π (U.fromSpecResidueField (genericPoint U))).flip.flip ‹_›
    haveI : LocallyOfFiniteType ((π.fiber (genericPoint U)).toSpecΓ ≫
        Spec.map ((Scheme.ΓSpecIso (U.residueField (genericPoint U))).inv ≫
          (π.fiberToSpecResidueField (genericPoint U)).appTop)) := by
      rw [hcomp]; exact this
    exact locallyOfFiniteType_of_comp (π.fiber (genericPoint U)).toSpecΓ
      (Spec.map ((Scheme.ΓSpecIso (U.residueField (genericPoint U))).inv ≫
          (π.fiberToSpecResidueField (genericPoint U)).appTop))
  have hdim := topologicalKrullDim_baseChange π.steinField L
    (Limits.pullback.fst (π.fiber (genericPoint U)).toSpecΓ
      (Spec.map (CommRingCat.ofHom ι)))
    (Limits.pullback.snd (π.fiber (genericPoint U)).toSpecΓ
      (Spec.map (CommRingCat.ofHom ι)))
    (π.fiber (genericPoint U)).toSpecΓ
    (IsPullback.of_hasPullback _ _)
  have hfib := MMP.Mori.topologicalKrullDim_eq_fiber_genericPoint_add π sU
  rw [hfib]
  exact congrArg (· + topologicalKrullDim U) hdim

end MMP.Scheme.Hom

end
