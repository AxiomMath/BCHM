module
public import MMP.AlgebraicGeometry.GenericFibre.SteinField
public import MMP.AlgebraicGeometry.GenericFibre.Integral

/-!
# Finiteness of Stein fields over residue fields at generic points

Let `π : X ⟶ U` be a dominant, universally closed morphism, locally of finite type, from an
integral scheme to an irreducible scheme, and let `η` be the generic point of `U` with residue
field `K = κ(η)`. The generic fibre `X_η` is an integral scheme, proper over `Spec K`, so its
ring of global functions `K' = Γ(X_η, 𝒪_{X_η})`, the Stein field `π.steinField`, is a finite
`K`-algebra which is a domain, hence a field finite over `K`.

## Main results

* `Scheme.Hom.isField_steinField_and_finite`: `π.steinField` is a field, and it is finite over
  `κ(η)` through the structure morphism `X_η ⟶ Spec κ(η)`.

## Implementation notes

[BCHM] states the result for a surjective projective morphism of normal projective complex
varieties. Only integrality of `X`, irreducibility of `U`, dominance of `π` (without which the
generic fibre is empty) and properness in the weak form "universally closed and locally of
finite type" are used. The `K`-algebra structure on `K'` is the ring map
`K ≅ Γ(Spec K, ⊤) ⟶ Γ(X_η, ⊤)` induced by `π.fiberToSpecResidueField η`. The field `K` is the
residue field `κ(η)`, which for integral `U` is the function field of `U`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Scheme.Hom

/-- For a dominant, universally closed morphism `π : X ⟶ U`, locally of finite type, from an
integral scheme to an irreducible scheme with generic point `η`, the Stein field
`π.steinField = Γ(X_η, 𝒪_{X_η})` is a field, finite over the residue field `κ(η)` through the
structure morphism of the generic fibre. -/
@[mmp "lem_bfd_stein_field"]
public theorem isField_steinField_and_finite {X U : Scheme.{u}} (π : X ⟶ U) [IsIntegral X]
    [IrreducibleSpace U] [IsDominant π] [UniversallyClosed π] [LocallyOfFiniteType π] :
    IsField π.steinField ∧
      ((Scheme.ΓSpecIso (U.residueField (genericPoint U))).inv ≫
        (π.fiberToSpecResidueField (genericPoint U)).appTop).hom.Finite := by
  haveI : IsIntegral (π.fiber (genericPoint U)) := isIntegral_fiber_genericPoint π
  have h := (IsPullback.of_hasPullback π (U.fromSpecResidueField (genericPoint U))).flip
  haveI : UniversallyClosed (π.fiberToSpecResidueField (genericPoint U)) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @UniversallyClosed) h.flip ‹_›
  haveI : LocallyOfFiniteType (π.fiberToSpecResidueField (genericPoint U)) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @LocallyOfFiniteType) h.flip ‹_›
  refine ⟨isField_of_universallyClosed (U.residueField (genericPoint U))
    (π.fiberToSpecResidueField (genericPoint U)), ?_⟩
  have hf := finite_appTop_of_universallyClosed (U.residueField (genericPoint U))
    (π.fiberToSpecResidueField (genericPoint U))
  rw [CommRingCat.hom_comp]
  exact hf.comp (RingHom.Finite.of_surjective _
    (Scheme.ΓSpecIso (U.residueField (genericPoint U))).commRingCatIsoToRingEquiv.symm.surjective)

end MMP.Scheme.Hom

end
