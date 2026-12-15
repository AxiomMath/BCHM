module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Variety.SmoothEmbedding

/-!
# The blow-up of a variety along a nonzero ideal sheaf

Let `X` be a variety over a field `k` (an integral scheme, separated and of finite type over
`k`), `I ⊆ 𝒪_X` a nonzero quasi-coherent ideal sheaf and `μ : Bl_I X ⟶ X` the blow-up of `X`
along `I`. Then `Bl_I X` is again a variety over `k`, `μ` is projective, the centre `V(I)` is a
proper closed subset of `X`, and `μ` restricts to an isomorphism `μ⁻¹(X ∖ V(I)) ≅ X ∖ V(I)`.

## Main results

* `isVariety_blowUp_and_isGrothendieckProjective_blowUpToBase`: `Bl_I X` is a variety over `k`,
  `μ` is projective, `V(I) ≠ X`, and `μ` is an isomorphism over `X ∖ V(I)`.

## Implementation notes

The ideal sheaf is an `AlgebraicGeometry.Scheme.IdealSheafData`, a quasi-coherent ideal sheaf;
on the Noetherian scheme `X` it is coherent, so no coherence hypothesis is needed. The centre
`V(I)` is `I.support`, its complement is the open `I.support.compl`, and the restriction of `μ`
over it is `AlgebraicGeometry.blowUpToBase I ∣_ I.support.compl`. The variety `Bl_I X` carries
the structure morphism `μ ≫ f`, where `f : X ⟶ Spec k` is the structure morphism of `X`.

## References

* [The Stacks Project, Tag 02NS][stacks-project]
* [The Stacks Project, Tag 02OS][stacks-project]
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP

/-- **The blow-up of a variety.** For a variety `f : X ⟶ Spec k` and a nonzero ideal sheaf `I`
on `X`, the blow-up `Bl_I X` is a variety over `k` (via `blowUpToBase I ≫ f`), the blow-up
morphism is projective, the centre `V(I)` is not all of `X`, and the blow-up morphism is an
isomorphism over the complement of the centre. -/
@[mmp "lem_tsr_lib_blowup_variety"]
public theorem isVariety_blowUp_and_isGrothendieckProjective_blowUpToBase
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (hX : IsVariety k f)
    (I : X.IdealSheafData) (hI : I ≠ ⊥) :
    IsVariety k (blowUpToBase I ≫ f) ∧ IsGrothendieckProjective (blowUpToBase I) ∧
      I.support ≠ ⊤ ∧ IsIso (blowUpToBase I ∣_ I.support.compl) := by
  have : IsIntegral X := hX.toIsIntegral
  have : IsSeparated f := hX.toIsSeparated
  have : LocallyOfFiniteType f := hX.toLocallyOfFiniteType
  have : QuasiCompact f := hX.toQuasiCompact
  have : IsNoetherian (Spec (CommRingCat.of k)) :=
    isNoetherian_Spec.mpr (inferInstanceAs (IsNoetherianRing k))
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hft : I.IsFiniteType := fun U =>
    haveI := IsLocallyNoetherian.component_noetherian U
    IsNoetherian.noetherian (I.ideal U)
  have : IsProper (blowUpToBase I) := isProper_blowUpToBase I
  have : IsIntegral (blowUp I) := isIntegral_blowUp I hI
  refine ⟨⟨⟩, Stacks.Blowup.isProjective_blowUpToBase I hft, fun h => hI ?_,
    isIso_blowUpToBase_restrict_compl_support I⟩
  exact Scheme.IdealSheafData.support_eq_top_iff.mp h

end MMP
