module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.Defs
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Resolution.Blowup.VarietyNonzeroIdeal
public import MMP.AlgebraicGeometry.Morphisms.ProjectivePermanence
public import MMP.AlgebraicGeometry.Normalization.LocallyOfFiniteTypeField
public import MMP.AlgebraicGeometry.Curves.NormalizationSmooth
public import MMP.AlgebraicGeometry.Morphisms.Birational.NormalizationFinite
public import MMP.AlgebraicGeometry.Normalization.Completion
public import MMP.AlgebraicGeometry.Variety.SmoothEmbedding
public import MMP.Analysis.Convex.RationalCone.Defs

/-!
# The normalized blow-up is projective

Let `X` be a variety over a field `k` and `I ⊆ 𝒪_X` a nonzero ideal sheaf. The normalized
blow-up `π_I : X_I ⟶ X`, the normalization `X_I ⟶ Bl_I X` of the blow-up followed by the
blow-up morphism `Bl_I X ⟶ X`, is projective. Indeed the blow-up morphism is projective, the
normalization of the variety `Bl_I X` is finite, hence projective, and a composite of projective
morphisms over the quasi-compact quasi-separated scheme `X` is projective.

## Main results

* `isGrothendieckProjective_normalizedBlowUp`: `π_I` is projective.

## Implementation notes

The ideal sheaf is an `AlgebraicGeometry.Scheme.IdealSheafData`; on the Noetherian scheme `X`
every such sheaf is coherent, so no coherence hypothesis is imposed. The argument `hI` is the
finiteness condition under which `normalizedBlowUp` is defined; it holds automatically here since
`Bl_I X` is Noetherian. The base field `k` is arbitrary.

## References

* [Stacks Project, Tag 035E](https://stacks.math.columbia.edu/tag/035E)
* [Stacks Project, Tag 01W8](https://stacks.math.columbia.edu/tag/01W8)
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP

/-- **The normalized blow-up is projective.** For a variety `f : X ⟶ Spec k` and a nonzero ideal
sheaf `I` on `X`, the normalized blow-up `π_I : X_I ⟶ X` is a projective morphism. -/
@[mmp "lem_tsr_blow_projective_morphism"]
public theorem isGrothendieckProjective_normalizedBlowUp
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (hX : IsVariety k f)
    (I : X.IdealSheafData) (hI₀ : I ≠ ⊥)
    (hI : ∀ U : (blowUp I).Opens, IsCompact (U : Set (blowUp I)) →
      (irreducibleComponents U).Finite) :
    IsGrothendieckProjective (normalizedBlowUp I hI) := by
  obtain ⟨hV, hP, -, -⟩ :=
    isVariety_blowUp_and_isGrothendieckProjective_blowUpToBase f hX I hI₀
  have : LocallyOfFiniteType (blowUpToBase I ≫ f) := hV.toLocallyOfFiniteType
  have : QuasiCompact (blowUpToBase I ≫ f) := hV.toQuasiCompact
  have hfin : IsFinite (Stacks.AlgebraicGeometry.Normalization.normalization (blowUp I) hI) :=
    (normalization_structure_of_locallyOfFiniteType k (blowUpToBase I ≫ f) hI).2.1
  have hν := isGrothendieckProjective_permanence.1 _ hfin
  have : IsNoetherian (Spec (CommRingCat.of k)) :=
    isNoetherian_Spec.mpr (inferInstanceAs (IsNoetherianRing k))
  have : LocallyOfFiniteType f := hX.toLocallyOfFiniteType
  have : QuasiCompact f := hX.toQuasiCompact
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := {}
  exact isGrothendieckProjective_permanence.2.2.2.1 _ _ hν hP

end MMP
