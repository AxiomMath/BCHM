module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.Defs
public import MMP.AlgebraicGeometry.Resolution.Blowup.VarietyBasic
public import MMP.AlgebraicGeometry.Morphisms.Birational.NormalizationFinite

/-!
# Normalized blow-ups of normal schemes are isomorphisms off their centres

Let $X$ be a normal scheme, let $I$ be an ideal sheaf on $X$, and let the centre $V(I)$ be the
vanishing locus of $I$. Write $\mathrm{Bl}_I X → X$ for the blow-up of $X$ along $I$
(`AlgebraicGeometry.blowUpToBase`) and $π_I : X_I → X$ for the normalized blow-up of $X$ along $I$
(`normalizedBlowUp`), the composite of the normalization of $\mathrm{Bl}_I X$ with
$\mathrm{Bl}_I X → X$. The morphism $π_I$ restricts to an isomorphism
$π_I^{-1}(X ∖ V(I)) → X ∖ V(I)$.

## Main results

* `isIso_normalizedBlowUp_restrict_compl_support`: the restriction of the normalized blow-up over
  $X ∖ V(I)$ is an isomorphism.

## Implementation notes

`normalizedBlowUp I hI` takes as an argument a proof `hI` that every quasi-compact open of
$\mathrm{Bl}_I X$ has finitely many irreducible components, as required to define
`Stacks.AlgebraicGeometry.Normalization.normalization` of $\mathrm{Bl}_I X$. The open $X ∖ V(I)$
is `I.support.compl`, and the restriction of $π_I$ to $π_I^{-1}(X ∖ V(I))$ is
`normalizedBlowUp I hI ∣_ I.support.compl` (`AlgebraicGeometry.morphismRestrict`). The theorem
holds for every normal scheme $X$ and every ideal sheaf $I$ on $X$, with no hypothesis that $X$ is
a variety or that $I$ is coherent or nonzero. For $I = ⊥$ the open $X ∖ V(I)$ is empty and the
restriction is trivially an isomorphism.

## References

* [Stacks Project, Tag 035E](https://stacks.math.columbia.edu/tag/035E)
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP

/-- A scheme with an open immersion into a normal scheme is normal. -/
private theorem isNormal_of_isOpenImmersion_aux {A B : Scheme.{u}} [IsNormal B] (f : A ⟶ B)
    [IsOpenImmersion f] : IsNormal A := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · haveI := IsNormal.stalk_isDomain (X := B) (f x)
    haveI : IsIso (f.stalkMap x) := IsOpenImmersion.instIsIsoCommRingCatStalkMap f x
    exact (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv.symm.toMulEquiv.isDomain _
  · haveI := IsNormal.stalk_normal (X := B) (f x)
    haveI : IsIso (f.stalkMap x) := IsOpenImmersion.instIsIsoCommRingCatStalkMap f x
    exact (IsIntegrallyClosed.of_equiv (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv)

/-- Let `X` be a normal scheme and `I` an ideal sheaf on `X`. Then the restriction
`normalizedBlowUp I hI ∣_ I.support.compl` of the normalized blow-up of `X` along `I` over the
complement of the support of `I` is an isomorphism. -/
@[mmp "lem_tsr_ak_normalized_blowup_iso_off_centre"]
public theorem isIso_normalizedBlowUp_restrict_compl_support {X : Scheme.{u}} [IsNormal X]
    (I : X.IdealSheafData)
    (hI : ∀ U : (blowUp I).Opens, IsCompact (U : Set (blowUp I)) →
      (irreducibleComponents U).Finite) :
    IsIso (normalizedBlowUp I hI ∣_ I.support.compl) := by
  haveI hμ : IsIso (blowUpToBase I ∣_ I.support.compl) :=
    isIso_blowUpToBase_restrict_compl_support I
  haveI : IsNormal ((blowUpToBase I ⁻¹ᵁ I.support.compl : (blowUp I).Opens) : Scheme) :=
    isNormal_of_isOpenImmersion_aux (blowUpToBase I ∣_ I.support.compl)
  have hν : IsIso (Stacks.AlgebraicGeometry.Normalization.normalization (blowUp I) hI ∣_
      (blowUpToBase I ⁻¹ᵁ I.support.compl)) :=
    Scheme.isIso_normalization_restrict_of_isNormal _ hI _ inferInstance
  show IsIso ((Stacks.AlgebraicGeometry.Normalization.normalization (blowUp I) hI ≫
    blowUpToBase I) ∣_ I.support.compl)
  rw [morphismRestrict_comp]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ hν hμ

end MMP

end
