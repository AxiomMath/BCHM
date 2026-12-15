module
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.AffineToricVariety
public import MMP.RingTheory.MonoidAlgebra.MonomialIdeal
public import MMP.AlgebraicGeometry.Singularities.Semismooth.Defs
public import MMP.AlgebraicGeometry.RegularEmbedding.ConesBlowups
public import StacksFrontier.AlgebraicGeometry.Blowup.ReesAlgebra.BlowUp
public import StacksFrontier.AlgebraicGeometry.NormalizationMono.GenericPoints

/-!
# Normalized blow-ups

The *normalized blow-up* of a scheme $X$ along an ideal sheaf $I ⊆ 𝒪_X$ is the composite
$π_I = μ_I ∘ ν_I : X_I → X$ of the blow-up $μ_I : Bl_I X → X$ of $X$ along $I$ with the
normalization $ν_I : X_I → Bl_I X$ of $Bl_I X$.

## Main definitions

* `normalizedBlowUp`: the normalized blow-up $π_I : X_I ⟶ X$ of a scheme $X$ along an ideal sheaf
  $I$. Its source is the scheme $X_I$.

## Implementation notes

The blow-up $Bl_I X$ is `AlgebraicGeometry.blowUp`, with structure morphism
`AlgebraicGeometry.blowUpToBase`. The normalization of a scheme $Y$,
`Stacks.AlgebraicGeometry.Normalization.normalization`, is the normalization of $Y$ in
$⨿_η Spec κ(η)$, taken over the generic points $η$ of the irreducible components of $Y$. It is
defined when every quasi-compact open of $Y$ has finitely many irreducible components, so
`normalizedBlowUp` takes this finiteness condition on $Bl_I X$ as a hypothesis. It holds when
$Bl_I X$ is locally Noetherian, for instance when $X$ is locally Noetherian and $I$ is coherent, so
coherence of $I$ is not assumed separately.

## References

* [Stacks Project, Tag 035E](https://stacks.math.columbia.edu/tag/035E)
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP

/-- The *normalized blow-up* $π_I : X_I ⟶ X$ of a scheme `X` along an ideal sheaf `I`: the
normalization $ν_I : X_I ⟶ Bl_I X$ of the blow-up, followed by the blow-up $μ_I : Bl_I X ⟶ X$. The
normalization needs every quasi-compact open of $Bl_I X$ to have finitely many irreducible
components, which is `hI`. -/
@[mmp "def_tsr_normalized_blowup"]
public noncomputable def normalizedBlowUp {X : Scheme.{u}} (I : X.IdealSheafData)
    (hI : ∀ U : (blowUp I).Opens, IsCompact (U : Set (blowUp I)) →
      (irreducibleComponents U).Finite) :
    Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp I) hI ⟶ X :=
  Stacks.AlgebraicGeometry.Normalization.normalization (blowUp I) hI ≫ blowUpToBase I

end MMP

end
