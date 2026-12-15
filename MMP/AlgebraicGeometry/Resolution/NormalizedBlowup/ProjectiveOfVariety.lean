module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.Defs
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.Projective

/-!
# Normalized blow-ups of varieties are projective

Let $X$ be a variety over a field $k$ and $0 \neq I \subseteq \mathcal{O}_X$ an ideal sheaf. The
normalized blow-up $\pi_I \colon X_I \to X$, the normalization of the blow-up $\mathrm{Bl}_I X$
followed by the blow-up morphism $\mathrm{Bl}_I X \to X$, is a projective morphism.

## Main results

* `isGrothendieckProjective_normalizedBlowUp_of_isVariety`: $\pi_I$ is projective.

## Implementation notes

Projectivity of $\pi_I$ does not use normality of $X$, so $X$ is not assumed normal. An
`AlgebraicGeometry.Scheme.IdealSheafData` on the Noetherian scheme $X$ is coherent, so no coherence
hypothesis is imposed. `normalizedBlowUp` is defined under the hypothesis that every quasi-compact
open of $\mathrm{Bl}_I X$ has finitely many irreducible components; this holds for a variety $X$,
since then $\mathrm{Bl}_I X$ is Noetherian.

## References

* [Stacks, Tag 035E], [Stacks, Tag 01W8]
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP

/-- **The normalized blow-up of a variety is projective.** For a variety `f : X ⟶ Spec k` and a
nonzero ideal sheaf `I` on `X`, the normalized blow-up `π_I : X_I ⟶ X` is a projective
morphism. -/
@[mmp "lem_tsr_ak_normalized_blowup_projective"]
public theorem isGrothendieckProjective_normalizedBlowUp_of_isVariety
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsVariety k f]
    (I : X.IdealSheafData) (hI₀ : I ≠ ⊥)
    (hI : ∀ U : (blowUp I).Opens, IsCompact (U : Set (blowUp I)) →
      (irreducibleComponents U).Finite) :
    IsGrothendieckProjective (normalizedBlowUp I hI) := by
  exact isGrothendieckProjective_normalizedBlowUp f ‹IsVariety k f› I hI₀ hI

end MMP
