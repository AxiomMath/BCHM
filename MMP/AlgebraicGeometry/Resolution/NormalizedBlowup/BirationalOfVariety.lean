module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.Defs
public import MMP.AlgebraicGeometry.Morphisms.Birational.RationalMap
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.Birational

/-!
# The normalized blow-up of a variety is a birational morphism

The normalized blow-up of a variety over a field along a non-zero ideal sheaf, that is, the
normalization of the blow-up along the ideal sheaf composed with the blow-up morphism, is a
birational morphism: it is an isomorphism over the dense open complement of the support of the
ideal sheaf.

## Main results

* `isBirationalMorphism_normalizedBlowUp_of_isVariety`: the normalized blow-up of a variety along
  a non-zero ideal sheaf is a birational morphism.

## Implementation notes

Normality of the variety is not assumed, since the statement holds for every variety. Ideal sheaves
are `Scheme.IdealSheafData`, and "non-zero" means different from `⊥`. A variety is locally
noetherian, so every ideal sheaf on it is coherent. The normalization of the blow-up requires every
quasi-compact open of the blow-up to have finitely many irreducible components, and this is taken
as a hypothesis of `normalizedBlowUp`.

## References

* [Stacks Project, Tag 035E](https://stacks.math.columbia.edu/tag/035E)
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP

/-- The normalized blow-up of a variety along a non-zero ideal sheaf is a birational morphism. -/
@[mmp "lem_tsr_ak_normalized_blowup_birational"]
public theorem isBirationalMorphism_normalizedBlowUp_of_isVariety
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsVariety k f]
    (I : X.IdealSheafData) (hI0 : I ≠ ⊥)
    (hI : ∀ U : (blowUp I).Opens, IsCompact (U : Set (blowUp I)) →
      (irreducibleComponents U).Finite) :
    Mori.IsBirationalMorphism (normalizedBlowUp I hI) := by
  exact isBirationalMorphism_normalizedBlowUp f ‹_› I hI0 hI

end MMP

end
