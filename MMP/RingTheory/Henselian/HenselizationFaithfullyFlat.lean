module
public import Mathlib
public import MMP.Attr
public import MMP.RingTheory.Henselian.ArtinApproximation

/-!
# The henselization of a local ring is faithfully flat

Let $R$ be a local ring and $R \to R^h$ its henselization: a henselian local $R$-algebra which is a
filtered colimit of étale $R$-algebras, with the same residue field as $R$. Then $R^h$ is a
faithfully flat $R$-algebra: $R \to R^h$ is a flat local homomorphism of local rings, and a flat
local homomorphism of local rings is faithfully flat.

## Main results

* `faithfullyFlat_henselization`: a henselization $R^h$ of a local ring $R$ is a faithfully flat
  $R$-module.

## Implementation notes

A henselization is not fixed as a construction: the result holds for every local $R$-algebra $R^h$
satisfying the characterising properties of a henselization of $R$ relative to its residue field.

## References

* [The Stacks Project, Tag 07QM](https://stacks.math.columbia.edu/tag/07QM)
-/

namespace MMP

/-- A henselization `Rh` of a local ring `R` is faithfully flat over `R`. -/
@[mmp "lem_tzn1_qt_henselization_flat"]
public theorem faithfullyFlat_henselization {R : Type*} [CommRing R] [IsLocalRing R]
    {Rh : Type*} [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    [IsLocalRing.IsHenselization R (IsLocalRing.ResidueField R) Rh] :
    Module.FaithfullyFlat R Rh := by
  exact IsLocalRing.IsHenselization.faithfullyFlat (L := IsLocalRing.ResidueField R)

end MMP
