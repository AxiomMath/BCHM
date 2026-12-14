module
public import MMP.Attr
public import StacksFrontier.RingTheory.Henselian.Henselization.Defs

/-!
# The henselization of a local ring is faithfully flat

Let `R` be a local ring and `R → Rʰ` a henselization: `Rʰ` is a henselian local ring which is a
filtered colimit of étale `R`-algebras and whose residue field is the residue field of `R`. Then
`Rʰ` is a faithfully flat `R`-algebra. Flatness holds because a filtered colimit of flat
`R`-algebras is flat; since `R → Rʰ` is moreover a local homomorphism of local rings, a flat local
homomorphism is faithfully flat.

## Main results

* `faithfullyFlat_of_isHenselization`: a henselization `Rʰ` of a local ring `R` is a faithfully
  flat `R`-module.

## Implementation notes

* A henselization of `R` is a local `R`-algebra `Rʰ` with
  `IsLocalRing.IsHenselization R (IsLocalRing.ResidueField R) Rʰ`, the residue field of `Rʰ` being
  identified with that of `R`.

## References

* [Stacks Project, Tag 07QM](https://stacks.math.columbia.edu/tag/07QM)
-/

namespace MMP

/-- A henselization `Rʰ` of a local ring `R` is faithfully flat over `R`. -/
@[mmp "lem_tzn1_cb_henselization_flat"]
public theorem faithfullyFlat_of_isHenselization {R : Type*} [CommRing R] [IsLocalRing R]
    {Rh : Type*} [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    [IsLocalRing.IsHenselization R (IsLocalRing.ResidueField R) Rh] :
    Module.FaithfullyFlat R Rh :=
  IsLocalRing.IsHenselization.faithfullyFlat (L := IsLocalRing.ResidueField R)

end MMP
