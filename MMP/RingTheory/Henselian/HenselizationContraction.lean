module
public import MMP.RingTheory.Henselian.FaithfullyFlatOfIsHenselization

/-!
# Ideals of a local ring are contracted from its henselization

Let `R` be a local ring and `R → Rh` a henselization. For every ideal `I` of `R`, the contraction
of the extended ideal `I Rh` to `R` is `I` itself, i.e. `I Rh ∩ R = I`. This follows from the
faithful flatness of `Rh` over `R`.

## Main results

* `comap_map_eq_self_of_isHenselization`: for a henselization `Rh` of a local ring `R` and an
  ideal `I` of `R`, `(I.map (algebraMap R Rh)).comap (algebraMap R Rh) = I`.

## Implementation notes

* A henselization of `R` is a local `R`-algebra `Rh` with
  `IsLocalRing.IsHenselization R (IsLocalRing.ResidueField R) Rh`.
* The intersection `I Rh ∩ R` is expressed as the preimage `Ideal.comap` of the extended ideal
  `Ideal.map` under the structure map.

## References

* [Stacks Project, Tag 07QM](https://stacks.math.columbia.edu/tag/07QM)
-/

namespace MMP

/-- For a henselization `Rh` of a local ring `R`, every ideal `I` of `R` satisfies
`I Rh ∩ R = I`. -/
@[mmp "lem_tzn1_qt_henselization_contraction"]
public theorem comap_map_eq_self_of_isHenselization {R : Type*} [CommRing R] [IsLocalRing R]
    {Rh : Type*} [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    [IsLocalRing.IsHenselization R (IsLocalRing.ResidueField R) Rh] (I : Ideal R) :
    (I.map (algebraMap R Rh)).comap (algebraMap R Rh) = I := by
  haveI := MMP.faithfullyFlat_of_isHenselization (R := R) (Rh := Rh)
  exact Ideal.comap_map_eq_self_of_faithfullyFlat I

end MMP
