module
public import MMP.Attr
public import MMP.RingTheory.Henselian.HenselizationQuotientResidueField

/-!
# Henselization commutes with quotients by ideals in the maximal ideal

Let $R$ be a local ring with maximal ideal $\mathfrak{m}$, let $R^h$ be a henselization of $R$
and let $I \subseteq \mathfrak{m}$ be an ideal. Then the quotient $R^h / I R^h$, with the
$R / I$-algebra structure induced by $R \to R^h$, is a henselization of the local ring $R / I$.

## Main results

* `isHenselization_quotient_of_le_maximalIdeal`: $R^h / I R^h$ is a henselization of $R / I$.

## Implementation notes

* Being a henselization of $R$ is expressed by the predicate `IsLocalRing.IsHenselization` over
  the residue field `IsLocalRing.ResidueField`, and the conclusion is the same predicate for
  $R / I$ and $R^h / I R^h$; it determines the henselization up to unique isomorphism.
* The two quotients are local because $I \subseteq \mathfrak{m}$ and
  $I R^h \subseteq \mathfrak{m} R^h$, the maximal ideal of $R^h$; these local-ring instances
  are given by `letI` in the statement of `isHenselization_quotient_of_le_maximalIdeal`.

## References

* [Stacks Project, Tag 05WQ](https://stacks.math.columbia.edu/tag/05WQ)
-/

open IsLocalRing

namespace MMP

/-- **Henselization commutes with quotients**. If `Rh` is a henselization of the local ring `R`
and `I ≤ maximalIdeal R`, then `Rh ⧸ I.map (algebraMap R Rh)` is a henselization of `R ⧸ I`. -/
@[mmp "lem_tzn1_qt_henselization_quotient"]
public theorem isHenselization_quotient_of_le_maximalIdeal {R : Type*} [CommRing R]
    [IsLocalRing R] {Rh : Type*} [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    [IsHenselization R (ResidueField R) Rh] {I : Ideal R} (hI : I ≤ maximalIdeal R) :
    letI : IsLocalRing (R ⧸ I) :=
      haveI : Nontrivial (R ⧸ I) :=
        Ideal.Quotient.nontrivial_iff.mpr
          (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hI)
      .of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    letI : IsLocalRing (Rh ⧸ I.map (algebraMap R Rh)) :=
      haveI : Nontrivial (Rh ⧸ I.map (algebraMap R Rh)) :=
        Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal Rh).ne_top
          ((Ideal.map_mono hI).trans
            (IsHenselization.map_maximalIdeal (R := R) (L := ResidueField R)).le))
      .of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    IsHenselization (R ⧸ I) (ResidueField (R ⧸ I)) (Rh ⧸ I.map (algebraMap R Rh)) :=
  MMP.isHenselization_quotient hI

end MMP
