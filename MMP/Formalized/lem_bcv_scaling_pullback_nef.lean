module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyDefs
public import MMP.AlgebraicGeometry.MMP.MinimalModel.NefWeakModelStep

/-!
# Pull-backs of relatively nef divisors

Let `πY : Y ⟶ U` and `πZ : Z ⟶ U` be morphisms and `h : Y ⟶ Z` a proper morphism over `U` of
normal varieties over a field `k`. If `G` is an `ℝ`-Cartier divisor on `Z` which is `πZ`-nef, then
its pull-back `h^*G` is `πY`-nef. Indeed, write `G = ∑ r_j L_j` with `L_j` Cartier, so that
`h^*G = ∑ r_j h^*L_j`, and let `C ⊆ Y` be a proper curve contracted by `πY`. If `h(C)` is a point,
the projection formula gives `h^*L_j · C = 0`; otherwise `h(C)` is a proper curve contracted by
`πZ` and `h^*G · C = [k(C) : k(h(C))] (G · h(C)) ≥ 0`.

## Main results

* `IsRCartierPullback.isRelativelyNef_of_isRelativelyNef`: the pull-back of a `πZ`-nef
  `ℝ`-Cartier divisor along a proper morphism `h` with `h ≫ πZ = πY` is `πY`-nef.

## Implementation notes

The pull-back `h^*G` is the relation `IsRCartierPullback h G G'`, taken as a hypothesis. Kollár
et al. [KollarFlips] assume `h` dominant, `πY` proper and `πZ` separated. Dominance of `h` is what
makes the pull-back exist, so it is not assumed once `G'` is given; the properness of `πY` and
separatedness of `πZ` make `h` proper, so we assume the properness of `h` directly and nothing
about `πY`, `πZ` or `U`. The varieties `Y`, `Z` are schemes with structure morphisms
`sY : Y ⟶ Spec k` and `sZ : Z ⟶ Spec k` satisfying `h ≫ sZ = sY`; only the hypotheses under
which curves and their intersection numbers are defined are kept.

## References

* [J. Kollár et al., *Flips and abundance for algebraic threefolds*][KollarFlips], 2.15
-/

universe u

open CategoryTheory AlgebraicGeometry

attribute [-instance] AlgebraicGeometry.IsVariety.toIsIntegral

namespace MMP.Flips

open MMP.Mori

/-- **Pull-backs of relatively nef divisors are relatively nef.** Let `πY : Y ⟶ U`,
`πZ : Z ⟶ U` and let `h : Y ⟶ Z` be a proper morphism over `k` with `h ≫ πZ = πY`. If `G` is a
`πZ`-nef `ℝ`-Cartier divisor on `Z` and `G'` is its pull-back `h^*G`, then `G'` is `πY`-nef. -/
@[mmp "lem_bcv_scaling_pullback_nef"]
public theorem IsRCartierPullback.isRelativelyNef_of_isRelativelyNef {k : Type u} [Field k]
    {Y Z U : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    [IsLocallyNoetherian Z] [IsNormal Z] {sY : Y ⟶ Spec (.of k)} {sZ : Z ⟶ Spec (.of k)}
    [QuasiCompact sY] [IsSeparated sZ] [LocallyOfFiniteType sZ] [QuasiCompact sZ]
    {πY : Y ⟶ U} {πZ : Z ⟶ U} {h : Y ⟶ Z} [IsProper h] (hhs : h ≫ sZ = sY)
    (hπ : h ≫ πZ = πY) {G : RDivisor Z} {G' : RDivisor Y} (hG' : IsRCartierPullback h G G')
    (hG : IsRelativelyNef k sZ πZ G) : IsRelativelyNef k sY πY G' := by
  subst hhs hπ
  exact MMP.Fourfold.isRelativelyNef_of_isRCartierPullback (𝟙 U) πZ (h ≫ πZ) h
    (Category.comp_id _) hG hG'

end MMP.Flips
