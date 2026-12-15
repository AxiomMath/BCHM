module
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.ProjectiveSchemes
public import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.QuasiProjectiveCategoryClosure
public import StacksFrontier.AlgebraicGeometry.QuasiProjectiveFieldDescent.Basic

/-!
# Varieties projective over a quasi-projective variety

If `sV : V ⟶ Spec k` is a quasi-projective variety over a field `k` and `g : V' ⟶ V` is a
projective morphism from an integral scheme `V'`, the scheme `V'` with structure morphism `g ≫ sV`
is a quasi-projective variety over `k`.

## Main results

* `IsQuasiProjectiveVariety.of_isGrothendieckProjective`: a variety projective over a
  quasi-projective variety is quasi-projective.

## Implementation notes

`V'` is not assumed to be a variety: separatedness and finite type of `V' ⟶ Spec k` follow
from those of `V` and the projectivity of `g`, so only the integrality of `V'` is assumed. The
structure morphism of `V'` is an arbitrary `sV'` with `g ≫ sV = sV'`, so
`IsQuasiProjectiveVariety.of_isGrothendieckProjective` applies directly to a variety with a given
structure morphism.

## References

* [Stacks, Tag 01VV], [Stacks, Tag 01W8]
* [BCHM10, §3.1]
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace MMP.Mori

/-- **A variety projective over a quasi-projective variety is quasi-projective.** If
`sV : V ⟶ Spec k` is a quasi-projective variety and `g : V' ⟶ V` is a projective morphism from an
integral scheme `V'`, then `V'` with structure morphism `sV' = g ≫ sV` is a quasi-projective
variety. -/
@[mmp "lem_bmn_stacks_projective_over_qp"]
public theorem IsQuasiProjectiveVariety.of_isGrothendieckProjective {k : Type u} [Field k]
    {V V' : Scheme.{u}} {sV : V ⟶ Spec (.of k)} {sV' : V' ⟶ Spec (.of k)}
    (hV : IsQuasiProjectiveVariety k sV) [IsIntegral V'] {g : V' ⟶ V}
    (hg : IsGrothendieckProjective g) (hgs : g ≫ sV = sV') :
    IsQuasiProjectiveVariety k sV' := by
  subst hgs
  obtain ⟨-, hVq⟩ := (isQuasiProjectiveVariety_iff k sV).1 hV
  have hAmple : HasAmpleInvertibleSheaf V :=
    (hasAmpleInvertibleSheaf_iff V).2
      (Stacks.QuasiProjectiveFieldDescent.hasAmpleModule_of_isQuasiProjective_of_isAffine sV hVq)
  have hfm : IsProjectiveMorphism g :=
    (isProjective_iff_isProjectiveMorphism_of_hasAmpleInvertibleSheaf g hAmple).1 hg
  haveI : IsProper g := hg.isProper
  have : IsVariety k sV := hV.toIsVariety
  have : LocallyOfFiniteType g := hg.isProper.toLocallyOfFiniteType
  refine (isQuasiProjectiveVariety_iff k (g ≫ sV)).2 ⟨{ }, ?_⟩
  exact isQuasiProjective_comp_of_exists_isAmple g sV ⟨_, inferInstance,
    Stacks.Ample.isAmple_unitModule_of_isAffine _⟩
    (Stacks.HProjective.isQuasiProjective_of_isHQuasiProjective g hfm.isHQuasiProjective) hVq

end MMP.Mori
