module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContraction
public import MMP.AlgebraicGeometry.Resolution.BlowupExceptionalAmple

/-!
# A proper birational morphism with exceptional set of codimension two is small

A proper birational morphism `φ : Y ⟶ Z` of normal varieties over a field `k` is small in the sense
of `Flips.IsSmall` as soon as its exceptional set `Flips.exceptionalCloseds φ`, the set of points
of `Y` having no open neighbourhood on which `φ` is an open immersion, has codimension at least two
in `Y`. Smallness means `𝒪_Z = φ_* 𝒪_Y`, `dim Y = dim Z`, and `φ` is an isomorphism off closed
subsets of codimension `≥ 2` of `Y` and of `Z`.

## Main results

* `Flips.isSmall_of_two_le_closedsCodimension_exceptionalCloseds`: a proper birational morphism of
  normal varieties whose exceptional set has codimension `≥ 2` is a small birational contraction.

## Implementation notes

Birkar, Cascini, Hacon and McKernan work over `ℂ`, while
`Flips.isSmall_of_two_le_closedsCodimension_exceptionalCloseds` holds over an arbitrary field `k`.
Over any field, Zariski's main theorem gives `𝒪_Z = φ_* 𝒪_Y` for a proper birational morphism onto
a normal variety (`Mori.isIso_app_of_isProper_of_isBirationalMorphism`), and birational varieties
have equal dimension (`Intersection.topologicalKrullDim_eq_of_isBirationalMorphism`).

## References

* [C. Birkar, P. Cascini, C. D. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, J. Amer. Math. Soc. 23 (2010)](https://arxiv.org/abs/math/0610203)
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

/-- A proper birational morphism `φ : Y ⟶ Z` of normal varieties over `k` whose exceptional set
`exceptionalCloseds φ` has codimension at least two in `Y` is a small birational contraction. -/
@[mmp "lem_bqp_small_of_codim_two"]
public theorem isSmall_of_two_le_closedsCodimension_exceptionalCloseds {k : Type u} [Field k]
    {Y Z : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} {sZ : Z ⟶ Spec (.of k)}
    (hY : Mori.IsNormalVariety k sY) (hZ : Mori.IsNormalVariety k sZ) {φ : Y ⟶ Z}
    (hφ : φ ≫ sZ = sY) [IsProper φ] (hb : Mori.IsBirationalMorphism φ)
    (h2 : 2 ≤ Mori.closedsCodimension (exceptionalCloseds φ)) :
    IsSmall k sZ sY φ := by
  haveI : IsNormal Z := hZ.2
  haveI := hY.1
  haveI := hZ.1
  subst hφ
  have hbc : IsBirationalContraction k sZ (φ ≫ sZ) φ :=
    { isVariety_target := hZ.1
      isVariety_source := hY.1
      comp_eq := rfl
      isProper := inferInstance
      isIso_app := Mori.isIso_app_of_isProper_of_isBirationalMorphism (φ ≫ sZ) sZ hY.1 hZ φ hb
      dim_eq := (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sZ (φ ≫ sZ)
        hb).symm }
  exact (isSmall_iff_two_le_closedsCodimension_exceptionalSet hbc).mpr h2

end MMP.Flips
