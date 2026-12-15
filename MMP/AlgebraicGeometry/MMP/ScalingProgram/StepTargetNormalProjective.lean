module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.Step
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective

/-!
# Normality and projectivity of the target of a step of the minimal model program

A step of the log minimal model program, in the sense of `BCHM.IsMMPStep`, is relative to a
projective base variety and contracts an extremal ray of the cone of curves of a variety. The
target of the contraction is a normal projective variety: it is normal as the target of a
contraction of an extremal ray, and it is projective because its structure morphism to the
projective base variety is projective.

## Main results

* `BCHM.IsMMPStep.isNormalVariety_and_isProjectiveVariety_target`: the target of the
  contraction of a step of the log minimal model program is a normal projective variety.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori

variable {k : Type u} [Field k] {X U Z Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  {sU : U ⟶ Spec (.of k)} {sZ : Z ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
  [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]

/-- If `IsMMPStep sX sU sZ sY π n K Δ R f πZ fY φ` holds, then the target `Z` of the contraction
`f : X ⟶ Z` is a normal projective variety over `k`. -/
@[mmp "lem_bcv_scaling_step_base_projective"]
public theorem IsMMPStep.isNormalVariety_and_isProjectiveVariety_target {π : X ⟶ U} {n : ℕ}
    {K : Divisor X} {Δ : RDivisor X} {R : Set (RelativeNumericalCurveClasses sX π)}
    {f : X ⟶ Z} {πZ : Z ⟶ U} {fY : Y ⟶ Z} {φ : X.RationalMap Y}
    (h : IsMMPStep sX sU sZ sY π n K Δ R f πZ fY φ) :
    IsNormalVariety k sZ ∧ MMP.Mori.IsProjectiveVariety k sZ := by
  have hZ := h.isContractionOfExtremalRay.isNormalVariety_target
  haveI : IsIntegral Z := ((MMP.Mori.isVariety_iff ..).1 hZ.1).1
  exact ⟨hZ, MMP.Mori.IsProjectiveVariety.of_isProjective h.isProjectiveVariety_base
    h.isContractionOfExtremalRay.isGrothendieckProjective_target
    h.isContractionOfExtremalRay.comp_eq_target⟩

end MMP.BCHM
