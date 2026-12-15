module
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepTargetNormalProjective

/-!
# Steps of the minimal model program have projective targets

Let `π : X ⟶ U` be a morphism of normal projective varieties, `(X, Δ)` a log canonical pair with
canonical divisor `K`, and `φ : X.RationalMap Y` a step of the `(K + Δ)`-minimal model program over
`U` (`IsMMPStep`), with contraction `f : X ⟶ Z` and projective morphism `fY : Y ⟶ Z`. Then `Y` is
a normal projective variety: it is normal by `IsMMPStep.isNormalVariety`, and projective because
`Z` is a projective variety and `fY` is projective.

## Main results

* `IsMMPStep.isNormalVariety_and_isProjectiveVariety`: if `φ : X.RationalMap Y` is a step of the
  `(K + Δ)`-minimal model program over `U`, then `Y` is a normal projective variety.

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

/-- If `φ : X.RationalMap Y` is a step of the `(K + Δ)`-minimal model program over `π : X ⟶ U`,
with contraction `f : X ⟶ Z` and `fY : Y ⟶ Z`, then `Y` is a normal projective variety. -/
@[mmp "lem_bcv_scaling_step_projective"]
public theorem IsMMPStep.isNormalVariety_and_isProjectiveVariety {π : X ⟶ U} {n : ℕ}
    {K : Divisor X} {Δ : RDivisor X} {R : Set (RelativeNumericalCurveClasses sX π)}
    {f : X ⟶ Z} {πZ : Z ⟶ U} {fY : Y ⟶ Z} {φ : X.RationalMap Y}
    (h : IsMMPStep sX sU sZ sY π n K Δ R f πZ fY φ) :
    IsNormalVariety k sY ∧ MMP.Mori.IsProjectiveVariety k sY := by
  haveI : IsIntegral Y := ((MMP.Mori.isVariety_iff ..).1 h.isNormalVariety.1).1
  exact ⟨h.isNormalVariety, MMP.Mori.IsProjectiveVariety.of_isProjective
    h.isNormalVariety_and_isProjectiveVariety_target.2 h.isGrothendieckProjective h.comp_eq⟩

end MMP.BCHM
