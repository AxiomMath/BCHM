module

public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Intersection.ConeOfCurves.Relative
public import MMP.AlgebraicGeometry.MMP.Contraction.Defs

/-!
# Contractions of extremal rays over a base

Let `π : X ⟶ U` be a projective morphism of normal varieties over a field `k` and `R` an extremal
ray of the relative cone of curves `NE(X/U)`. A *contraction of `R`* is a contraction
`f : X ⟶ Z` onto a normal variety `Z` (so `f` is proper and `𝒪_Z ⟶ f_* 𝒪_X` is an isomorphism)
together with a projective morphism `π_Z : Z ⟶ U` such that `π_Z ∘ f = π`, `f` is projective,
and an irreducible curve `C ⊆ X` with `π(C)` a point is mapped to a point by `f` if and only if
its class `[C] ∈ N₁(X/U)` lies in `R`.

## Main definitions

* `BCHM.IsContractionOfExtremalRay`: `(f, π_Z)` is a contraction of the extremal ray `R` of
  `NE(X/U)`.

## Implementation notes

The relative cone of curves is `Mori.relativeClosedConeOfCurves`, a closed cone in the space
`Mori.RelativeNumericalCurveClasses` of relative curve classes, and extremal rays are
`Mori.IsExtremalRay`. Projectivity is `IsGrothendieckProjective`. The standing hypotheses on `π`
and `R` (normality of `X` and `U`, projectivity of `π`, and that `R` is an extremal ray) are fields
of the predicate, so that it records the whole situation. All morphisms are morphisms of
`k`-varieties: `π` and `π_Z` commute with the structure morphisms to `Spec k`.

The base field is an arbitrary field `k`; [BCHM] works over `k = ℂ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

variable (k : Type u) [Field k] {X U Z : Scheme.{u}} (sX : X ⟶ Spec (.of k))
  (sU : U ⟶ Spec (.of k)) (sZ : Z ⟶ Spec (.of k))

/-- Let `π : X ⟶ U` be a projective morphism of normal varieties and `R` an extremal ray of
`NE(X/U)`. The pair `(f, π_Z)` is a *contraction of `R`* if `f : X ⟶ Z` is a contraction onto a
normal variety `Z`, `π_Z : Z ⟶ U` is projective with `π_Z ∘ f = π`, `f` is projective, and a
curve `C ⊆ X` with `π(C)` a point is mapped to a point by `f` if and only if `[C] ∈ R`. -/
@[mmp "def_voc_extremal_contraction"]
public structure IsContractionOfExtremalRay (π : X ⟶ U)
    (R : Set (RelativeNumericalCurveClasses sX π)) (f : X ⟶ Z) (πZ : Z ⟶ U) : Prop where
  /-- `X` is a normal variety. -/
  isNormalVariety_source : IsNormalVariety k sX
  /-- `U` is a normal variety. -/
  isNormalVariety_base : IsNormalVariety k sU
  /-- `π` is a morphism of `k`-varieties. -/
  comp_eq_source : π ≫ sU = sX
  /-- `π : X ⟶ U` is projective. -/
  isGrothendieckProjective_source : IsGrothendieckProjective π
  /-- `R` is an extremal ray of `NE(X/U)`. -/
  isExtremalRay :
    IsExtremalRay ℝ (relativeClosedConeOfCurves sX π : Set (RelativeNumericalCurveClasses sX π)) R
  /-- `f : X ⟶ Z` is a contraction. -/
  isContraction : IsContraction k sZ sX f
  /-- `Z` is a normal variety. -/
  isNormalVariety_target : IsNormalVariety k sZ
  /-- `π_Z` is a morphism of `k`-varieties. -/
  comp_eq_target : πZ ≫ sU = sZ
  /-- `π_Z : Z ⟶ U` is projective. -/
  isGrothendieckProjective_target : IsGrothendieckProjective πZ
  /-- `π_Z ∘ f = π`. -/
  comp_eq : f ≫ πZ = π
  /-- `f` is projective. -/
  isGrothendieckProjective : IsGrothendieckProjective f
  /-- A curve `C ⊆ X` with `π(C)` a point is mapped to a point by `f` if and only if its class
  lies in `R`. -/
  isContractedBy_iff : ∀ (C : ProperCurve sX) (hC : C.IsContractedBy π),
    C.IsContractedBy f ↔ C.relativeClass π hC ∈ R

end MMP.BCHM
