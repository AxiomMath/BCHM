module
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.CentreExistsProper
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepDiscrepancyStrict
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakLcModelComparison
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyExistence
public import MMP.AlgebraicGeometry.Singularities.DivisorOfFunctionFieldTransport
public import MMP.AlgebraicGeometry.Morphisms.Birational.CompHomIso

/-!
# Steps of the minimal model program are isomorphisms at non-klt centres

Let `Δ` be an `ℝ`-divisor on a complex variety `X` that is projective over a base `U`, with
`(X, Δ)` log canonical, and let `φ : X ⤏ Y` be a step of the minimal model program for `K_X + Δ`
over `U` (`IsMMPStep`). If `ν` is a divisor of the function field `ℂ(X) = ℂ(Y)` whose log
discrepancy `a_ℓ(ν, Y, φ_* Δ)` is at most `0`, then the inverse rational map `φ⁻¹ : Y ⤏ X` is an
isomorphism near the generic point of the centre `Center_Y(ν)` of `ν` on `Y`. The non-klt centres
of `(Y, φ_* Δ)` are exactly the centres `Center_Y(ν)` of the divisors `ν` with
`a_ℓ(ν, Y, φ_* Δ) ≤ 0`, so `φ⁻¹` is an isomorphism near the generic point of every non-klt centre
of `(Y, φ_* Δ)`.

Since `(X, Δ)` is log canonical and `X` is projective, `ν` has nonempty centre on `X` and
`a_ℓ(ν, X, Δ) ≥ 0`. If `φ⁻¹` were not an isomorphism near the generic point of `Center_Y(ν)`, the
log discrepancy of `ν` would increase strictly from `(X, Δ)` to `(Y, φ_* Δ)`, giving
`0 ≤ a_ℓ(ν, X, Δ) < a_ℓ(ν, Y, φ_* Δ) ≤ 0`.

## Main results

* `IsMMPStep.isIsoNear_of_isLogDiscrepancy_nonpos`: `φ⁻¹` is an isomorphism near the generic
  point of `Center_Y(ν)` when `a_ℓ(ν, Y, φ_* Δ) ≤ 0`.

## Implementation notes

The inverse `φ⁻¹` is any rational map `ψ : Y ⤏ X` with `Mori.RationalMap.IsInverse φ ψ`.

The divisor `ν` is a valuation of the function field `ℂ(Y)`, which `φ` identifies with `ℂ(X)`; a
non-klt centre of `(Y, φ_* Δ)` is the centre on `Y` of a valuation of `ℂ(Y)`. The hypothesis on
the log discrepancy is that `Flips.IsLogDiscrepancy` holds for `ν` with some value `b ≤ 0`,
computed with an arbitrary canonical divisor `K_Y` of `Y`; over `ℂ` the value does not depend on
the choice of `K_Y`, and `φ_* K_X` is a canonical divisor of `Y`. `Flips.IsLogDiscrepancy` contains
the conditions that `K_Y + φ_* Δ` is `ℝ`-Cartier and that `ν` has nonempty centre on `Y`, so
neither condition is a separate hypothesis.

The centre `Center_Y(ν)` is the centre `Flips.ProperDivisorOver.center` of a divisor `E` over `Y`
realizing `ν`, and `Center_Y(ν)` does not depend on the choice of `E`. A generic point of
`Center_Y(ν)` is any `y` with `IsGenericPoint y Center_Y(ν)`.

All varieties are over `ℂ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.10
-/

open CategoryTheory AlgebraicGeometry
open scoped WithZero

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- If `φ : X ⤏ Y` is a step of the minimal model program for `K + Δ` (`IsMMPStep`), `ψ` is an
inverse rational map of `φ`, the divisor `ν` of the function field of `Y` has log discrepancy
`b ≤ 0` with respect to `K_Y` and `φ_* Δ`, `E` is a divisor over `Y` with valuation `ν`, and `y` is
a generic point of the centre of `E`, then `ψ` is an isomorphism near `y`. -/
@[mmp "lem_bcv_scaling_one_step_centres"]
public theorem IsMMPStep.isIsoNear_of_isLogDiscrepancy_nonpos {X U Z Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)} {sZ : Z ⟶ Spec (.of ℂ)}
    {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    {π : X ⟶ U} {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
    {R : Set (RelativeNumericalCurveClasses sX π)} {f : X ⟶ Z} {πZ : Z ⟶ U} {fY : Y ⟶ Z}
    {φ : X.RationalMap Y} (h : IsMMPStep sX sU sZ sY π n K Δ R f πZ fY φ)
    {ψ : Y.RationalMap X} (hψ : RationalMap.IsInverse φ ψ)
    {KY : Divisor Y} {ν : Valuation Y.functionField ℤᵐ⁰} {b : ℝ}
    (hb : IsLogDiscrepancy sY n KY (RationalMap.transformDivisor φ Δ) ν b) (hb0 : b ≤ 0)
    (E : ProperDivisorOver ℂ sY) (hE : E.valuation = ν)
    {y : Y} (hy : IsGenericPoint y (E.center : Set Y)) :
    RationalMap.IsIsoNear ψ {y} := by
  classical
  by_contra hψy
  have hc := h.isContractionOfExtremalRay
  have hXn : IsNormalVariety ℂ sX := hc.isNormalVariety_source
  have hZn : IsNormalVariety ℂ sZ := hc.isNormalVariety_target
  have hYn : IsNormalVariety ℂ sY := h.isNormalVariety
  have hXv : AlgebraicGeometry.IsVariety ℂ sX := hXn.1
  have hYv : AlgebraicGeometry.IsVariety ℂ sY := hYn.1
  have hZv : AlgebraicGeometry.IsVariety ℂ sZ := hZn.1
  haveI : IsIntegral Z := hZv.toIsIntegral
  haveI : IsNormal Z := hZn.2
  haveI : LocallyOfFiniteType sZ := hZv.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian sZ
  haveI : QuasiCompact sX := hXv.toQuasiCompact
  haveI : QuasiCompact sY := hYv.toQuasiCompact
  haveI : QuasiCompact sZ := hZv.toQuasiCompact
  haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace sZ
  haveI : IsSeparated sX := hXv.toIsSeparated
  haveI : IsSeparated sY := hYv.toIsSeparated
  haveI : IsSeparated sZ := hZv.toIsSeparated
  haveI : IsProper f := hc.isContraction.isProper
  haveI : IsProper fY := h.isGrothendieckProjective.isProper
  have hfs : f ≫ sZ = sX := hc.isContraction.comp_eq
  have hfYs : fY ≫ sZ = sY := h.comp_eq
  have hbc := h.isBirationalContractionOver
  have hπs : π ≫ sU = sX := hc.comp_eq_source
  have hπYs : (fY ≫ πZ) ≫ sU = sY := by
    rw [Category.assoc, hc.comp_eq_target, hfYs]
  have hmod : IsModificationOf f fY φ := by
    rcases h.divisorial_or_flip with ⟨-, -, hmod⟩ | hfl
    · exact hmod
    · exact hfl.isFlip.isModificationOf
  have hover : φ.compHom sY = sX.toRationalMap := by
    rw [← hπYs, ← Scheme.RationalMap.compHom_compHom, hbc.isOver,
      ← Scheme.Hom.toRationalMap_comp, hπs]
  obtain ⟨θ, hθb, hθ, -⟩ :=
    MMP.Flips.IsModificationOf.exists_ringHom_functionField hXn hYn hZv hfs hfYs hmod
  let e : Y.functionField ≃+* X.functionField := RingEquiv.ofBijective θ hθb
  let ν' : Valuation X.functionField ℤᵐ⁰ :=
    ν.comap (e.symm : X.functionField →+* Y.functionField)
  have hνν : ν'.comap θ = ν := by
    refine Valuation.ext fun x => ?_
    simp only [ν', Valuation.comap_apply]
    exact congrArg ν (e.symm_apply_apply x)
  have hdiv : IsDivisorOfFunctionField ℂ sX ν' :=
    (hE ▸ E.isDivisorOfFunctionField).comap_ringEquiv e
      (MMP.Flips.RationalMap.map_algebraMap_of_compHom_eq hover θ hθ)
  have hXproj := h.isProjectiveVariety_source
  have hcen : HasNonemptyCenter ℂ sX ν' :=
    IsDivisorOfFunctionField.hasNonemptyCenter (haveI := hXproj; inferInstance) hdiv
  obtain ⟨-, hK, hKD, hlc⟩ := (isLogCanonical_iff_logDiscrepancy sX n K Δ).1 h.isLogCanonical
  obtain ⟨-, D, hD⟩ := id hcen
  obtain ⟨a, ha⟩ := MMP.Flips.exists_isLogDiscrepancy_of_isCanonicalDivisor hXn hK hKD D
  rw [hD] at ha
  have ha0 : 0 ≤ a := hlc ν' hcen a ha
  have hb' : IsLogDiscrepancy sY n KY (RationalMap.transformDivisor φ Δ) (ν'.comap θ) b := by
    rwa [hνν]
  have hlt :=
    h.lt_of_isLogDiscrepancy_of_not_isIsoNear hψ θ hθ E (hE.trans hνν.symm) hy hψy ha hb'
  linarith

end MMP.BCHM
