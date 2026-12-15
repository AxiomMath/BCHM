module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.DeRham.RationalForms.FormDivisor
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardCoefficient
public import MMP.AlgebraicGeometry.Morphisms.Birational.DivisorLocalRingImage
public import MMP.AlgebraicGeometry.Divisor.Canonical.OrdFormLocalRing
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties

/-!
# Canonical divisors under a birational contraction

Let `π : X ⟶ U` and `π_Y : Y ⟶ U` be projective morphisms of normal varieties over a field `k`,
and `φ : X ⤏ Y` a birational contraction over `U`. The birational map `φ` identifies the function
fields, `θ : k(Y) ≅ k(X)`, and through it a rational `n`-form `ω` on `X` is a rational `n`-form
on `Y`. Then `φ_* div_X(ω) = div_Y(ω)`. Indeed every prime divisor `Q` of `Y` is `φ_* P` for a
prime divisor `P` of `X`, the coefficient of `φ_* div_X(ω)` along `Q` is `ord_P(ω)`, and `θ` maps
`𝒪_{Y,Q}` onto `𝒪_{X,P}`; as the order of a form along a prime divisor only depends on its local
ring inside the function field, `ord_P(ω) = ord_Q(ω)`.

## Main results

* `BCHM.RationalMap.IsBirationalContractionOver.transformDivisor_formDivisor`:
  `φ_* div_X(ω) = div_Y(ω)`.

## Implementation notes

The identification of function fields is a ring map `θ : k(Y) → k(X)` inducing `φ` at the
generic points, `Spec k(X) ⟶ Spec k(Y) ⟶ Y` being `φ` on `Spec k(X)`; it is `k`-linear. The form
`ω` on `X`, regarded on `Y`, is the rational `n`-form `ω_Y` on `Y` whose image under the map
`Ω^n_{k(Y)/k} → Ω^n_{k(X)/k}` induced by `θ` is `ω`. The divisor of a form is
`Mori.formDivisor`, the push-forward `Mori.RationalMap.transformDivisor`.

[BCHM] takes `ω ≠ 0` and `n = dim X`; the identity holds for every form of every degree (both
sides vanish for `ω = 0`), so these hypotheses are omitted. [BCHM] works over `ℂ`; any base field
will do.

## References

* [C. Birkar, P. Cascini, C. Hacon and J. McKernan, *Existence of minimal models for varieties
  of log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap.IsBirationalContractionOver

open MMP.Mori

/-- The push-forward of divisors commutes with the change of coefficients `ℤ → ℝ`. -/
private theorem transformDivisor_toRDivisor' {X' Y' : Scheme.{u}} (φ : X'.RationalMap Y')
    (D : Divisor X') :
    Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor D) =
      Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ D) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D D' h h' => simp only [map_add, h, h']
  | single P r =>
    have h1 : ∀ (Z : Scheme.{u}) (Q : Mori.PrimeDivisor Z),
        Divisor.toRDivisor (Finsupp.single Q r) = Finsupp.single Q (r : ℝ) := fun Z Q => by
      rw [Divisor.toRDivisor]
      rw [DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
      exact Finsupp.mapRange_single
    rw [h1, Mori.RationalMap.transformDivisor_single, Mori.RationalMap.transformDivisor_single]
    rcases Mori.RationalMap.transformPrimeDivisor φ P with _ | Q
    · exact (map_zero Divisor.toRDivisor).symm
    · exact (h1 Y' Q).symm

/-- **Canonical divisors under a birational contraction.** Let `φ : X ⤏ Y` be a birational
contraction over `U` of normal varieties over `k`, let `θ : k(Y) → k(X)` be the `k`-linear map of
function fields inducing `φ`, and let `ω` be a rational `n`-form on `X`, regarded as the rational
`n`-form `ω_Y` on `Y` with `θ_* ω_Y = ω`. Then `φ_* div_X(ω) = div_Y(ω_Y)`. -/
@[mmp "lem_bcv_model_canonical_pushforward"]
public theorem transformDivisor_formDivisor
    {k : Type u} [Field k] {X Y U : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    (hX : IsNormalVariety k sX) (hY : IsNormalVariety k sY)
    {π : X ⟶ U} {πY : Y ⟶ U} {φ : X.RationalMap Y}
    (hφ : IsBirationalContractionOver π πY φ)
    (θ : Y.functionField →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) = φ.fromFunctionField)
    (hθk : letI := functionFieldAlgebra sX; letI := functionFieldAlgebra sY
      θ.comp (algebraMap k Y.functionField) = algebraMap k X.functionField)
    {n : ℕ} (ω : RationalTopForms sX n) (ωY : RationalTopForms sY n)
    (hω : letI := functionFieldAlgebra sX; letI := functionFieldAlgebra sY; letI := θ.toAlgebra
      haveI : IsScalarTower k Y.functionField X.functionField := .of_algebraMap_eq' hθk.symm
      topFormsMap k Y.functionField X.functionField n ωY = ω) :
    Mori.RationalMap.transformDivisor φ (formDivisor sX ω) = formDivisor sY ωY := by
  classical
  haveI : IsNormal X := hX.2
  haveI : IsNormal Y := hY.2
  haveI : IsSeparated (Y ↘ ⊤_ Scheme) := by
    have := hY.1
    rw [show (Y ↘ ⊤_ Scheme) = sY ≫ (Spec (.of k) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  haveI : IsReduced X := inferInstance
  refine Finsupp.ext fun Q => ?_
  obtain ⟨P, hPQ⟩ : ∃ P, Mori.RationalMap.transformPrimeDivisor φ P = some Q := by
    by_contra hcon
    exact hφ.not_isInverseExceptional Q fun P hP => hcon ⟨P, hP⟩
  have hcoe := hφ.coeff_transformDivisor hX.1 hY hPQ (Divisor.toRDivisor (formDivisor sX ω))
  rw [transformDivisor_toRDivisor', Divisor.coeff_toRDivisor, Divisor.coeff_toRDivisor] at hcoe
  have hcoe' : (Mori.RationalMap.transformDivisor φ (formDivisor sX ω)).coeff Q =
      (formDivisor sX ω).coeff P := by exact_mod_cast hcoe
  obtain ⟨hdef, -⟩ := Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mp hPQ
  obtain ⟨g', hg'P, hg'⟩ := Mori.RationalMap.definedAt_iff.mp hdef
  have hη := MMP.Flips.genericPoint_eq_of_transformPrimeDivisor_eq_some hPQ g' hg' hg'P
  have hrange := Mori.RationalMap.IsBirational.map_range_algebraMap_localRing_eq
    hφ.isBirational θ hθ ⟨g', hg', hg'P, hη.symm⟩
  change (Mori.RationalMap.transformDivisor φ (formDivisor sX ω)).coeff Q =
    Q.ordForm (ωY.toPluriForms sY)
  rw [hcoe']
  exact PrimeDivisor.ordForm_toPluriForms_eq_of_map_range_eq θ hθk hrange ω ωY hω

end MMP.BCHM.RationalMap.IsBirationalContractionOver
