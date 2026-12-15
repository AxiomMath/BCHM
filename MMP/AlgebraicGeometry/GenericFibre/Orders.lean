module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.GenericFibre.PrimeDivisors
public import MMP.AlgebraicGeometry.GenericFibre.LocalRings
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
public import MMP.AlgebraicGeometry.Divisor.Canonical.Compatible

/-!
# Orders of vanishing along prime divisors of the generic fibre

Let `π : X ⟶ U` be a morphism from a normal integral scheme to an integral scheme with generic
point `η`, and let `j : X_η ⟶ X` be the projection from the generic fibre. The function fields of
`X_η` and `X` are identified through `j`. For a prime divisor `P'` of `X_η` and a prime divisor `P`
of `X` whose generic point is `j(ξ_{P'})`, the stalk map `𝒪_{X,ξ_P} ⟶ 𝒪_{X_η,ξ_{P'}}` is an
isomorphism of discrete valuation rings compatible with this identification, so the orders of
vanishing along `P'` and along `P` agree on every nonzero rational function.

## Main results

* `Mori.PrimeDivisor.ord_map_fiberι_genericPoint`: for a nonzero rational function `φ` of `X`,
  `ord_{P'}(φ) = ord_P(φ)`.

## Implementation notes

In [BCHM] the morphism is a dominant projective morphism from a normal complex variety to a
variety. Here `X` is only assumed to be a locally Noetherian normal integral scheme and `U` to be
integral; projectivity and the base field play no role. That the generic fibre is integral,
locally Noetherian and normal, and that `j` is dominant, are taken as instance arguments. A
rational function `φ` of `X` is regarded as one of `X_η` through
`rationalFunctionsEquivFunctionField` and `functionFieldMap j`. The prime divisor `P` is described
by its generic point.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.PrimeDivisor

/-- Let `j : X_η ⟶ X` be the projection from the generic fibre of `π : X ⟶ U`. If the prime
divisor `P` of `X` has generic point `j(ξ_{P'})` for a prime divisor `P'` of `X_η`, then the order
of vanishing along `P'` of a nonzero rational function `φ` of `X`, viewed on `X_η` through `j`, is
the order of vanishing of `φ` along `P`. -/
@[mmp "lem_bpr_generic_fibre_orders"]
public theorem ord_map_fiberι_genericPoint {X U : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral U] (π : X ⟶ U)
    [IsIntegral (π.fiber (_root_.genericPoint U))]
    [IsLocallyNoetherian (π.fiber (_root_.genericPoint U))]
    [IsNormal (π.fiber (_root_.genericPoint U))] [IsDominant (π.fiberι (_root_.genericPoint U))]
    (P' : PrimeDivisor (π.fiber (_root_.genericPoint U))) (P : PrimeDivisor X)
    (hP : P.genericPoint = π.fiberι (_root_.genericPoint U) P'.genericPoint)
    (φ : (RationalFunctions X)ˣ) :
    P'.ord (Units.map
      ((rationalFunctionsEquivFunctionField (π.fiber (_root_.genericPoint U))).symm.toRingHom.comp
        ((functionFieldMap (π.fiberι (_root_.genericPoint U))).comp
          (rationalFunctionsEquivFunctionField X).toRingHom)).toMonoidHom φ) = P.ord φ := by
  haveI : IsIso ((π.fiberι (_root_.genericPoint U)).stalkMap P'.genericPoint) :=
    Scheme.Hom.isIso_stalkMap_fiberι_genericPoint π _
  rw [Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField' P',
    Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField' P]
  have h := MMP.Positivity.ord_functionFieldMap_of_isIso (π.fiberι (_root_.genericPoint U)) P' P
    hP.symm (rationalFunctionsEquivFunctionField X φ)
  simpa using h

end MMP.Mori.PrimeDivisor
