module
public import MMP.AlgebraicGeometry.GenericFibre.GeometricGenericFibre
public import MMP.AlgebraicGeometry.Geometrically.BaseFieldExtensionOrders
public import MMP.AlgebraicGeometry.GenericFibre.Principal

/-!
# Principal divisors restrict to principal divisors on the geometric generic fibre

Let `π : X ⟶ U` be a morphism from a normal integral Noetherian scheme to an integral scheme,
with generic point `η` of `U`, generic fibre `j : X_η ⟶ X` and Stein field
`K' = Γ(X_η, 𝒪_{X_η})`. Let `K' ⟶ L` be an algebraic extension of fields of characteristic
zero, `Y = X_η ×_{K'} Spec L` the geometric generic fibre and `q : Y ⟶ X_η` the projection.
For a nonzero rational function `φ` on `X`, the two-step restriction `q^♮ j^♮ div_X(φ)` of its
principal divisor is the principal divisor `div_Y(q^* φ)` of the image of `φ` under the maps of
function fields `K(X) ⟶ K(X_η) ⟶ K(Y)` induced by `j` and `q`.

Coefficientwise: for a prime divisor `Q` of `Y`, the closure `P'` of `q(ξ_Q)` is a prime divisor
of `X_η` with `ord_Q(q^* φ) = ord_{P'}(φ)`, because `q` is a base change along an algebraic
extension of a perfect field; and `P'` corresponds to a prime divisor `P` of `X` with
`ord_{P'}(φ) = ord_P(φ)`.

## Main results

* `Mori.restrictAlong_pullbackFst_restrictAlong_fiberι_principalDivisor`:
  `q^♮ j^♮ div_X(φ) = div_Y(q^* φ)`.

## Implementation notes

In [BCHM], `π` is a surjective projective morphism of normal complex projective varieties and
`L = ℂ`, embedded through `ι : K' ⟶ ℂ` with `ℂ` algebraic over `ι(K')`. Here `L` is any field of
characteristic zero which is an algebraic `K'`-algebra; the embedding `ι` is recovered as
`algebraMap`. Characteristic zero makes `K'` perfect, which is what the comparison of orders of
vanishing uses; in positive characteristic a purely inseparable extension can multiply orders.
That `K'` is a field is assumed (`IsField π.steinField`).

The facts that `X_η` and `Y` are integral, Noetherian and normal, and that `j` and `q` are
dominant, are what the restrictions `j^♮`, `q^♮`, the principal divisors on `Y` and the maps of
function fields need in order to be defined; they hold in the setting of [BCHM] and enter here as
instance arguments. Rational functions are transported through
`Mori.rationalFunctionsEquivFunctionField` and `AlgebraicGeometry.functionFieldMap`, as in
`Mori.restrictAlong_fiberι_principalDivisor`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace MMP.Mori

/-- Principal divisors restrict to principal divisors on the geometric generic fibre: for a
rational function `φ` on `X`, restricting `div_X(φ)` first along the generic fibre
`j : X_η ⟶ X` of `π : X ⟶ U` and then along the projection `q : Y ⟶ X_η` from the geometric
generic fibre `Y = X_η ×_{K'} Spec L` gives `div_Y(q^* φ)`, where `q^* φ` is the image of `φ`
under the maps of function fields induced by `j` and `q`. Here `L` is an algebraic extension of
characteristic zero of the Stein field `K'` of `π`. -/
@[mmp "lem_bfd_geometric_generic_fibre_principal"]
public theorem restrictAlong_pullbackFst_restrictAlong_fiberι_principalDivisor
    {X U : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [IsNormal X] [IsIntegral U] (π : X ⟶ U)
    [IsIntegral (π.fiber (genericPoint U))] [IsNoetherian (π.fiber (genericPoint U))]
    [IsNormal (π.fiber (genericPoint U))] [IsDominant (π.fiberι (genericPoint U))]
    (hK : IsField π.steinField) {L : Type u} [Field L] [CharZero L]
    [Algebra π.steinField L] [Algebra.IsAlgebraic π.steinField L]
    [IsIntegral (π.geometricGenericFibre (algebraMap π.steinField L))]
    [IsLocallyNoetherian (π.geometricGenericFibre (algebraMap π.steinField L))]
    [TopologicalSpace.NoetherianSpace (π.geometricGenericFibre (algebraMap π.steinField L))]
    [IsNormal (π.geometricGenericFibre (algebraMap π.steinField L))]
    [IsDominant (pullback.fst (π.fiber (genericPoint U)).toSpecΓ
      (Spec.map (CommRingCat.ofHom (algebraMap π.steinField L))))]
    (φ : (RationalFunctions X)ˣ) :
    ((principalDivisor φ).restrictAlong (π.fiberι (genericPoint U))).restrictAlong
        (pullback.fst (π.fiber (genericPoint U)).toSpecΓ
          (Spec.map (CommRingCat.ofHom (algebraMap π.steinField L)))) =
      principalDivisor (Units.map
        ((rationalFunctionsEquivFunctionField
            (π.geometricGenericFibre (algebraMap π.steinField L))).symm.toRingHom.comp
          ((functionFieldMap (pullback.fst (π.fiber (genericPoint U)).toSpecΓ
              (Spec.map (CommRingCat.ofHom (algebraMap π.steinField L))))).comp
            ((functionFieldMap (π.fiberι (genericPoint U))).comp
              (rationalFunctionsEquivFunctionField X).toRingHom))).toMonoidHom φ) := by
  classical
  letI : Field π.steinField := hK.toField
  haveI : CharZero π.steinField := (algebraMap π.steinField L).charZero
  rw [restrictAlong_fiberι_principalDivisor π φ]
  ext Q
  obtain ⟨P, -, hP⟩ := PrimeDivisor.exists_support_eq_closure_pullback_fst_genericPoint
    (k := π.steinField) (L := L) (π.fiber (genericPoint U)).toSpecΓ Q
  rw [DivisorWithCoeffs.coeff_restrictAlong_of_genericPoint_eq _ _ hP,
    coeff_principalDivisor, coeff_principalDivisor]
  refine (PrimeDivisor.ord_map_pullback_fst_genericPoint (k := π.steinField)
    (L := L) (π.fiber (genericPoint U)).toSpecΓ Q P hP
    (Units.map ((rationalFunctionsEquivFunctionField (π.fiber (genericPoint U))).symm.toRingHom.comp
          ((functionFieldMap (π.fiberι (genericPoint U))).comp
            (rationalFunctionsEquivFunctionField X).toRingHom)).toMonoidHom φ)).symm.trans ?_
  congr 1
  ext
  simp

end MMP.Mori
