module
public import MMP.Formalized.lem_bpr_generic_fibre_coefficients
public import MMP.Formalized.lem_bpr_generic_fibre_orders

/-!
# Principal divisors restrict to principal divisors on the generic fibre

Let `π : X ⟶ U` be a morphism from a normal integral Noetherian scheme to an integral scheme, with
generic point `η` of `U`, and let `j : X_η ⟶ X` be the generic fibre. When `X_η` is itself a normal
integral Noetherian scheme and `j` is dominant, `j` identifies the function field of `X_η` with the
function field of `X`, and for every rational function `φ` on `X` the restriction `j^♮ div_X(φ)` of
its principal divisor equals the principal divisor `div_{X_η}(φ)` of `φ` viewed on `X_η`. The
prime divisors `P'` of `X_η` correspond to the horizontal prime divisors `P` of `X`, and `j`
induces an isomorphism of local rings `𝒪_{X,P} ≅ 𝒪_{X_η,P'}` compatible with the function fields,
so the order of `φ` along `P` equals the order of `φ` along `P'`.

## Main results

* `Mori.restrictAlong_fiberι_principalDivisor`: `j^♮ div_X(φ) = div_{X_η}(φ)`.

## Implementation notes

The rational function `φ` on `X` is transported to `X_η` through the identifications of the rings
of rational functions of the integral schemes `X` and `X_η` with their function fields and the
map of function fields `functionFieldMap j` induced by the dominant morphism `j`.

In [BCHM] the morphism `π` is a dominant projective morphism from a normal complex variety to a
variety, which guarantees that `X_η` is normal, integral and Noetherian and that `j` is dominant.
The formalization assumes these properties as instances; projectivity and the base field play no
role.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

/-- Principal divisors restrict to principal divisors on the generic fibre: for a rational
function `φ` on `X`, the restriction of `div_X(φ)` along the generic fibre
`j : X_η ⟶ X` of `π : X ⟶ U` is `div_{X_η}(φ)`, where `φ` is viewed on `X_η` through the map of
function fields induced by `j`. -/
@[mmp "lem_bpr_generic_fibre_principal"]
public theorem restrictAlong_fiberι_principalDivisor {X U : Scheme.{u}} [IsIntegral X]
    [IsNoetherian X] [IsNormal X] [IsIntegral U] (π : X ⟶ U)
    [IsIntegral (π.fiber (genericPoint U))] [IsNoetherian (π.fiber (genericPoint U))]
    [IsNormal (π.fiber (genericPoint U))] [IsDominant (π.fiberι (genericPoint U))]
    (φ : (RationalFunctions X)ˣ) :
    (principalDivisor φ).restrictAlong (π.fiberι (genericPoint U)) =
      principalDivisor (Units.map
        ((rationalFunctionsEquivFunctionField (π.fiber (genericPoint U))).symm.toRingHom.comp
          ((functionFieldMap (π.fiberι (genericPoint U))).comp
            (rationalFunctionsEquivFunctionField X).toRingHom)).toMonoidHom φ) := by
  obtain ⟨e, he⟩ := PrimeDivisor.exists_equiv_isHorizontal_fiber_genericPoint π
  ext P'
  rw [DivisorWithCoeffs.coeff_restrictAlong_of_genericPoint_eq _ _ (he P'),
    coeff_principalDivisor, coeff_principalDivisor]
  exact (PrimeDivisor.ord_map_fiberι_genericPoint π P' (e P').1 (he P') φ).symm

end MMP.Mori
