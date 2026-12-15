module
public import MMP.AlgebraicGeometry.GenericFibre.PrimeDivisors

/-!
# Prime divisors of the generic fibre dominate the base

Let `π : X ⟶ U` be a morphism of schemes with `U` integral, `η` the generic point of `U` and
`j : X_η ⟶ X` the projection from the generic fibre. For a prime divisor `P'` of `X_η` with
generic point `ξ_{P'}`, the closure of `j(ξ_{P'})` in `X` is the support of a prime divisor `P` of
`X`, and `P` dominates `U`: its image under `π` is dense in `U`.

## Main results

* `Mori.PrimeDivisor.exists_isHorizontal_support_eq_closure_fiberι`: the closure of `j(ξ_{P'})`
  is the support of a prime divisor of `X` horizontal over `U`.

## Implementation notes

In [BCHM] the lemma is stated for a surjective projective morphism of normal complex projective
varieties. Only the integrality of `U` is needed, so the statement is made for an arbitrary
morphism to an integral scheme. That `P` dominates `U` is expressed by
`Mori.PrimeDivisor.IsHorizontal`, density of `π(P)` in `U`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.PrimeDivisor

/-- For a morphism `π : X ⟶ U` to an integral scheme with generic point `η`, and a prime divisor
`P'` of the generic fibre `X_η` with projection `j : X_η ⟶ X`, the closure of `j(ξ_{P'})` is the
support of a prime divisor of `X` that is horizontal over `U`, that is, dominates `U`. -/
@[mmp "lem_bfd_generic_fibre_primes"]
public theorem exists_isHorizontal_support_eq_closure_fiberι {X U : Scheme.{u}} (π : X ⟶ U)
    [IsIntegral U] (P' : PrimeDivisor (π.fiber (_root_.genericPoint U))) :
    ∃ P : PrimeDivisor X,
      (P.support : Set X) = closure {π.fiberι (_root_.genericPoint U) P'.genericPoint} ∧
        P.IsHorizontal π := by
  obtain ⟨e, he⟩ := exists_equiv_isHorizontal_fiber_genericPoint π
  refine ⟨(e P').1, ?_, (e P').2⟩
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
  exact congrArg (fun x => closure {x}) (he P')

end MMP.Mori.PrimeDivisor
