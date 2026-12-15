module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Snc.ReducedPreimageComponents

/-!
# Prime divisors over prime divisors under finite surjective morphisms

For a finite surjective morphism `q : Y ⟶ X` of integral schemes with `X` locally Noetherian and
normal, the support of every prime divisor `E` of `X` is the image under `q` of the support of a
prime divisor of `Y`: the closure of a point of `Y` lying over the generic point of `E`.

## Main results

* `Mori.PrimeDivisor.exists_image_support_eq_of_isFinite`: the support of every prime divisor of
  `X` is the image of the support of a prime divisor of `Y`.

## Implementation notes

Neither normality of `Y` nor a base field is assumed; `Y` is locally Noetherian since `q` is of
finite type.

## References

* [Stacks Project, Tag 00GQ](https://stacks.math.columbia.edu/tag/00GQ)
* [Stacks Project, Tag 00OK](https://stacks.math.columbia.edu/tag/00OK)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.PrimeDivisor

/-- **Prime divisors over prime divisors.** If `q : Y ⟶ X` is a finite surjective morphism of
integral schemes with `X` locally Noetherian and normal, then for every prime divisor `E` of `X`
there is a prime divisor `E'` of `Y` with `q '' E'.support = E.support`. -/
@[mmp "lem_msp_stacks_prime_over_prime"]
public theorem exists_image_support_eq_of_isFinite {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian X] [IsNormal X] (q : Y ⟶ X) [IsFinite q]
    [Surjective q] (E : MMP.Mori.PrimeDivisor X) :
    ∃ E' : MMP.Mori.PrimeDivisor Y, q '' E'.support = E.support := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian q
  obtain ⟨y, hy⟩ := q.surjective E.genericPoint
  obtain ⟨E', hE'⟩ :=
    MMP.FourfoldProofs.FractionalLogComplexProof.exists_primeDivisor_genericPoint_eq_of_map_eq
      q E hy
  refine ⟨E', ?_⟩
  change AlgebraicGeometry.PrimeDivisor.genericPoint E' = y at hE'
  change q y = AlgebraicGeometry.PrimeDivisor.genericPoint E at hy
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure,
    AlgebraicGeometry.PrimeDivisor.support_eq_closure, hE',
    ← q.isClosedMap.closure_image_eq_of_continuous q.continuous, Set.image_singleton, hy]

end MMP.Mori.PrimeDivisor
