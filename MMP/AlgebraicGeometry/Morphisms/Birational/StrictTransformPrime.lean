module
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties

/-!
# The strict transform of a prime divisor is a prime divisor

Let `f : Y ⟶ X` be a proper birational morphism of normal complex varieties and `P` a prime
divisor of `X`. Every codimension-one point of `X` lies in the open set over which `f` is an
isomorphism, so the birational transform `f⁻¹_* P` is the closure in `Y` of the preimage of
`P` over that open set, again a prime divisor of `Y`.

## Main results

* `exists_birationalInverseTransform_single_eq_single`: there is a prime divisor `Q` of `Y` with
  `f⁻¹_*(r P) = r Q` for every coefficient `r`.

## Implementation notes

A prime divisor `P`, regarded as a divisor, is `Finsupp.single P 1`. The statement is given for
`r P` with `r` in an arbitrary additive commutative monoid of coefficients, with the same `Q`
for all `r`; the case `r = 1` in `ℤ` says that `f⁻¹_* P` is the prime divisor `Q`.

## References

* C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, J. Amer. Math. Soc. 23 (2010)
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-- **The strict transform of a prime divisor is a prime divisor.** Let `f : Y ⟶ X` be a proper
birational morphism of normal varieties over `ℂ` and `P` a prime divisor of `X`. Then there is a
prime divisor `Q` of `Y` with `f⁻¹_*(r P) = r Q` for every coefficient `r`; in particular the
birational transform `f⁻¹_* P` is the prime divisor `Q`. -/
@[mmp "lem_bpr_strict_transform_prime"]
public theorem exists_birationalInverseTransform_single_eq_single {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} (hX : IsNormalVariety ℂ sX) (f : Y ⟶ X)
    (hY : IsNormalVariety ℂ (f ≫ sX)) [IsProper f] (hf : IsBirationalMorphism f)
    {R : Type*} [AddCommMonoid R] (P : Mori.PrimeDivisor X) :
    ∃ Q : Mori.PrimeDivisor Y, ∀ r : R,
      birationalInverseTransform f hf (Finsupp.single P r) = Finsupp.single Q r := by
  haveI : IsIntegral X := hX.1.toIsIntegral
  haveI : IsIntegral Y := hY.1.toIsIntegral
  haveI : IsNormal X := hX.2
  haveI : IsNormal Y := hY.2
  haveI : LocallyOfFiniteType sX := hX.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  haveI : LocallyOfFiniteType (f ≫ sX) := hY.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (f ≫ sX)
  haveI : IsSeparated sX := hX.1.toIsSeparated
  haveI : IsSeparated (f ≫ sX) := hY.1.toIsSeparated
  haveI : IsSeparated (X ↘ ⊤_ Scheme) := by
    rw [show (X ↘ ⊤_ Scheme) = sX ≫ (Spec (.of ℂ) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  haveI : IsSeparated (Y ↘ ⊤_ Scheme) := by
    rw [show (Y ↘ ⊤_ Scheme) = (f ≫ sX) ≫ (Spec (.of ℂ) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  obtain ⟨E, hE, -, -⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{0, 0} hX hY hf P
  exact ⟨E, fun r =>
    DivisorWithCoeffs.mapPrimeDivisors_single_of_eq_some
      (transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY.1 hf hE) r⟩

end MMP.Flips
