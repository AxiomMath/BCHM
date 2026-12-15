module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyDefs
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforward

/-!
# Push-forward of strict transforms of prime divisors

Let `f : Y ⟶ X` be a proper birational morphism of normal complex varieties and `P` a prime
divisor of `X`. The birational transform `f⁻¹_* P` of `P` under the rational inverse of `f` is a
prime divisor of `Y` whose generic point is the unique point of `Y` over the generic point of `P`;
its push-forward `f_* f⁻¹_* P` along `f`, regarded as a rational map, is `P` again.

## Main results

* `Flips.transformDivisor_birationalInverseTransform_single`: `f_* f⁻¹_* (r P) = r P` for every
  prime divisor `P` of `X` and every coefficient `r`.

## Implementation notes

The prime divisor `P` is taken with an arbitrary coefficient `r` in an additive commutative
monoid `R`, as the divisor `Finsupp.single P r`; the statement in [BCHM] is the case `r = 1`.
The push-forward along `f` is the birational transform `Mori.RationalMap.transformDivisor` of
`f` regarded as a rational map, and `f⁻¹_*` is `Flips.birationalInverseTransform`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-- **Push-forward of strict transforms of prime divisors.** Let `f : Y ⟶ X` be a proper
birational morphism of normal varieties over `ℂ` and `P` a prime divisor of `X`. Then
`f_* f⁻¹_* P = P`; more generally `f_* f⁻¹_* (r P) = r P` for every coefficient `r`. -/
@[mmp "lem_bpr_strict_transform_pushforward"]
public theorem transformDivisor_birationalInverseTransform_single {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} (hX : IsNormalVariety ℂ sX) {f : Y ⟶ X}
    (hY : IsNormalVariety ℂ (f ≫ sX)) [IsProper f] (hf : IsBirationalMorphism f)
    {R : Type*} [AddCommMonoid R] (P : Mori.PrimeDivisor X) (r : R) :
    Mori.RationalMap.transformDivisor (X := Y) f.toRationalMap
        (birationalInverseTransform f hf (Finsupp.single P r)) = Finsupp.single P r := by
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
  obtain ⟨E, hE, -, htr⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{0, _} hX hY hf P
  have hinv : birationalInverseTransform f hf (Finsupp.single P r) = Finsupp.single E r :=
    DivisorWithCoeffs.mapPrimeDivisors_single_of_eq_some
      (transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY.1 hf hE) r
  rw [hinv]
  refine Finsupp.ext fun P' => ?_
  by_cases hPP : P' = P
  · subst hPP
    rw [htr]
    simp
  · obtain ⟨E', hE', -, htr'⟩ :=
      MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{0, _} hX hY hf P'
    rw [htr']
    have hne : E' ≠ E := by
      rintro rfl
      exact hPP (AlgebraicGeometry.PrimeDivisor.genericPoint_injective (hE'.symm.trans hE))
    rw [Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne hPP]

end MMP.Flips
