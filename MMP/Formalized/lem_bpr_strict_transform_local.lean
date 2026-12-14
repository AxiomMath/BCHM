module
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties

/-!
# Local rings at a prime divisor and at its strict transform

Let `f : Y ⟶ X` be a proper birational morphism of normal varieties, `P` a prime divisor of `X`
and `P_Y = f⁻¹_* P` its strict transform, a prime divisor of `Y`. Then `f` maps the generic point
of `P_Y` to the generic point of `P`, and the induced homomorphism of local rings
`f^♯ : 𝒪_{X,η_P} ⟶ 𝒪_{Y,η_{P_Y}}` is an isomorphism.

## Main results

* `Flips.map_genericPoint_eq_and_isIso_stalkMap_of_birationalInverseTransform_single_eq_single`
  states that if `f⁻¹_* P = P_Y`, then `f η_{P_Y} = η_P` and `f.stalkMap η_{P_Y}` is an
  isomorphism.

## Implementation notes

The prime divisor `P` is the divisor `Finsupp.single P 1` with integer coefficients, and the
hypothesis `f⁻¹_* P = P_Y` reads
`birationalInverseTransform f hf (Finsupp.single P 1) = Finsupp.single P_Y 1`.

The isomorphism of local rings is the stalk map `f.stalkMap η_{P_Y}`, whose domain is the stalk
of `X` at `f η_{P_Y} = η_P`. Its compatibility with the extension of function fields
`f^* : k(X) → k(Y)` holds at every point of `Y` and is
`Mori.functionFieldMap_algebraMap_stalk`, so it is not repeated in the conclusion.

Birkar, Cascini, Hacon and McKernan [BCHM] work over `ℂ`; here the base field `k` is arbitrary.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Flips

open MMP.Mori

/-- **Local rings along a strict transform.** Let `f : Y ⟶ X` be a proper birational morphism of
normal varieties over `k`, `P` a prime divisor of `X` and `P_Y` the prime divisor of `Y` with
`f⁻¹_* P = P_Y`. Then `f` maps the generic point of `P_Y` to the generic point of `P`, and the
induced homomorphism of local rings `𝒪_{X,η_P} ⟶ 𝒪_{Y,η_{P_Y}}` is an isomorphism. -/
@[mmp "lem_bpr_strict_transform_local"]
public theorem map_genericPoint_eq_and_isIso_stalkMap_of_birationalInverseTransform_single_eq_single
    {k : Type u} [Field k] {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    (hX : IsNormalVariety k sX) (f : Y ⟶ X) (hY : IsNormalVariety k (f ≫ sX)) [IsProper f]
    (hf : IsBirationalMorphism f) {P : Mori.PrimeDivisor X} {P_Y : Mori.PrimeDivisor Y}
    (hP : birationalInverseTransform f hf (Finsupp.single P (1 : ℤ)) = Finsupp.single P_Y 1) :
    f P_Y.genericPoint = P.genericPoint ∧ IsIso (f.stalkMap P_Y.genericPoint) := by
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
    rw [show (X ↘ ⊤_ Scheme) = sX ≫ (Spec (.of k) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  haveI : IsSeparated (Y ↘ ⊤_ Scheme) := by
    rw [show (Y ↘ ⊤_ Scheme) = (f ≫ sX) ≫ (Spec (.of k) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  obtain ⟨E, hE, hiso, -⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{u, 0} hX hY hf P
  have hinv : birationalInverseTransform f hf (Finsupp.single P (1 : ℤ)) = Finsupp.single E 1 :=
    DivisorWithCoeffs.mapPrimeDivisors_single_of_eq_some
      (transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY.1 hf hE) 1
  rw [hinv] at hP
  obtain rfl := Finsupp.single_left_injective one_ne_zero hP
  exact ⟨hE, hiso⟩

end MMP.Flips
