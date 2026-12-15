module

public import MMP.AlgebraicGeometry.Morphisms.Birational.StrictTransformLocalRing

/-!
# Pull-backs keep their coefficients at strict transforms

Let `f : Y ⟶ X` be a proper birational morphism of normal varieties, `P` a prime divisor of `X`
and `P_Y = f⁻¹_* P` its strict transform, a prime divisor of `Y`. For an `ℝ`-Cartier divisor `D`
on `X` with pull-back `f^*D`, the coefficient of `f^*D` along `P_Y` equals the coefficient of `D`
along `P`: near the generic point of `P` the morphism `f` is an isomorphism of local rings, which
carries the valuation `v_P` to `v_{P_Y}`.

## Main results

* `IsRCartierPullback.coeff_of_transformPrimeDivisor_inverse_eq_some`:
  `coeff_{f⁻¹_* P} (f^*D) = coeff_P D`.

## Implementation notes

The strict transform `f⁻¹_* P` is the transform `RationalMap.transformPrimeDivisor` of `P` under
the inverse rational map `RationalMap.IsBirational.inverse` of `f`, and
`IsRCartierPullback.coeff_of_transformPrimeDivisor_inverse_eq_some` assumes it is `some P_Y` for a
prime divisor `P_Y` of `Y`. That `D` is `ℝ`-Cartier is part of the datum of a pull-back
`IsRCartierPullback f D G`. The varieties are over an arbitrary field `k`.

## References

* [J. Kollár et al., *Flips and abundance for algebraic threefolds*][KollarFlips], 2.4.1, 2.5.1
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsNormal X] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]

/-- **Pull-backs keep their coefficients at strict transforms.** Let `f : Y ⟶ X` be a proper
birational morphism of normal varieties over `k`, `P` a prime divisor of `X` whose strict transform
`f⁻¹_* P` is the prime divisor `P_Y` of `Y`, and `G = f^*D` a pull-back of an `ℝ`-Cartier divisor
`D` on `X`. Then the coefficient of `G` along `P_Y` is the coefficient of `D` along `P`. -/
@[mmp "lem_bpr_pullback_coefficient_strict_transform"]
public theorem IsRCartierPullback.coeff_of_transformPrimeDivisor_inverse_eq_some
    (hX : IsNormalVariety k sX) {f : Y ⟶ X} [IsProper f] (hY : IsNormalVariety k (f ≫ sX))
    (hf : IsBirationalMorphism f) {D : RDivisor X} {G : RDivisor Y}
    (hG : IsRCartierPullback f D G) {P : Mori.PrimeDivisor X} {P_Y : Mori.PrimeDivisor Y}
    (hP : Mori.RationalMap.transformPrimeDivisor (Mori.RationalMap.IsBirational.inverse hf) P =
      some P_Y) :
    G.coeff P_Y = D.coeff P := by
  have hP' : birationalInverseTransform f hf (Finsupp.single P (1 : ℤ)) = Finsupp.single P_Y 1 :=
    DivisorWithCoeffs.mapPrimeDivisors_single_of_eq_some hP 1
  obtain ⟨heq, hiso⟩ :=
    map_genericPoint_eq_and_isIso_stalkMap_of_birationalInverseTransform_single_eq_single
      hX f hY hf hP'
  obtain ⟨m, r, L, L', hL, hD, hpb, hG⟩ := hG
  subst hD hG
  simp only [DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply, Finsupp.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨hB, hp⟩ := hpb j
  have := MMP.Positivity.coeff_eq_of_isPullback P_Y P heq (hL j) hp
  simp only [DivisorWithCoeffs.coeff_apply] at this
  show r j * (((L' j) P_Y : ℤ) : ℝ) = r j * (((L j) P : ℤ) : ℝ)
  rw [this]

end MMP.Flips
