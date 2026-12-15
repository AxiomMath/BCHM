module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.CrepantBoundary.Defs
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackStrictTransform
public import MMP.AlgebraicGeometry.Morphisms.Birational.StrictTransformLocalRing
public import MMP.AlgebraicGeometry.Divisor.Canonical.OrdFormBijective

/-!
# The crepant boundary at strict transforms

Let `f : Y ⟶ X` be a proper birational morphism of normal varieties over a field `k`, `σ` a
rational top form on `X`, `Δ` an `ℝ`-divisor on `X` and `Δ_Y` the crepant boundary of `Δ` along `f`
(`Flips.IsCrepantBoundaryWith`), so that `K_Y + Δ_Y = f^*(K_X + Δ)` with `K_X = div_X(σ)` and
`K_Y = div_Y(f^*σ)`. For every prime divisor `P` of `X` whose strict transform `f⁻¹_* P` is a prime
divisor `P_Y` of `Y`, the coefficient of `Δ_Y` along `P_Y` equals the coefficient of `Δ` along `P`.
Since `f` induces an isomorphism of the local rings at the generic points of `P_Y` and `P`,
`f^*(K_X + Δ)` and `div_Y(f^*σ)` have the same coefficients along `P_Y` as `K_X + Δ` and `div_X(σ)`
along `P`.

## Main results

* `Flips.IsCrepantBoundaryWith.coeff_of_transformPrimeDivisor_inverse_eq_some`: for a prime divisor
  `P` of `X` with strict transform `P_Y`, `coeff_{P_Y} Δ_Y = coeff_P Δ`.

## Implementation notes

The strict transform `f⁻¹_* P` is the transform of `P` under the inverse rational map of `f`
(`Mori.RationalMap.transformPrimeDivisor` applied to `Mori.RationalMap.IsBirational.inverse`), and
the hypothesis of `Flips.IsCrepantBoundaryWith.coeff_of_transformPrimeDivisor_inverse_eq_some` is
that the transform of `P` is `some P_Y` for a prime divisor `P_Y` of `Y`. No assumption is made on
the base field `k`.

## References

* C. Birkar, P. Cascini, C. D. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, J. Amer. Math. Soc. 23 (2010), 405–468.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace MMP.Flips

open MMP.Mori

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
  [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]

/-- **The crepant boundary on strict transforms.** Let `f : Y ⟶ X` be a proper birational
morphism of normal varieties over `k` and `Δ_Y` the crepant boundary of the `ℝ`-divisor `Δ`
along `f`, computed with a rational top form `σ`. If `P` is a prime divisor of `X` whose strict
transform `f⁻¹_* P` is the prime divisor `P_Y` of `Y`, then the coefficient of `Δ_Y` along `P_Y`
is the coefficient of `Δ` along `P`. -/
@[mmp "lem_bpr_crepant_boundary_strict_transform"]
public theorem IsCrepantBoundaryWith.coeff_of_transformPrimeDivisor_inverse_eq_some
    (hX : IsNormalVariety k sX) {f : Y ⟶ X} [IsDominant f] [LocallyOfFiniteType (f ≫ sX)]
    [IsProper f] (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f) {n : ℕ}
    {σ : RationalTopForms sX n} {Δ : RDivisor X} {ΔY : RDivisor Y}
    (hΔY : IsCrepantBoundaryWith sX f σ Δ ΔY) {P : Mori.PrimeDivisor X}
    {P_Y : Mori.PrimeDivisor Y}
    (hP : Mori.RationalMap.transformPrimeDivisor (Mori.RationalMap.IsBirational.inverse hf) P =
      some P_Y) :
    ΔY.coeff P_Y = Δ.coeff P := by
  obtain ⟨-, -, hpb⟩ := hΔY
  have hP' : birationalInverseTransform f hf (Finsupp.single P (1 : ℤ)) = Finsupp.single P_Y 1 :=
    DivisorWithCoeffs.mapPrimeDivisors_single_of_eq_some hP 1
  obtain ⟨heq, hiso⟩ :=
    map_genericPoint_eq_and_isIso_stalkMap_of_birationalInverseTransform_single_eq_single
      hX f hY hf hP'
  have hcoeff := IsRCartierPullback.coeff_of_transformPrimeDivisor_inverse_eq_some hX hY hf hpb hP
  have hord : (divisorOfForm (pullbackRationalPluriForms sX f (σ.toPluriForms sX))).coeff P_Y =
      (formDivisor sX σ).coeff P :=
    P_Y.ordForm_pullbackRationalPluriForms_of_isIso f hf.functionFieldMap_bijective P heq _
  simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor, hord] at hcoeff
  linarith

end MMP.Flips
