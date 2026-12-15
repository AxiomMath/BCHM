module

public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackStrictTransform
public import MMP.AlgebraicGeometry.Morphisms.Birational.NoncontractedStrictTransform

/-!
# Coefficients of a pull-back at a prime divisor that is not contracted

Let `h : W ⟶ X` be a proper birational morphism of normal varieties, `D` an `ℝ`-Cartier divisor
on `X` and `G` a prime divisor of `W` whose push-forward `h_* G` is a prime divisor `P` of `X`
(that is, `G` is not contracted by `h`). Then the coefficient of the pull-back `h^*D` along `G` is
the coefficient of `D` along `P`: `h` maps the generic point of `G` to that of `P`, and the local
rings `𝒪_{W,G}` and `𝒪_{X,P}` coincide inside the common function field, so the valuations
`ord_G` and `ord_P` agree on the local equations of the Cartier divisors making up `D`.

## Main results

* `Flips.IsRCartierPullback.coeff_of_transformPrimeDivisor_eq_some`:
  `coeff_G (h^*D) = coeff_P D` when `h_* G = P`.

## Implementation notes

The push-forward `h_* G` of a prime divisor is the birational transform of `G` under the rational
map of `h`, `Mori.RationalMap.transformPrimeDivisor h.toRationalMap G`; the hypothesis
`h_* G = P ≠ 0` is that this transform is `some P`. The pull-back `h^*D` is a divisor `G'` with
`Flips.IsRCartierPullback h D G'`, which records in particular that `D` is `ℝ`-Cartier. The
result is stated over an arbitrary base field `k`.

## References

* J. Kollár et al., *Flips and abundance for algebraic threefolds*, 2.4.1, 2.5.1
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-- **Coefficients of a pull-back at a non-contracted prime divisor.** Let `h : W ⟶ X` be a proper
birational morphism of normal varieties over `k`, `G'` the pull-back `h^*D` of an `ℝ`-Cartier
divisor `D` on `X`, and `G` a prime divisor of `W` whose push-forward `h_* G` is the prime divisor
`P` of `X`. Then the coefficient of `h^*D` along `G` is the coefficient of `D` along `P`. -/
@[mmp "lem_bcv_model_pullback_coefficient"]
public theorem IsRCartierPullback.coeff_of_transformPrimeDivisor_eq_some
    {k : Type u} [Field k] {X W : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian W] [IsNormal W]
    (hX : IsNormalVariety k sX) {h : W ⟶ X} [IsProper h] (hW : IsNormalVariety k (h ≫ sX))
    (hh : IsBirationalMorphism h) {D : RDivisor X} {G' : RDivisor W}
    (hG' : IsRCartierPullback h D G') {G : Mori.PrimeDivisor W} {P : Mori.PrimeDivisor X}
    (hG : Mori.RationalMap.transformPrimeDivisor (X := W) h.toRationalMap G = some P) :
    G'.coeff G = D.coeff P := by
  have : IsIntegral X := hX.1.toIsIntegral
  have : IsIntegral W := hW.1.toIsIntegral
  exact hG'.coeff_of_transformPrimeDivisor_inverse_eq_some hX hW hh
    (transformPrimeDivisor_inverse_eq_some_of_transformPrimeDivisor_eq_some hX hW.1 hh hG)

end MMP.Flips
