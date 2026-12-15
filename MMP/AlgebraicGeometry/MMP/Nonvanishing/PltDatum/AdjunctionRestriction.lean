module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.AdjunctionBoundary
public import MMP.AlgebraicGeometry.Divisor.Restriction.Defs
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.ModelCanonical

/-!
# Adjunction along a birational contraction of a plt datum

Let `X` be a smooth variety over a field `k` with canonical divisor `K_X`, and let `D` be a
`BCHM.NonvanishingPltDatum` on `X` with prime divisor `S` and ample `ℚ`-divisor `A`. Let
`ψ : X ⤏ Z` be a birational contraction over `Spec k` onto a normal variety `Z`, and write `ψ_*`
for the push-forward of divisors along `ψ`. Let `T` be a normal prime divisor of `Z`, let `B''` be
an `ℝ`-divisor on `X`, and let `Θ` be an `ℝ`-divisor on `T` satisfying
`BCHM.NonvanishingPltDatum.IsAdjunctionBoundary` with respect to rational top forms `σZ` on `Z` and
`ρT` on `T`. Writing `K_Z` for `ψ_* K_X` and `K_T` for the divisor of `ρT`, the adjunction formula
`(K_Z + T + ψ_*(A + B''))|_T = K_T + Θ` holds.

## Main results

* `BCHM.NonvanishingPltDatum.IsAdjunctionBoundary.isRestriction`: `K_T + Θ` is a restriction of
  `K_Z + T + ψ_*(A + B'')` to `T`.

## Implementation notes

The push-forward `ψ_*` is `Mori.RationalMap.transformDivisor`, the divisor of a rational top form
is `Mori.formDivisor`, and restriction to `T` is `Mori.RDivisor.IsRestriction` along the inclusion
of the reduced closed subscheme `T`. Birkar, Cascini, Hacon and McKernan state the formula for a
log terminal model `ψ`; the theorem `IsAdjunctionBoundary.isRestriction` assumes only that `ψ` is a
birational contraction over `Spec k`, which suffices to identify `ψ_* K_X` with the divisor of
`σZ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

attribute [local instance] AlgebraicGeometry.PrimeDivisor.integral

universe u

namespace MMP.BCHM.NonvanishingPltDatum

open MMP.Mori MMP.Flips

/-- **Adjunction on a model.** Let `D` be a plt datum on `X` with canonical divisor `K`,
`ψ : X ⤏ Z` a birational contraction over `Spec k` onto a normal scheme `Z`, and `Θ` an adjunction
boundary on the prime divisor `T` of `Z` for `B''`, computed with the forms `σZ` and `ρT`. Then
`(K_Z + T + ψ_*(A + B''))|_T = K_T + Θ`, where `A = D.A`, `K_Z = ψ_* K` and `K_T` is the divisor
of `ρT`. -/
@[mmp "lem_bnv_plt_adjunction"]
public theorem IsAdjunctionBoundary.isRestriction {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsSmoothVariety k sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {n : ℕ} {K : Divisor X} {S : Mori.PrimeDivisor X} {B : RDivisor X}
    {A₀ : QDivisor X} {D : NonvanishingPltDatum sX n K S B A₀} {Z : Scheme.{u}}
    {sZ : Z ⟶ Spec (.of k)} [IsIntegral Z] [IsLocallyNoetherian Z] [CompactSpace Z] [IsNormal Z]
    [LocallyOfFiniteType sZ] {ψ : X.RationalMap Z} {T : Mori.PrimeDivisor Z}
    [IsNormal T.idealSheaf.subscheme] {B'' : RDivisor X} {σZ : RationalTopForms sZ (n + 1)}
    {ρT : RationalTopForms (T.idealSheaf.subschemeι ≫ sZ) n}
    {Θ : RDivisor T.idealSheaf.subscheme}
    (h : D.IsAdjunctionBoundary sZ ψ T B'' σZ ρT Θ)
    (hψ : RationalMap.IsBirationalContractionOver sX sZ ψ) :
    haveI : IsLocallyNoetherian T.idealSheaf.subscheme :=
      LocallyOfFiniteType.isLocallyNoetherian (T.idealSheaf.subschemeι ≫ sZ)
    haveI : CompactSpace T.idealSheaf.subscheme :=
      T.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
    RDivisor.IsRestriction T.idealSheaf.subschemeι T
      (Divisor.toRDivisor (Mori.RationalMap.transformDivisor ψ K) + Finsupp.single T 1 +
        Mori.RationalMap.transformDivisor ψ (D.A.toRDivisor + B''))
      (Divisor.toRDivisor (formDivisor (T.idealSheaf.subschemeι ≫ sZ) ρT) + Θ) := by
  obtain ⟨_, θ, hθk, θT, hθTk, hθ, hσZ, _, _, hdiff⟩ := h
  rw [transformDivisor_eq_formDivisor D hψ θ hθ hθk σZ hσZ, add_comm _ Θ]
  exact hdiff

end MMP.BCHM.NonvanishingPltDatum

end
