module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.CrepantBoundary.Defs
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties

/-!
# The log pull-back decomposition of the crepant boundary

Let `f : Y ⟶ X` be a morphism of normal varieties, `Δ` an `ℝ`-divisor on `X` and `Δ_Y` the
crepant boundary of `Δ` along `f`, computed with a nonzero rational top form `σ`, so that
`K_Y + Δ_Y = f^*(K_X + Δ)` with `K_X = div_X(σ)` and `K_Y = div_Y(f^*σ)`. Write
`Γ = Δ_Y⁺ = ∑_G max(coeff_G Δ_Y, 0) G` for the boundary part and
`E = Δ_Y⁻ = ∑_G max(-coeff_G Δ_Y, 0) G` for the excess. Then
`K_Y + Γ = f^*(K_X + Δ) + E`.

## Main results

* `IsCrepantBoundaryWith.add_posPart_eq_add_negPart`: `K_Y + Δ_Y⁺ = f^*(K_X + Δ) + Δ_Y⁻`.

## Implementation notes

The pull-back `f^*(K_X + Δ)` is any `ℝ`-divisor `G` on `Y` with
`IsRCartierPullback f (K_X + Δ) G`; such a `G` is unique. The boundary part and the excess of
`Δ_Y` are the positive and negative parts `Δ_Y⁺` and `Δ_Y⁻` of `Δ_Y` in the lattice-ordered
group of `ℝ`-divisors. The result holds for any dominant morphism `f`, over an arbitrary base
field `k`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Flips

open MMP.Mori

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
  [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]

/-- **The log pull-back decomposition.** Let `Δ_Y` be the crepant boundary of the `ℝ`-divisor
`Δ` along `f : Y ⟶ X`, computed with a rational top form `σ`, and let `G = f^*(K_X + Δ)` be the
pull-back of `K_X + Δ`, where `K_X = div_X(σ)`. With `K_Y = div_Y(f^*σ)`, the boundary part
`Γ = Δ_Y⁺` and the excess `E = Δ_Y⁻` of `Δ_Y` satisfy `K_Y + Γ = f^*(K_X + Δ) + E`. -/
@[mmp "lem_bpr_log_pullback_decomposition"]
public theorem IsCrepantBoundaryWith.add_posPart_eq_add_negPart {f : Y ⟶ X} [IsDominant f]
    [LocallyOfFiniteType (f ≫ sX)] {n : ℕ} {σ : RationalTopForms sX n} {Δ : RDivisor X}
    {ΔY : RDivisor Y} (hΔY : IsCrepantBoundaryWith sX f σ Δ ΔY) {G : RDivisor Y}
    (hG : IsRCartierPullback f (Divisor.toRDivisor (formDivisor sX σ) + Δ) G) :
    Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f (σ.toPluriForms sX))) +
        ΔY⁺ = G + ΔY⁻ := by
  rw [← IsRCartierPullback.eq f hΔY.2.2 hG]
  nth_rw 2 [← posPart_sub_negPart ΔY]
  abel

end MMP.Flips
