module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.CrepantBoundary.Defs
public import MMP.AlgebraicGeometry.Singularities.CrepantBoundary.StrictTransform
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforward
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties

/-!
# The boundary part of a log pull-back pushes forward to the boundary

Let `f : Y ⟶ X` be a proper birational morphism of normal varieties, `Δ ≥ 0` an `ℝ`-divisor on `X`
and `Δ_Y` the crepant boundary of `Δ` along `f`, so that `K_Y + Δ_Y = f^*(K_X + Δ)`. The boundary
part of the log pull-back is `Γ = Δ_Y⁺ = ∑_G max(coeff_G Δ_Y, 0) G`. Its push-forward is
`f_* Γ = Δ`: the prime divisors of `Y` not contracted by `f` are exactly the strict transforms
`P_Y = f⁻¹_* P`, and `coeff_{P_Y} Γ = max(coeff_P Δ, 0) = coeff_P Δ` since `Δ ≥ 0`.

## Main results

* `Flips.IsCrepantBoundaryWith.transformDivisor_posPart`: `f_* Δ_Y⁺ = Δ` for `Δ ≥ 0`.

## Implementation notes

The boundary part `Γ` is the positive part `ΔY⁺` (`posPart`) of `ΔY` in the lattice-ordered group
of `ℝ`-divisors, whose coefficient along `G` is `max (ΔY.coeff G) 0`. The push-forward `f_*` is the
birational transform `Mori.RationalMap.transformDivisor` of `f` regarded as a rational map.
`Flips.IsCrepantBoundaryWith.transformDivisor_posPart` is stated over an arbitrary base field `k`,
whereas [BCHM] works over `ℂ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of log
  general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Flips

open MMP.Mori

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
  [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]

/-- **The boundary part pushes forward to the boundary.** Let `f : Y ⟶ X` be a proper birational
morphism of normal varieties over `k`, `Δ ≥ 0` an `ℝ`-divisor on `X` and `Δ_Y` the crepant boundary
of `Δ` along `f`, computed with a rational top form `σ`. Then the push-forward of the boundary part
`Δ_Y⁺` of the log pull-back is `Δ`. -/
@[mmp "lem_bpr_log_pullback_pushforward"]
public theorem IsCrepantBoundaryWith.transformDivisor_posPart
    (hX : IsNormalVariety k sX) {f : Y ⟶ X} [IsDominant f] [LocallyOfFiniteType (f ≫ sX)]
    [IsProper f] (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f) {n : ℕ}
    {σ : RationalTopForms sX n} {Δ : RDivisor X} {ΔY : RDivisor Y}
    (hΔY : IsCrepantBoundaryWith sX f σ Δ ΔY) (hΔ : 0 ≤ Δ) :
    RationalMap.transformDivisor (X := Y) f.toRationalMap ΔY⁺ = Δ := by
  refine Finsupp.ext fun P => ?_
  obtain ⟨E, hE, -, htr⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply hX hY hf P
  rw [htr]
  have hP := transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY.1 hf hE
  have hc := hΔY.coeff_of_transformPrimeDivisor_inverse_eq_some hX hY hf hP
  have h1 : (ΔY⁺) E = max (ΔY E) 0 := by
    simp [posPart_def, Finsupp.sup_apply]
  rw [h1]
  have h2 : ΔY E = Δ P := hc
  rw [h2]
  exact max_eq_left (hΔ P)

end MMP.Flips
