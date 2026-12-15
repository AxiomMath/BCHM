module
public import MMP.AlgebraicGeometry.Singularities.CrepantBoundary.StrictTransform
public import MMP.AlgebraicGeometry.Dimension.LocallyOfFiniteType

/-!
# The exceptional part of the log pull-back is exceptional

Let `f : Y ⟶ X` be a proper birational morphism of normal varieties, `Δ ≥ 0` an `ℝ`-divisor on
`X` and `Δ_Y` the crepant boundary of `Δ` along `f`, so that `K_Y + Δ_Y = f^*(K_X + Δ)`. Write
`Δ_Y = Γ - E` with `Γ = Δ_Y⁺` the boundary part and `E = Δ_Y⁻` the exceptional part, so that
`K_Y + Γ = f^*(K_X + Δ) + E`. Every prime divisor `G` of `Y` occurring in `E` is exceptional
over `X`: if `G` were not, it would be the strict transform of the prime divisor `P = f_* G` of
`X`, so `coeff_G Δ_Y = coeff_P Δ ≥ 0` and `coeff_G E = max (-coeff_G Δ_Y) 0 = 0`.

## Main results

* `IsCrepantBoundaryWith.isExceptionalPrimeDivisor_of_coeff_negPart_ne_zero`: a prime divisor `G`
  of `Y` with `coeff_G Δ_Y⁻ ≠ 0` is exceptional over `X`.

## Implementation notes

The exceptional part `E` is the negative part `Δ_Y⁻` of the `ℝ`-divisor `Δ_Y`, a finitely supported
function on prime divisors; its coefficient along `G` is `max (-coeff_G Δ_Y) 0`. That the divisor
`(Y, f, G)` over `X` is exceptional, `dim f(G) ≤ dim X - 2`, is `IsExceptionalPrimeDivisor`. The
result is stated over an arbitrary base field `k`.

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

/-- **The exceptional part is exceptional.** Let `f : Y ⟶ X` be a proper birational morphism of
normal varieties over `k`, `Δ ≥ 0` an `ℝ`-divisor on `X` and `Δ_Y` the crepant boundary of `Δ`
along `f`, computed with a rational top form `σ`. Every prime divisor `G` of `Y` with nonzero
coefficient in the exceptional part `Δ_Y⁻` is exceptional over `X`. -/
@[mmp "lem_bpr_log_pullback_exceptional"]
public theorem IsCrepantBoundaryWith.isExceptionalPrimeDivisor_of_coeff_negPart_ne_zero
    (hX : IsNormalVariety k sX) {f : Y ⟶ X} [IsDominant f] [LocallyOfFiniteType (f ≫ sX)]
    [IsProper f] (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f) {n : ℕ}
    {σ : RationalTopForms sX n} {Δ : RDivisor X} {ΔY : RDivisor Y}
    (hΔY : IsCrepantBoundaryWith sX f σ Δ ΔY) (hΔ : 0 ≤ Δ) {G : Mori.PrimeDivisor Y}
    (hG : (ΔY⁻).coeff G ≠ 0) :
    IsExceptionalPrimeDivisor sX f G := by
  by_contra hexc
  obtain ⟨n, hn⟩ := exists_topologicalKrullDim_eq_natCast_of_locallyOfFiniteType sX
  obtain ⟨P, hGP, -⟩ := exists_primeDivisor_of_not_isExceptionalPrimeDivisor hX hn f hY hf hexc
  have hP := transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY.1 hf hGP
  have hc := hΔY.coeff_of_transformPrimeDivisor_inverse_eq_some hX hY hf hP
  apply hG
  have h1 : (ΔY⁻) G = max (-ΔY G) 0 := by
    simp [negPart_def, Finsupp.sup_apply]
  have h2 : ΔY G = Δ P := hc
  change (ΔY⁻) G = 0
  rw [h1, h2]
  exact max_eq_right (neg_nonpos.mpr (hΔ P))

end MMP.Flips
