module
public import MMP.AlgebraicGeometry.Morphisms.Birational.CommonResolution
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyCrepantPullbackDifference

/-!
# Log discrepancies on a common resolution

Let `φ : X ⤏ Y` be a birational map of normal varieties of dimension `n` over a perfect field
`k`, `(W, p, q)` a common resolution of `φ`, and `Δ`, `Γ` `ℝ`-divisors on `X`, `Y` with
`K_X + Δ` and `K_Y + Γ` `ℝ`-Cartier, where `K_X = div_X(ω)` and `K_Y = div_Y(ω)` for a
nonzero rational top form `ω`. For a divisor `ν` of `k(X) = k(W) = k(Y)` with nonempty centre on
`W`, `a_ℓ(ν, Y, Γ) = a_ℓ(ν, X, Δ) + mult_ν(p^*(K_X + Δ) - q^*(K_Y + Γ))`.

With `K_W = div_W(ω)`, `Δ_W = p^*(K_X + Δ) - K_W` and `Γ_W = q^*(K_Y + Γ) - K_W`, discrepancies
are invariant under crepant pull-back, `a(ν, X, Δ) = a(ν, W, Δ_W)` and `a(ν, Y, Γ) = a(ν, W, Γ_W)`,
and `a(ν, W, B)` is affine in the boundary `B` on `W`, with
`Γ_W - Δ_W = -(p^*(K_X + Δ) - q^*(K_Y + Γ))`.

## Main results

* `Mori.IsCommonResolution.isLogDiscrepancy_iff_isLogDiscrepancy_add`: `b` is the log discrepancy
  `a_ℓ(ν, X, Δ)` if and only if `b + μ` is the log discrepancy `a_ℓ(ν, Y, Γ)`, where
  `μ = mult_ν(p^*(K_X + Δ) - q^*(K_Y + Γ))`.

## Implementation notes

The divisor `ν` is a valuation of `k(W)`; it is regarded as a divisor of `k(X)` and of `k(Y)`
through the isomorphisms of function fields induced by `p` and `q`. That `ν` has nonempty
centre on `W` is part of `Flips.IsMultiplicityAlong`, the predicate stating that `μ` is the
multiplicity of `ν`, which also carries a presentation of `p^*(K_X + Δ) - q^*(K_Y + Γ)` by
Cartier divisors and a realization of `ν` over `W`. The pull-backs `p^*(K_X + Δ)` and
`q^*(K_Y + Γ)` are `ℝ`-divisors related to their arguments by `Flips.IsRCartierPullback`, which
records that `K_X + Δ` and `K_Y + Γ` are `ℝ`-Cartier.

The log discrepancy `a_ℓ` is the predicate `Flips.IsLogDiscrepancy` on its value, so the formula
for `a_ℓ(ν, Y, Γ)` is stated as an equivalence. In [BCHM], `K_X` and `K_Y` are the divisors of one
rational top form; in `isLogDiscrepancy_iff_isLogDiscrepancy_add` the forms `ω_X` and `ω_Y`
defining them are required only to pull back to forms with the same divisor on `W`, which is
implied by `ω_Y = φ_* ω_X`. The base field is a perfect field `k`, over which the discrepancy
`a(ν, X, Δ)` is a single real number; [BCHM] works over `ℂ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.6
-/

open CategoryTheory AlgebraicGeometry
open scoped WithZero

universe u

namespace MMP.Mori.IsCommonResolution

open MMP.Mori MMP.Flips

/-- **Log discrepancies on a common resolution.** Let `φ : X ⤏ Y` be a birational map of normal
varieties of dimension `n` over a perfect field `k`, `(W, p, q)` a common resolution of `φ`, and
`ω_X ≠ 0`, `ω_Y ≠ 0` rational top forms on `X`, `Y` whose divisors `K_X = div_X(ω_X)`,
`K_Y = div_Y(ω_Y)` are canonical and whose pull-backs have the same divisor on `W`. Let `Δ`, `Γ`
be `ℝ`-divisors on `X`, `Y`, with `ℝ`-Cartier pull-backs `p^*(K_X + Δ)`, `q^*(K_Y + Γ)` to `W`,
and let `μ` be the multiplicity of `p^*(K_X + Δ) - q^*(K_Y + Γ)` along a divisor `ν` of `k(W)`
with nonempty centre on `W`. Then `b` is the log discrepancy `a_ℓ(ν, X, Δ)` if and only if
`b + μ` is the log discrepancy `a_ℓ(ν, Y, Γ)`. -/
@[mmp "lem_bcv_scaling_common_resolution_log_discrepancy"]
public theorem isLogDiscrepancy_iff_isLogDiscrepancy_add {k : Type u} [Field k] [PerfectField k]
    {X Y W : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]
    (hX : IsNormalVariety k sX) (hY : IsNormalVariety k sY)
    {φ : X.RationalMap Y} {p : W ⟶ X} {q : W ⟶ Y} (hpq : IsCommonResolution sX sY φ p q)
    [LocallyOfFiniteType (p ≫ sX)] [LocallyOfFiniteType (q ≫ sY)]
    {n : ℕ} {ωX : RationalPluriForms sX n 1} {ωY : RationalPluriForms sY n 1}
    (hωX : ωX ≠ 0) (hωY : ωY ≠ 0)
    (hKX : (divisorOfForm ωX).IsCanonicalDivisor sX n)
    (hKY : (divisorOfForm ωY).IsCanonicalDivisor sY n)
    (hω : haveI := hpq.isBirationalMorphism_fst.isDominant
      haveI := hpq.isBirationalMorphism_snd.isDominant
      divisorOfForm (pullbackRationalPluriForms sX p ωX) =
        divisorOfForm (pullbackRationalPluriForms sY q ωY))
    {Δ : RDivisor X} {Γ : RDivisor Y} {pD qD : RDivisor W}
    (hpD : IsRCartierPullback p (Divisor.toRDivisor (divisorOfForm ωX) + Δ) pD)
    (hqD : IsRCartierPullback q (Divisor.toRDivisor (divisorOfForm ωY) + Γ) qD)
    {ν : Valuation W.functionField ℤᵐ⁰} {m : ℕ} {r : Fin m → ℝ} {L : Fin m → Divisor W}
    {E : ProperDivisorOver k (p ≫ sX)} {μ : ℝ}
    (hμ : IsMultiplicityAlong (p ≫ sX) (pD - qD) r L ν E μ) (b : ℝ) :
    haveI := hpq.isBirationalMorphism_fst.isDominant
    haveI := hpq.isBirationalMorphism_snd.isDominant
    IsLogDiscrepancy sX n (divisorOfForm ωX) Δ (ν.comap (functionFieldMap p)) b ↔
      IsLogDiscrepancy sY n (divisorOfForm ωY) Γ (ν.comap (functionFieldMap q)) (b + μ) := by
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  have hWp : IsNormalVariety k (p ≫ sX) := hpq.isNormalVariety
  have hss : q ≫ sY = p ≫ sX := hpq.comp_eq_comp
  have hWq : IsNormalVariety k (q ≫ sY) := by rwa [hss]
  have hω' : divisorOfForm (pullbackRationalPluriForms sX p ωX) =
      divisorOfForm (pullbackRationalPluriForms sY q ωY) := hω
  have hEν : E.valuation = ν := hμ.2.2.1
  obtain ⟨E', hE'⟩ := ProperDivisorOver.exists_valuation_eq_of_structureMorphism_eq hss.symm E
  set K := divisorOfForm (pullbackRationalPluriForms sX p ωX)
  have hXs : ∀ a, MMP.Flips.IsDiscrepancy sX n (divisorOfForm ωX) Δ
      (ν.comap (functionFieldMap p)) a ↔
      MMP.Flips.IsDiscrepancy (p ≫ sX) n K (pD - Divisor.toRDivisor K) ν a := fun a => by
    have := isDiscrepancy_comap_functionFieldMap_iff_sub hX hωX hKX p hWp
      hpq.isBirationalMorphism_fst hpD E a
    rwa [hEν] at this
  have hYs : ∀ a, MMP.Flips.IsDiscrepancy sY n (divisorOfForm ωY) Γ
      (ν.comap (functionFieldMap q)) a ↔
      MMP.Flips.IsDiscrepancy (p ≫ sX) n K (qD - Divisor.toRDivisor K) ν a := fun a => by
    have := isDiscrepancy_comap_functionFieldMap_iff_sub hY hωY hKY q hWq
      hpq.isBirationalMorphism_snd hqD E' a
    rw [hE', hEν, ← hω'] at this
    exact this.trans (isDiscrepancy_congr_structureMorphism hss)
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨a + μ, (hYs _).mpr ?_, by ring⟩
    have h2 := ((hXs a).mp ha).sub_of_isMultiplicityAlong
      (by rw [sub_sub_sub_cancel_right, ← neg_sub]; exact hμ.neg)
    rwa [sub_neg_eq_add] at h2
  · rintro ⟨a, ha, hb⟩
    refine ⟨a - μ, (hXs _).mpr ?_, by linarith⟩
    exact ((hYs a).mp ha).sub_of_isMultiplicityAlong (by rwa [sub_sub_sub_cancel_right])

end MMP.Mori.IsCommonResolution
