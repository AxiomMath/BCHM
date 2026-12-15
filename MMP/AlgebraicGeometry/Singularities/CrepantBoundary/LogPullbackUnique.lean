module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.CrepantBoundary.Defs
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties

/-!
# Uniqueness of the log pull-back decomposition

Let `f : Y ⟶ X` be a dominant morphism of normal varieties, `Δ` an `ℝ`-divisor on `X`, `σ ≠ 0`
a rational top form on `X`, `K_X = div_X(σ)` (`formDivisor`), `K_Y = div_Y(f^*σ)` (`divisorOfForm`
of `pullbackRationalPluriForms`), and `Δ_Y` an `ℝ`-divisor on `Y` with `K_Y + Δ_Y = f^*(K_X + Δ)`,
that is, `IsCrepantBoundaryWith`. The *log pull-back* decomposes `Δ_Y` as `Γ - E` with boundary
part `Γ = Δ_Y⁺ = ∑_G max(coeff_G Δ_Y, 0) G` and exceptional part
`E = Δ_Y⁻ = ∑_G max(-coeff_G Δ_Y, 0) G`, so that `K_Y + Γ = f^*(K_X + Δ) + E`.

The log pull-back decomposition is unique: if `Γ' ≥ 0` and `E' ≥ 0` are `ℝ`-divisors on `Y` without
common component and `K_Y + Γ' = f^*(K_X + Δ) + E'`, then `Γ' = Δ_Y⁺` and `E' = Δ_Y⁻`. Indeed
`Γ' - E' = Δ_Y`, and at each prime divisor `G` the coefficients `a, b ≥ 0` of `Γ'` and `E'` satisfy
`a b = 0` and `a - b = coeff_G Δ_Y`, which forces `a = max(coeff_G Δ_Y, 0)` and
`b = max(-coeff_G Δ_Y, 0)`.

## Main results

* `IsCrepantBoundaryWith.eq_posPart_and_eq_negPart`: an effective decomposition
  `K_Y + Γ' = f^*(K_X + Δ) + E'` without common components has `Γ' = Δ_Y⁺` and `E' = Δ_Y⁻`.

## Implementation notes

The boundary part and the exceptional part of the log pull-back are the lattice positive and
negative parts `Δ_Y⁺` and `Δ_Y⁻` of `Δ_Y` in the lattice-ordered group of `ℝ`-divisors, whose
coefficients are `max(coeff_G Δ_Y, 0)` and `max(-coeff_G Δ_Y, 0)`. The pull-back `f^*(K_X + Δ)`
is a relation (`IsRCartierPullback`), so the identity `K_Y + Γ' = f^*(K_X + Δ) + E'` is stated as:
`K_Y + Γ' - E'` is a pull-back of `K_X + Δ`. "Without common component" is the disjointness of the
supports of `Γ'` and `E'`. `IsCrepantBoundaryWith.eq_posPart_and_eq_negPart` is stated for a
dominant morphism over an arbitrary field `k`, which generalises the setting of [BCHM], a proper
birational morphism of normal varieties over `ℂ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Flips

open MMP.Mori

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
  [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]

/-- **Uniqueness of the log pull-back decomposition.** Let `Δ_Y` be the crepant boundary of the
`ℝ`-divisor `Δ` along a dominant morphism `f : Y ⟶ X` of normal varieties, computed with the
rational top form `σ`, and put `K_X = div_X(σ)`, `K_Y = div_Y(f^*σ)`. If `Γ' ≥ 0` and `E' ≥ 0`
are `ℝ`-divisors on `Y` without common component such that `K_Y + Γ' = f^*(K_X + Δ) + E'`, then
`Γ'` is the boundary part `Δ_Y⁺` and `E'` is the exceptional part `Δ_Y⁻` of the log pull-back. -/
@[mmp "lem_bpr_log_pullback_unique"]
public theorem IsCrepantBoundaryWith.eq_posPart_and_eq_negPart {f : Y ⟶ X} [IsDominant f]
    [LocallyOfFiniteType (f ≫ sX)] {n : ℕ} {σ : RationalTopForms sX n} {Δ : RDivisor X}
    {ΔY : RDivisor Y} (hΔY : IsCrepantBoundaryWith sX f σ Δ ΔY) {Γ' E' : RDivisor Y}
    (hΓ' : 0 ≤ Γ') (hE' : 0 ≤ E') (hdisj : Disjoint Γ'.support E'.support)
    (hpb : IsRCartierPullback f (Divisor.toRDivisor (formDivisor sX σ) + Δ)
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f (σ.toPluriForms sX))) +
        Γ' - E')) :
    Γ' = ΔY⁺ ∧ E' = ΔY⁻ := by
  have h := IsRCartierPullback.eq f hpb hΔY.2.2
  have hΔ : ΔY = Γ' - E' := by
    have h' : Γ' - E' = ΔY := by
      have := h
      rw [add_sub_assoc] at this
      exact add_left_cancel this
    exact h'.symm
  have key : ∀ G, Γ' G = max (ΔY G) 0 ∧ E' G = max (-ΔY G) 0 := by
    intro G
    have hc : ΔY G = Γ' G - E' G := by rw [hΔ]; simp
    have ha : 0 ≤ Γ' G := hΓ' G
    have hb : 0 ≤ E' G := hE' G
    have hab : Γ' G = 0 ∨ E' G = 0 := by
      by_contra hne
      rw [not_or] at hne
      apply Finset.disjoint_left.mp hdisj (Finsupp.mem_support_iff.mpr hne.1)
      exact Finsupp.mem_support_iff.mpr hne.2
    rw [hc]
    rcases hab with h0 | h0
    · rw [h0]
      constructor
      · simp [hb]
      · simp [hb]
    · rw [h0]
      constructor
      · simp [ha]
      · simp [ha]
  constructor
  · refine Finsupp.ext fun G => ?_
    rw [(key G).1]
    simp [posPart_def, Finsupp.sup_apply]
  · refine Finsupp.ext fun G => ?_
    rw [(key G).2]
    simp [negPart_def, Finsupp.sup_apply]

end MMP.Flips
