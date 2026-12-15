module
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.OrderAlongDivisor
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackLinear
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties

/-!
# Linearity of the order along a divisor over a variety

Let `X` be a normal variety and `(Y, f, E)` a divisor over `X`. The order
`ord_E(D) = coeff_E(f^*D)` (`DivisorOver.ord`) is `ℝ`-linear on `ℝ`-Cartier divisors: for
`ℝ`-Cartier divisors `D₁, D₂` on `X` and `a₁, a₂ ∈ ℝ`,
`ord_E(a₁ D₁ + a₂ D₂) = a₁ ord_E(D₁) + a₂ ord_E(D₂)`.

## Main results

* `DivisorOver.ord_smul_add_smul`: the order along `E` is `ℝ`-linear on `ℝ`-Cartier divisors.

## Implementation notes

The hypothesis that `D₁` and `D₂` are `ℝ`-Cartier (`Flips.IsCartierCombination`) cannot be
dropped: `DivisorOver.ord` is `0` on an `ℝ`-divisor with no pull-back along `f`, so for an
`ℝ`-divisor `D₁` on `X` that is not `ℝ`-Cartier, a Cartier divisor `C` on `X` and `D₂ = C - D₁`,
one has `ord_E(D₁ + D₂) = ord_E(C)` while `ord_E(D₁) + ord_E(D₂) = 0`, since `D₂` is not
`ℝ`-Cartier either.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.3
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.DivisorOver

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsLocallyNoetherian X] [IsNormal X]

/-- **Linearity of the order.** For a divisor `E` over a normal variety `X`, `ℝ`-Cartier divisors
`D₁, D₂` on `X` and `a₁, a₂ ∈ ℝ`, `ord_E(a₁ D₁ + a₂ D₂) = a₁ ord_E(D₁) + a₂ ord_E(D₂)`. -/
@[mmp "lem_nak_order_linear"]
public theorem ord_smul_add_smul (E : DivisorOver k sX) {D₁ D₂ : RDivisor X}
    (hD₁ : MMP.Flips.IsCartierCombination D₁) (hD₂ : MMP.Flips.IsCartierCombination D₂)
    (a₁ a₂ : ℝ) :
    E.ord (a₁ • D₁ + a₂ • D₂) = a₁ * E.ord D₁ + a₂ * E.ord D₂ := by
  haveI := E.isIntegral
  haveI := E.isNormal
  haveI := E.isLocallyNoetherian
  haveI := E.isDominant
  haveI : CompactSpace E.Y := by
    haveI := E.isNormalVariety.1.toLocallyOfFiniteType
    haveI := E.isNormalVariety.1.toQuasiCompact
    exact QuasiCompact.compactSpace_of_compactSpace (E.f ≫ sX)
  have key : ∀ {D : RDivisor X} {G : RDivisor E.Y},
      MMP.Flips.IsRCartierPullback E.f D G → E.ord D = G.coeff E.E := by
    intro D G hG
    have h : ∃ G : RDivisor E.Y, MMP.Flips.IsRCartierPullback E.f D G := ⟨G, hG⟩
    unfold ord
    rw [dif_pos h, MMP.Flips.IsRCartierPullback.eq E.f h.choose_spec hG]
  obtain ⟨G₁, h₁, -⟩ := MMP.Flips.existsUnique_isRCartierPullback E.f hD₁
  obtain ⟨G₂, h₂, -⟩ := MMP.Flips.existsUnique_isRCartierPullback E.f hD₂
  rw [key (MMP.Flips.IsRCartierPullback.smul_add_smul h₁ h₂ a₁ a₂), key h₁, key h₂]
  simp [MMP.Mori.DivisorWithCoeffs.coeff_apply]

end MMP.Mori.DivisorOver
