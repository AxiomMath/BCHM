module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyDefs

/-!
# Linearity of the pull-back of `ℝ`-Cartier divisors

Let `f : Y ⟶ X` be a morphism of normal schemes and `D₁, D₂` `ℝ`-Cartier divisors on `X` with
pull-backs `G₁ = f^*D₁` and `G₂ = f^*D₂`. For `a₁, a₂ ∈ ℝ`, the `ℝ`-divisor `a₁ G₁ + a₂ G₂` is a
pull-back of `a₁ D₁ + a₂ D₂`: concatenating presentations `D₁ = ∑ rⱼ Lⱼ` and `D₂ = ∑ sₖ Mₖ` by
Cartier divisors and scaling gives a presentation of `a₁ D₁ + a₂ D₂`.

## Main results

* `IsRCartierPullback.smul_add_smul`: `f^*(a₁ D₁ + a₂ D₂) = a₁ f^*D₁ + a₂ f^*D₂`.

## Implementation notes

The pull-back of an `ℝ`-Cartier divisor is the relation `IsRCartierPullback f D G` ("`G` is a
pull-back of `D` along `f`"), which determines `G` when `f` is dominant. Linearity is therefore
stated as: pull-backs of `D₁` and `D₂` combine to a pull-back of `a₁ D₁ + a₂ D₂`. The relation
already records that generic points of `Y` map outside the supports of the Cartier divisors used,
so no dominance or integrality hypothesis is needed.

## References

* [J. Kollár et al., *Flips and abundance for algebraic threefolds*][KollarFlips], 2.4.1
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

variable {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y]
  [IsNormal Y]

/-- **The pull-back of `ℝ`-Cartier divisors is linear.** If `G₁` and `G₂` are pull-backs of
`D₁` and `D₂` along `f`, then `a₁ • G₁ + a₂ • G₂` is a pull-back of `a₁ • D₁ + a₂ • D₂`. -/
@[mmp "lem_nak_pullback_linear"]
public theorem IsRCartierPullback.smul_add_smul {f : Y ⟶ X} {D₁ D₂ : RDivisor X}
    {G₁ G₂ : RDivisor Y} (h₁ : IsRCartierPullback f D₁ G₁) (h₂ : IsRCartierPullback f D₂ G₂)
    (a₁ a₂ : ℝ) :
    IsRCartierPullback f (a₁ • D₁ + a₂ • D₂) (a₁ • G₁ + a₂ • G₂) := by
  obtain ⟨m, r, L, L', hL, hD, hpb, hG⟩ := h₁
  obtain ⟨m', r', M, M', hM, hD', hpb', hG'⟩ := h₂
  refine ⟨m + m', Fin.append (a₁ • r) (a₂ • r'), Fin.append L M, Fin.append L' M',
    fun j => Fin.addCases (motive := fun j => (Fin.append L M j).IsCartier)
      (fun i => by simpa using hL i) (fun i => by simpa using hM i) j, ?_,
    fun j => Fin.addCases (motive := fun j => ∃ hB : ∀ Z : irreducibleComponents Y,
        f (componentGenericPoint Y Z) ∉ (Fin.append L M j).supp,
        (Fin.append L M j).IsPullback f hB (Fin.append L' M' j))
      (fun i => by simpa using hpb i) (fun i => by simpa using hpb' i) j, ?_⟩
  · simp [Fin.sum_univ_add, hD, hD', Finset.smul_sum, smul_smul]
  · simp [Fin.sum_univ_add, hG, hG', Finset.smul_sum, smul_smul]

end MMP.Flips
