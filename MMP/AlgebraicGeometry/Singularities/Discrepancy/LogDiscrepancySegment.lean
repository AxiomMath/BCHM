module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Contraction.Defs
public import MMP.AlgebraicGeometry.MMP.Contraction.SmallContractionBasics
public import MMP.AlgebraicGeometry.Singularities.BoundaryPerturbation

/-!
# Log discrepancies are affine along a segment of boundaries

Let `X` be a normal variety over a perfect field `k` with a canonical divisor `K_X`, and let
`Θ₁`, `Θ₂` be `ℝ`-divisors on `X` with `K_X + Θ₁` and `K_X + Θ₂` `ℝ`-Cartier. For `t ∈ ℝ` put
`Θ_t = (1 - t) Θ₁ + t Θ₂`. Then for every divisor `F` of `k(X)` with nonempty centre on `X`,
`a_ℓ(F, X, Θ_t) = (1 - t) a_ℓ(F, X, Θ₁) + t a_ℓ(F, X, Θ₂)`. Indeed, if `μ = mult_F(Θ₂ - Θ₁)`
then `a(F, Θ₂) = a(F, Θ₁) - μ` and `a(F, Θ_t) = a(F, Θ₁) - t μ`, since the discrepancy is affine
in the boundary.

## Main results

* `Flips.IsLogDiscrepancy.one_sub_smul_add_smul`: if `b₁ = a_ℓ(F, X, Θ₁)` and
  `b₂ = a_ℓ(F, X, Θ₂)`, then `(1 - t) b₁ + t b₂ = a_ℓ(F, X, (1 - t) Θ₁ + t Θ₂)`.

## Implementation notes

The log discrepancy is the relation `Flips.IsLogDiscrepancy` between a valuation and a real number;
it records that `K_X + Θ` is `ℝ`-Cartier and that `F` has nonempty centre on `X`. So the hypotheses
that `K_X + Θᵢ` is `ℝ`-Cartier and that `F` has nonempty centre are carried by the two log
discrepancies, and the equality in [BCHM] is stated as: `(1 - t) b₁ + t b₂` is the log discrepancy
of `F` with respect to `Θ_t`. [BCHM] also assumes that `K_X + Θ_t` is `ℝ`-Cartier; this follows
from the hypotheses (`Θ_t - Θ₁ = t (Θ₂ - Θ₁)` is `ℝ`-Cartier), so it is not assumed here. [BCHM]
works over `ℂ`; here `k` is any perfect field, over which the log discrepancy is a single number
(`Flips.IsDiscrepancy.eq`).

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry
open scoped WithZero

universe u

namespace MMP.Flips

open MMP.Mori

/-- **Log discrepancies are affine along a segment of boundaries.** Let `X` be a normal variety
of dimension `n` over a perfect field `k`, `K` a canonical divisor and `Θ₁`, `Θ₂` `ℝ`-divisors on
`X`. If `b₁` and `b₂` are the log discrepancies of a divisor `F` of `k(X)` with respect to `Θ₁`
and `Θ₂`, then for every `t ∈ ℝ` the log discrepancy of `F` with respect to
`(1 - t) Θ₁ + t Θ₂` is `(1 - t) b₁ + t b₂`. -/
@[mmp "lem_bcv_log_discrepancy_segment"]
public theorem IsLogDiscrepancy.one_sub_smul_add_smul {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] {n : ℕ} {K : Divisor X} {Θ₁ Θ₂ : RDivisor X}
    {F : Valuation X.functionField ℤᵐ⁰} {b₁ b₂ : ℝ} (h₁ : IsLogDiscrepancy sX n K Θ₁ F b₁)
    (h₂ : IsLogDiscrepancy sX n K Θ₂ F b₂) (t : ℝ) :
    IsLogDiscrepancy sX n K ((1 - t) • Θ₁ + t • Θ₂) F ((1 - t) * b₁ + t * b₂) := by
  obtain ⟨a₁, ha₁, rfl⟩ := h₁
  obtain ⟨a₂, ha₂, rfl⟩ := h₂
  obtain ⟨-, ⟨m₁, r₁, L₁, hL₁, hs₁⟩, hF, E, -, -, -, -, hEF, -, hX, -⟩ := id ha₁
  obtain ⟨-, ⟨m₂, r₂, L₂, hL₂, hs₂⟩, -⟩ := id ha₂
  have hc : ∀ j, (Fin.append L₂ L₁ j).IsCartier :=
    Fin.addCases (fun j => by simpa using hL₂ j) (fun j => by simpa using hL₁ j)
  have hsum : Θ₂ - Θ₁ = ∑ j, Fin.append r₂ (fun i => -r₁ i) j •
      Divisor.toRDivisor (Fin.append L₂ L₁ j) := by
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, neg_smul,
      Finset.sum_neg_distrib]
    have e₁ : ∑ x, r₁ x • Divisor.toRDivisor (L₁ x) = Divisor.toRDivisor K + Θ₁ := hs₁.symm
    have e₂ : ∑ x, r₂ x • Divisor.toRDivisor (L₂ x) = Divisor.toRDivisor K + Θ₂ := hs₂.symm
    rw [e₁, e₂]
    abel
  obtain ⟨μ, hμ⟩ := exists_isMultiplicityAlong_of_eq_sum hc hsum hX hF hEF
  have hμt := hμ.smul t (G' := ((1 - t) • Θ₁ + t • Θ₂) - Θ₁) (by module)
  have h2 := IsDiscrepancy.sub_of_isMultiplicityAlong ha₁ hμ
  have ht := IsDiscrepancy.sub_of_isMultiplicityAlong ha₁ hμt
  have e := ha₂.eq h2
  exact ⟨a₁ - t * μ, ht, by rw [e]; ring⟩

end MMP.Flips
