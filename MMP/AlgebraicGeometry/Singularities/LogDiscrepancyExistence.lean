module

public import MMP.AlgebraicGeometry.Singularities.DiscrepancyExistence

/-!
# Existence of log discrepancies

Let `X` be a normal variety over a perfect field `k`, `K` a canonical divisor of `X` and `D` an
`ℝ`-divisor with `K + D` `ℝ`-Cartier. Then every divisor `E` over `X` with a proper model has a
log discrepancy `a_ℓ(E, X, D)` computed with `K`: over a perfect field `K` is the divisor of a
rational top form `ω`, and a presentation `K + D = ∑ r_j L_j` by Cartier divisors pulls back to
the model of `E`.

## Main results

* `MMP.Flips.exists_isLogDiscrepancy_of_isCanonicalDivisor`: every divisor with proper model over
  `X` has a log discrepancy computed with a canonical divisor `K`, once `K + D` is `ℝ`-Cartier.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-- For a canonical divisor `K` of a normal variety over a perfect field, with `K + D`
`ℝ`-Cartier, every divisor over `X` with a proper model has a log discrepancy computed with
`K`. -/
theorem exists_isLogDiscrepancy_of_isCanonicalDivisor
    {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] {n : ℕ} {K : Divisor X} {D : RDivisor X}
    (hX : IsNormalVariety k sX) (hK : K.IsCanonicalDivisor sX n)
    (hKD : IsCartierCombination (Divisor.toRDivisor K + D))
    (E : ProperDivisorOver k sX) : ∃ b, IsLogDiscrepancy sX n K D E.valuation b := by
  obtain ⟨ω, hω0, hω⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hX hK
  have hDiv : divisorOfForm ω = K :=
    DivisorWithCoeffs.ext' fun Γ => by rw [coeff_divisorOfForm, hω]
  obtain ⟨m, r, L, hLc, hsum⟩ := id hKD
  rw [← hDiv] at hsum
  obtain ⟨a, ha⟩ :=
    exists_isDiscrepancyWith_of_isCartier hX hK.topologicalKrullDim_eq hω0 hLc hsum E
  exact ⟨1 + a, a, ⟨hK, hKD, E.hasNonemptyCenter, E, ω, m, r, L, rfl, hDiv, ha⟩, rfl⟩

end MMP.Flips

@[deprecated MMP.Flips.exists_isLogDiscrepancy_of_isCanonicalDivisor (since := "2026-11-27")]
alias Helpers_lem_bcv_lc_combination_non_klt_centres.exists_isLogDiscrepancy_of_canonical :=
  MMP.Flips.exists_isLogDiscrepancy_of_isCanonicalDivisor
