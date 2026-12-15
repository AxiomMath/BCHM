module
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.OrderLinear
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.OrderNonneg
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.RepresentativeBound
public import MMP.AlgebraicGeometry.MMP.ExceptionalCodimensionCartier

/-!
# Subtracting the fixed part from a big divisor

Let `X` be a smooth projective variety over `ℂ`, `D` a big `ℝ`-divisor on `X` and `F ≥ 0` an
`ℝ`-divisor with `coeff_Γ(F) ≤ o_Γ(D)` for every prime divisor `Γ` of `X`. Then for every divisor
`E` over `X`, `o_E(D - F) = o_E(D) - ord_E(F)`. Indeed, `D'' ↦ D'' + F` maps `|D - F|_ℚ` into
`|D|_ℚ`, and by the hypothesis every `D' ∈ |D|_ℚ` dominates `F`, so `D' ↦ D' - F` maps `|D|_ℚ`
into `|D - F|_ℚ`; the order `ord_E` is additive on these divisors.

## Main results

* `Mori.DivisorOver.asymptoticOrder_sub_add_ord`: `o_E(D - F) + ord_E(F) = o_E(D)`.

## Implementation notes

The asymptotic order `Mori.DivisorOver.asymptoticOrder` takes values in `ℝ≥0∞`, and the order
`Mori.DivisorOver.ord` in `ℝ`. The identity is stated additively, `o_E(D - F) + ord_E(F) = o_E(D)`
with `ord_E(F)` entering through `ENNReal.ofReal`. Since `ord_E(F) ≥ 0` for the effective `F` and
both asymptotic orders are finite (`D` and `D - F` are big), this is the real identity
`o_E(D - F) = o_E(D) - ord_E(F)`; unlike the truncated subtraction of `ℝ≥0∞` it also records
`ord_E(F) ≤ o_E(D)`. For a prime divisor `Γ`, `o_Γ(D)` is the asymptotic order along
`Mori.DivisorOver.ofPrimeDivisor ℂ hX Γ`, which needs the normal variety structure `hX` of `X`.
Smoothness is `AlgebraicGeometry.IsSmoothVariety ℂ sX` and bigness is `Mori.RDivisor.IsBigOver`
along `sX`, which contains projectivity.

## References

* [N. Nakayama, *Zariski-decomposition and abundance*][Nakayama2004], III.1
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.DivisorOver

/-- **Subtracting the fixed part, big case.** Let `X` be a smooth projective variety over `ℂ`,
`D` a big `ℝ`-divisor on `X`, `F ≥ 0` an `ℝ`-divisor with `coeff_Γ(F) ≤ o_Γ(D)` for every prime
divisor `Γ` of `X`, and `E` a divisor over `X`. Then `o_E(D - F) + ord_E(F) = o_E(D)`, that is,
`o_E(D - F) = o_E(D) - ord_E(F)`. -/
@[mmp "lem_nak_order_subtract"]
public theorem asymptoticOrder_sub_add_ord {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    (hX : IsNormalVariety ℂ sX) (E : DivisorOver ℂ sX) {D F : RDivisor X}
    (hD : D.IsBigOver sX) (hF₀ : 0 ≤ F)
    (hF : ∀ Γ : PrimeDivisor X,
      ENNReal.ofReal (F.coeff Γ) ≤ (ofPrimeDivisor ℂ hX Γ).asymptoticOrder D) :
    E.asymptoticOrder (D - F) + ENNReal.ofReal (E.ord F) = E.asymptoticOrder D := by
  classical
  have hcart : ∀ G : Divisor X, G.IsCartier :=
    (Divisor.cartier_weil_dictionary_of_isSmoothVariety ℂ sX).1
  have hCC : ∀ G : RDivisor X, MMP.Flips.IsCartierCombination G := fun G =>
    Helpers_lem_bsl_snc_terminal.isCartierCombination_of_forall_isCartier hcart G
  have hc : 0 ≤ E.ord F := ord_nonneg E hF₀
  have key : ∀ A B : RDivisor X, E.ord (A + B) = E.ord A + E.ord B := by
    intro A B
    have := ord_smul_add_smul E (hCC A) (hCC B) 1 1
    simpa using this
  unfold asymptoticOrder
  apply le_antisymm
  · refine le_iInf₂ fun D' hD' => ?_
    have hdom : F ≤ D' := fun Γ => by
      have h := (hF Γ).trans (asymptoticOrder_ofPrimeDivisor_le_coeff hX Γ hD')
      exact (ENNReal.ofReal_le_ofReal_iff (hD'.1 Γ)).1 h
    have hmem : D' - F ∈ (D - F).rationalLinearSystem := by
      refine ⟨sub_nonneg.2 hdom, ?_⟩
      obtain ⟨k, q, φ, h⟩ := hD'.2
      exact ⟨k, q, φ, by rw [show D' - F - (D - F) = D' - D by abel]; exact h⟩
    calc (⨅ D'' ∈ (D - F).rationalLinearSystem, ENNReal.ofReal (E.ord D''))
          + ENNReal.ofReal (E.ord F)
        ≤ ENNReal.ofReal (E.ord (D' - F)) + ENNReal.ofReal (E.ord F) :=
          add_le_add_left (iInf₂_le (f := fun D'' (_ : D'' ∈ (D - F).rationalLinearSystem) =>
            ENNReal.ofReal (E.ord D'')) _ hmem) _
      _ = ENNReal.ofReal (E.ord (D' - F) + E.ord F) :=
          (ENNReal.ofReal_add (ord_nonneg E (sub_nonneg.2 hdom)) hc).symm
      _ = ENNReal.ofReal (E.ord D') := by rw [← key, sub_add_cancel]
  · rw [← tsub_le_iff_right]
    refine le_iInf₂ fun D'' hD'' => ?_
    rw [tsub_le_iff_right]
    have hmem : D'' + F ∈ D.rationalLinearSystem := by
      refine ⟨add_nonneg hD''.1 hF₀, ?_⟩
      obtain ⟨k, q, φ, h⟩ := hD''.2
      exact ⟨k, q, φ, by rw [show D'' + F - D = D'' - (D - F) by abel]; exact h⟩
    calc (⨅ D' ∈ D.rationalLinearSystem, ENNReal.ofReal (E.ord D'))
        ≤ ENNReal.ofReal (E.ord (D'' + F)) :=
          iInf₂_le (f := fun D' (_ : D' ∈ D.rationalLinearSystem) =>
            ENNReal.ofReal (E.ord D')) _ hmem
      _ = ENNReal.ofReal (E.ord D'' + E.ord F) := by rw [key]
      _ = ENNReal.ofReal (E.ord D'') + ENNReal.ofReal (E.ord F) :=
          ENNReal.ofReal_add (ord_nonneg E hD''.1) hc

end MMP.Mori.DivisorOver

end
