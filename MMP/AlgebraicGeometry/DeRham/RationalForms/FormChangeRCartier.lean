module
public import MMP.AlgebraicGeometry.DeRham.RationalForms.FormDivisor
public import MMP.AlgebraicGeometry.SpreadingOut.CanonicalDivisor

/-!
# Changing a rational top form preserves `ℝ`-Cartierness

Let `X` be a normal variety of dimension `n` over a perfect field `k`, with structure morphism
`sX : X ⟶ Spec k`, and let `Δ` be an `ℝ`-divisor on `X`. A nonzero rational `n`-form `σ` on `X`
has a Weil divisor `formDivisor sX σ`. Any two nonzero rational `n`-forms `σ` and `σ'` differ by a
nonzero rational function `φ`, so the divisor of `σ'` is the divisor of `σ` plus the principal
divisor of `φ`. Principal divisors are Cartier, hence `formDivisor sX σ + Δ` is `ℝ`-Cartier if and
only if `formDivisor sX σ' + Δ` is.

## Main results

* `isCartierCombination_formDivisor_add`: for nonzero rational `n`-forms `σ` and `σ'` on `X`, if
  `formDivisor sX σ + Δ` is `ℝ`-Cartier, then so is `formDivisor sX σ' + Δ`.

## Implementation notes

Birkar–Cascini–Hacon–McKernan [BCHM] work over `ℂ`; `isCartierCombination_formDivisor_add` is
stated over any perfect field `k`, where the nonzero rational `n`-forms on an `n`-dimensional
normal variety form a single orbit under multiplication by `k(X)ˣ`. The hypothesis
`hn : topologicalKrullDim X = n` of `isCartierCombination_formDivisor_add` makes the elements of
`RationalTopForms sX n` top forms.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

/-- **Changing the top form.** On a normal variety `X` of dimension `n` over a perfect field, if
`formDivisor sX σ + Δ` is `ℝ`-Cartier for a nonzero rational top form `σ`, then
`formDivisor sX σ' + Δ` is `ℝ`-Cartier for every nonzero rational top form `σ'`. -/
@[mmp "lem_bpr_form_change_r_cartier"]
public theorem isCartierCombination_formDivisor_add {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] (hX : IsNormalVariety k sX) {n : ℕ}
    (hn : topologicalKrullDim X = n) {σ σ' : RationalTopForms sX n} (hσ : σ ≠ 0) (hσ' : σ' ≠ 0)
    {Δ : RDivisor X}
    (h : MMP.Flips.IsCartierCombination (Divisor.toRDivisor (formDivisor sX σ) + Δ)) :
    MMP.Flips.IsCartierCombination (Divisor.toRDivisor (formDivisor sX σ') + Δ) := by
  obtain ⟨φ, hφ⟩ := MMP.Spreading.CanonExist.linearlyEquivalent_topFormDivisor hX hn hσ'
    (MMP.Spreading.CanonExist.isCanonicalDivisor_topFormDivisor hX hn hσ)
  obtain ⟨m, r, L, hL, hD⟩ := h
  have e : Divisor.toRDivisor (formDivisor sX σ') + Δ =
      (Divisor.toRDivisor (formDivisor sX σ) + Δ) +
        Divisor.toRDivisor (principalDivisor φ) := by
    rw [← hφ, map_sub]
    abel
  rw [e]
  refine ⟨m + 1, Fin.snoc r 1, Fin.snoc L (principalDivisor φ), fun j => ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa using Divisor.isCartier_principalDivisor φ
    · simpa using hL i
  · rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, one_smul]
    rw [← hD]
    rfl

end MMP.Mori

end
