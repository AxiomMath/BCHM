module

public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Divisor.EffectiveRCartierPositivity
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyComparison

/-!
# Lowering the boundary of a klt pair

Let `(X, Δ)` be a Kawamata log terminal pair and `Δ'` an `ℝ`-divisor with `0 ≤ Δ' ≤ Δ` and
`K_X + Δ'` `ℝ`-Cartier. Then `(X, Δ')` is again Kawamata log terminal: `Δ'` is a boundary because
`Δ` is one, and discrepancies only increase when the boundary decreases, so every log discrepancy
`a_ℓ(F, Δ')` dominates `a_ℓ(F, Δ) > 0`.

## Main results

* `Flips.IsKawamataLogTerminal.of_le`: klt is preserved by lowering the boundary.

## Implementation notes

The base field `k` is assumed perfect; this is the setting in which discrepancies with respect to
two comparable boundaries are compared.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
* [J. Kollár et al., *Flips and abundance for algebraic threefolds*][KollarFlips], 2.13.5
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

variable {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- With a presentation of `div(ω) + D` by Cartier divisors, every divisor over `X` (with proper
model) has a discrepancy computed with these choices. -/
private theorem exists_isDiscrepancyWith_of_presentation (hX : IsNormalVariety k sX) {n : ℕ}
    (hn : topologicalKrullDim X = n) {D : RDivisor X} {ω : RationalPluriForms sX n 1}
    (hω : ω ≠ 0) {m : ℕ} {r : Fin m → ℝ} {L : Fin m → Divisor X} (hLc : ∀ j, (L j).IsCartier)
    (hsum : Divisor.toRDivisor (divisorOfForm ω) + D = ∑ j, r j • Divisor.toRDivisor (L j))
    (E : ProperDivisorOver k sX) : ∃ b, IsDiscrepancyWith sX n D ω r L E b := by
  haveI := E.isIntegral
  haveI := E.isNormal
  haveI := E.isLocallyNoetherian
  haveI := E.isDominant
  haveI := E.isProper
  haveI : CompactSpace E.Y := QuasiCompact.compactSpace_of_compactSpace E.f
  choose L' hL' using fun j => MMP.Threefold.Bridges.exists_isPullback_of_isDominant E.f (hLc j)
  exact ⟨_, hX, hn, hω, hLc, hsum, L', fun j => ⟨_, hL' j⟩, rfl⟩

/-- **Klt is preserved by lowering the boundary.** If `(X, Δ)` is klt and `Δ'` is an `ℝ`-divisor
with `0 ≤ Δ' ≤ Δ` and `K_X + Δ'` `ℝ`-Cartier, then `(X, Δ')` is klt. -/
@[mmp "lem_bfd_klt_smaller_boundary"]
public theorem IsKawamataLogTerminal.of_le {n : ℕ} {K : Divisor X} {Δ Δ' : RDivisor X}
    (h : IsKawamataLogTerminal sX n K Δ) (h₀ : 0 ≤ Δ') (hle : Δ' ≤ Δ)
    (hC : IsCartierCombination (Divisor.toRDivisor K + Δ')) :
    IsKawamataLogTerminal sX n K Δ' := by
  obtain ⟨hlv, hK, hC0, hpos⟩ := h
  refine ⟨⟨hlv.isNormalVariety, fun E => ⟨h₀ E, (hle E).trans (hlv.isBoundary E).2⟩⟩, hK, hC, ?_⟩
  intro F hF b hb
  obtain ⟨a', ha', rfl⟩ := hb
  obtain ⟨-, -, -, E, ω, m, r, L, hE, hω, hwd⟩ := id ha'
  obtain ⟨hX, hn, hω0, -⟩ := hwd
  obtain ⟨m₂, r₂, L₂, hLc₂, hsum₂⟩ := id hC0
  rw [← hω] at hsum₂
  obtain ⟨a, ha⟩ := exists_isDiscrepancyWith_of_presentation hX hn hω0 hLc₂ hsum₂ E
  have hdisc : IsDiscrepancy sX n K Δ F a :=
    ⟨hK, hC0, hF, E, ω, m₂, r₂, L₂, hE, hω, ha⟩
  have h1 := hpos F hF (1 + a) ⟨a, hdisc, rfl⟩
  have h2 := IsDiscrepancy.le_of_le hdisc ha' hle
  linarith

end MMP.Flips
