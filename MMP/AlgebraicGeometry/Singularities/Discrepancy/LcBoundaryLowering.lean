module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Divisor.EffectiveRCartierPositivity
public import MMP.AlgebraicGeometry.MMP.Contraction.SmallContractionBasics
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyComparison

/-!
# Lowering the boundary of a log canonical pair

Let `(X, Θ)` be a log canonical pair and `Θ'` an `ℝ`-divisor with `0 ≤ Θ' ≤ Θ` and
`K_X + Θ'` `ℝ`-Cartier. Then `(X, Θ')` is log canonical: `Θ'` is again a boundary, and since
discrepancies decrease as the boundary increases, `a(F, Θ') ≥ a(F, Θ) ≥ -1` for every divisor `F`
of `k(X)` with nonempty center on `X`.

## Main results

* `Flips.IsLogCanonical.of_le`: an effective `ℝ`-divisor below the boundary of a log
  canonical pair, with `K_X + Θ'` `ℝ`-Cartier, again gives a log canonical pair.

## Implementation notes

The variety is a `k`-scheme `X` with structure morphism `sX : X ⟶ Spec k` over a perfect field
`k`, where [BCHM] works over `k = ℂ`. Log canonicity is `Flips.IsLogCanonical`, computed with
an explicit canonical divisor `K` of dimension `n`, the same for both pairs. The inequalities
`0 ≤ Θ' ≤ Θ` are the coefficientwise order on `ℝ`-divisors.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Flips

open MMP.Mori
open scoped WithZero

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- Every presentation `G = ∑ r_j L_j` by Cartier divisors and every divisor `E` over `X`
realizing `F` compute some multiplicity `mult_F(G)`. -/
private lemma exists_isMultiplicityAlong_aux {G : RDivisor X} {m : ℕ} {r : Fin m → ℝ}
    {L : Fin m → Divisor X} {F : Valuation X.functionField ℤᵐ⁰} {E : ProperDivisorOver k sX}
    (hLc : ∀ j, (L j).IsCartier) (hX : IsNormalVariety k sX) (hF : HasNonemptyCenter k sX F)
    (hE : E.valuation = F) (hG : G = ∑ j, r j • Divisor.toRDivisor (L j)) :
    ∃ μ : ℝ, IsMultiplicityAlong sX G r L F E μ := by
  have := E.isIntegral
  have := E.isLocallyNoetherian
  have := E.isNormal
  have := E.isDominant
  have : IsProper E.f := E.isProper
  have : CompactSpace E.Y := QuasiCompact.compactSpace_of_compactSpace E.f
  choose M hM using fun j => MMP.Threefold.Bridges.exists_isPullback_of_isDominant E.f (hLc j)
  exact ⟨_, hX, hF, hE, hLc, hG, M, fun j => ⟨_, hM j⟩, rfl⟩

/-- If `(X, Θ)` is log canonical and `Θ'` is an `ℝ`-divisor with `0 ≤ Θ' ≤ Θ` and `K_X + Θ'`
`ℝ`-Cartier, then `(X, Θ')` is log canonical. -/
@[mmp "lem_bcv_lc_lower"]
public theorem IsLogCanonical.of_le [PerfectField k] {n : ℕ} {K : Divisor X}
    {Θ Θ' : RDivisor X} (h : IsLogCanonical sX n K Θ) (h0 : 0 ≤ Θ') (hle : Θ' ≤ Θ)
    (hc : IsCartierCombination (Divisor.toRDivisor K + Θ')) :
    IsLogCanonical sX n K Θ' := by
  obtain ⟨⟨hX, hB⟩, hK, hcΘ, hdisc⟩ := h
  refine ⟨⟨hX, fun P => ⟨h0 P, (hle P).trans (hB P).2⟩⟩, hK, hc, fun F hF a' ha' => ?_⟩
  obtain ⟨-, -, -, E₂, ω₂, m₂, r₂, L₂, hE₂, hω₂, -, -, -, hL₂c, hsum₂, -⟩ := id ha'
  obtain ⟨m, r, L, hL, hsum⟩ := hcΘ
  obtain ⟨m', r', L', hL', hsum'⟩ := hc
  have hsum1 : Divisor.toRDivisor K + Θ = ∑ j, r j • Divisor.toRDivisor (L j) := hsum
  have hsum1' : Divisor.toRDivisor K + Θ' = ∑ j, r' j • Divisor.toRDivisor (L' j) := hsum'
  obtain ⟨μ, hμ⟩ := exists_isMultiplicityAlong_aux (G := Θ - Θ') (r := Fin.append r (-r'))
    (L := Fin.append L L') (E := E₂) (Fin.addCases (fun j => by simpa using hL j)
      (fun j => by simpa using hL' j)) hX hF hE₂ (by
      simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.neg_apply, neg_smul,
        Finset.sum_neg_distrib, ← hsum1, ← hsum1']
      abel)
  have h1 := hdisc F hF _ (IsDiscrepancy.sub_of_isMultiplicityAlong ha' hμ)
  have h2 := hμ.nonneg (sub_nonneg.mpr hle)
  linarith

end MMP.Flips
