module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.Defs
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Positivity.Big.BigOpen
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.BigFinite
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.Convexity

/-!
# Continuity of the asymptotic order at a big divisor

Let `X` be a smooth projective variety over `ℂ`, `E` a divisor over `X`, `D` a big `ℝ`-divisor
on `X` and `(Bᵢ)_{i ∈ ι}` a finite family of `ℝ`-divisors on `X`. Then the asymptotic order
`o_E` is continuous at `D` along the directions `Bᵢ`: for every `ε > 0` there is `δ > 0` such
that `|o_E(D + ∑ tᵢ Bᵢ) - o_E(D)| < ε` whenever `|tᵢ| < δ` for every `i`.

## Main results

* `Mori.DivisorOver.continuousAt_asymptoticOrder_add_sum_smul`: the map
  `t ↦ o_E(D + ∑ᵢ tᵢ • Bᵢ)` from `ι → ℝ` to `ℝ≥0∞` is continuous at `t = 0` when `D` is big.

## Implementation notes

The asymptotic order `Mori.DivisorOver.asymptoticOrder` takes values in `ℝ≥0∞`, and the statement
is continuity at `0` of `t ↦ o_E(D + ∑ᵢ tᵢ • Bᵢ)` for the product topology on `ι → ℝ` and the order
topology on `ℝ≥0∞`. Since `D` is big, `o_E(D)` is finite, and a neighbourhood of a finite point of
`ℝ≥0∞` is a neighbourhood in `ℝ≥0`; so this continuity says exactly that for every `ε > 0` there is
`δ > 0` with `o_E(D + ∑ tᵢ Bᵢ)` finite and within `ε` of `o_E(D)` whenever `|tᵢ| < δ` for all `i`
(the sup-norm balls form a basis of neighbourhoods of `0` in `ι → ℝ`). The divisors `Bᵢ` are
indexed by an arbitrary finite type `ι`.

## References

* [N. Nakayama, *Zariski-decomposition and abundance*][Nakayama2004], III.1
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.DivisorOver

/-- Let `X` be a smooth projective variety over `ℂ` with structure morphism `sX`, `E` a divisor
over `X`, `D` a big `ℝ`-divisor and `Bᵢ` (`i ∈ ι`, `ι` finite) `ℝ`-divisors on `X`. Then
`t ↦ o_E(D + ∑ᵢ tᵢ • Bᵢ)` is continuous at `t = 0`. -/
@[mmp "lem_nak_order_continuous"]
public theorem continuousAt_asymptoticOrder_add_sum_smul {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] (E : DivisorOver ℂ sX) {D : RDivisor X} (hD : D.IsBigOver sX) {ι : Type*}
    [Fintype ι] (B : ι → RDivisor X) :
    ContinuousAt (fun t : ι → ℝ => E.asymptoticOrder (D + ∑ i, t i • B i)) 0 := by
  obtain ⟨δ, hδ, hbig⟩ := RDivisor.IsBigOver.exists_pos_isBigOver_add_sum_smul hD B
  set C : Set (ι → ℝ) := Set.pi Set.univ fun _ => Set.Ioo (-δ) δ with hC
  have hmem : ∀ t : ι → ℝ, t ∈ C ↔ ∀ i, |t i| < δ := fun t => by
    simp only [hC, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo, abs_lt]
  have hCopen : IsOpen C := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have hCconv : Convex ℝ C := convex_pi fun _ _ => convex_Ioo _ _
  have hfin : ∀ t ∈ C, E.asymptoticOrder (D + ∑ i, t i • B i) < ⊤ := fun t ht =>
    asymptoticOrder_lt_top_of_isBigOver E (hbig t ((hmem t).1 ht))
  set g : (ι → ℝ) → ℝ := fun t => (E.asymptoticOrder (D + ∑ i, t i • B i)).toReal with hg
  have hconv : ConvexOn ℝ C g := by
    refine ⟨hCconv, fun x hx y hy a b ha hb hab => ?_⟩
    have key : D + ∑ i, (a • x + b • y) i • B i =
        ∑ j : Fin 2, ![a, b] j • (D + ∑ i, (![x, y] j) i • B i) := by
      have hb' : b = 1 - a := by linarith
      subst hb'
      simp [Fin.sum_univ_two, add_smul, smul_add, Finset.sum_add_distrib, Finset.smul_sum,
        smul_smul]
    have hle := asymptoticOrder_sum_smul_le E (Finset.univ : Finset (Fin 2))
      (D := fun j => D + ∑ i, (![x, y] j) i • B i)
      (w := ![a, b])
      (by
        intro j _
        fin_cases j
        · exact hbig x ((hmem x).1 hx)
        · exact hbig y ((hmem y).1 hy))
      (by
        intro j _
        fin_cases j
        · exact ha
        · exact hb)
      (by simpa [Fin.sum_univ_two] using hab)
    rw [← key] at hle
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
    have hx' := hfin x hx
    have hy' := hfin y hy
    have hrhs : ENNReal.ofReal a * E.asymptoticOrder (D + ∑ i, x i • B i) +
        ENNReal.ofReal b * E.asymptoticOrder (D + ∑ i, y i • B i) ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx'.ne,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hy'.ne⟩
    have := ENNReal.toReal_mono hrhs hle
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx'.ne)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hy'.ne), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb] at this
    simpa [hg] using this
  have h0 : (0 : ι → ℝ) ∈ C := (hmem 0).2 fun i => by simpa using hδ
  have hcont : ContinuousAt g 0 :=
    (hconv.continuousOn hCopen).continuousAt (hCopen.mem_nhds h0)
  have h2 : ContinuousAt (fun t => ENNReal.ofReal (g t)) 0 :=
    ENNReal.continuous_ofReal.continuousAt.comp hcont
  refine h2.congr ?_
  filter_upwards [hCopen.mem_nhds h0] with t ht
  simp only [hg]
  exact ENNReal.ofReal_toReal (hfin t ht).ne

end MMP.Mori.DivisorOver
