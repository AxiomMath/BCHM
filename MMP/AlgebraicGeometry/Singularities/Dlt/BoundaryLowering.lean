module

public import MMP.AlgebraicGeometry.Singularities.Pair.DivisoriallyLogTerminal
public import MMP.AlgebraicGeometry.MMP.ExceptionalCodimensionCartier
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.AddDivisorAvoidingCentresLcAux
public import MMP.AlgebraicGeometry.Singularities.BoundaryComparison
public import MMP.AlgebraicGeometry.Singularities.Snc.OpenImmersion

/-!
# Lowering the boundary of a dlt pair

If `(X, Δ)` is a dlt pair and `Δ'` is an `ℝ`-divisor with `0 ≤ Δ' ≤ Δ` such that `K_X + Δ'` is
`ℝ`-Cartier, then `(X, Δ')` is again dlt: the closed subset `Z` witnessing that `(X, Δ)` is dlt
also works for `(X, Δ')`, since the support of `Δ'` is contained in that of `Δ`, and lowering the
boundary only raises log discrepancies.

## Main results

* `BCHM.IsDivisoriallyLogTerminal.of_le`: `(X, Δ')` is dlt when `(X, Δ)` is dlt,
  `0 ≤ Δ' ≤ Δ` and `K_X + Δ'` is `ℝ`-Cartier.

## Implementation notes

The variety is a `k`-scheme `X` with structure morphism `sX : X ⟶ Spec k`, for a perfect field
`k`; [BCHM] works over `k = ℂ`. Perfectness is used so that any two canonical divisors of `X` are
linearly equivalent: the dlt condition for `Δ'` is asked of every canonical divisor `K'` with
`K' + Δ'` `ℝ`-Cartier, and comparing it with the dlt condition for `Δ` needs `K' + Δ` to be
`ℝ`-Cartier as well. Over an imperfect field canonical divisors agree only on the smooth locus,
which may be empty. That `K_X + Δ'` is `ℝ`-Cartier is stated for one canonical divisor `K` of `X`
of dimension `n`, as in `BCHM.IsLogPair`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

section Aux

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}

/-- A prime divisor lies in the support of the reduced divisor `D_red` if and only if it lies in
the support of `D`. -/
private theorem mem_support_reducedDivisor {R : Type*} [Zero R] (D : DivisorWithCoeffs R X)
    (E : Mori.PrimeDivisor X) :
    E ∈ (MMP.Intersection.reducedDivisor D).support ↔ E ∈ D.support := by
  classical
  have := MMP.Intersection.coeff_reducedDivisorOf D.support E
  unfold MMP.Intersection.reducedDivisor
  rw [Finsupp.mem_support_iff, ← DivisorWithCoeffs.coeff_apply, this]
  by_cases h : E ∈ D.support <;> simp [h]

variable [IsLocallyNoetherian X] [IsNormal X]

/-- Log smoothness passes to a smaller effective boundary. -/
private theorem isLogSmooth_of_le {Θ Θ' : RDivisor X} (h : IsLogSmooth sX Θ) (h0 : 0 ≤ Θ')
    (hle : Θ' ≤ Θ) : IsLogSmooth sX Θ' := by
  have hsupp : Θ'.support ⊆ Θ.support := fun P hP => by
    rw [Finsupp.mem_support_iff] at hP ⊢
    intro h1
    have h2 : (0 : ℝ) ≤ Θ' P := h0 P
    have h3 : Θ' P ≤ Θ P := hle P
    exact hP (le_antisymm (h1 ▸ h3) h2)
  obtain ⟨⟨hX, -, n, K, hK, hKc⟩, hsm, hsnc⟩ := h
  refine ⟨⟨hX, fun P => (h0 P : (0 : ℝ) ≤ Θ' P), n, K, hK, ?_⟩, hsm, ?_⟩
  · exact Helpers_lem_bsl_snc_terminal.isCartierCombination_of_forall_isCartier
      (MMP.Fourfold.isCartier_of_isSmoothScheme hsm) _
  · refine IsSNCDivisor.of_support_subset hsnc (fun E => ?_) fun E hE => ?_
    · unfold MMP.Intersection.reducedDivisor
      rw [MMP.Intersection.coeff_reducedDivisorOf]
      split_ifs <;> simp
    · rw [mem_support_reducedDivisor] at hE ⊢
      exact hsupp hE

end Aux

/-- **Lowering the boundary of a dlt pair.** If `(X, Δ)` is dlt and `Δ'` is an `ℝ`-divisor with
`0 ≤ Δ' ≤ Δ` such that `K + Δ'` is `ℝ`-Cartier for a canonical divisor `K` of `X`, then
`(X, Δ')` is dlt. -/
@[mmp "lem_bcv_scaling_dlt_lower"]
public theorem IsDivisoriallyLogTerminal.of_le {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] {Δ Δ' : RDivisor X}
    (hΔ : IsDivisoriallyLogTerminal sX Δ) (h0 : 0 ≤ Δ') (hle : Δ' ≤ Δ) {n : ℕ} {K : Divisor X}
    (hK : K.IsCanonicalDivisor sX n)
    (hKΔ' : IsCartierCombination (Divisor.toRDivisor K + Δ')) :
    IsDivisoriallyLogTerminal sX Δ' := by
  obtain ⟨⟨hX, -, n₀, K₀, hK₀, hc₀⟩, hbd, Z, hZls, hZpos⟩ := hΔ
  refine ⟨⟨hX, fun P => (h0 P : (0 : ℝ) ≤ Δ' P), n, K, hK, hKΔ'⟩,
    fun P => ⟨(h0 P : (0 : ℝ) ≤ Δ' P), ((hle P).trans (hbd P).2 : Δ' P ≤ 1)⟩, Z,
    isLogSmooth_of_le hZls (DivisorWithCoeffs.restrictOpen_nonneg _ h0)
      (DivisorWithCoeffs.restrictOpen_mono _ hle), ?_⟩
  intro n' K' E hE b hb
  obtain ⟨a', ha', rfl⟩ := hb
  have hK'c := ha'.1
  have hc : IsCartierCombination (Divisor.toRDivisor K' + Δ) :=
    (MMP.Threefold.Mori.linearlyEquivalent_of_isCanonicalDivisor sX hX hK₀
      hK'c).isCartierCombination_toRDivisor_add hc₀
  obtain ⟨a, ha⟩ :=
    Helpers_lem_bcv_add_divisor_avoiding_centres.exists_isDiscrepancy_of_isCartierCombination
      hX hK'c hc E
  have hle' := IsDiscrepancy.le_of_le ha ha' hle
  have hpos := hZpos n' K' E hE (1 + a) ⟨a, ha, rfl⟩
  linarith

end MMP.BCHM
