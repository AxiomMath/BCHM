module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Adjunction.FormIndependentDifferent
public import MMP.AlgebraicGeometry.Divisor.Restriction.Defs
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.Singularities.Pair.PurelyLogTerminal
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program
public import MMP.AlgebraicGeometry.Singularities.Adjunction.DifferentWithForms
public import MMP.AlgebraicGeometry.Divisor.Restriction.ExistsUnique
public import MMP.AlgebraicGeometry.Divisor.Restriction.Linearity
public import MMP.AlgebraicGeometry.Singularities.Adjunction.DifferentEffective
public import MMP.AlgebraicGeometry.Singularities.Adjunction.RestrictionEffective

/-!
# Supports of the differents of a plt pair

Let `Y` be a `ℚ`-factorial normal variety and `(Y, Γ)` a plt log pair whose round down
`T = ⌊Γ⌋` is a normal prime divisor. Then the support of the different `Diff_T(0)` and the
support of the restriction `B|_T` of every component `B` of `Γ - T` are contained in the support
of `Diff_T(Γ - T)`.

## Main results

* `BCHM.IsPurelyLogTerminal.support_subset_support_different`: the supports of `Diff_T(0)` and
  of the `B|_T` lie in `Supp Diff_T(Γ - T)`.

## Implementation notes

The different (`Mori.RDivisor.IsFormIndependentDifferent`) and the restriction
(`Mori.RDivisor.IsRestriction`) are predicates on an `ℝ`-divisor of `T`, so the statement is made
for every `Ψ` with `Ψ = Diff_T(Γ - T)`, every `Θ` with `Θ = Diff_T(0)` and every `G` with
`G = B|_T`. The divisor `T` is given by a closed immersion `j : T ⟶ Y` of a normal integral scheme
whose image is the prime divisor `P`, and `⌊Γ⌋ = T` is the equality
`Mori.DivisorWithCoeffs.roundDown Γ = Finsupp.single P 1`; a component of `Γ - T` is a prime
divisor `B` with `coeff_B (Γ - T) ≠ 0`, and `B` as an `ℝ`-divisor is `Finsupp.single B 1`. The
dimension of `Y` is written `n + 1`, so that the forms of degree `n + 1` on `Y` and `n` on `T` are
top forms. The base is any field of characteristic zero; [BCHM] works over `ℂ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §4
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori

/-- The difference of two `ℝ`-Cartier divisors is `ℝ`-Cartier. -/
private theorem isCartierCombination_sub_aux {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] {D D' : RDivisor X} (h : MMP.Flips.IsCartierCombination D)
    (h' : MMP.Flips.IsCartierCombination D') : MMP.Flips.IsCartierCombination (D - D') := by
  obtain ⟨m, r, L, hL, rfl⟩ := h
  obtain ⟨m', r', L', hL', rfl⟩ := h'
  refine ⟨m + m', Fin.append r (fun j => -r' j), Fin.append L L',
    Fin.addCases (fun j => by simpa using hL j) (fun j => by simpa using hL' j), ?_⟩
  simp [Fin.sum_univ_add, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- A divisor which has a restriction has coefficient zero along the divisor. -/
private theorem coeff_eq_zero_of_isRestriction {X S : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [IsLocallyNoetherian S] [IsNormal S] {j : S ⟶ X} {P : Mori.PrimeDivisor X}
    {D : RDivisor X} {G : RDivisor S} (h : D.IsRestriction j P G) : D.coeff P = 0 := by
  obtain ⟨m, r, L, L', -, h0, hD, -, -⟩ := h
  rw [hD, DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finsupp.smul_apply, ← DivisorWithCoeffs.coeff_apply, Divisor.coeff_toRDivisor, h0 i]
  simp

/-- **The differents of a plt pair are supported in `Diff_T(Γ - T)`.** Let `Y` be a
`ℚ`-factorial normal variety of dimension `n + 1` over a field of characteristic zero, and
`(Y, Γ)` a plt log pair with `⌊Γ⌋ = P` a prime divisor, which is the image of a closed
immersion `j : T ⟶ Y` of a normal integral scheme. If `Ψ = Diff_T(Γ - T)` and `Θ = Diff_T(0)`,
then `Supp Θ ⊆ Supp Ψ`, and for every component `B` of `Γ - T` and every `G = B|_T`,
`Supp G ⊆ Supp Ψ`. -/
@[mmp "lem_bsl_differents_support"]
public theorem IsPurelyLogTerminal.support_subset_support_different {k : Type u} [Field k]
    [CharZero k] {Y T : Scheme.{u}}
    [IsIntegral Y] [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y]
    [IsIntegral T] [IsLocallyNoetherian T] [CompactSpace T] [IsNormal T]
    {sY : Y ⟶ Spec (.of k)} [LocallyOfFiniteType sY] (hY : Fourfold.IsQFactorial sY)
    {Γ : RDivisor Y} (hΓ : IsPurelyLogTerminal sY Γ)
    {j : T ⟶ Y} [IsClosedImmersion j] [LocallyOfFiniteType (j ≫ sY)]
    {P : Mori.PrimeDivisor Y} (hP : Set.range j.base = (P.support : Set Y))
    (hT : DivisorWithCoeffs.roundDown Γ = Finsupp.single P 1)
    {n : ℕ} (hn : topologicalKrullDim Y = (n + 1 : ℕ))
    {Ψ : RDivisor T}
    (hΨ : RDivisor.IsFormIndependentDifferent sY j P n (Γ - Finsupp.single P 1) Ψ)
    {Θ : RDivisor T} (hΘ : RDivisor.IsFormIndependentDifferent sY j P n 0 Θ) :
    Θ.support ⊆ Ψ.support ∧
      ∀ B : Mori.PrimeDivisor Y, (Γ - Finsupp.single P 1).coeff B ≠ 0 →
        ∀ G : RDivisor T, RDivisor.IsRestriction j P (Finsupp.single B 1) G →
          G.support ⊆ Ψ.support := by
  classical
  have hX : IsNormalVariety k sY := hY.1
  obtain ⟨⟨σ, ρ, hσ, hρ, hres, hcartΨ⟩, hΨall⟩ := hΨ
  have hΨd := hΨall σ ρ hσ hρ hres hcartΨ
  have hcP : Γ.coeff P = 1 := by
    have h1 := congrArg (fun D : Divisor Y => D.coeff P) hT
    simp only [DivisorWithCoeffs.coeff_roundDown, DivisorWithCoeffs.coeff_single_self] at h1
    have h2 := (Int.floor_eq_iff.mp h1).1
    have h3 := (hΓ.isBoundary P).2
    push_cast at h2
    linarith
  set D : RDivisor Y := Γ - Finsupp.single P 1 with hDdef
  have hDapp : ∀ Q, D.coeff Q = Γ.coeff Q - (Finsupp.single P (1 : ℝ) : RDivisor Y) Q := fun Q => by
    simp [hDdef, DivisorWithCoeffs.coeff_apply]
  have hD0 : 0 ≤ D := by
    refine Finsupp.le_def.mpr fun Q => ?_
    have := hDapp Q
    rw [DivisorWithCoeffs.coeff_apply] at this
    rw [Finsupp.coe_zero, Pi.zero_apply, this]
    by_cases hQ : Q = P
    · subst hQ
      rw [Finsupp.single_eq_same]
      have := hcP
      rw [DivisorWithCoeffs.coeff_apply] at this
      linarith
    · rw [Finsupp.single_eq_of_ne hQ]
      have := (hΓ.isBoundary Q).1
      linarith
  have hDP : D.coeff P = 0 := by
    rw [hDapp, hcP, Finsupp.single_eq_same]; norm_num
  have hQcart : ∀ (E : RDivisor Y) (_ : 0 ≤ E) (_ : E.coeff P = 0),
      MMP.Flips.IsCartierCombination E ∧ ∀ G : RDivisor T, E.IsRestriction j P G → 0 ≤ G :=
    fun E hE0 hEP => by
      obtain ⟨h1, h2⟩ := RDivisor.isCartierCombination_and_isRestriction_nonneg j P hP E hE0 hEP
        (fun Q _ => hY.2 (Finsupp.single Q 1))
      exact ⟨h1, fun G hG => (h2 G hG).1⟩
  obtain ⟨hDcart, hDres⟩ := hQcart D hD0 hDP
  have hc0 : MMP.Flips.IsCartierCombination
      (Divisor.toRDivisor (formDivisor sY σ) + Finsupp.single P 1 + 0) := by
    have := isCartierCombination_sub_aux hcartΨ hDcart
    convert this using 1
    abel
  have hΘd := hΘ.2 σ ρ hσ hρ hres hc0
  have hΘ0 : 0 ≤ Θ := RDivisor.IsFormIndependentDifferent.nonneg hX hP hn (le_refl 0)
    (by simp [DivisorWithCoeffs.coeff_apply]) hΘ
  have hEP := coeff_eq_zero_of_isRestriction hΨd
  have huniq := RDivisor.existsUnique_isRestriction j P hP _ hcartΨ hEP
  obtain ⟨G_D, hGD⟩ := (RDivisor.existsUnique_isRestriction j P hP D hDcart hDP).exists
  have hsum := RDivisor.IsRestriction.smul_add_smul hΘd hGD 1 1
  have e1 : (1 : ℝ) • (Divisor.toRDivisor (formDivisor sY σ) + Finsupp.single P 1 + 0) +
      (1 : ℝ) • D = Divisor.toRDivisor (formDivisor sY σ) + Finsupp.single P 1 + D := by
    simp [add_assoc]
  rw [e1] at hsum
  have heq := huniq.unique hΨd hsum
  have hΨeq : ∀ Q, Ψ Q = Θ Q + G_D Q := fun Q => by
    have := DFunLike.congr_fun heq Q
    simp only [one_smul, Finsupp.coe_add, Pi.add_apply] at this
    linarith
  have hGD0 := hDres G_D hGD
  refine ⟨fun Q hQ => ?_, fun B hB G hG => ?_⟩
  · rw [Finsupp.mem_support_iff] at hQ ⊢
    rw [hΨeq]
    have h1 : 0 ≤ Θ Q := hΘ0 Q
    have h2 : 0  ≤ G_D Q := hGD0 Q
    have h3 : 0 < Θ Q := lt_of_le_of_ne h1 (Ne.symm hQ)
    linarith
  · have hBP : B ≠ P := fun h => hB (h ▸ hDP)
    have hBc : 0 < D.coeff B := lt_of_le_of_ne (by simpa [DivisorWithCoeffs.coeff_apply] using hD0 B)
      (Ne.symm hB)
    set c : ℝ := D.coeff B with hc
    have hsingleP : DivisorWithCoeffs.coeff (Finsupp.single B (1 : ℝ) : RDivisor Y) P = 0 := by
      simp [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply, Ne.symm hBP]
    have hG0 := (hQcart _ (by
      refine Finsupp.le_def.mpr fun Q => ?_
      simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_apply]
      split_ifs <;> norm_num) hsingleP).2 G hG
    set D' : RDivisor Y := D - c • Finsupp.single B 1 with hD'def
    have hD'app : ∀ Q, D' Q = D Q - c * (Finsupp.single B (1 : ℝ) : RDivisor Y) Q := fun Q => by
      simp only [hD'def, Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_smul, Pi.smul_apply,
        smul_eq_mul]
    have hD'0 : 0 ≤ D' := by
      refine Finsupp.le_def.mpr fun Q => ?_
      rw [Finsupp.coe_zero, Pi.zero_apply, hD'app]
      by_cases hQ : Q = B
      · subst hQ
        rw [Finsupp.single_eq_same]
        have : D Q = c := by rw [hc]; rfl
        linarith
      · rw [Finsupp.single_eq_of_ne hQ]
        have := hD0 Q
        simp only [Finsupp.coe_zero, Pi.zero_apply] at this
        linarith
    have hD'P : D'.coeff P = 0 := by
      rw [DivisorWithCoeffs.coeff_apply, hD'app, Finsupp.single_eq_of_ne (Ne.symm hBP)]
      have := hDP
      rw [DivisorWithCoeffs.coeff_apply] at this
      rw [this]; ring
    obtain ⟨hD'cart, hD'res⟩ := hQcart D' hD'0 hD'P
    obtain ⟨G', hG'⟩ := (RDivisor.existsUnique_isRestriction j P hP D' hD'cart hD'P).exists
    have hsum2 := RDivisor.IsRestriction.smul_add_smul hG hG' c 1
    have e2 : c • (Finsupp.single B (1 : ℝ) : RDivisor Y) + (1 : ℝ) • D' = D := by
      simp [hD'def]
    rw [e2] at hsum2
    have heq2 := (RDivisor.existsUnique_isRestriction j P hP D hDcart hDP).unique hGD hsum2
    have hG'0 := hD'res G' hG'
    intro Q hQ
    rw [Finsupp.mem_support_iff] at hQ ⊢
    have h5 : G_D Q = c * G Q + G' Q := by
      have := DFunLike.congr_fun heq2 Q
      simpa using this
    rw [hΨeq, h5]
    have h1 : 0 ≤ Θ Q := hΘ0 Q
    have h2 : 0 ≤ G' Q := hG'0 Q
    have h3 : 0 < G Q := lt_of_le_of_ne (hG0 Q) (Ne.symm hQ)
    have h4 : 0 < c * G Q := mul_pos hBc h3
    linarith

end MMP.BCHM

end
