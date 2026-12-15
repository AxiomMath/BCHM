module
public import MMP.AlgebraicGeometry.Singularities.Pair.PurelyLogTerminal
public import MMP.AlgebraicGeometry.Singularities.Plt.TestedOnOneResolution
public import MMP.AlgebraicGeometry.MMP.Abundance.FiniteRepresentationGeneration
public import MMP.AlgebraicGeometry.Resolution.Principalization.SimultaneousLogResolution
public import MMP.AlgebraicGeometry.Singularities.SncDiscrepancy
public import MMP.AlgebraicGeometry.Singularities.TerminalThreefoldEchoFinite
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyCanonicalChoice

/-!
# Purely log terminal pairs with rational boundary have discrepancy greater than `-1`

Let `X` be a normal variety over a field `k` of characteristic zero, `K_X` a canonical divisor of
`X` and `Δ` a boundary on `X`. For a divisor `E` over `X`, `a(E, X, Δ)` denotes the discrepancy of
`E` with respect to `(X, Δ)`, and `1 + a(E, X, Δ)` is the log discrepancy of `E`. The pair `(X, Δ)`
is purely log terminal when `1 + a(E, X, Δ) > 0` for every exceptional divisor `E` over `X`, and
`discrep(X, Δ)` is the infimum of `a(E, X, Δ)` over exceptional divisors `E` over `X`. If `(X, Δ)`
is purely log terminal, `Δ` is a `ℚ`-divisor, `K_X + Δ` is `ℚ`-Cartier and `⌊Δ⌋` is a prime
divisor, then `discrep(X, Δ) > -1`.

## Main results

* `BCHM.IsPurelyLogTerminal.isPltPair`: a purely log terminal log pair `(X, Δ)` with `Δ` a
  `ℚ`-divisor, `K_X + Δ` `ℚ`-Cartier and `⌊Δ⌋` a prime divisor has `discrep(X, Δ) > -1`.

## Implementation notes

In `BCHM.IsPurelyLogTerminal.isPltPair` the base field `k` is an arbitrary field of characteristic
zero, `X` is a scheme with structure morphism `sX : X ⟶ Spec k`, and the `ℚ`-divisor `Δ` enters
`IsPurelyLogTerminal` as the `ℝ`-divisor `QDivisor.toRDivisor Δ`. A canonical divisor `K` of `X`
and the dimension `n` of `X` appear in `IsPltPair sX n K Δ`, with hypotheses
`K.IsCanonicalDivisor sX n` and `(Divisor.toQDivisor K + Δ).IsQCartier`. For a prime divisor
`S : Mori.PrimeDivisor X`, the hypothesis `Δ.roundDown = Finsupp.single S 1` expresses `⌊Δ⌋ = S`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KollarMori], Definition 2.34
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped WithZero

namespace MMP.BCHM

open MMP.Mori MMP.Flips

section Aux

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]

/-- If `M = m(K + B)` with `m > 0`, then `K + B = m⁻¹ M` as `ℝ`-divisors. -/
private theorem toRDivisor_add_eq_sum' {K : Divisor X} {B : QDivisor X} {m : ℕ} (hm : 0 < m)
    {M : Divisor X} (hM : Divisor.toQDivisor M = (m : ℤ) • (Divisor.toQDivisor K + B)) :
    Divisor.toRDivisor K + QDivisor.toRDivisor B =
      ∑ _j : Fin 1, (1 / (m : ℝ)) • Divisor.toRDivisor M := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  refine DivisorWithCoeffs.ext' fun Γ => ?_
  have h' : (M.coeff Γ : ℚ) = m * (K.coeff Γ + B.coeff Γ) := by
    simpa [mul_add] using congrArg (fun G : QDivisor X => G.coeff Γ) hM
  have h'' : (M.coeff Γ : ℝ) = m * (K.coeff Γ + B.coeff Γ) := by exact_mod_cast h'
  rw [Flips.coeff_sum_smul_toRDivisor, Fin.sum_univ_one, h'', DivisorWithCoeffs.coeff_add,
    Divisor.coeff_toRDivisor, QDivisor.coeff_toRDivisor]
  field_simp

/-- If `m(K + B)` is Cartier, `K + B` is an `ℝ`-combination of Cartier divisors. -/
private theorem isCartierCombination_toRDivisor_add' {K : Divisor X} {B : QDivisor X}
    (h : (Divisor.toQDivisor K + B).IsQCartier) :
    Flips.IsCartierCombination (Divisor.toRDivisor K + QDivisor.toRDivisor B) := by
  obtain ⟨m, hm, M, hM, hMc⟩ := h.exists_pos
  refine ⟨1, fun _ => 1 / (m : ℝ), fun _ => M, fun _ => hMc, ?_⟩
  rw [toRDivisor_add_eq_sum' hm hM]
  simp only [Flips.toRDivisor_eq_mapCoeffs]

/-- A divisor `E` over `X` with proper structure map and the same valuation as an exceptional
divisor `D` over `X` is exceptional: the center `W` of `E` satisfies `dim W + 2 ≤ dim X`. -/
private theorem properDivisorOver_isExceptional_of_valuation_eq [LocallyOfFiniteType sX]
    (hX : IsNormalVariety k sX) {D : DivisorOver k sX} (hD : D.IsExceptional)
    {E : Flips.ProperDivisorOver k sX} (hE : E.valuation = D.valuation) : E.IsExceptional := by
  have h2 : 2 ≤ codimension D.center :=
    (DivisorOver.isExceptional_iff_two_le_codimension hX D).mp hD
  rw [← MMP.Positivity.DivisorOver.center_eq_of_valuation_eq hX.1 hE] at h2
  unfold Flips.ProperDivisorOver.IsExceptional
  rw [E.center_eq_toDivisorOver_center]
  set W := E.toDivisorOver.center with hW
  have hxW : closure {W.isIrreducible.genericPoint} = (W : Set X) :=
    W.isIrreducible.isGenericPoint_genericPoint_closure.trans W.isClosed.closure_eq
  have hcod : (2 : ℕ∞) ≤ Order.coheight W.isIrreducible.genericPoint := by
    rwa [← Flips.codimension_eq_coheight_genericPoint]
  have h := Flips.topologicalKrullDim_closure_singleton_add_coheight sX
    W.isIrreducible.genericPoint
  rw [hxW] at h
  have hcod' : (2 : WithBot ℕ∞) ≤ ((Order.coheight W.isIrreducible.genericPoint : ℕ∞) :
      WithBot ℕ∞) := WithBot.coe_le_coe.mpr hcod
  calc topologicalKrullDim (W : Set X) + 2
      ≤ topologicalKrullDim (W : Set X) +
        ((Order.coheight W.isIrreducible.genericPoint : ℕ∞) : WithBot ℕ∞) := by gcongr
    _ = topologicalKrullDim X := h

/-- If `Δ` is a boundary with `⌊Δ⌋ = S`, then `Δ = S + B` with `B` effective, `B` has coefficient
`0` along `S` and all coefficients of `B` are less than `1`. -/
theorem exists_single_add_eq_toRDivisor_of_roundDown_eq_single {Δ : QDivisor X}
    (hbd : IsBoundary (QDivisor.toRDivisor Δ)) {S : Mori.PrimeDivisor X}
    (hS : Δ.roundDown = Finsupp.single S 1) :
    ∃ B : RDivisor X, Finsupp.single S 1 + B = QDivisor.toRDivisor Δ ∧ 0 ≤ B ∧ B.coeff S = 0 ∧
      ∀ P, B.coeff P < 1 := by
  classical
  obtain ⟨B, hB⟩ : ∃ B : RDivisor X, Finsupp.single S 1 + B = QDivisor.toRDivisor Δ :=
    ⟨QDivisor.toRDivisor Δ - Finsupp.single S 1, add_sub_cancel _ _⟩
  have hBc : ∀ P, (QDivisor.toRDivisor Δ).coeff P =
      (if P = S then 1 else 0) + B.coeff P := by
    intro P
    have := congrArg (fun D : RDivisor X => D.coeff P) hB
    simp only [DivisorWithCoeffs.coeff_apply, Finsupp.add_apply, Finsupp.single_apply] at this ⊢
    rw [← this]
    simp [eq_comm]
  have hfl : ∀ P, ⌊Δ.coeff P⌋ = if P = S then 1 else 0 := by
    intro P
    have := congrArg (fun D : Divisor X => D.coeff P) hS
    simp only [DivisorWithCoeffs.coeff_roundDown] at this
    rw [this]
    simp [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply, eq_comm]
  have hcoeffΔ : ∀ P, (QDivisor.toRDivisor Δ).coeff P = (Δ.coeff P : ℝ) := fun P =>
    QDivisor.coeff_toRDivisor Δ P
  have hBS : B.coeff S = 0 := by
    have h1 := hfl S
    have h2 := hbd S
    have h3 := hBc S
    rw [hcoeffΔ] at h2 h3
    simp only [if_true] at h1 h3
    have h4 : (1 : ℚ) ≤ Δ.coeff S := by
      have := (Int.floor_eq_iff.mp h1).1
      simpa using this
    have h5 : (1 : ℝ) ≤ (Δ.coeff S : ℝ) := by exact_mod_cast h4
    linarith [h2.2]
  refine ⟨B, hB, ?_, hBS, ?_⟩
  · intro P
    have h2 := hbd P
    have h3 := hBc P
    rw [hcoeffΔ] at h2 h3
    change (0 : ℝ) ≤ B.coeff P
    by_cases hPS : P = S
    · subst hPS
      rw [hBS]
    · simp only [hPS, if_false] at h3
      linarith [h2.1]
  · intro P
    have h2 := hbd P
    have h3 := hBc P
    rw [hcoeffΔ] at h2 h3
    by_cases hPS : P = S
    · subst hPS
      rw [hBS]
      exact one_pos
    · have h1 := hfl P
      simp only [hPS, if_false] at h1 h3
      have h4 : Δ.coeff P < 1 := by
        have := (Int.floor_eq_iff.mp h1).2
        simpa using this
      have h5 : (Δ.coeff P : ℝ) < 1 := by exact_mod_cast h4
      linarith

end Aux

/-- A purely log terminal log pair `(X, Δ)` over a field of characteristic zero, with `Δ` a
`ℚ`-divisor, `K` a canonical divisor of `X` of dimension `n` such that `K + Δ` is `ℚ`-Cartier, and
`⌊Δ⌋` a prime divisor `S`, has `discrep(X, Δ) > -1`. -/
@[mmp "lem_bsl_plt_km"]
public theorem IsPurelyLogTerminal.isPltPair {k : Type u} [Field k] [CharZero k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] {Δ : QDivisor X}
    (hΔ : IsPurelyLogTerminal sX (QDivisor.toRDivisor Δ)) {n : ℕ} {K : Divisor X}
    (hK : K.IsCanonicalDivisor sX n) (hKΔ : (Divisor.toQDivisor K + Δ).IsQCartier)
    {S : Mori.PrimeDivisor X} (hS : Δ.roundDown = Finsupp.single S 1) :
    IsPltPair sX n K Δ := by
  classical
  haveI : PerfectField k := PerfectField.ofCharZero
  have hX : IsNormalVariety k sX := hΔ.isNormalVariety
  obtain ⟨m, hm, M, hM, hMc⟩ := hKΔ.exists_pos
  have hbd := hΔ.isBoundary
  obtain ⟨B, hB, hB0, hBS, hB1⟩ := exists_single_add_eq_toRDivisor_of_roundDown_eq_single hbd hS
  have hKSB : IsCartierCombination (Divisor.toRDivisor K + (Finsupp.single S 1 + B)) := by
    rw [hB]
    exact isCartierCombination_toRDivisor_add' hKΔ
  obtain ⟨ω, hω0, hω⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hX hK
  obtain rfl : divisorOfForm ω = K := DivisorWithCoeffs.ext' hω
  have hbd' : IsBoundary (Finsupp.single S 1 + B) := by rw [hB]; exact hbd
  obtain ⟨X', h, hh, -⟩ := exists_isLogResolution_isProjectiveMorphism sX hX _ hbd'
  obtain ⟨hlv, hXv', hsm, hp, hf, G, hG01, hGiff, hsnc⟩ := id hh
  haveI : IsProper h := hp
  haveI : IsNormal X' :=
    isNormal_of_isRegular X' (MMP.Threefold.Resolution.isRegular_of_isSmoothScheme hsm)
  haveI : IsIntegral X' := hXv'.toIsIntegral
  haveI : LocallyOfFiniteType (h ≫ sX) := hXv'.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian X' := LocallyOfFiniteType.isLocallyNoetherian (h ≫ sX)
  haveI : CompactSpace X' := hXv'.toQuasiCompact.compactSpace_of_compactSpace
  haveI : IsDominant h := hf.isDominant
  have hY : IsNormalVariety k (h ≫ sX) := ⟨hXv', inferInstance⟩
  obtain ⟨hKY, hpush⟩ :=
    MMP.Mori.isCanonicalDivisor_and_transformDivisor_divisorOfForm_pullback
      hX hω0 hK h hY hf
  have hσ0 := MMP.Fourfold.SNCWeight.SNCModel.pullbackRationalPluriForms_ne_zero' h
    hf.functionFieldMap_bijective
    (toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX) hK.topologicalKrullDim_eq) hω0
  obtain ⟨G', hG'⟩ := (existsUnique_isRCartierPullback h hKSB).exists
  set KY := divisorOfForm (pullbackRationalPluriForms sX h ω) with hKYdef
  set Γ := G' - Divisor.toRDivisor KY with hΓdef
  have hΓ : IsRCartierPullback h (Divisor.toRDivisor (divisorOfForm ω) + (Finsupp.single S 1 + B))
      (Divisor.toRDivisor KY + Γ) := by
    rwa [hΓdef, add_sub_cancel]
  have hKDY : IsCartierCombination (Divisor.toRDivisor KY + Γ) := by
    obtain ⟨m', r', L', L'', hLc, -, hpb, heq⟩ := hΓ
    refine ⟨m', r', L'', fun j => (hpb j).2.isCartier (hLc j), ?_⟩
    rw [heq]
    simp only [toRDivisor_eq_mapCoeffs]
  have hΓ1 : ∀ E : Mori.PrimeDivisor X', IsExceptionalPrimeDivisor sX h E → Γ.coeff E < 1 := by
    intro E hE
    obtain ⟨hY', hf', hp', hex⟩ := hE
    let ER : ProperDivisorOver k (h ≫ sX) :=
      ⟨DivisorOver.ofPrimeDivisor k hY E, (inferInstance : IsProper (𝟙 X'))⟩
    have hER : ER.valuation = E.divisorialValuation := Valuation.ext fun φ => by
      change E.divisorialValuation (functionFieldMap (𝟙 X') φ) = _
      rw [functionFieldMap_id_apply]
    have h1 := isDiscrepancy_divisorialValuation hY _ hσ0 hKY hKDY E
    rw [← hER] at h1
    have h2 := (isDiscrepancy_comap_functionFieldMap_iff_of_transformDivisor_eq h hf hX hK hKY
      hpush hΓ h1.2.2.1 _).mpr h1
    rw [hB] at h2
    let EX : ProperDivisorOver k sX := ProperDivisorOver.mk ⟨X', h, hY, hf, E⟩ hp
    have hEXv : EX.valuation = E.divisorialValuation.comap (functionFieldMap h) :=
      Valuation.ext fun φ => rfl
    rw [hER, ← hEXv] at h2
    have := hΔ.logDiscrepancy_pos n (divisorOfForm ω) EX hex _ ⟨_, h2, rfl⟩
    linarith
  obtain ⟨c, hc0, hc'⟩ := IsLogResolution.exists_pos_le_logDiscrepancy hK hB0 hBS hB1 hKSB hh
    hKY hpush hΓ hΓ1
  rw [hB] at hc'
  refine ⟨⟨hX, hK, hKΔ⟩, ?_⟩
  have hle : (((c - 1 : ℝ)) : EReal) ≤ discrep sX n (divisorOfForm ω) Δ := by
    refine le_discrep_iff.mpr fun D a hD ha => ?_
    obtain ⟨E, hE⟩ := MMP.Threefold.Bridges.exists_properDivisorOver_valuation_eq hX D
    obtain ⟨z, hz⟩ := Flips.exists_isDiscrepancy_intCast_div hX hK hm hM hMc E
    have hEx : E.IsExceptional := properDivisorOver_isExceptional_of_valuation_eq hX hD hE
    have h1 := hc' E hEx _ ⟨_, hz, rfl⟩
    rw [← hz.eq_of_valuation_eq hE.symm ha]
    exact EReal.coe_le_coe_iff.mpr (by linarith)
  refine lt_of_lt_of_le ?_ hle
  rw [show (-1 : EReal) = ((-1 : ℝ) : EReal) by simp]
  exact EReal.coe_lt_coe_iff.mpr (by linarith)

end MMP.BCHM
