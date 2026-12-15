module
public import MMP.AlgebraicGeometry.MMP.Contraction.NegativeContraction
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalence
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardPullback
public import MMP.AlgebraicGeometry.Positivity.NefPullback
public import MMP.AlgebraicGeometry.Divisor.PrincipalDivisorPullbackDominant
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackLinear
public import MMP.AlgebraicGeometry.Divisor.Birational.EffectiveZeroPushforwardExceptional
public import MMP.AlgebraicGeometry.Divisor.QFactorialRCartier
public import MMP.AlgebraicGeometry.Divisor.Negativity.ProperBirational
public import MMP.AlgebraicGeometry.Positivity.RelativeNefSum

/-!
# Negativity survives subtracting a nef divisor

Let `φ : X ⤏ Y` be a birational contraction of normal varieties over a field `k` of characteristic
zero, with `Y` `ℚ`-factorial, and let `D` be an `ℝ`-divisor on `X` such that `φ` is `D`-negative.
If `P` is a nef `ℝ`-Cartier divisor on `X` and `D' ∼_ℝ D - P`, then `φ` is `D'`-negative.

On a common resolution `(W, p, q)` witnessing `D`-negativity, with `E = p^* D - q^* φ_* D ≥ 0`,
write `D' = D - P + ∑ rᵢ div(φᵢ)`. Then `p^* D' - q^* φ_* D' = E + E_P` with
`E_P = q^* φ_* P - p^* P`. Since `q_* E_P = 0` and `-E_P` is `q`-nef (`p^* P` is nef, and
`q^* φ_* P` is numerically trivial on the curves contracted by `q`), `E_P ≥ 0` by
`Flips.isEffective_of_isRelativelyNef_neg_of_isEffective_transformDivisor_of_isProper`. So
`E + E_P` is effective and `q`-exceptional, its support contains that of `E`, and `(W, p, q)`
witnesses `D'`-negativity.

## Main results

* `BCHM.RationalMap.IsNegative.of_rLinearlyEquivalent_sub`: if `φ` is `D`-negative, `P` is nef and
  `D' ∼_ℝ D - P`, then `φ` is `D'`-negative.

## Implementation notes

The base field `k` is any field of characteristic zero, the birational contraction is over an
arbitrary base `U` (through `π : X ⟶ U` and `πY : Y ⟶ U`), and `P` is nef in the absolute sense,
`Flips.IsRelativelyNef k sX sX P`.

`D`, `P` and `D'` are automatically `ℝ`-Cartier. `BCHM.RationalMap.IsNegative` contains an
`ℝ`-Cartier pull-back of `D`, and that `φ` is a birational contraction; nefness contains a
presentation of `P` as a real combination of Cartier divisors; and `D' = D - P + ∑ rᵢ div(φᵢ)` is
then `ℝ`-Cartier because principal divisors are Cartier.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §6
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

section Aux

private theorem pb_add {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian Y] [IsNormal Y] {f : Y ⟶ X} {D₁ D₂ : RDivisor X} {G₁ G₂ : RDivisor Y}
    (h₁ : IsRCartierPullback f D₁ G₁) (h₂ : IsRCartierPullback f D₂ G₂) :
    IsRCartierPullback f (D₁ + D₂) (G₁ + G₂) := by
  simpa only [one_smul] using h₁.smul_add_smul h₂ 1 1

private theorem pb_neg {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian Y] [IsNormal Y] {f : Y ⟶ X} {D : RDivisor X} {G : RDivisor Y}
    (h : IsRCartierPullback f D G) : IsRCartierPullback f (-D) (-G) := by
  simpa only [zero_smul, add_zero, neg_one_smul] using h.smul_add_smul h (-1) 0

private theorem pb_sub {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian Y] [IsNormal Y] {f : Y ⟶ X} {D₁ D₂ : RDivisor X} {G₁ G₂ : RDivisor Y}
    (h₁ : IsRCartierPullback f D₁ G₁) (h₂ : IsRCartierPullback f D₂ G₂) :
    IsRCartierPullback f (D₁ - D₂) (G₁ - G₂) := by
  simpa only [sub_eq_add_neg] using pb_add h₁ (pb_neg h₂)

/-- The push-forward of a combination of principal divisors on `X` has the same pull-back along `q`
as the combination has along `p`. -/
private theorem exists_isRCartierPullback_sum_principal
    {k : Type u} [Field k] {X Y U W : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y]
    [IsLocallyNoetherian W] [IsNormal W] [IsIntegral X] [IsIntegral W] [IsIntegral Y]
    [CompactSpace X] [CompactSpace W] [CompactSpace Y]
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} {π : X ⟶ U} {πY : Y ⟶ U}
    {φ : X.RationalMap Y} {p : W ⟶ X} {q : W ⟶ Y} [IsDominant p] [IsProper q]
    (hX : IsNormalVariety k sX) (hY : IsNormalVariety k sY)
    (hφ : IsBirationalContractionOver π πY φ) (hpq : IsCommonResolution sX sY φ p q)
    (hW' : IsNormalVariety k (q ≫ sY)) {n : ℕ} (r : Fin n → ℝ)
    (φs : Fin n → (RationalFunctions X)ˣ) :
    ∃ pT : RDivisor W,
      IsRCartierPullback p (∑ i, r i • Divisor.toRDivisor (principalDivisor (φs i))) pT ∧
      IsRCartierPullback q (Mori.RationalMap.transformDivisor φ
        (∑ i, r i • Divisor.toRDivisor (principalDivisor (φs i)))) pT := by
  have hqb : IsBirationalMorphism q := hpq.isBirationalMorphism_snd
  have hpi : ∀ i, ∃ χ : (RationalFunctions W)ˣ, (principalDivisor (φs i)).IsPullback p
      (MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant p _) (principalDivisor χ) :=
    fun i => ⟨_, Divisor.isPullback_principalDivisor_functionFieldMap p (φs i)⟩
  choose χ hχ using hpi
  have hψ : ∀ i, ∃ (ψ : (RationalFunctions Y)ˣ)
      (hψ : ∀ Z : irreducibleComponents W, q (componentGenericPoint W Z) ∉
        (principalDivisor ψ).supp), pullbackRationalFunction q ψ hψ = χ i :=
    fun i => MMP.Fourfold.exists_pullbackRationalFunction_eq hqb (χ i)
  choose ψ hψ' hψχ using hψ
  have hpT : IsRCartierPullback p
      (∑ i, r i • Divisor.toRDivisor (principalDivisor (φs i)))
      (∑ i, r i • Divisor.toRDivisor (principalDivisor (χ i))) :=
    ⟨n, r, fun i => principalDivisor (φs i), fun i => principalDivisor (χ i),
      fun i => Divisor.isCartier_principalDivisor _, rfl, fun i => ⟨_, hχ i⟩, rfl⟩
  have hqT : IsRCartierPullback q
      (∑ i, r i • Divisor.toRDivisor (principalDivisor (ψ i)))
      (∑ i, r i • Divisor.toRDivisor (principalDivisor (χ i))) :=
    ⟨n, r, fun i => principalDivisor (ψ i), fun i => principalDivisor (χ i),
      fun i => Divisor.isCartier_principalDivisor _, rfl, fun i => ⟨hψ' i, by
        have := Divisor.isPullback_principalDivisor (ψ i) (hψ' i)
        rwa [hψχ i] at this⟩, rfl⟩
  have h1 := IsBirationalContractionOver.transformDivisor_of_isRCartierPullback hX hY hφ hpq hpT
  have h2 := MMP.Flips.transformDivisor_of_isRCartierPullback hY hW' hqb hqT
  refine ⟨_, hpT, ?_⟩
  rw [← h1, h2]
  exact hqT

end Aux

/-- **Negativity survives subtracting a nef divisor.** Let `φ : X ⤏ Y` be a birational contraction
over `U` of normal varieties over a field `k` of characteristic zero, with `Y` `ℚ`-factorial, and
let `φ` be `D`-negative. If `P` is a nef `ℝ`-Cartier divisor on `X` and `D'` is an `ℝ`-divisor with
`D' ∼_ℝ D - P`, then `φ` is `D'`-negative. -/
@[mmp "lem_bnv_negative_perturbation"]
public theorem IsNegative.of_rLinearlyEquivalent_sub {k : Type u} [Field k] [CharZero k]
    {X Y U : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [IsLocallyNoetherian Y] [IsNormal Y]
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (hX : IsNormalVariety k sX) (hY : Fourfold.IsQFactorial sY)
    {π : X ⟶ U} {πY : Y ⟶ U} {φ : X.RationalMap Y} {D P D' : RDivisor X}
    (hneg : IsNegative sX sY π πY φ D) (hP : IsRelativelyNef k sX sX P)
    (hD' : D'.RLinearlyEquivalent (D - P)) :
    IsNegative sX sY π πY φ D' := by
  classical
  have hφ := hneg.isBirationalContractionOver
  obtain ⟨W, p, q, hpq, hWln, hWno, pD, qD, hpD, hqD, hE0, hexc, hmain⟩ :=
    hneg.exists_commonResolution
  have hYn : IsNormalVariety k sY := hY.1
  have hW : IsNormalVariety k (p ≫ sX) := hpq.isNormalVariety
  haveI : IsIntegral W := hW.1.toIsIntegral
  haveI : IsIntegral X := hX.1.toIsIntegral
  haveI : IsIntegral Y := hYn.1.toIsIntegral
  haveI : IsSeparated sX := hX.1.toIsSeparated
  haveI : LocallyOfFiniteType sX := hX.1.toLocallyOfFiniteType
  haveI : QuasiCompact sX := hX.1.toQuasiCompact
  haveI : IsSeparated sY := hYn.1.toIsSeparated
  haveI : LocallyOfFiniteType sY := hYn.1.toLocallyOfFiniteType
  haveI : QuasiCompact sY := hYn.1.toQuasiCompact
  haveI : QuasiCompact (p ≫ sX) := hW.1.toQuasiCompact
  haveI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace (p ≫ sX)
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  have hqY : q ≫ sY = p ≫ sX := hpq.comp_eq_comp
  have hW' : IsNormalVariety k (q ≫ sY) := by rw [hqY]; exact hW
  have hqb : IsBirationalMorphism q := hpq.isBirationalMorphism_snd
  obtain ⟨n, r, φs, hT⟩ := hD'
  have hD'eq : D' = D - P + ∑ i, r i • Divisor.toRDivisor (principalDivisor (φs i)) := by
    rw [← hT]; abel
  have hPc : IsCartierCombination P := by
    obtain ⟨m, r, L, hL, hD, -⟩ := hP
    exact ⟨m, r, L, hL, hD⟩
  have hφPc : IsCartierCombination (Mori.RationalMap.transformDivisor φ P) :=
    hY.isCartierCombination _
  obtain ⟨pP, hpP, -⟩ := existsUnique_isRCartierPullback p hPc
  obtain ⟨qP, hqP, -⟩ := existsUnique_isRCartierPullback q hφPc
  obtain ⟨pT, hpT, hqT⟩ := exists_isRCartierPullback_sum_principal (p := p) (q := q) hX hYn hφ
    hpq hW' r φs
  have hpD' : IsRCartierPullback p D' (pD - pP + pT) := by
    rw [hD'eq]; exact pb_add (pb_sub hpD hpP) hpT
  have hqD'' : IsRCartierPullback q (Mori.RationalMap.transformDivisor φ D')
      (qD - qP + pT) := by
    rw [hD'eq, map_add, map_sub]; exact pb_add (pb_sub hqD hqP) hqT
  have hnefpP : IsRelativelyNef k (p ≫ sX) q pP := by
    have h1 : IsRelativelyNef k (p ≫ sX) (p ≫ sX) pP :=
      IsRCartierPullback.isRelativelyNef_of_isRelativelyNef rfl rfl hpP hP
    have h2 : IsRelativelyNef k (p ≫ sX) (q ≫ sY) pP := by rw [hqY]; exact h1
    exact h2.of_comp
  have hnefqP : IsRelativelyNef k (p ≫ sX) q (-qP) :=
    IsRCartierPullback.isRelativelyNef_of_isRelativelyNef (πZ := 𝟙 Y) hqY (Category.comp_id q)
      (pb_neg hqP) ((hY.isCartierCombination _).isRelativelyNef_of_isIso (𝟙 Y))
  have hnefE : IsRelativelyNef k (p ≫ sX) q (-(qP - pP)) := by
    rw [show -(qP - pP) = pP + -qP by abel]
    exact hnefpP.add hnefqP
  have hq0P : Mori.RationalMap.transformDivisor (X := W) q.toRationalMap (qP - pP) = 0 := by
    rw [map_sub, MMP.Flips.transformDivisor_of_isRCartierPullback hYn hW' hqb hqP,
      IsBirationalContractionOver.transformDivisor_of_isRCartierPullback hX hYn hφ hpq hpP,
      sub_self]
  have hEP : 0 ≤ qP - pP := DivisorWithCoeffs.isEffective_iff_nonneg.1 <|
    isEffective_of_isRelativelyNef_neg_of_isEffective_transformDivisor_of_isProper sY (p ≫ sX)
      hYn hW q hqY hqb hnefE (DivisorWithCoeffs.isEffective_iff_nonneg.2 hq0P.ge)
  have hF : (pD - pP + pT) - (qD - qP + pT) = (pD - qD) + (qP - pP) := by abel
  have hF0 : 0 ≤ (pD - pP + pT) - (qD - qP + pT) := by
    rw [hF]; exact add_nonneg hE0 hEP
  have hFq0 : Mori.RationalMap.transformDivisor (X := W) q.toRationalMap
      ((pD - pP + pT) - (qD - qP + pT)) = 0 := by
    rw [map_sub, IsBirationalContractionOver.transformDivisor_of_isRCartierPullback hX hYn hφ
      hpq hpD', MMP.Flips.transformDivisor_of_isRCartierPullback hYn hW' hqb hqD'', sub_self]
  refine ⟨hφ, W, p, q, hpq, hWln, hWno, pD - pP + pT, qD - qP + pT, hpD', hqD'', hF0, ?_, ?_⟩
  · intro G hG
    exact MMP.BCHM.isExceptionalPrimeDivisor_of_transformDivisor_eq_zero hYn hW' hqb hF0 hFq0 hG
  · intro G P0 hGP hex
    have h1 := hmain G P0 hGP hex
    have e1 : (pD - qD).coeff G = (pD - qD) G := DivisorWithCoeffs.coeff_apply _ _
    have e2 : 0 ≤ (qP - pP) G := by simpa using hEP G
    have e3 : 0 ≤ (pD - qD) G := by simpa using hE0 G
    have h1' : (pD - qD) G ≠ 0 := by rwa [e1] at h1
    rw [DivisorWithCoeffs.coeff_apply, hF, Finsupp.add_apply]
    exact (lt_of_lt_of_le (lt_of_le_of_ne e3 (Ne.symm h1')) (le_add_of_nonneg_right e2)).ne'

end MMP.BCHM.RationalMap
