module
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.FiniteBaseChangeValuationLift
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.FiniteBaseChangeThresholdMulSubset
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.LogResolution
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.ComputingResolutionExists
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.FiniteBaseChangeThresholdMulSubset
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.LogResolution

/-!
# Threshold sets under a finite base change

Let `f₁ : X₁ ⟶ Y₁` and `f₂ : X₂ ⟶ Y₂` be proper surjective morphisms of normal varieties over a
field `k` of characteristic zero, `τ : Y₂ ⟶ Y₁` a finite surjective morphism and `ν : X₂ ⟶ X₁` a
proper, generically finite, surjective morphism with `f₁ ν = τ f₂`. Let `K_{X₁} = div(Ω)` for a
nonzero rational top form `Ω`, `B₁` a `ℚ`-divisor with `K_{X₁} + B₁` `ℚ`-Cartier such that
`(X₁, B₁)` is sub-lc over the generic point of `Y₁`, `K_{X₂} = div(ν^*Ω)` and
`B₂ = ν^*(K_{X₁} + B₁) - K_{X₂}`. Let `P₂` be a prime divisor of `Y₂`, `P₁ = τ(P₂)`,
`u ∈ k(Y₁)` with `ord_{P₁}(u) = 1` and `e = ord_{P₂}(τ^*u)`. If `f₁` is a contraction or `τ` is
an isomorphism, then `S_{P₂}(f₂, B₂) ⊆ e · S_{P₁}(f₁, B₁)`, where `S_P(f, B)` is the set whose
supremum is the threshold `Flips.lcThresholdOver`.

For `t ∈ S_{P₂}(f₂, B₂)` one shows `t / e ∈ S_{P₁}(f₁, B₁)` on a log resolution of `(X₁, B₁)` near
`P₁`: every divisor `E` over `X₁` with centre over `η_{P₁}` lifts to a divisor `E'` over `X₂` with
centre over `η_{P₂}` whose valuation restricts to a positive multiple of `ord_E`, and the log
discrepancies of `E'` and `E` differ by that multiple.

## Main results

* `Flips.lcThresholdSet_subset_smul_of_finiteBaseChange`:
  `S_{P₂}(f₂, B₂) ⊆ e · S_{P₁}(f₁, B₁)`.

## Implementation notes

* Both threshold sets are written out with the same data as in `Flips.lcThresholdOver`: an open
  `U ∋ η_P` with `f⁻¹(U)` non-empty, the restriction `P|_U` Cartier, and a pull-back `P'` of
  `P|_U` along `f ∣_ U` with `(X, B|_{f⁻¹(U)} + t P')` sub-lc over `U`. The set `e · S` is the
  pointwise scalar multiple of sets.
* The setting is that of `Flips.exists_isRCartierPullback_of_finiteBaseChange`: `P₁ = τ(P₂)` is
  the hypothesis `P₁.support = τ '' P₂.support`, and `e` is given by `ord_{P₂}(τ^*u) = e`.
* `X₂` and `Y₂` are `k`-schemes through `ν ≫ s_{X₁}` and `τ ≫ s_{Y₁}`, and `f₁` is a
  `k`-morphism. *Generically finite* is the finiteness of `k(X₂)` over `k(X₁)`.
* That `X₁` is a normal variety and `div(Ω)` a canonical divisor is part of
  `Flips.IsSubLcOverGenericPoint`, so it is not assumed separately.
* The crepant pull-back `B₂ = ν^*(K_{X₁} + B₁) - K_{X₂}` is the `ℚ`-Cartier pull-back relation
  `div(ν^*Ω) + B₂ = ν^*(div(Ω) + B₁)` (`Mori.QDivisor.IsPullback`); the boundaries are regarded
  as `ℝ`-divisors through `Mori.QDivisor.toRDivisor`.
* [Ambro2004] works over `ℂ`; here `k` is any field of characteristic zero.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], the lemma on finite base change
-/

public section

universe u

open CategoryTheory AlgebraicGeometry
open TopologicalSpace
open scoped Pointwise WithZero

namespace MMP.Flips

open MMP.Mori Helpers_lem_bcv_model_dlt_lc

section PieceA

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- **A log discrepancy over a larger open is nonnegative if the pair is sub-lc over a smaller
open containing the centre.** Let `U' ≤ U` be opens of the base with `f⁻¹(U')` non-empty, `D` an
`ℝ`-divisor on `f⁻¹(U)` with `K|_{f⁻¹(U)} + D` `ℝ`-Cartier, such that `(X, D|_{f⁻¹(U')})` is
sub-lc over `U'`. Then every log discrepancy over `f⁻¹(U)` with respect to `D` of a divisor over
`X` with centre in `f⁻¹(U')` is nonnegative. -/
private theorem nonneg_of_isSubLcOver_restrict [PerfectField k] {Y : Scheme.{u}} {f : X ⟶ Y}
    {U U' : Y.Opens} (hUU' : U' ≤ U) [Nonempty (f ⁻¹ᵁ U')] {A : X.Opens} (hA : A = f ⁻¹ᵁ U)
    (hle : f ⁻¹ᵁ U' ≤ A) [hNB : Nonempty A] {n : ℕ}
    {K : Divisor X} {D : RDivisor A}
    (hcc : IsCartierCombination (Divisor.toRDivisor (K.restrictOpen A) + D))
    (hsmall : IsSubLcOver sX f U' n K
        (Finsupp.comapDomain
          (OpenWeilRestriction.primeDivisorMap (X.homOfLE hle)) D
          (OpenWeilRestriction.primeDivisorMap_injective
            (X.homOfLE hle)).injOn))
    (E : ProperDivisorOver k sX) (hEA : E.f E.E.genericPoint ∈ f ⁻¹ᵁ U')
    (F' : Valuation A.toScheme.functionField ℤᵐ⁰)
    (hF' : F'.comap (functionFieldMap A.ι) = E.valuation) (b : ℝ)
    (hb : IsLogDiscrepancy (A.ι ≫ sX) n (K.restrictOpen A) D F' b) :
    0 ≤ b := by
  subst hA
  haveI : IsNoetherian X := {}
  haveI hCB : CompactSpace (f ⁻¹ᵁ U) :=
    isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact _)
  haveI hCA : CompactSpace (f ⁻¹ᵁ U') :=
    isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact _)
  have h : f ⁻¹ᵁ U' ≤ f ⁻¹ᵁ U := f.preimage_mono hUU'
  unfold IsSubLcOver at hsmall
  obtain ⟨hX, hK, -, hall⟩ := hsmall
  obtain ⟨m, r, L, hLc, hsum⟩ := hcc
  obtain ⟨ω, hω0, hω⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hX hK
  obtain rfl : divisorOfForm ω = K := DivisorWithCoeffs.ext' fun Γ => by
    rw [coeff_divisorOfForm, hω]
  have hn := hK.topologicalKrullDim_eq
  have hsum' : Divisor.toRDivisor ((divisorOfForm ω).restrictOpen (f ⁻¹ᵁ U)) + D =
      ∑ j, r j • Divisor.toRDivisor (L j) := hsum
  have hsumA := restrict_presentation h (divisorOfForm ω) hsum'
  have hLcA : ∀ j, Divisor.IsCartier (comapLE h (L j)) := fun j => by
    haveI : IsDominant (X.homOfLE h) :=
      MMP.Positivity.DivisorOver.isDominant_of_isOpenImmersion _
    exact isCartier_comapDomain (X.homOfLE h) (hLc j)
  have hEB : E.f E.E.genericPoint ∈ f ⁻¹ᵁ U := h hEA
  have := E.isIntegral
  have := E.isLocallyNoetherian
  have := E.isNormal
  have := E.isDominant
  have := E.isProper
  have : CompactSpace E.Y := QuasiCompact.compactSpace_of_compactSpace E.f
  have hωB := divisorOfForm_pullback_ι (f ⁻¹ᵁ U) hn ω
  have hωA := divisorOfForm_pullback_ι (f ⁻¹ᵁ U') hn ω
  haveI := isDominant_ι_of_nonempty (f ⁻¹ᵁ U)
  haveI := isDominant_ι_of_nonempty (f ⁻¹ᵁ U')
  obtain ⟨hYB, hfB, hpB, EB, hEB'⟩ := exists_restrict_data E (f ⁻¹ᵁ U) hEB
  obtain ⟨hYA, hfA, hpA, EA, hEA'⟩ := exists_restrict_data E (f ⁻¹ᵁ U') hEA
  haveI : IsDominant (E.f ∣_ f ⁻¹ᵁ U) := hfB.isDominant
  haveI : IsDominant (E.f ∣_ f ⁻¹ᵁ U') := hfA.isDominant
  haveI : Nonempty (E.f ⁻¹ᵁ (f ⁻¹ᵁ U)) := ⟨⟨E.E.genericPoint, hEB⟩⟩
  haveI : Nonempty (E.f ⁻¹ᵁ (f ⁻¹ᵁ U')) := ⟨⟨E.E.genericPoint, hEA⟩⟩
  haveI : IsNoetherian E.Y := {}
  haveI : CompactSpace (E.f ⁻¹ᵁ (f ⁻¹ᵁ U)) :=
    isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact _)
  haveI : CompactSpace (E.f ⁻¹ᵁ (f ⁻¹ᵁ U')) :=
    isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact _)
  choose QB hQB using fun j =>
    MMP.Threefold.Bridges.exists_isPullback_of_isDominant (E.f ∣_ f ⁻¹ᵁ U) (hLc j)
  choose QA hQA using fun j =>
    MMP.Threefold.Bridges.exists_isPullback_of_isDominant (E.f ∣_ f ⁻¹ᵁ U') (hLcA j)
  have hwB := isDiscrepancyWith_restrict hX hn (f ⁻¹ᵁ U) E hYB hfB hpB EB hEB' hω0 hLc
    (by rw [hωB]; exact hsum') (fun j => ⟨_, hQB j⟩)
  have hwA := isDiscrepancyWith_restrict hX hn (f ⁻¹ᵁ U') E hYA hfA hpA EA hEA' hω0 hLcA
    (by rw [hωA]; exact hsumA) (fun j => ⟨_, hQA j⟩)
  have hpdm : OpenWeilRestriction.primeDivisorMap (E.Y.homOfLE (E.f.preimage_mono h)) EA = EB := by
    refine OpenWeilRestriction.primeDivisorMap_injective (E.f ⁻¹ᵁ (f ⁻¹ᵁ U)).ι ?_
    rw [← pdm_comp, hEB', ← hEA']
    exact pdm_congr (Scheme.homOfLE_ι _ _) EA
  have hcoeff : ∀ j, (QA j).coeff EA = (QB j).coeff EB := fun j =>
    coeff_eq_of_isPullback_restrict E.f h (hLc j) (hQB j) (hQA j) EA EB hpdm
  simp only [hcoeff] at hwA
  have hdiscB : IsDiscrepancy ((f ⁻¹ᵁ U).ι ≫ sX) n
      (DivisorWithCoeffs.restrictOpen (f ⁻¹ᵁ U) (divisorOfForm ω)) D
      (ProperDivisorOver.mk ⟨_, E.f ∣_ f ⁻¹ᵁ U, hYB, hfB, EB⟩ hpB).valuation
      ((E.toDivisorOver.ordPullback ω : ℝ) - ∑ j, r j * (QB j).coeff EB) :=
    ⟨hK.restrictOpen hX _, ⟨m, r, L, hLc, hsum⟩, hasNonemptyCenter_valuation _, _, _, m, r, L,
      rfl, hωB, hwB⟩
  have hdiscA : IsDiscrepancy ((f ⁻¹ᵁ U').ι ≫ sX) n
      (DivisorWithCoeffs.restrictOpen (f ⁻¹ᵁ U') (divisorOfForm ω)) (comapLE h D)
      (ProperDivisorOver.mk ⟨_, E.f ∣_ f ⁻¹ᵁ U', hYA, hfA, EA⟩ hpA).valuation
      ((E.toDivisorOver.ordPullback ω : ℝ) - ∑ j, r j * (QB j).coeff EB) :=
    ⟨hK.restrictOpen hX _, ⟨m, r, fun j => comapLE h (L j), hLcA, hsumA⟩,
      hasNonemptyCenter_valuation _, _, _, m, r, fun j => comapLE h (L j), rfl, hωA, hwA⟩
  have hFB := (valuation_eq_comap_restrict E.toDivisorOver (f ⁻¹ᵁ U) hYB hfB EB hEB').symm
  have hFA := (valuation_eq_comap_restrict E.toDivisorOver (f ⁻¹ᵁ U') hYA hfA EA hEA').symm
  have h0 := hall E hEA _ hFA _ ⟨_, hdiscA, rfl⟩
  have hF'eq : F' = (ProperDivisorOver.mk ⟨_, E.f ∣_ f ⁻¹ᵁ U, hYB, hfB, EB⟩ hpB).valuation :=
    valuation_eq_of_comap_eq (functionFieldMap_ι_bijective (f ⁻¹ᵁ U)).2 (hF'.trans hFB.symm)
  obtain ⟨a', ha', rfl⟩ := hb
  rw [hF'eq] at ha'
  rw [IsDiscrepancy.eq ha' hdiscB]
  exact h0

end PieceA

section PieceB

/-- **Local equations over every smaller open.** The comparison of the boundaries of
`exists_isRCartierPullback_of_finiteBaseChange`, over any open `W ⊆ U₂ ∩ τ⁻¹(U)` containing
`η_{P₂}` instead of `U₂ ∩ τ⁻¹(U)` itself. -/
private theorem exists_isRCartierPullback_of_finiteBaseChange_le {k : Type u} [Field k]
    {X₁ : Scheme.{u}} {sX₁ : X₁ ⟶ Spec (.of k)} [IsIntegral X₁] [IsLocallyNoetherian X₁]
    [IsNormal X₁] [CompactSpace X₁] [LocallyOfFiniteType sX₁]
    {X₂ : Scheme.{u}} [IsIntegral X₂] [IsLocallyNoetherian X₂] [IsNormal X₂]
    {Y₁ : Scheme.{u}} [IsIntegral Y₁] [IsLocallyNoetherian Y₁] [IsNormal Y₁]
    {Y₂ : Scheme.{u}} [IsIntegral Y₂] [IsLocallyNoetherian Y₂] [IsNormal Y₂]
    (f₁ : X₁ ⟶ Y₁) [IsDominant f₁] (f₂ : X₂ ⟶ Y₂) [IsDominant f₂]
    (τ : Y₂ ⟶ Y₁) [IsDominant τ] (ν : X₂ ⟶ X₁) [IsProper ν] [Surjective ν]
    (hcomm : ν ≫ f₁ = f₂ ≫ τ)
    {n : ℕ} (Ω : RationalPluriForms sX₁ n 1)
    (B₁ : QDivisor X₁) (hKB : (Divisor.toQDivisor (divisorOfForm Ω) + B₁).IsQCartier)
    (B₂ : QDivisor X₂)
    (P₂ : Mori.PrimeDivisor Y₂) (P₁ : Mori.PrimeDivisor Y₁) (hP : P₁.support = τ '' P₂.support)
    (u : Y₁.functionField) (hu : Y₁.ord u P₁.genericPoint = 1)
    {e : ℤ} (he : Y₂.ord (functionFieldMap τ u) P₂.genericPoint = e) :
    haveI : CompactSpace X₂ := QuasiCompact.compactSpace_of_compactSpace ν
    (∃ hB, (Divisor.toQDivisor (divisorOfForm Ω) + B₁).IsPullback ν hB
      (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX₁ ν Ω)) + B₂)) →
    1 ≤ e ∧ ∃ (U₁ : Y₁.Opens) (U₂ : Y₂.Opens), P₁.genericPoint ∈ U₁ ∧ U₂ ≤ τ ⁻¹ᵁ U₁ ∧
      P₂.genericPoint ∈ U₂ ∧
      Divisor.IsCartier (DivisorWithCoeffs.restrictOpen U₁ (Finsupp.single P₁ 1 : Divisor Y₁)) ∧
      ∀ (U : Y₁.Opens), U ≤ U₁ → P₁.genericPoint ∈ U → ∀ s : ℝ,
        ∀ (hB₁ : ∀ Z : irreducibleComponents (f₁ ⁻¹ᵁ U),
            (f₁ ∣_ U) (componentGenericPoint (f₁ ⁻¹ᵁ U) Z) ∉
              DivisorWithCoeffs.supp
                (DivisorWithCoeffs.restrictOpen U (Finsupp.single P₁ 1 : Divisor Y₁)))
          (P₁' : Divisor (f₁ ⁻¹ᵁ U)),
          Divisor.IsPullback (f₁ ∣_ U)
            (DivisorWithCoeffs.restrictOpen U (Finsupp.single P₁ 1 : Divisor Y₁)) hB₁ P₁' →
        ∀ (W : Y₂.Opens), W ≤ U₂ ⊓ τ ⁻¹ᵁ U → P₂.genericPoint ∈ W →
        ∀ (hB₂ : ∀ Z : irreducibleComponents (f₂ ⁻¹ᵁ W),
            (f₂ ∣_ W) (componentGenericPoint (f₂ ⁻¹ᵁ W) Z) ∉
              DivisorWithCoeffs.supp
                (DivisorWithCoeffs.restrictOpen W (Finsupp.single P₂ 1 : Divisor Y₂)))
          (P₂' : Divisor (f₂ ⁻¹ᵁ W)),
          Divisor.IsPullback (f₂ ∣_ W)
            (DivisorWithCoeffs.restrictOpen W (Finsupp.single P₂ 1 : Divisor Y₂)) hB₂ P₂' →
        ∃ h : f₂ ⁻¹ᵁ W ≤ ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U),
          IsRCartierPullback (ν.resLE (f₁ ⁻¹ᵁ U) (f₂ ⁻¹ᵁ W) h)
            ((Divisor.toRDivisor (divisorOfForm Ω) + QDivisor.toRDivisor B₁).restrictOpen
                (f₁ ⁻¹ᵁ U) + s • Divisor.toRDivisor P₁')
            ((Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX₁ ν Ω)) +
                QDivisor.toRDivisor B₂).restrictOpen (f₂ ⁻¹ᵁ W) +
              ((e : ℝ) * s) • Divisor.toRDivisor P₂') := by
  haveI : CompactSpace X₂ := QuasiCompact.compactSpace_of_compactSpace ν
  intro hpbex
  obtain ⟨hB, hpb⟩ := hpbex
  have hη : τ P₂.genericPoint = P₁.genericPoint :=
    map_genericPoint_eq_of_support_eq_image τ P₂ P₁ hP
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp [Scheme.ord_zero] at hu
  have hτu0 : functionFieldMap τ u ≠ 0 := (map_ne_zero _).mpr hu0
  have he1 : 1 ≤ e := he ▸ one_le_ord_functionFieldMap τ hη hu
  have hsupp : ∀ {Y : Scheme.{u}} (P E : Mori.PrimeDivisor Y), P.genericPoint ∈ E.support →
      E = P := by
    intro Y P E hE
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure, ← specializes_iff_mem_closure] at hE
    exact MMP.Positivity.PrimeDivisor.eq_of_genericPoint_specializes hE
  obtain ⟨U₁, hη₁, hU₁⟩ := exists_open_forall_coeff_eq_ord
    (D := (Finsupp.single P₁ 1 : Divisor Y₁)) (x := P₁.genericPoint) hu0 (fun E hE => by
      obtain rfl := hsupp P₁ E hE
      rw [hu]
      simp [DivisorWithCoeffs.coeff])
  obtain ⟨ϖ, hϖ⟩ := exists_ord_genericPoint_eq_one P₂
  have hϖ0 : ϖ ≠ 0 := by
    rintro rfl
    simp [Scheme.ord_zero] at hϖ
  obtain ⟨V', hη₂', hV'⟩ := exists_open_forall_coeff_eq_ord
    (D := (Finsupp.single P₂ 1 : Divisor Y₂)) (x := P₂.genericPoint) hϖ0 (fun E hE => by
      obtain rfl := hsupp P₂ E hE
      rw [hϖ]
      simp [DivisorWithCoeffs.coeff])
  obtain ⟨V'', hη₂'', hV''⟩ := exists_open_forall_coeff_eq_ord
    (D := (e • Finsupp.single P₂ 1 : Divisor Y₂)) (x := P₂.genericPoint) hτu0 (fun E hE => by
      obtain rfl := hsupp P₂ E hE
      rw [he]
      simp [DivisorWithCoeffs.coeff])
  have hη₂U₁ : P₂.genericPoint ∈ τ ⁻¹ᵁ U₁ := by
    show τ P₂.genericPoint ∈ U₁
    rw [hη]
    exact hη₁
  have hη₂ : P₂.genericPoint ∈ V' ⊓ V'' ⊓ τ ⁻¹ᵁ U₁ := ⟨⟨hη₂', hη₂''⟩, hη₂U₁⟩
  refine ⟨he1, U₁, V' ⊓ V'' ⊓ τ ⁻¹ᵁ U₁, hη₁, inf_le_right, hη₂,
    isCartier_restrictOpen_of_forall_coeff_eq_ord ⟨_, hη₁⟩ hu0 hU₁, ?_⟩
  intro U hUU₁ hηU s hB₁ P₁' hP₁ W hWle hηW hB₂ P₂' hP₂
  have hD₁ : Divisor.IsCartier (DivisorWithCoeffs.restrictOpen U
      (Finsupp.single P₁ 1 : Divisor Y₁)) :=
    isCartier_restrictOpen_of_forall_coeff_eq_ord ⟨_, hηU⟩ hu0 (fun E hE => hU₁ E (hUU₁ hE))
  have hD₂ : Divisor.IsCartier (DivisorWithCoeffs.restrictOpen W
      (Finsupp.single P₂ 1 : Divisor Y₂)) :=
    isCartier_restrictOpen_of_forall_coeff_eq_ord ⟨_, hηW⟩ hϖ0
      (fun E hE => hV' E (hWle hE).1.1.1)
  have hWU : W ≤ τ ⁻¹ᵁ U := hWle.trans inf_le_right
  have hτ : ∀ hB, Divisor.IsPullback
      (τ.resLE U W hWU)
      (DivisorWithCoeffs.restrictOpen U (Finsupp.single P₁ 1 : Divisor Y₁)) hB
      (e • DivisorWithCoeffs.restrictOpen W
        (Finsupp.single P₂ 1 : Divisor Y₂)) := by
    intro hB
    have := isPullback_resLE_restrictOpen τ U W ⟨_, hηW⟩
      hWU (D := (Finsupp.single P₁ 1 : Divisor Y₁))
      (D' := (e • Finsupp.single P₂ 1 : Divisor Y₂)) hu0
      (fun E hE => hU₁ E (hUU₁ hE)) (fun E hE => hV'' E (hWle hE).1.1.2) hB
    rwa [restrictOpen_zsmul] at this
  have hG : IsRCartierPullback ν
      (Divisor.toRDivisor (divisorOfForm Ω) + QDivisor.toRDivisor B₁)
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX₁ ν Ω)) +
        QDivisor.toRDivisor B₂) := by
    have := isRCartierPullback_of_isPullback' ν hKB hpb
    rwa [toRDivisor_toQDivisor_add, toRDivisor_toQDivisor_add] at this
  exact exists_isRCartierPullback_resLE_add_smul f₁ f₂ τ ν hcomm e U W ⟨_, hηW⟩ hWU
    hD₁ hD₂ hτ hG s hB₁ P₁' hP₁ hB₂ P₂' hP₂

end PieceB

section PieceC

/-- **Nonnegativity on the source from nonnegativity on the cover.** Let `V` and `W` be normal
varieties, `F_V` and `F_W` valuations of their function fields, and `e > 0`. Suppose that the log
discrepancies of `F_V` with respect to `D₀` and to `D₀ + P` are the `e`-th fractions of those of
`F_W` with respect to `D₀'` and `D₀' + N`, for Cartier divisors `P` and `N`. If every log
discrepancy of `F_W` with respect to `D₀' + s N` is nonnegative, so is every log discrepancy of
`F_V` with respect to `D₀ + s P`. -/
private theorem nonneg_of_comparison_rev {k : Type u} [Field k] [PerfectField k]
    {V W : Scheme.{u}} {sV : V ⟶ Spec (.of k)} {sW : W ⟶ Spec (.of k)}
    [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V] [LocallyOfFiniteType sV]
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W] [LocallyOfFiniteType sW]
    {n : ℕ} {KV : Divisor V} {KW : Divisor W} {D₀ : RDivisor V} {D₀' : RDivisor W}
    {P : Divisor V} {N : Divisor W} (hP : P.IsCartier) (hN : N.IsCartier) (s : ℝ) {e : ℝ}
    (he : 0 < e) {FV : Valuation V.functionField ℤᵐ⁰} {FW : Valuation W.functionField ℤᵐ⁰}
    (h0 : ∀ b, IsLogDiscrepancy sV n KV D₀ FV b ↔ IsLogDiscrepancy sW n KW D₀' FW (e * b))
    (h1 : ∀ b, IsLogDiscrepancy sV n KV (D₀ + Divisor.toRDivisor P) FV b ↔
      IsLogDiscrepancy sW n KW (D₀' + Divisor.toRDivisor N) FW (e * b))
    (hsub : ∀ b', IsLogDiscrepancy sW n KW (D₀' + s • Divisor.toRDivisor N) FW b' → 0 ≤ b')
    {b : ℝ} (hb : IsLogDiscrepancy sV n KV (D₀ + s • Divisor.toRDivisor P) FV b) :
    0 ≤ b := by
  obtain ⟨aV, haV, rfl⟩ := hb
  obtain ⟨-, -, hFV, E_V, ω, m, r, L, hEV, -, hwith⟩ := id haV
  obtain ⟨ν₁, hν₁⟩ := exists_isMultiplicityAlong_smul hP hwith.1 hFV hEV
  have hm₀ : IsMultiplicityAlong sV (D₀ - (D₀ + s • Divisor.toRDivisor P))
      (fun _ : Fin 1 => -s) (fun _ => P) FV E_V (-s * ν₁) := by
    have := hν₁ (-s)
    have e1 : D₀ - (D₀ + s • Divisor.toRDivisor P) = (-s) • Divisor.toRDivisor P := by
      rw [sub_add_cancel_left, neg_smul]
    rwa [e1]
  have ha₀ : IsDiscrepancy sV n KV D₀ FV (aV - (-s * ν₁)) :=
    IsDiscrepancy.sub_of_isMultiplicityAlong haV hm₀
  have hb₀ : IsLogDiscrepancy sV n KV D₀ FV (1 + (aV - (-s * ν₁))) := ⟨_, ha₀, rfl⟩
  obtain ⟨a₀', ha₀', hb₀'⟩ := (h0 _).mp hb₀
  obtain ⟨-, -, hFW, E_W, ω', m', r', L', hEW, -, hwithW⟩ := id ha₀'
  obtain ⟨ν₂, hν₂⟩ := exists_isMultiplicityAlong_smul hN hwithW.1 hFW hEW
  have hsW : IsDiscrepancy sW n KW (D₀' + s • Divisor.toRDivisor N) FW (a₀' - s * ν₂) :=
    IsDiscrepancy.sub_of_isMultiplicityAlong ha₀' (by
      have := hν₂ s
      rwa [add_sub_cancel_left])
  have hsub' := hsub _ ⟨_, hsW, rfl⟩
  have hV1 : IsDiscrepancy sV n KV (D₀ + Divisor.toRDivisor P) FV
      ((aV - (-s * ν₁)) - 1 * ν₁) :=
    IsDiscrepancy.sub_of_isMultiplicityAlong ha₀ (by
      have h := hν₁ 1
      rw [one_smul] at h
      rw [add_sub_cancel_left]
      exact h)
  obtain ⟨a'', ha'', hb''⟩ := (h1 _).mp ⟨_, hV1, rfl⟩
  have hW1 : IsDiscrepancy sW n KW (D₀' + Divisor.toRDivisor N) FW (a₀' - 1 * ν₂) :=
    IsDiscrepancy.sub_of_isMultiplicityAlong ha₀' (by
      have h := hν₂ 1
      rw [one_smul] at h
      rw [add_sub_cancel_left]
      exact h)
  have heq := IsDiscrepancy.eq ha'' hW1
  have hν : ν₂ = e * ν₁ := by nlinarith
  have key : 1 + (a₀' - s * ν₂) = e * (1 + aV) := by
    rw [hν]; nlinarith
  rw [key] at hsub'
  exact (mul_nonneg_iff_of_pos_left he).mp hsub'

end PieceC

section PieceD

open IsSubLcOverGenericPoint in
/-- **The core of the lifting argument.** Let `E` be a divisor over `X₁` with centre in
`V = f₁⁻¹(U)` and `E'` a divisor over `X₂` with centre in `ν⁻¹(V)` whose valuation restricts to the
`e'`-th power of `ord_E`. If every log discrepancy of `E'` with respect to `B₂|_{ν⁻¹V} + s N` is
nonnegative, where `N` is the pull-back of `P'` along `ν ∣_ V`, then every log discrepancy of `E`
with respect to `B₁|_V + s P'` is nonnegative. -/
private theorem nonneg_of_lift_core {k : Type u} [Field k] [CharZero k]
    {X₁ : Scheme.{u}} {sX₁ : X₁ ⟶ Spec (.of k)} [IsIntegral X₁] [IsLocallyNoetherian X₁]
    [IsNormal X₁] [CompactSpace X₁] [LocallyOfFiniteType sX₁]
    {X₂ : Scheme.{u}} [IsIntegral X₂] [IsLocallyNoetherian X₂] [IsNormal X₂] [CompactSpace X₂]
    {Y₁ : Scheme.{u}} (f₁ : X₁ ⟶ Y₁) (ν : X₂ ⟶ X₁) [IsProper ν] [Surjective ν]
    (hX₁ : IsNormalVariety k sX₁)
    (hX₂ : IsNormalVariety k (ν ≫ sX₁))
    (hν : letI := functionFieldMapAlgebra ν
      Module.Finite X₁.functionField X₂.functionField)
    {n : ℕ} (Ω : RationalPluriForms sX₁ n 1) (hΩ : Ω ≠ 0)
    (hK₁ : (divisorOfForm Ω).IsCanonicalDivisor sX₁ n)
    (B₁ : QDivisor X₁) (hKB : (Divisor.toQDivisor (divisorOfForm Ω) + B₁).IsQCartier)
    (B₂ : QDivisor X₂)
    (hpbex : ∃ hB, (Divisor.toQDivisor (divisorOfForm Ω) + B₁).IsPullback ν hB
      (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX₁ ν Ω)) + B₂))
    (U : Y₁.Opens) [Nonempty (f₁ ⁻¹ᵁ U)] [Nonempty (ν ⁻¹ᵁ f₁ ⁻¹ᵁ U)]
    (P' : Divisor (f₁ ⁻¹ᵁ U)) (hP'c : P'.IsCartier) (s : ℝ)
    (N : Divisor (ν ⁻¹ᵁ f₁ ⁻¹ᵁ U)) (hN : ∃ hB, P'.IsPullback (ν ∣_ f₁ ⁻¹ᵁ U) hB N)
    (E : ProperDivisorOver k sX₁) (hEV : E.f E.E.genericPoint ∈ f₁ ⁻¹ᵁ U)
    (E' : ProperDivisorOver k (ν ≫ sX₁)) (e' : ℕ) (he' : 0 < e')
    (hE'val : ∀ h : X₁.functionField, E'.valuation (functionFieldMap ν h) = E.valuation h ^ e')
    (hE'V : E'.f E'.E.genericPoint ∈ ν ⁻¹ᵁ f₁ ⁻¹ᵁ U)
    (hsubN : ∀ F₂ : Valuation (ν ⁻¹ᵁ f₁ ⁻¹ᵁ U).toScheme.functionField ℤᵐ⁰,
      F₂.comap (functionFieldMap (ν ⁻¹ᵁ f₁ ⁻¹ᵁ U).ι) = E'.valuation → ∀ b₂ : ℝ,
      IsLogDiscrepancy ((ν ⁻¹ᵁ f₁ ⁻¹ᵁ U).ι ≫ ν ≫ sX₁) n
        ((divisorOfForm (pullbackRationalPluriForms sX₁ ν Ω)).restrictOpen (ν ⁻¹ᵁ f₁ ⁻¹ᵁ U))
        ((QDivisor.toRDivisor B₂).restrictOpen (ν ⁻¹ᵁ f₁ ⁻¹ᵁ U) + s • Divisor.toRDivisor N)
        F₂ b₂ → 0 ≤ b₂)
    (F : Valuation (f₁ ⁻¹ᵁ U).toScheme.functionField ℤᵐ⁰)
    (hF : F.comap (functionFieldMap (f₁ ⁻¹ᵁ U).ι) = E.valuation) (b : ℝ)
    (hb : IsLogDiscrepancy ((f₁ ⁻¹ᵁ U).ι ≫ sX₁) n
      ((divisorOfForm Ω).restrictOpen (f₁ ⁻¹ᵁ U))
      ((QDivisor.toRDivisor B₁).restrictOpen (f₁ ⁻¹ᵁ U) + s • Divisor.toRDivisor P') F b) :
    0 ≤ b := by
  obtain ⟨hB, hpull⟩ := hpbex
  obtain ⟨hBN, hNp⟩ := hN
  haveI hdomν : IsDominant ν := inferInstance
  have hn : topologicalKrullDim X₁ = n := hK₁.topologicalKrullDim_eq
  have hn₂ : topologicalKrullDim X₂ = n :=
    (topologicalKrullDim_eq_of_finite_functionField' (sW := sX₁) ν hν).trans hn
  have hΩ₂ : pullbackRationalPluriForms sX₁ ν Ω ≠ 0 :=
    pullbackRationalPluriForms_ne_zero_of_dim_eq' ν hn hn₂ hΩ
  haveI hdV : IsDominant (f₁ ⁻¹ᵁ U).ι :=
    Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty _
  haveI hdW : IsDominant (ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U)).ι :=
    Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty _
  haveI : IsDominant ((ν ∣_ (f₁ ⁻¹ᵁ U)) ≫ (f₁ ⁻¹ᵁ U).ι) := by
    rw [morphismRestrict_ι]; infer_instance
  haveI hdφ : IsDominant (ν ∣_ (f₁ ⁻¹ᵁ U)) :=
    IsDominant.of_comp_of_isOpenImmersion (ν ∣_ (f₁ ⁻¹ᵁ U)) (f₁ ⁻¹ᵁ U).ι
  haveI : CompactSpace (f₁ ⁻¹ᵁ U) := compactSpace_opens' _
  haveI : CompactSpace (ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U)) := compactSpace_opens' _
  haveI : LocallyOfFiniteType (ν ≫ sX₁) := hX₂.1.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType ((f₁ ⁻¹ᵁ U).ι ≫ sX₁) := (hX₁.restrictOpen _).1.toLocallyOfFiniteType
  have hW1 : IsNormalVariety k ((ν ∣_ (f₁ ⁻¹ᵁ U)) ≫ (f₁ ⁻¹ᵁ U).ι ≫ sX₁) := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
    exact hX₂.restrictOpen _
  haveI : LocallyOfFiniteType ((ν ∣_ (f₁ ⁻¹ᵁ U)) ≫ (f₁ ⁻¹ᵁ U).ι ≫ sX₁) :=
    hW1.1.toLocallyOfFiniteType
  have hKV : divisorOfForm (pullbackRationalPluriForms sX₁ (f₁ ⁻¹ᵁ U).ι Ω) =
      DivisorWithCoeffs.restrictOpen (f₁ ⁻¹ᵁ U) (divisorOfForm Ω) :=
    Helpers_lem_bcv_model_dlt_lc.divisorOfForm_pullback_ι _ hn Ω
  have hKW := divisorOfForm_restrict_pullback' hX₁ ν hX₂ (f₁ ⁻¹ᵁ U) hn hn₂ Ω
  have eQ1 : Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX₁
      (f₁ ⁻¹ᵁ U).ι Ω)) + DivisorWithCoeffs.restrictOpen (f₁ ⁻¹ᵁ U) B₁ =
      DivisorWithCoeffs.restrictOpen (f₁ ⁻¹ᵁ U)
        (Divisor.toQDivisor (divisorOfForm Ω) + B₁) := by
    rw [hKV, restrictOpen_add', restrictOpen_toQDivisor']
  have eQ2 : Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms (
      (f₁ ⁻¹ᵁ U).ι ≫ sX₁) (ν ∣_ (f₁ ⁻¹ᵁ U))
      (pullbackRationalPluriForms sX₁ (f₁ ⁻¹ᵁ U).ι Ω))) +
      DivisorWithCoeffs.restrictOpen (ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U)) B₂ =
      DivisorWithCoeffs.restrictOpen (ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U))
        (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX₁ ν Ω)) + B₂) := by
    rw [← hKW, restrictOpen_add', restrictOpen_toQDivisor']
  have hq₀ : (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX₁
      (f₁ ⁻¹ᵁ U).ι Ω)) + DivisorWithCoeffs.restrictOpen (f₁ ⁻¹ᵁ U) B₁).IsQCartier := by
    rw [eQ1]
    exact isQCartier_restrictOpen' _ hKB
  have hpull₀ : ∃ hB, (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX₁
      (f₁ ⁻¹ᵁ U).ι Ω)) + DivisorWithCoeffs.restrictOpen (f₁ ⁻¹ᵁ U) B₁).IsPullback
      (ν ∣_ (f₁ ⁻¹ᵁ U)) hB
      (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms ((f₁ ⁻¹ᵁ U).ι ≫ sX₁)
        (ν ∣_ (f₁ ⁻¹ᵁ U)) (pullbackRationalPluriForms sX₁ (f₁ ⁻¹ᵁ U).ι Ω))) +
        DivisorWithCoeffs.restrictOpen (ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U)) B₂) := by
    rw [eQ1, eQ2]
    exact exists_isPullback_restrictOpen_q ν (f₁ ⁻¹ᵁ U) hKB hpull
  have hNc : N.IsCartier := hNp.isCartier hP'c
  have hq₁ : (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX₁
      (f₁ ⁻¹ᵁ U).ι Ω)) + (DivisorWithCoeffs.restrictOpen (f₁ ⁻¹ᵁ U) B₁ +
        Divisor.toQDivisor P')).IsQCartier := by
    rw [← add_assoc]
    exact isQCartier_add_toQDivisor hq₀ hP'c
  have hpull₁ : ∃ hB, (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX₁
      (f₁ ⁻¹ᵁ U).ι Ω)) + (DivisorWithCoeffs.restrictOpen (f₁ ⁻¹ᵁ U) B₁ +
        Divisor.toQDivisor P')).IsPullback
      (ν ∣_ (f₁ ⁻¹ᵁ U)) hB
      (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms ((f₁ ⁻¹ᵁ U).ι ≫ sX₁)
        (ν ∣_ (f₁ ⁻¹ᵁ U)) (pullbackRationalPluriForms sX₁ (f₁ ⁻¹ᵁ U).ι Ω))) +
        (DivisorWithCoeffs.restrictOpen (ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U)) B₂ + Divisor.toQDivisor N)) := by
    rw [← add_assoc, ← add_assoc]
    obtain ⟨hB0, h0⟩ := hpull₀
    exact ⟨_, isPullback_add_toQDivisor (ν ∣_ (f₁ ⁻¹ᵁ U)) h0 hP'c hNp
      (fun Z => notMem_supp_of_isDominant (ν ∣_ (f₁ ⁻¹ᵁ U)) _ Z)⟩
  have heq1 : (ν ∣_ (f₁ ⁻¹ᵁ U)) ≫ (f₁ ⁻¹ᵁ U).ι ≫ sX₁ =
      (ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U)).ι ≫ ν ≫ sX₁ := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
  haveI : LocallyOfFiniteType ((ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U)).ι ≫ ν ≫ sX₁) :=
    (hX₂.restrictOpen (ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U))).1.toLocallyOfFiniteType
  have hlemma := ProperDivisorOver.exists_isLogDiscrepancy_natCast_mul_iff hX₁ ν hX₂ hν
    (f₁ ⁻¹ᵁ U) Ω hΩ
  dsimp only at hlemma
  obtain ⟨E₀, e₀, he₀, hEf₀, hEval₀, hiff₀⟩ := hlemma _ _ hq₀ hpull₀ E' hE'V
  obtain ⟨E₁, e₁, he₁, hEf₁, hEval₁, hiff₁⟩ := hlemma _ _ hq₁ hpull₁ E' hE'V
  obtain ⟨hee, hEE⟩ := pow_unique he₀ he₁ (fun g => (hEval₀ g).symm.trans (hEval₁ g))
    (exists_valuation_eq_exp_neg_one E₀) (exists_valuation_eq_exp_neg_one E₁)
  subst hee
  obtain ⟨hee', hEE'⟩ := pow_unique he' he₀ (fun g => (hE'val g).symm.trans (hEval₀ g))
    (exists_valuation_eq_exp_neg_one E) (exists_valuation_eq_exp_neg_one E₀)
  let eV₂ := RingEquiv.ofBijective (functionFieldMap (ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U)).ι)
    (Helpers_lem_bcv_model_dlt_lc.functionFieldMap_ι_bijective (ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U)))
  let F₂ : Valuation (ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U) : Scheme.{u}).functionField ℤᵐ⁰ :=
    E'.valuation.comap (eV₂.symm : _ →+* _)
  have hF₂ : F₂.comap (functionFieldMap (ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U)).ι) = E'.valuation := by
    ext x
    exact congrArg E'.valuation (eV₂.symm_apply_apply x)
  have hF₀ : F.comap (functionFieldMap (f₁ ⁻¹ᵁ U).ι) = E₀.valuation := hF.trans hEE'
  have hF₁ : F.comap (functionFieldMap (f₁ ⁻¹ᵁ U).ι) = E₁.valuation := hF₀.trans hEE
  have h0 : ∀ b, IsLogDiscrepancy ((f₁ ⁻¹ᵁ U).ι ≫ sX₁) n
      (DivisorWithCoeffs.restrictOpen (f₁ ⁻¹ᵁ U) (divisorOfForm Ω))
      (DivisorWithCoeffs.restrictOpen (f₁ ⁻¹ᵁ U) (QDivisor.toRDivisor B₁)) F b ↔
      IsLogDiscrepancy ((ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U)).ι ≫ ν ≫ sX₁) n
        (DivisorWithCoeffs.restrictOpen (ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U))
          (divisorOfForm (pullbackRationalPluriForms sX₁ ν Ω)))
        (DivisorWithCoeffs.restrictOpen (ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U)) (QDivisor.toRDivisor B₂)) F₂
        ((e₀ : ℝ) * b) := by
    intro b
    have := hiff₀ F F₂ hF₀ hF₂ b
    rw [hKV, toRDivisor_restrictOpen', ← hKW, toRDivisor_restrictOpen'] at this
    exact this.trans (isLogDiscrepancy_congr' heq1 n _ _ F₂ _)
  have h1 : ∀ b, IsLogDiscrepancy ((f₁ ⁻¹ᵁ U).ι ≫ sX₁) n
      (DivisorWithCoeffs.restrictOpen (f₁ ⁻¹ᵁ U) (divisorOfForm Ω))
      (DivisorWithCoeffs.restrictOpen (f₁ ⁻¹ᵁ U) (QDivisor.toRDivisor B₁) +
        Divisor.toRDivisor P') F b ↔
      IsLogDiscrepancy ((ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U)).ι ≫ ν ≫ sX₁) n
        (DivisorWithCoeffs.restrictOpen (ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U))
          (divisorOfForm (pullbackRationalPluriForms sX₁ ν Ω)))
        (DivisorWithCoeffs.restrictOpen (ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U)) (QDivisor.toRDivisor B₂) +
          Divisor.toRDivisor N) F₂ ((e₀ : ℝ) * b) := by
    intro b
    have := hiff₁ F F₂ hF₁ hF₂ b
    rw [hKV, map_add, QDivisor.toRDivisor_toQDivisor, toRDivisor_restrictOpen', ← hKW,
      map_add, QDivisor.toRDivisor_toQDivisor, toRDivisor_restrictOpen'] at this
    exact this.trans (isLogDiscrepancy_congr' heq1 n _ _ F₂ _)
  exact nonneg_of_comparison_rev (sV := (f₁ ⁻¹ᵁ U).ι ≫ sX₁)
    (sW := (ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U)).ι ≫ ν ≫ sX₁) hP'c hNc s (e := (e₀ : ℝ))
    (by exact_mod_cast he₀) h0 h1 (fun b' hb' => hsubN F₂ hF₂ b' hb') hb

end PieceD

section PieceF

variable {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
  {X' : Scheme.{u}} [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X']

/-- **A coefficient bound from nonnegativity at one centre.** As
`coeff_le_one_of_isSubLcOver`, but only the divisors over `X` with centre mapping to a given point
`y` of the base are required to have nonnegative log discrepancies, and only the coefficient along
a prime divisor of `μ⁻¹(f⁻¹ U)` mapping to `y` is bounded. -/
private theorem coeff_le_one_of_nonneg_at (hX : IsNormalVariety k sX) {n : ℕ}
    {Ω : RationalPluriForms sX n 1} (hΩ : Ω ≠ 0) (hK : (divisorOfForm Ω).IsCanonicalDivisor sX n)
    {Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) (y : Y)
    [Nonempty (f ⁻¹ᵁ U)] (μ : X' ⟶ X) [IsProper μ] (hμ : IsBirationalMorphism μ)
    (hX' : IsNormalVariety k (μ ≫ sX)) [CompactSpace X'] [LocallyOfFiniteType (μ ≫ sX)]
    [Nonempty (μ ⁻¹ᵁ (f ⁻¹ᵁ U))] {D_V : RDivisor (f ⁻¹ᵁ U)}
    {D' : RDivisor (μ ⁻¹ᵁ (f ⁻¹ᵁ U))}
    (hcl : haveI : IsDominant (f ⁻¹ᵁ U).ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty _
      ∀ E : ProperDivisorOver k sX, E.f E.E.genericPoint ∈ f ⁻¹ᵁ U →
        f (E.f E.E.genericPoint) = y →
      ∀ F : Valuation (f ⁻¹ᵁ U).toScheme.functionField ℤᵐ⁰,
        F.comap (functionFieldMap (f ⁻¹ᵁ U).ι) = E.valuation →
        ∀ b : ℝ, IsLogDiscrepancy ((f ⁻¹ᵁ U).ι ≫ sX) n ((divisorOfForm Ω).restrictOpen (f ⁻¹ᵁ U))
          D_V F b → 0 ≤ b)
    (E'' : Mori.PrimeDivisor (μ ⁻¹ᵁ (f ⁻¹ᵁ U)))
    (hEy : f (μ ((μ ⁻¹ᵁ (f ⁻¹ᵁ U)).ι E''.genericPoint)) = y) :
    haveI : IsDominant μ := hμ.isDominant
    haveI : IsDominant (f ⁻¹ᵁ U).ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty _
    haveI : IsDominant (μ ∣_ (f ⁻¹ᵁ U)) := isDominant_morphismRestrict μ (f ⁻¹ᵁ U)
    haveI : LocallyOfFiniteType (μ ∣_ (f ⁻¹ᵁ U) ≫ (f ⁻¹ᵁ U).ι ≫ sX) :=
      locallyOfFiniteType_morphismRestrict_comp μ (f ⁻¹ᵁ U)
    IsRCartierPullback (μ ∣_ (f ⁻¹ᵁ U))
        (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX (f ⁻¹ᵁ U).ι Ω)) + D_V)
        (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms ((f ⁻¹ᵁ U).ι ≫ sX)
          (μ ∣_ (f ⁻¹ᵁ U)) (pullbackRationalPluriForms sX (f ⁻¹ᵁ U).ι Ω))) + D') →
      D'.coeff E'' ≤ 1 := by
  haveI : IsDominant μ := hμ.isDominant
  haveI : IsDominant (f ⁻¹ᵁ U).ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty _
  haveI : IsDominant (μ ∣_ (f ⁻¹ᵁ U)) := isDominant_morphismRestrict μ (f ⁻¹ᵁ U)
  haveI : LocallyOfFiniteType (μ ∣_ (f ⁻¹ᵁ U) ≫ (f ⁻¹ᵁ U).ι ≫ sX) :=
    locallyOfFiniteType_morphismRestrict_comp μ (f ⁻¹ᵁ U)
  intro hpb
  haveI : IsNoetherian X' := {}
  have hn := hK.topologicalKrullDim_eq
  have hd := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX) hn
  have hωV : pullbackRationalPluriForms sX (f ⁻¹ᵁ U).ι Ω ≠ 0 :=
    Helpers_lem_bcv_model_dlt_lc.pullbackRationalPluriForms_ne_zero _
      (Helpers_lem_bcv_model_dlt_lc.functionFieldMap_ι_bijective _) hd hΩ
  have hKV_eq : divisorOfForm (pullbackRationalPluriForms sX (f ⁻¹ᵁ U).ι Ω) =
      (divisorOfForm Ω).restrictOpen (f ⁻¹ᵁ U) :=
    Helpers_lem_bcv_model_dlt_lc.divisorOfForm_pullback_ι _ hn Ω
  have hKV : (divisorOfForm (pullbackRationalPluriForms sX (f ⁻¹ᵁ U).ι Ω)).IsCanonicalDivisor
      ((f ⁻¹ᵁ U).ι ≫ sX) n := by
    rw [hKV_eq]
    exact hK.restrictOpen hX _
  have hKDV : IsCartierCombination (Divisor.toRDivisor
      (divisorOfForm (pullbackRationalPluriForms sX (f ⁻¹ᵁ U).ι Ω)) + D_V) :=
    (Helpers_lem_bqp_exceptional_contracted.isCartierCombination_of_isRCartierPullback' hpb).1
  have hY : IsNormalVariety k ((μ ∣_ (f ⁻¹ᵁ U)) ≫ (f ⁻¹ᵁ U).ι ≫ sX) := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
    exact hX'.restrictOpen _
  have hg : IsBirationalMorphism (μ ∣_ (f ⁻¹ᵁ U)) :=
    MMP.Mori.isBirationalMorphism_morphismRestrict hμ _
  haveI : IsProper (μ ∣_ (f ⁻¹ᵁ U)) := inferInstance
  have hKY := (MMP.Mori.isCanonicalDivisor_and_transformDivisor_divisorOfForm_pullback
    (hX.restrictOpen (f ⁻¹ᵁ U)) hωV hKV (μ ∣_ (f ⁻¹ᵁ U)) hY hg).1
  have hEdisc := isDiscrepancy_primeDivisor_of_model (hX.restrictOpen (f ⁻¹ᵁ U)) hωV hKV hKDV
    (μ ∣_ (f ⁻¹ᵁ U)) hY hg hpb hKY E''
  let EX : ProperDivisorOver k sX :=
    ⟨⟨X', μ, hX', hμ, OpenWeilRestriction.primeDivisorMap (μ ⁻¹ᵁ (f ⁻¹ᵁ U)).ι E''⟩,
      inferInstance⟩
  have hEXg : EX.f EX.E.genericPoint = μ ((μ ⁻¹ᵁ (f ⁻¹ᵁ U)).ι E''.genericPoint) := by
    change μ (OpenWeilRestriction.primeDivisorMap (μ ⁻¹ᵁ (f ⁻¹ᵁ U)).ι E'').genericPoint = _
    rw [OpenWeilRestriction.genericPoint_primeDivisorMap]
  have hEXU : EX.f EX.E.genericPoint ∈ f ⁻¹ᵁ U := by
    rw [hEXg]
    exact E''.genericPoint.2
  have hcen : ((EX.center : Set X) ∩ (f ⁻¹ᵁ U)).Nonempty := by
    refine ⟨EX.f EX.E.genericPoint, ?_, hEXU⟩
    rw [ProperDivisorOver.center_eq_toDivisorOver_center,
      DivisorOver.center_eq_closure_genericPoint]
    exact subset_closure rfl
  obtain ⟨hY', hf', hp', E', hE'⟩ := ProperDivisorOver.exists_restrictOpen EX (f ⁻¹ᵁ U) hcen
  have hval := valuation_eq_comap_restrict EX.toDivisorOver (f ⁻¹ᵁ U) hY' hf' E'' rfl
  have hb : IsLogDiscrepancy ((f ⁻¹ᵁ U).ι ≫ sX) n ((divisorOfForm Ω).restrictOpen (f ⁻¹ᵁ U)) D_V
      (DivisorOver.valuation (⟨_, μ ∣_ (f ⁻¹ᵁ U), hY', hf', E''⟩ :
        DivisorOver k ((f ⁻¹ᵁ U).ι ≫ sX))) (1 + -D'.coeff E'') :=
    ⟨_, by rw [← hKV_eq]; exact hEdisc, rfl⟩
  have := hcl EX hEXU (by rw [hEXg]; exact hEy) _ hval.symm _ hb
  linarith

/-- **The coefficient bound over `η_P` from a witness.** In the situation of
`exists_isSubLcOver_add_smul_iff_of_isSNCDivisor`, suppose that for some open `U ∋ η_P` and some
pull-back `P'` of `P|_U`, every log discrepancy over `f⁻¹(U)` with respect to `B|_{f⁻¹U} + t P'` of
a divisor over `X` with centre over `η_P` is nonnegative. Then `coeff_E(B̃) + t coeff_E(h^*P₀) ≤ 1`
for every component `E` of `h⁻¹(U₀)` with `h(η_E) = η_P`. -/
private theorem coeff_le_one_of_nonneg_over_prime (hX : IsNormalVariety k sX) {Y : Scheme.{u}}
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (f : X ⟶ Y) [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} (hΩ : Ω ≠ 0)
    (hK : (divisorOfForm Ω).IsCanonicalDivisor sX n) {B : RDivisor X}
    (P : Mori.PrimeDivisor Y) {U₀ : Y.Opens} {P₀ : Divisor U₀}
    (hP₀ : P₀.IsCartier) (hP₀P : P₀ = DivisorWithCoeffs.restrictOpen U₀ (Finsupp.single P 1))
    (μ : X' ⟶ X) [IsProper μ] [IsDominant μ] (hμ : IsBirationalMorphism μ)
    (hX'v : Mori.IsVariety k (μ ≫ sX)) [CompactSpace X'] (B' : RDivisor X')
    (P₀' : Divisor ((μ ≫ f) ⁻¹ᵁ U₀))
    (hRC : IsRCartierPullback μ (Divisor.toRDivisor (divisorOfForm Ω) + B)
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX μ Ω)) + B'))
    (hP₀' : ∃ hP₀' : ∀ Z : irreducibleComponents ((μ ≫ f) ⁻¹ᵁ U₀),
        ((μ ≫ f) ∣_ U₀) (componentGenericPoint _ Z) ∉ P₀.supp,
      P₀.IsPullback ((μ ≫ f) ∣_ U₀) hP₀' P₀') (t : ℝ)
    (h : ∃ (U : Y.Opens) (_ : P.genericPoint ∈ U) (_ : Nonempty (f ⁻¹ᵁ U))
          (_ : Divisor.IsCartier
            (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor Y)))
          (hB : ∀ Z : irreducibleComponents (f ⁻¹ᵁ U),
            (f ∣_ U) (componentGenericPoint (f ⁻¹ᵁ U) Z) ∉
              DivisorWithCoeffs.supp
                (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor Y)))
          (P' : Divisor (f ⁻¹ᵁ U)),
            Divisor.IsPullback (f ∣_ U)
              (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor Y)) hB P' ∧
            ∀ E : ProperDivisorOver k sX, E.f E.E.genericPoint ∈ f ⁻¹ᵁ U →
              f (E.f E.E.genericPoint) = P.genericPoint →
              ∀ F : Valuation (f ⁻¹ᵁ U).toScheme.functionField ℤᵐ⁰,
                F.comap (functionFieldMap (f ⁻¹ᵁ U).ι) = E.valuation →
                ∀ b : ℝ, IsLogDiscrepancy ((f ⁻¹ᵁ U).ι ≫ sX) n
                  ((divisorOfForm Ω).restrictOpen (f ⁻¹ᵁ U))
                  (B.restrictOpen (f ⁻¹ᵁ U) + t • Divisor.toRDivisor P') F b → 0 ≤ b)
    (E : Mori.PrimeDivisor ((μ ≫ f) ⁻¹ᵁ U₀))
    (hcond : f (μ (((μ ≫ f) ⁻¹ᵁ U₀).ι E.genericPoint)) = P.genericPoint) :
    (B'.restrictOpen ((μ ≫ f) ⁻¹ᵁ U₀)).coeff E + t * (P₀'.coeff E : ℝ) ≤ 1 := by
  obtain ⟨U, hηU, hNe, hCart, hB, P', hP', hcl⟩ := h
  subst hP₀P
  obtain ⟨hP₀', hP₀pb⟩ := hP₀'
  haveI := hNe
  haveI : LocallyOfFiniteType (μ ≫ sX) := hX'v.toLocallyOfFiniteType
  have hX'nv : IsNormalVariety k (μ ≫ sX) := ⟨hX'v, inferInstance⟩
  have hn := hK.topologicalKrullDim_eq
  have hhU : f (μ (((μ ≫ f) ⁻¹ᵁ U₀).ι E.genericPoint)) ∈ U := by
    rw [hcond]; exact hηU
  have hxV' : ((μ ≫ f) ⁻¹ᵁ U₀).ι E.genericPoint ∈ μ ⁻¹ᵁ (f ⁻¹ᵁ U) := hhU
  obtain ⟨E'', hE''⟩ := (OpenWeilRestriction.mem_range_primeDivisorMap_iff
    (μ ⁻¹ᵁ (f ⁻¹ᵁ U)).ι (OpenWeilRestriction.primeDivisorMap ((μ ≫ f) ⁻¹ᵁ U₀).ι E)).2 (by
      rw [OpenWeilRestriction.genericPoint_primeDivisorMap, Scheme.Opens.range_ι]
      exact hxV')
  haveI : Nonempty (μ ⁻¹ᵁ (f ⁻¹ᵁ U)) := ⟨E''.genericPoint⟩
  obtain ⟨Q, hQ, hQpb, hcrep⟩ := exists_isRCartierPullback_restrict hX hn μ hμ hX'nv hRC
    (f ⁻¹ᵁ U) (hP'.isCartier hCart) t
  have hgp : (μ ⁻¹ᵁ (f ⁻¹ᵁ U)).ι E''.genericPoint = ((μ ≫ f) ⁻¹ᵁ U₀).ι E.genericPoint := by
    rw [← OpenWeilRestriction.genericPoint_primeDivisorMap, hE'',
      OpenWeilRestriction.genericPoint_primeDivisorMap]
  have hle := coeff_le_one_of_nonneg_at hX hΩ hK f U P.genericPoint μ hμ hX'nv
    (D_V := B.restrictOpen (f ⁻¹ᵁ U) + t • Divisor.toRDivisor P') hcl E'' (by rw [hgp]; exact hcond)
    hcrep
  have hcoeff : Q.coeff E'' = P₀'.coeff E :=
    coeff_eq_of_isPullback' f μ _ U U₀ hCart hP₀ hP' hQpb hP₀pb E'' E hE''
      (by rw [hgp]; exact hhU) (by rw [hgp]; exact E.genericPoint.2)
  simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul,
    Divisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_restrictOpen, smul_eq_mul] at hle ⊢
  rw [hE'', hcoeff] at hle
  exact hle

end PieceF

section PieceG

/-- **The pull-back of `P'` to the smaller open.** If the `ℝ`-Cartier pull-back relation of the
local equations holds for every multiple of `P'` along `ν : f₂⁻¹(W) ⟶ f₁⁻¹(U)`, then the
restriction of the pull-back `N` of `P'` along `ν ∣_ f₁⁻¹(U)` to `f₂⁻¹(W)` is `e` times the
pull-back of `P₂|_W`. -/
private theorem toRDivisor_comapLE_eq_smul {X₁ X₂ Y₁ Y₂ : Scheme.{u}}
    [IsIntegral X₁] [IsLocallyNoetherian X₁] [IsNormal X₁] [CompactSpace X₁]
    [IsIntegral X₂] [IsLocallyNoetherian X₂] [IsNormal X₂] [CompactSpace X₂]
    [IsIntegral Y₁] [IsLocallyNoetherian Y₁] [IsNormal Y₁]
    [IsIntegral Y₂] [IsLocallyNoetherian Y₂] [IsNormal Y₂]
    (f₁ : X₁ ⟶ Y₁) [IsDominant f₁] (ν : X₂ ⟶ X₁) [IsDominant ν]
    (f₂ : X₂ ⟶ Y₂) [IsDominant f₂] (U : Y₁.Opens) (W : Y₂.Opens)
    [Nonempty (f₁ ⁻¹ᵁ U)] [Nonempty (f₂ ⁻¹ᵁ W)] (e : ℤ)
    (P' : Divisor (f₁ ⁻¹ᵁ U)) (hP'c : P'.IsCartier) (P₂'' : Divisor (f₂ ⁻¹ᵁ W))
    (h₂ : f₂ ⁻¹ᵁ W ≤ ν ⁻¹ᵁ f₁ ⁻¹ᵁ U) [Nonempty (ν ⁻¹ᵁ f₁ ⁻¹ᵁ U)]
    (N : Divisor (ν ⁻¹ᵁ f₁ ⁻¹ᵁ U)) (hNp : ∃ hB, P'.IsPullback (ν ∣_ f₁ ⁻¹ᵁ U) hB N)
    {G₁ : RDivisor (f₁ ⁻¹ᵁ U)} {G₂ : RDivisor (f₂ ⁻¹ᵁ W)}
    (hRC : ∀ r : ℝ, ∃ h : f₂ ⁻¹ᵁ W ≤ ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U),
      IsRCartierPullback (ν.resLE (f₁ ⁻¹ᵁ U) (f₂ ⁻¹ᵁ W) h)
        (G₁ + r • Divisor.toRDivisor P') (G₂ + ((e : ℝ) * r) • Divisor.toRDivisor P₂'')) :
    Divisor.toRDivisor (comapLE h₂ N) = (e : ℝ) • Divisor.toRDivisor P₂'' := by
  obtain ⟨h, hRC0⟩ := hRC 0
  obtain ⟨h', hRC1⟩ := hRC 1
  obtain ⟨hBN, hNp'⟩ := hNp
  have hNc : N.IsCartier := hNp'.isCartier hP'c
  haveI : IsDominant (ν ∣_ f₁ ⁻¹ᵁ U) := by
    haveI : IsDominant (f₁ ⁻¹ᵁ U).ι := isDominant_ι_of_nonempty _
    haveI : IsDominant ((ν ∣_ (f₁ ⁻¹ᵁ U)) ≫ (f₁ ⁻¹ᵁ U).ι) := by
      rw [morphismRestrict_ι]
      haveI : IsDominant (ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U)).ι := isDominant_ι_of_nonempty _
      infer_instance
    exact IsDominant.of_comp_of_isOpenImmersion (ν ∣_ (f₁ ⁻¹ᵁ U)) (f₁ ⁻¹ᵁ U).ι
  haveI hdj : IsDominant (X₂.homOfLE h₂) :=
    MMP.Positivity.DivisorOver.isDominant_of_isOpenImmersion _
  haveI : CompactSpace (f₂ ⁻¹ᵁ W) := compactSpace_opens _
  haveI : CompactSpace (f₁ ⁻¹ᵁ U) := compactSpace_opens _
  have hQ := isPullback_comapDomain' (X₂.homOfLE h₂) hNc
  have hcomp := Divisor.IsPullback.comp hP'c hNp' hQ
    (fun Z => map_componentGenericPoint_notMem_supp_of_isDominant _ _ Z)
  have hmor : X₂.homOfLE h₂ ≫ (ν ∣_ f₁ ⁻¹ᵁ U) = ν.resLE (f₁ ⁻¹ᵁ U) (f₂ ⁻¹ᵁ W) h := by
    rw [← cancel_mono (f₁ ⁻¹ᵁ U).ι, Category.assoc, morphismRestrict_ι, ← Category.assoc,
      Scheme.homOfLE_ι, Scheme.Hom.resLE_comp_ι]
  obtain ⟨x₀⟩ := ‹Nonempty (f₂ ⁻¹ᵁ W)›
  haveI : IsDominant (ν.resLE (f₁ ⁻¹ᵁ U) (f₂ ⁻¹ᵁ W) h) :=
    isDominant_resLE ν _ _ ⟨x₀.1, x₀.2⟩ h
  have hPb : IsRCartierPullback (ν.resLE (f₁ ⁻¹ᵁ U) (f₂ ⁻¹ᵁ W) h) (Divisor.toRDivisor P')
      (Divisor.toRDivisor (comapLE h₂ N)) :=
    ⟨1, fun _ => 1, fun _ => P', fun _ => comapLE h₂ N, fun _ => hP'c, by simp,
      fun _ => ⟨_, isPullback_of_hom_eq hmor
        (fun Z => map_componentGenericPoint_notMem_supp_of_isDominant _ _ Z) hcomp⟩, by simp⟩
  have hA0 := hRC0
  simp only [zero_smul, add_zero, mul_zero] at hA0
  have hsum := IsRCartierPullback.smul_add_smul hA0 hPb 1 1
  simp only [one_smul] at hsum
  simp only [one_smul, mul_one] at hRC1
  have heq := IsRCartierPullback.eq _ hsum hRC1
  exact add_left_cancel heq

end PieceG

section PieceE

open IsSubLcOverGenericPoint in
/-- **Nonnegativity over `η_{P₁}` from a witness over `η_{P₂}`.** Let `t` lie in the threshold set
of `(f₂, B₂)` over `P₂`. Then `e ≥ 1` and there are an open `U₁ ∋ η_{P₁}` and a pull-back `P'` of
`P₁|_{U₁}` along `f₁ ∣_{U₁}` such that every log discrepancy over `f₁⁻¹(U₁)` with respect to
`B₁|_{f₁⁻¹ U₁} + (t / e) P'` of a divisor over `X₁` with centre over `η_{P₁}` is nonnegative. -/
private theorem exists_nonneg_over_prime {k : Type u} [Field k] [CharZero k]
    {X₁ : Scheme.{u}} {sX₁ : X₁ ⟶ Spec (.of k)} [IsIntegral X₁] [IsLocallyNoetherian X₁]
    [IsNormal X₁] [CompactSpace X₁] [LocallyOfFiniteType sX₁]
    {Y₁ : Scheme.{u}} {sY₁ : Y₁ ⟶ Spec (.of k)} [IsIntegral Y₁] [IsLocallyNoetherian Y₁]
    [IsNormal Y₁] [CompactSpace Y₁] [LocallyOfFiniteType sY₁] (hY₁ : IsNormalVariety k sY₁)
    {X₂ : Scheme.{u}} [IsIntegral X₂] [IsLocallyNoetherian X₂] [IsNormal X₂]
    {Y₂ : Scheme.{u}} [IsIntegral Y₂] [IsLocallyNoetherian Y₂] [IsNormal Y₂]
    (f₁ : X₁ ⟶ Y₁) [IsProper f₁] [Surjective f₁] (hf₁ : f₁ ≫ sY₁ = sX₁)
    (f₂ : X₂ ⟶ Y₂) [IsProper f₂] [Surjective f₂]
    (τ : Y₂ ⟶ Y₁) [IsFinite τ] [Surjective τ] (hY₂ : IsNormalVariety k (τ ≫ sY₁))
    (ν : X₂ ⟶ X₁) [IsProper ν] [Surjective ν] (hX₂ : IsNormalVariety k (ν ≫ sX₁))
    [CompactSpace X₂]
    (hν : letI := functionFieldMapAlgebra ν
      Module.Finite X₁.functionField X₂.functionField)
    (hcomm : ν ≫ f₁ = f₂ ≫ τ)
    {n : ℕ} (Ω : RationalPluriForms sX₁ n 1) (hΩ : Ω ≠ 0)
    (hX₁ : IsNormalVariety k sX₁) (hK₁ : (divisorOfForm Ω).IsCanonicalDivisor sX₁ n)
    (B₁ : QDivisor X₁) (hKB : (Divisor.toQDivisor (divisorOfForm Ω) + B₁).IsQCartier)
    (hf₁τ : IsContraction k sY₁ sX₁ f₁ ∨ IsIso τ) (B₂ : QDivisor X₂)
    (P₂ : Mori.PrimeDivisor Y₂) (P₁ : Mori.PrimeDivisor Y₁) (hP₁ : P₁.support = τ '' P₂.support)
    (u : Y₁.functionField) (hu : Y₁.ord u P₁.genericPoint = 1)
    {e : ℤ} (he : Y₂.ord (functionFieldMap τ u) P₂.genericPoint = e)
    (t : ℝ) (U' : Y₂.Opens) (hη' : P₂.genericPoint ∈ U') (hne' : Nonempty (f₂ ⁻¹ᵁ U'))
    (hC' : Divisor.IsCartier (DivisorWithCoeffs.restrictOpen U' (Finsupp.single P₂ 1 : Divisor Y₂)))
    (hB' : ∀ Z : irreducibleComponents (f₂ ⁻¹ᵁ U'),
      (f₂ ∣_ U') (componentGenericPoint (f₂ ⁻¹ᵁ U') Z) ∉
        DivisorWithCoeffs.supp
          (DivisorWithCoeffs.restrictOpen U' (Finsupp.single P₂ 1 : Divisor Y₂)))
    (P'' : Divisor (f₂ ⁻¹ᵁ U'))
    (hpb'' : Divisor.IsPullback (f₂ ∣_ U')
      (DivisorWithCoeffs.restrictOpen U' (Finsupp.single P₂ 1 : Divisor Y₂)) hB' P'')
    (hsub'' : IsSubLcOver (ν ≫ sX₁) f₂ U' n
      (divisorOfForm (pullbackRationalPluriForms sX₁ ν Ω))
      ((QDivisor.toRDivisor B₂).restrictOpen (f₂ ⁻¹ᵁ U') + t • Divisor.toRDivisor P'')) :
    (∃ hB, (Divisor.toQDivisor (divisorOfForm Ω) + B₁).IsPullback ν hB
      (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX₁ ν Ω)) + B₂)) →
    1 ≤ e ∧ ∃ (U : Y₁.Opens) (_ : P₁.genericPoint ∈ U) (_ : Nonempty (f₁ ⁻¹ᵁ U))
          (_ : Divisor.IsCartier
            (DivisorWithCoeffs.restrictOpen U (Finsupp.single P₁ 1 : Divisor Y₁)))
          (hB : ∀ Z : irreducibleComponents (f₁ ⁻¹ᵁ U),
            (f₁ ∣_ U) (componentGenericPoint (f₁ ⁻¹ᵁ U) Z) ∉
              DivisorWithCoeffs.supp
                (DivisorWithCoeffs.restrictOpen U (Finsupp.single P₁ 1 : Divisor Y₁)))
          (P' : Divisor (f₁ ⁻¹ᵁ U)),
            Divisor.IsPullback (f₁ ∣_ U)
              (DivisorWithCoeffs.restrictOpen U (Finsupp.single P₁ 1 : Divisor Y₁)) hB P' ∧
            ∀ E : ProperDivisorOver k sX₁, E.f E.E.genericPoint ∈ f₁ ⁻¹ᵁ U →
              f₁ (E.f E.E.genericPoint) = P₁.genericPoint →
              ∀ F : Valuation (f₁ ⁻¹ᵁ U).toScheme.functionField ℤᵐ⁰,
                F.comap (functionFieldMap (f₁ ⁻¹ᵁ U).ι) = E.valuation →
                ∀ b : ℝ, IsLogDiscrepancy ((f₁ ⁻¹ᵁ U).ι ≫ sX₁) n
                  ((divisorOfForm Ω).restrictOpen (f₁ ⁻¹ᵁ U))
                  ((QDivisor.toRDivisor B₁).restrictOpen (f₁ ⁻¹ᵁ U) +
                    (t / (e : ℝ)) • Divisor.toRDivisor P') F b → 0 ≤ b := by
  intro hpbex
  haveI : IsDominant f₁ := inferInstance
  haveI : IsDominant f₂ := inferInstance
  haveI : IsDominant τ := inferInstance
  haveI : IsDominant ν := inferInstance
  haveI := hne'
  obtain ⟨he1, U₁, U₂, hη₁, hU₂τ, hη₂, hC₁, hmain⟩ :=
    exists_isRCartierPullback_of_finiteBaseChange_le f₁ f₂ τ ν hcomm Ω B₁ hKB B₂ P₂ P₁ hP₁ u hu he
      hpbex
  refine ⟨he1, ?_⟩
  have hη : τ P₂.genericPoint = P₁.genericPoint :=
    map_genericPoint_eq_of_support_eq_image τ P₂ P₁ hP₁
  have hepos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he1
  have hdr := (inferInstance : IsDominant f₁).denseRange
  obtain ⟨x₁, hx₁⟩ := hdr.exists_mem_open U₁.isOpen
    (show (U₁ : Set Y₁).Nonempty from ⟨P₁.genericPoint, hη₁⟩)
  haveI hne₁ : Nonempty (f₁ ⁻¹ᵁ U₁) := ⟨⟨x₁, hx₁⟩⟩
  haveI : Nonempty U₁ := ⟨⟨_, hη₁⟩⟩
  haveI : IsDominant (f₁ ∣_ U₁) := isDominant_morphismRestrict f₁ U₁
  haveI : CompactSpace (f₁ ⁻¹ᵁ U₁) := compactSpace_opens _
  have hB₁' : ∀ Z : irreducibleComponents (f₁ ⁻¹ᵁ U₁),
      (f₁ ∣_ U₁) (componentGenericPoint (f₁ ⁻¹ᵁ U₁) Z) ∉
        DivisorWithCoeffs.supp
          (DivisorWithCoeffs.restrictOpen U₁ (Finsupp.single P₁ 1 : Divisor Y₁)) :=
    fun Z => map_componentGenericPoint_notMem_supp_of_isDominant _ _ Z
  obtain ⟨P', hP'⟩ := MMP.Threefold.Bridges.exists_isPullback_of_isDominant (f₁ ∣_ U₁) hC₁
  refine ⟨U₁, hη₁, hne₁, hC₁, hB₁', P', hP', ?_⟩
  intro E hEU hEη F hF b hb
  have hP'c : P'.IsCartier := hP'.isCartier hC₁
  -- the lift of `E` to `X₂`
  obtain ⟨E', e', he', hE'val, hE'f⟩ := ProperDivisorOver.exists_lift_of_finiteBaseChange hX₁ hY₁
    f₁ hf₁ f₂ τ hY₂ ν hX₂ hν hcomm hf₁τ P₂ E (hEη.trans hη.symm)
  -- the open of `Y₂` and the shrunk witness
  have hηW : P₂.genericPoint ∈ (U₂ ⊓ τ ⁻¹ᵁ U₁) ⊓ U' :=
    ⟨⟨hη₂, show τ P₂.genericPoint ∈ U₁ by rw [hη]; exact hη₁⟩, hη'⟩
  haveI : LocallyOfFiniteType (ν ≫ sX₁) := hX₂.1.toLocallyOfFiniteType
  obtain ⟨hneW, hCW, hBW, P₂'', hpbW, hsubW⟩ := IsSubLcOver.exists_isPullback_of_le (ν ≫ sX₁) f₂ n
    (divisorOfForm (pullbackRationalPluriForms sX₁ ν Ω)) (QDivisor.toRDivisor B₂) P₂ t
    (U := U') (U' := (U₂ ⊓ τ ⁻¹ᵁ U₁) ⊓ U') inf_le_right hηW hC' hB' P'' hpb'' hsub''
  have hRC := fun r : ℝ => hmain U₁ le_rfl hη₁ r hB₁' P' hP' ((U₂ ⊓ τ ⁻¹ᵁ U₁) ⊓ U') inf_le_left
    hηW hBW P₂'' hpbW
  obtain ⟨h₂, -⟩ := hRC 0
  have hE'W : E'.f E'.E.genericPoint ∈ f₂ ⁻¹ᵁ ((U₂ ⊓ τ ⁻¹ᵁ U₁) ⊓ U') := by
    show f₂ (E'.f E'.E.genericPoint) ∈ ((U₂ ⊓ τ ⁻¹ᵁ U₁) ⊓ U')
    rw [hE'f]
    exact hηW
  have hE'V : E'.f E'.E.genericPoint ∈ ν ⁻¹ᵁ f₁ ⁻¹ᵁ U₁ := h₂ hE'W
  haveI hneA : Nonempty (ν ⁻¹ᵁ f₁ ⁻¹ᵁ U₁) := ⟨⟨_, hE'V⟩⟩
  haveI : IsDominant (f₁ ⁻¹ᵁ U₁).ι := isDominant_ι_of_nonempty _
  haveI : IsDominant (ν ⁻¹ᵁ f₁ ⁻¹ᵁ U₁).ι := isDominant_ι_of_nonempty _
  haveI : IsDominant ((ν ∣_ (f₁ ⁻¹ᵁ U₁)) ≫ (f₁ ⁻¹ᵁ U₁).ι) := by
    rw [morphismRestrict_ι]; infer_instance
  haveI : IsDominant (ν ∣_ (f₁ ⁻¹ᵁ U₁)) :=
    IsDominant.of_comp_of_isOpenImmersion (ν ∣_ (f₁ ⁻¹ᵁ U₁)) (f₁ ⁻¹ᵁ U₁).ι
  haveI : CompactSpace (ν ⁻¹ᵁ f₁ ⁻¹ᵁ U₁) := compactSpace_opens _
  obtain ⟨N, hN⟩ := MMP.Threefold.Bridges.exists_isPullback_of_isDominant (ν ∣_ f₁ ⁻¹ᵁ U₁) hP'c
  have hNp : ∃ hB, P'.IsPullback (ν ∣_ f₁ ⁻¹ᵁ U₁) hB N := ⟨_, hN⟩
  have hNc : N.IsCartier := hN.isCartier hP'c
  have hstar := toRDivisor_comapLE_eq_smul f₁ ν f₂ U₁ ((U₂ ⊓ τ ⁻¹ᵁ U₁) ⊓ U') e P' hP'c P₂'' h₂ N
    hNp hRC
  have hA : ν ⁻¹ᵁ f₁ ⁻¹ᵁ U₁ = f₂ ⁻¹ᵁ τ ⁻¹ᵁ U₁ := by
    show (ν ≫ f₁) ⁻¹ᵁ U₁ = (f₂ ≫ τ) ⁻¹ᵁ U₁
    rw [hcomm]
  have hWU : (U₂ ⊓ τ ⁻¹ᵁ U₁) ⊓ U' ≤ τ ⁻¹ᵁ U₁ := fun x hx => hx.1.2
  obtain ⟨hB0, hpull⟩ := hpbex
  have hsubN : ∀ F₂ : Valuation (ν ⁻¹ᵁ f₁ ⁻¹ᵁ U₁).toScheme.functionField ℤᵐ⁰,
      F₂.comap (functionFieldMap (ν ⁻¹ᵁ f₁ ⁻¹ᵁ U₁).ι) = E'.valuation → ∀ b₂ : ℝ,
      IsLogDiscrepancy ((ν ⁻¹ᵁ f₁ ⁻¹ᵁ U₁).ι ≫ ν ≫ sX₁) n
        ((divisorOfForm (pullbackRationalPluriForms sX₁ ν Ω)).restrictOpen (ν ⁻¹ᵁ f₁ ⁻¹ᵁ U₁))
        ((QDivisor.toRDivisor B₂).restrictOpen (ν ⁻¹ᵁ f₁ ⁻¹ᵁ U₁) +
          (t / (e : ℝ)) • Divisor.toRDivisor N) F₂ b₂ → 0 ≤ b₂ := by
    intro F₂ hF₂ b₂ hb₂
    have hn : topologicalKrullDim X₁ = n := hK₁.topologicalKrullDim_eq
    have hn₂ : topologicalKrullDim X₂ = n :=
      (topologicalKrullDim_eq_of_finite_functionField' (sW := sX₁) ν hν).trans hn
    have hΩ₂ : pullbackRationalPluriForms sX₁ ν Ω ≠ 0 :=
      pullbackRationalPluriForms_ne_zero_of_dim_eq' ν hn hn₂ hΩ
    have hK₂ := isCanonicalDivisor_divisorOfForm' hX₂ hn₂ hΩ₂
    have hcc₂ : IsCartierCombination (Divisor.toRDivisor
        (divisorOfForm (pullbackRationalPluriForms sX₁ ν Ω)) + QDivisor.toRDivisor B₂) := by
      rw [← toRDivisor_toQDivisor_add']
      exact isCartierCombination_of_isPullback_q hKB hpull
    have hcc : IsCartierCombination (Divisor.toRDivisor
        ((divisorOfForm (pullbackRationalPluriForms sX₁ ν Ω)).restrictOpen
          (ν ⁻¹ᵁ f₁ ⁻¹ᵁ U₁)) +
        ((QDivisor.toRDivisor B₂).restrictOpen (ν ⁻¹ᵁ f₁ ⁻¹ᵁ U₁) +
          (t / (e : ℝ)) • Divisor.toRDivisor N)) := by
      have h1 := Helpers_lem_bqp_exceptional_contracted.isRCartierPullback_restrictOpen
        (ν ⁻¹ᵁ f₁ ⁻¹ᵁ U₁) hcc₂
      have h2 := (Helpers_lem_bqp_exceptional_contracted.isCartierCombination_of_isRCartierPullback'
        h1).2
      rw [restrictOpen_toRDivisor_add'] at h2
      have h3 := isCartierCombination_add_aux h2
        (isCartierCombination_smul_aux hNc (t / (e : ℝ)))
      convert h3 using 1
      exact (add_assoc _ _ _).symm
    have hsmall : IsSubLcOver (ν ≫ sX₁) f₂ ((U₂ ⊓ τ ⁻¹ᵁ U₁) ⊓ U') n
        (divisorOfForm (pullbackRationalPluriForms sX₁ ν Ω))
        (comapLE h₂ ((QDivisor.toRDivisor B₂).restrictOpen (ν ⁻¹ᵁ f₁ ⁻¹ᵁ U₁) +
          (t / (e : ℝ)) • Divisor.toRDivisor N)) := by
      have h3 : comapLE h₂ ((QDivisor.toRDivisor B₂).restrictOpen (ν ⁻¹ᵁ f₁ ⁻¹ᵁ U₁) +
          (t / (e : ℝ)) • Divisor.toRDivisor N) =
          (QDivisor.toRDivisor B₂).restrictOpen (f₂ ⁻¹ᵁ ((U₂ ⊓ τ ⁻¹ᵁ U₁) ⊓ U')) +
            t • Divisor.toRDivisor P₂'' := by
        have hts : t = t / (e : ℝ) * (e : ℝ) := by field_simp
        rw [restrictOpen_eq_comapLE' (QDivisor.toRDivisor B₂) h₂]
        conv_rhs => rw [hts, mul_smul, ← hstar]
        ext E
        simp only [comapLE, DivisorWithCoeffs.coeff_apply, Finsupp.comapDomain_apply,
          Finsupp.add_apply, Finsupp.smul_apply, Divisor.coeff_toRDivisor, smul_eq_mul]
        rfl
      rw [h3]
      exact hsubW
    exact nonneg_of_isSubLcOver_restrict (f := f₂) (U := τ ⁻¹ᵁ U₁)
      (U' := (U₂ ⊓ τ ⁻¹ᵁ U₁) ⊓ U') hWU hA h₂ hcc hsmall E' hE'W F₂ hF₂ b₂ hb₂
  exact nonneg_of_lift_core f₁ ν hX₁ hX₂ hν Ω hΩ hK₁ B₁ hKB B₂ ⟨hB0, hpull⟩ U₁ P' hP'c
    (t / (e : ℝ)) N hNp E hEU E' e' he' hE'val hE'V hsubN F hF b hb

end PieceE

/-- A prime divisor whose generic point maps off the support of a Cartier divisor has
coefficient zero in its pull-back. -/
private theorem divisor_coeff_eq_zero_of_isPullback' {X Y : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y] {f : X ⟶ Y} {B : Divisor Y}
    (hBc : B.IsCartier) {hB : ∀ W : irreducibleComponents X, f (componentGenericPoint X W) ∉ B.supp}
    {B' : Divisor X} (h : B.IsPullback f hB B') (E : Mori.PrimeDivisor X)
    (hE : f E.genericPoint ∉ B.supp) : B'.coeff E = 0 := by
  obtain ⟨U, hU, φ, hφ⟩ := hBc (f E.genericPoint)
  have hEU : (E.support ∩ f ⁻¹ᵁ U).Nonempty := (E.genericPoint_mem_iff _).mp hU
  rw [h U φ hφ E hEU]
  have hsp : componentGenericPoint X E.component ⤳ E.genericPoint := E.specializes_genericPoint
  have hsp' : f (componentGenericPoint X E.component) ⤳ f E.genericPoint :=
    f.base.hom.map_specializes hsp
  set W := pointComponent (f (componentGenericPoint X E.component))
  have hW : f (componentGenericPoint X E.component) ∈ W.1 := mem_pointComponent _
  have hyW : f E.genericPoint ∈ W.1 :=
    hsp'.mem_closed (isClosed_of_mem_irreducibleComponents _ W.2) hW
  obtain ⟨c, hc⟩ := hφ.exists_unit_stalk hU hE hyW
  let c' : (Y.presheaf.stalk (f (componentGenericPoint X E.component)))ˣ :=
    Units.map (Y.presheaf.stalkSpecializes hsp').hom.toMonoidHom c
  have hc' : (stalkToRationalFunctions Y hW).hom c' = (φ : RationalFunctions Y) W := by
    rw [← hc]
    change (Y.presheaf.stalkSpecializes hsp' ≫ Y.presheaf.stalkSpecializes _).hom c.val =
      (Y.presheaf.stalkSpecializes _).hom c.val
    rw [TopCat.Presheaf.stalkSpecializes_comp]
  rw [pullbackComponent_eq hB hφ _ hW c' hc']
  refine E.ordUnit_eq_zero_of_isUnit ((c.isUnit).map (f.stalkMap E.genericPoint).hom) ?_
  change (X.presheaf.stalkSpecializes _).hom ((f.stalkMap E.genericPoint).hom
    c.val) = (f.stalkMap _).hom ((Y.presheaf.stalkSpecializes hsp').hom c.val)
  rw [Scheme.Hom.stalkSpecializes_stalkMap_apply]

/-- The generic point of an integral scheme lies on no prime divisor. -/
private theorem genericPoint_notMem_support_primeDivisor_aux {X : Scheme.{u}} [IsIntegral X]
    (E : AlgebraicGeometry.PrimeDivisor X) : genericPoint X ∉ E.support := by
  intro h
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at h
  have h3 : genericPoint X = E.genericPoint :=
    ((genericPoint_specializes _).antisymm (specializes_iff_mem_closure.mpr h)).eq
  have := E.coheight_genericPoint
  rw [← h3, Order.coheight_eq_zero.mpr fun y _ => genericPoint_specializes y] at this
  exact absurd this (by decide)

/-- A point of an open subscheme mapping to the generic point of `Y` lies on no prime divisor of
the restriction of a divisor of `Y`. -/
private theorem notMem_supp_restrictOpen_single {Y : Scheme.{u}} [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] (P : Mori.PrimeDivisor Y) (U₀ : Y.Opens)
    (x : U₀.toScheme) (hx : U₀.ι x = genericPoint Y) :
    x ∉ (DivisorWithCoeffs.restrictOpen U₀ (Finsupp.single P 1 : Divisor Y)).supp := by
  haveI : Nonempty U₀ := ⟨x⟩
  intro h
  obtain ⟨E, -, hmem⟩ := DivisorWithCoeffs.mem_supp_iff.mp h
  have h2 : U₀.ι (genericPoint U₀) ⤳ U₀.ι x :=
    (genericPoint_specializes x).map U₀.ι.base.hom.continuous
  rw [hx] at h2
  have h3 : genericPoint Y ⤳ U₀.ι (genericPoint U₀) := genericPoint_specializes _
  have h4 : x = genericPoint U₀ := by
    refine U₀.ι.isOpenEmbedding.injective ?_
    rw [hx, (h3.antisymm h2).eq]
  rw [h4] at hmem
  exact genericPoint_notMem_support_primeDivisor_aux E hmem

/-- **The threshold set of a finite base change is contained in `e` times that of the source.**
Let `f₁ : X₁ ⟶ Y₁`, `f₂ : X₂ ⟶ Y₂` be proper surjective morphisms of normal varieties over a field
of characteristic zero, `τ : Y₂ ⟶ Y₁` finite surjective and `ν : X₂ ⟶ X₁` proper, generically
finite and surjective with `ν ≫ f₁ = f₂ ≫ τ`. Let `Ω ≠ 0` be a rational top form on `X₁`, `B₁` a
`ℚ`-divisor with `div(Ω) + B₁` `ℚ`-Cartier and `(X₁, B₁)` sub-lc over the generic point of `Y₁`,
and `B₂` the `ℚ`-divisor with `div(ν^*Ω) + B₂ = ν^*(div(Ω) + B₁)`. Let `P₂` be a prime divisor of
`Y₂`, `P₁ = τ(P₂)`, `u ∈ k(Y₁)` with `ord_{P₁}(u) = 1` and `e = ord_{P₂}(τ^*u)`. If `f₁` is a
contraction or `τ` is an isomorphism, then `S_{P₂}(f₂, B₂) ⊆ e · S_{P₁}(f₁, B₁)`. -/
@[mmp "lem_cbf_finite_base_change_threshold_subset_mul"]
public theorem lcThresholdSet_subset_smul_of_finiteBaseChange {k : Type u} [Field k] [CharZero k]
    {X₁ : Scheme.{u}} {sX₁ : X₁ ⟶ Spec (.of k)} [IsIntegral X₁] [IsLocallyNoetherian X₁]
    [IsNormal X₁] [CompactSpace X₁] [LocallyOfFiniteType sX₁]
    {Y₁ : Scheme.{u}} {sY₁ : Y₁ ⟶ Spec (.of k)} [IsIntegral Y₁] [IsLocallyNoetherian Y₁]
    [IsNormal Y₁] [CompactSpace Y₁] [LocallyOfFiniteType sY₁] (hY₁ : IsNormalVariety k sY₁)
    {X₂ : Scheme.{u}} [IsIntegral X₂] [IsLocallyNoetherian X₂] [IsNormal X₂]
    {Y₂ : Scheme.{u}} [IsIntegral Y₂] [IsLocallyNoetherian Y₂] [IsNormal Y₂]
    (f₁ : X₁ ⟶ Y₁) [IsProper f₁] [Surjective f₁] (hf₁ : f₁ ≫ sY₁ = sX₁)
    (f₂ : X₂ ⟶ Y₂) [IsProper f₂] [Surjective f₂]
    (τ : Y₂ ⟶ Y₁) [IsFinite τ] [Surjective τ] (hY₂ : IsNormalVariety k (τ ≫ sY₁))
    (ν : X₂ ⟶ X₁) [IsProper ν] [Surjective ν] (hX₂ : IsNormalVariety k (ν ≫ sX₁))
    (hν : letI := functionFieldMapAlgebra ν
      Module.Finite X₁.functionField X₂.functionField)
    (hcomm : ν ≫ f₁ = f₂ ≫ τ)
    {n : ℕ} (Ω : RationalPluriForms sX₁ n 1) (hΩ : Ω ≠ 0)
    (B₁ : QDivisor X₁) (hKB : (Divisor.toQDivisor (divisorOfForm Ω) + B₁).IsQCartier)
    (hB₁ : IsSubLcOverGenericPoint sX₁ f₁ n (divisorOfForm Ω) (QDivisor.toRDivisor B₁))
    (hf₁τ : IsContraction k sY₁ sX₁ f₁ ∨ IsIso τ) (B₂ : QDivisor X₂)
    (P₂ : Mori.PrimeDivisor Y₂) (P₁ : Mori.PrimeDivisor Y₁) (hP₁ : P₁.support = τ '' P₂.support)
    (u : Y₁.functionField) (hu : Y₁.ord u P₁.genericPoint = 1)
    {e : ℤ} (he : Y₂.ord (functionFieldMap τ u) P₂.genericPoint = e) :
    haveI : CompactSpace X₂ := QuasiCompact.compactSpace_of_compactSpace ν
    (∃ hB, (Divisor.toQDivisor (divisorOfForm Ω) + B₁).IsPullback ν hB
      (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX₁ ν Ω)) + B₂)) →
    {t : ℝ | ∃ (U : Y₂.Opens) (_ : P₂.genericPoint ∈ U) (_ : Nonempty (f₂ ⁻¹ᵁ U))
      (_ : Divisor.IsCartier (DivisorWithCoeffs.restrictOpen U (Finsupp.single P₂ 1 : Divisor Y₂)))
      (hP : ∀ Z : irreducibleComponents (f₂ ⁻¹ᵁ U),
        (f₂ ∣_ U) (componentGenericPoint (f₂ ⁻¹ᵁ U) Z) ∉
          DivisorWithCoeffs.supp
            (DivisorWithCoeffs.restrictOpen U (Finsupp.single P₂ 1 : Divisor Y₂)))
      (P' : Divisor (f₂ ⁻¹ᵁ U)),
        Divisor.IsPullback (f₂ ∣_ U)
          (DivisorWithCoeffs.restrictOpen U (Finsupp.single P₂ 1 : Divisor Y₂)) hP P' ∧
          IsSubLcOver (ν ≫ sX₁) f₂ U n (divisorOfForm (pullbackRationalPluriForms sX₁ ν Ω))
            ((QDivisor.toRDivisor B₂).restrictOpen (f₂ ⁻¹ᵁ U) + t • Divisor.toRDivisor P')} ⊆
    (e : ℝ) • {s : ℝ | ∃ (U : Y₁.Opens) (_ : P₁.genericPoint ∈ U) (_ : Nonempty (f₁ ⁻¹ᵁ U))
      (_ : Divisor.IsCartier (DivisorWithCoeffs.restrictOpen U (Finsupp.single P₁ 1 : Divisor Y₁)))
      (hP : ∀ Z : irreducibleComponents (f₁ ⁻¹ᵁ U),
        (f₁ ∣_ U) (componentGenericPoint (f₁ ⁻¹ᵁ U) Z) ∉
          DivisorWithCoeffs.supp
            (DivisorWithCoeffs.restrictOpen U (Finsupp.single P₁ 1 : Divisor Y₁)))
      (P' : Divisor (f₁ ⁻¹ᵁ U)),
        Divisor.IsPullback (f₁ ∣_ U)
          (DivisorWithCoeffs.restrictOpen U (Finsupp.single P₁ 1 : Divisor Y₁)) hP P' ∧
          IsSubLcOver sX₁ f₁ U n (divisorOfForm Ω)
            ((QDivisor.toRDivisor B₁).restrictOpen (f₁ ⁻¹ᵁ U) + s • Divisor.toRDivisor P')} := by
  haveI : CompactSpace X₂ := QuasiCompact.compactSpace_of_compactSpace ν
  intro hpbex t ht
  obtain ⟨U', hη', hne', hC', hB', P'', hpb'', hsub''⟩ := ht
  haveI : IsDominant f₁ := inferInstance
  obtain ⟨hKcart, U₁₀, hU₁ne, hsub₀⟩ := id hB₁
  have hX₁ : IsNormalVariety k sX₁ := hsub₀.1
  have hK₁ : (divisorOfForm Ω).IsCanonicalDivisor sX₁ n := hsub₀.2.1
  obtain ⟨he1, U, hηU, hneU, hCU, hBU, P', hP', hnn⟩ := exists_nonneg_over_prime hY₁ f₁ hf₁ f₂ τ
    hY₂ ν hX₂ hν hcomm Ω hΩ hX₁ hK₁ B₁ hKB hf₁τ B₂ P₂ P₁ hP₁ u hu he t U' hη' hne' hC' hB' P''
    hpb'' hsub'' hpbex
  have hepos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he1
  refine Set.mem_smul_set.mpr ⟨t / (e : ℝ), ?_, by rw [smul_eq_mul]; field_simp⟩
  obtain ⟨U₀, P₀, hηU₀, hP₀c, hP₀eq, X', _, _, _, μ, _, hμ, -, hvar, hsm, hrest⟩ :=
    IsSubLcOverGenericPoint.exists_snc_resolution_near_primeDivisor f₁ Ω hΩ
      (QDivisor.toRDivisor B₁) hB₁ P₁
  haveI : IsDominant μ := hμ.isDominant
  haveI : CompactSpace X' := QuasiCompact.compactSpace_of_compactSpace μ
  obtain ⟨B', P₀', G, hRC, hP₀', hG, hBG, hPG, -, hβ⟩ := hrest
  refine (exists_isSubLcOver_add_smul_iff_of_isSNCDivisor hX₁ f₁ hΩ hK₁ hKcart P₁ hηU₀ hP₀c
    hP₀eq μ hμ hvar hsm B' P₀' G hRC hP₀' hG hBG hPG (t / (e : ℝ))).mpr ?_
  intro E hE hcond
  rcases hcond with h | h
  · -- horizontal components
    have hcoef : P₀'.coeff E = 0 := by
      obtain ⟨hP₀'', hpull⟩ := hP₀'
      subst hP₀eq
      refine divisor_coeff_eq_zero_of_isPullback' hP₀c hpull E ?_
      refine notMem_supp_restrictOpen_single P₁ U₀ _ ?_
      have := congrArg (fun φ => φ E.genericPoint) (morphismRestrict_ι (μ ≫ f₁) U₀)
      simp only [Scheme.Hom.comp_apply] at this
      rw [← this] at h
      exact h
    rw [hcoef]
    have := hβ E hE h
    simpa using this
  · exact coeff_le_one_of_nonneg_over_prime hX₁ f₁ hΩ hK₁ P₁ hP₀c hP₀eq μ hμ hvar B' P₀' hRC hP₀'
      (t / (e : ℝ)) ⟨U, hηU, hneU, hCU, hBU, P', hP', hnn⟩ E h

end MMP.Flips
