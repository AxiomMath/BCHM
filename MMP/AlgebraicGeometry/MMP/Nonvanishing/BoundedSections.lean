module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Induction.ExistenceOfLogTerminalModels
public import MMP.AlgebraicGeometry.Singularities.Pair.LogSmooth
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalence
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Divisor.LinearSystem
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.BoundedTwistedSections
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NegativePartExistsUnique
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NegativePartNonneg
public import MMP.AlgebraicGeometry.Positivity.Big.AmpleBig
public import MMP.AlgebraicGeometry.Positivity.Big.BigAddEffective
public import MMP.AlgebraicGeometry.Singularities.LogSmoothKlt
public import MMP.AlgebraicGeometry.Divisor.LinearEquivalence.RLinearEquivalenceOverSpec
public import MMP.AlgebraicGeometry.Divisor.LinearEquivalence.SemiampleEffectiveRepresentative
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.EffectiveFromModel
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.GeneralAmpleFamilyExists
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.AddGeneralAmpleKlt
public import MMP.AlgebraicGeometry.MMP.MinimalModel.BigBoundaryToAmpleLinear
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModelNumericalEquivalence
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleNumericalInvariance
public import MMP.AlgebraicGeometry.Intersection.LinearEquivalenceNumerical
public import MMP.AlgebraicGeometry.Singularities.KltNonPositiveContraction
public import MMP.AlgebraicGeometry.Positivity.BigPushforwardContraction
public import MMP.AlgebraicGeometry.MMP.BasepointFree.NefAdjointBigBoundarySemiample
public import MMP.AlgebraicGeometry.MMP.ExceptionalCodimensionCartier
public import MMP.AlgebraicGeometry.MMP.MinimalModel.BigBoundaryToAmpleLinearAux
public import MMP.AlgebraicGeometry.Variety.SmoothTopForms

/-!
# Non-vanishing for log smooth pairs with bounded spaces of global sections

Let `X` be a smooth projective complex variety of dimension `n` with canonical divisor `K_X`, and
let `Δ` be an `ℝ`-divisor on `X` such that `(X, Δ)` is a log smooth log pair, every coefficient of
`Δ` is smaller than `1`, `K_X + Δ` is pseudo-effective, and `Δ ≥ A` for an ample `ℚ`-divisor
`A ≥ 0`. Suppose that log terminal models exist in dimension `n`
(`BCHM.ExistenceOfLogTerminalModels n`): every klt pair of dimension `n` with big boundary whose
log canonical divisor is `ℝ`-linearly equivalent to an effective `ℝ`-divisor has a log terminal
model. Suppose also that for every integer `k ≥ 1` such that `kA` is integral,
`h⁰(X, 𝒪_X(⌊mk(K_X + Δ)⌋ + kA))` is a bounded function of `m ∈ ℕ`. Here `⌊·⌋` is the round-down
of an `ℝ`-divisor, `𝒪_X(L)` is the sheaf associated to a divisor `L`, and `h⁰` is the dimension
over `ℂ` of the space of global sections. Then `K_X + Δ ∼_ℝ D` for some `ℝ`-divisor `D ≥ 0`, that
is, `K_X + Δ` is `ℝ`-linearly equivalent to an effective `ℝ`-divisor.

## Main results

* `BCHM.exists_nonneg_rLinearlyEquivalent_of_bddAbove_h0`: if log terminal models exist in
  dimension `n` and for every `k ≥ 1` with `kA` integral the function
  `m ↦ h⁰(X, 𝒪_X(⌊mk(K_X + Δ)⌋ + kA))` is bounded, then `K_X + Δ` is `ℝ`-linearly equivalent to an
  effective `ℝ`-divisor.

## Implementation notes

Varieties over `ℂ` are objects of `Scheme.{0}` with a structure morphism `sX : X ⟶ Spec ℂ`. The
dimension of `X` enters through a canonical divisor `K` of dimension `n`
(`Mori.Divisor.IsCanonicalDivisor`), and `K_X + Δ` is written `K + Δ`. Smoothness of `X` is part
of `BCHM.IsLogSmooth`. The ample `ℚ`-divisor `A` is a `Mori.QDivisor` whose underlying `ℝ`-divisor
satisfies `Flips.IsRelativelyAmple` over `Spec ℂ`. Integrality of `kA` is recorded by a divisor `L`
with `L = kA` as `ℚ`-divisors, and `h⁰(X, 𝒪_X(·))` is `Mori.Divisor.h0`; boundedness of the
function of `m ∈ ℕ` is `BddAbove` of its range.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

section Aux

/-! ### `ℝ`-linear equivalence is a linear relation -/

variable {X : Scheme.{0}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

private theorem rle_refl_bnvb (D : RDivisor X) : D.RLinearlyEquivalent D :=
  ⟨0, Fin.elim0, Fin.elim0, by simp⟩

private theorem rle_symm_bnvb {D D' : RDivisor X} (h : D.RLinearlyEquivalent D') :
    D'.RLinearlyEquivalent D := by
  obtain ⟨k, r, φ, h⟩ := h
  refine ⟨k, fun i => - r i, φ, ?_⟩
  rw [← neg_sub, h]
  simp [Finset.sum_neg_distrib]

private theorem rle_add_bnvb {D₁ D₁' D₂ D₂' : RDivisor X} (h₁ : D₁.RLinearlyEquivalent D₁')
    (h₂ : D₂.RLinearlyEquivalent D₂') : (D₁ + D₂).RLinearlyEquivalent (D₁' + D₂') := by
  obtain ⟨k, r, φ, h₁⟩ := h₁
  obtain ⟨k', r', φ', h₂⟩ := h₂
  refine ⟨k + k', Fin.append r r', Fin.append φ φ', ?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [← h₁, ← h₂]
  abel

private theorem rle_trans_bnvb {D₁ D₂ D₃ : RDivisor X} (h₁ : D₁.RLinearlyEquivalent D₂)
    (h₂ : D₂.RLinearlyEquivalent D₃) : D₁.RLinearlyEquivalent D₃ := by
  have := rle_add_bnvb h₁ h₂
  obtain ⟨k, r, φ, h⟩ := this
  exact ⟨k, r, φ, by rw [← h]; abel⟩

private theorem rle_smul_bnvb {D D' : RDivisor X} (c : ℝ) (h : D.RLinearlyEquivalent D') :
    (c • D).RLinearlyEquivalent (c • D') := by
  obtain ⟨k, r, φ, h⟩ := h
  refine ⟨k, fun i => c * r i, φ, ?_⟩
  rw [← smul_sub, h, Finset.smul_sum]
  simp [smul_smul]

private theorem rle_sum_smul_bnvb {ι : Type*} (s : Finset ι) (c : ι → ℝ) {D D' : ι → RDivisor X}
    (h : ∀ i ∈ s, (D i).RLinearlyEquivalent (D' i)) :
    (∑ i ∈ s, c i • D i).RLinearlyEquivalent (∑ i ∈ s, c i • D' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rle_refl_bnvb (0 : RDivisor X)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact rle_add_bnvb (rle_smul_bnvb _ (h a (Finset.mem_insert_self a s)))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end Aux

section Numerical

variable {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [QuasiCompact sX]
  [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]

private theorem isRIntersectionNumber_zero_bnvb (C : ProperCurve sX) :
    IsRIntersectionNumber ℂ sX 0 (Fin.elim0 : Fin 0 → ℝ) (Fin.elim0 : Fin 0 → Divisor X) C 0 :=
  ⟨fun j => j.elim0, Fin.elim0, by simp, fun j => j.elim0, by simp⟩

private theorem isCartierCombination_add_smul_bnvb {D N : RDivisor X}
    (hD : IsCartierCombination D) (hN : IsCartierCombination N) (c : ℝ) :
    IsCartierCombination (D + c • N) := by
  obtain ⟨m, r, L, hL, rfl⟩ := hD
  obtain ⟨m', r', L', hL', rfl⟩ := hN
  refine ⟨m + m', Fin.append r (c • r'), Fin.append L L', fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL j
    · simpa using hL' j
  · rw [Fin.sum_univ_add, Finset.smul_sum]
    simp [smul_smul]

private theorem eq_zero_of_isNumericallyTrivialOver_bnvb {Y : Scheme.{0}} {f : X ⟶ Y}
    {N : RDivisor X} (hN : IsNumericallyTrivialOver ℂ sX f N) {C : ProperCurve sX}
    (hC : C.IsContractedBy f) {m : ℕ} {r : Fin m → ℝ} {L : Fin m → Divisor X} {x : ℝ}
    (hx : IsRIntersectionNumber ℂ sX N r L C x) : x = 0 :=
  hN.2.2 C hC m r L x 0 Fin.elim0 Fin.elim0 0 hx (isRIntersectionNumber_zero_bnvb C)

private theorem isNumericallyTrivialOver_add_smul_bnvb {Y : Scheme.{0}} {f : X ⟶ Y}
    {T N : RDivisor X} (hT : IsNumericallyTrivialOver ℂ sX f T)
    (hN : IsNumericallyTrivialOver ℂ sX f N) (c : ℝ) :
    IsNumericallyTrivialOver ℂ sX f (T + c • N) := by
  refine ⟨isCartierCombination_add_smul_bnvb hT.1 hN.1 c, ⟨0, Fin.elim0, Fin.elim0,
    fun j => j.elim0, by simp⟩, fun C hC m₁ r₁ L₁ x₁ m₂ r₂ L₂ x₂ h₁ h₂ => ?_⟩
  obtain ⟨_, rT, LT, xT, hxT⟩ := MMP.Flips.exists_isRIntersectionNumber (k := ℂ) hT.1 C
  obtain ⟨_, rN, LN, xN, hxN⟩ := MMP.Flips.exists_isRIntersectionNumber (k := ℂ) hN.1 C
  have hsum := (IsRIntersectionNumber.eq_and_linear ℂ sX C).2 T N rT LT rN LN xT xN 1 c hxT hxN
  rw [one_smul] at hsum
  rw [(IsRIntersectionNumber.eq_and_linear ℂ sX C).1 _ r₁ L₁ _ _ x₁ _ h₁ hsum,
    (IsRIntersectionNumber.eq_and_linear ℂ sX C).1 _ r₂ L₂ _ _ x₂ _ h₂
      (isRIntersectionNumber_zero_bnvb C), eq_zero_of_isNumericallyTrivialOver_bnvb hT hC hxT,
    eq_zero_of_isNumericallyTrivialOver_bnvb hN hC hxN]
  ring

private theorem isNumericallyTrivialOver_smul_bnvb {Y : Scheme.{0}} {f : X ⟶ Y} {N : RDivisor X}
    (hN : IsNumericallyTrivialOver ℂ sX f N) (a : ℝ) :
    IsNumericallyTrivialOver ℂ sX f (a • N) := by
  have := isNumericallyTrivialOver_add_smul_bnvb hN hN (a - 1)
  convert this using 1
  module

end Numerical

section Misc

/-- An ample `ℝ`-divisor is a combination, with coefficients in `[0, 1]`, of finitely many
`ℚ`-divisors that are themselves ample. -/
private theorem exists_decomposition_bnvb {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    (hQ : ∀ D : QDivisor X, D.IsQCartier) {A'' : RDivisor X} (hA : IsRelativelyAmple sX A'') :
    ∃ (ι : Type) (_ : Fintype ι) (s : ι → ℝ) (A0 : ι → QDivisor X),
      (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ i, (A0 i).IsQCartier) ∧
      (∀ i, IsRelativelyAmple sX (A0 i).toRDivisor) ∧
      A'' = ∑ i, s i • (A0 i).toRDivisor := by
  obtain ⟨m, r, L, hm, hr, hL, rfl⟩ := hA
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ j, r j ≤ M :=
    ⟨⌈∑ j, r j⌉₊, fun j => (Finset.single_le_sum (fun i _ => (hr i).le)
      (Finset.mem_univ j)).trans (Nat.le_ceil _)⟩
  have hMpos : 0 < (M : ℝ) := lt_of_lt_of_le (hr ⟨0, hm⟩) (hM ⟨0, hm⟩)
  refine ⟨Fin m × Fin M, inferInstance, fun p => r p.1 / M,
    fun p => Divisor.toQDivisor (L p.1),
    fun p => ⟨div_nonneg (hr _).le hMpos.le, (div_le_one hMpos).2 (hM _)⟩, fun p => hQ _,
    fun p => ?_, ?_⟩
  · rw [QDivisor.toRDivisor_toQDivisor]
    exact ⟨1, fun _ => 1, fun _ => L p.1, le_rfl, fun _ => one_pos, fun _ => hL p.1, by simp⟩
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [QDivisor.toRDivisor_toQDivisor, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    have : (M : ℝ) * (r j / M) = r j := by field_simp
    rw [this]

/-- `ℚ`-linear equivalence over `Spec ℂ` gives `ℝ`-linear equivalence. -/
private theorem rle_of_qLinearlyEquivalentOver_bnvb {X : Scheme.{0}} [IsIntegral X]
    [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] (sX : X ⟶ Spec (.of ℂ))
    {D D' : RDivisor X} (h : RDivisor.QLinearlyEquivalentOver sX D D') :
    D.RLinearlyEquivalent D' := by
  obtain ⟨k, l, r, φ, s, L, hL, hD⟩ := h
  exact (RDivisor.rLinearlyEquivalentOver_spec_iff sX D D').1
    ⟨k, l, fun i => (r i : ℝ), φ, fun j => (s j : ℝ), L, hL, hD⟩

/-- An effective `ℝ`-divisor with coefficients `< 1` has zero round-down. -/
private theorem roundDown_eq_zero_bnvb {X : Scheme.{0}} {D : RDivisor X} (h0 : 0 ≤ D)
    (h1 : ∀ P, D.coeff P < 1) : DivisorWithCoeffs.roundDown D = 0 := by
  refine Finsupp.ext fun P => ?_
  show (DivisorWithCoeffs.roundDown D).coeff P = 0
  rw [DivisorWithCoeffs.coeff_roundDown]
  exact Int.floor_eq_zero_iff.2 ⟨h0 P, h1 P⟩

open scoped Classical in
private theorem coeff_reducedDivisor_bnvb {R : Type*} [Zero R] {X : Scheme.{0}}
    (E : DivisorWithCoeffs R X) (P : Mori.PrimeDivisor X) :
    (MMP.Intersection.reducedDivisor E).coeff P = if E P ≠ 0 then 1 else 0 := by
  unfold MMP.Intersection.reducedDivisor
  rw [MMP.Intersection.coeff_reducedDivisorOf]
  by_cases h : E P = 0
  · have : P ∉ E.support := by simpa using h
    simp [this, h]
  · have : P ∈ E.support := by simpa using h
    simp [this, h]

/-- For `0 ≤ Θ ≤ Δ`, the reduced divisor of `Θ` is snc whenever that of `Δ` is. -/
private theorem isSNCDivisor_reducedDivisor_of_le_bnvb {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    {Θ Δ : RDivisor X} (h0 : 0 ≤ Θ) (hle : Θ ≤ Δ)
    (hΔ : IsSNCDivisor sX (MMP.Intersection.reducedDivisor Δ)) :
    IsSNCDivisor sX (MMP.Intersection.reducedDivisor Θ) := by
  classical
  refine Helpers_lem_bcv_linear_ample.isSNCDivisor_of_support_subset' hΔ ?_ ?_
  · intro P
    rw [coeff_reducedDivisor_bnvb]
    split_ifs <;> simp
  · intro P hP
    have hP' : (MMP.Intersection.reducedDivisor Θ).coeff P ≠ 0 :=
      Finsupp.mem_support_iff.1 hP
    rw [coeff_reducedDivisor_bnvb] at hP'
    have hΘP : Θ P ≠ 0 := by
      by_contra hc
      simp [hc] at hP'
    have hΔP : Δ P ≠ 0 := by
      intro hc
      have h1 : Θ P ≤ Δ P := hle P
      have h2 : 0 ≤ Θ P := h0 P
      exact hΘP (le_antisymm (hc ▸ h1) h2)
    have : (MMP.Intersection.reducedDivisor Δ).coeff P ≠ 0 := by
      rw [coeff_reducedDivisor_bnvb]
      simp [hΔP]
    exact Finsupp.mem_support_iff.2 this

/-- The push-forward of divisors commutes with the change of coefficients `ℤ → ℝ`. -/
private theorem transformDivisor_toRDivisor_bnvb {X' Y' : Scheme.{0}} (φ : X'.RationalMap Y')
    (D : Divisor X') :
    Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor D) =
      Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ D) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D D' h h' => simp only [map_add, h, h']
  | single P r =>
    have h1 : ∀ (Z : Scheme.{0}) (Q : Mori.PrimeDivisor Z),
        Divisor.toRDivisor (Finsupp.single Q r) = Finsupp.single Q (r : ℝ) := fun Z Q => by
      rw [Divisor.toRDivisor]
      rw [DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
      exact Finsupp.mapRange_single
    rw [h1, Mori.RationalMap.transformDivisor_single, Mori.RationalMap.transformDivisor_single]
    rcases Mori.RationalMap.transformPrimeDivisor φ P with _ | Q
    · exact (map_zero Divisor.toRDivisor).symm
    · exact (h1 Y' Q).symm

end Misc

/-- **Non-vanishing in the bounded case**. Assume `ExistenceOfLogTerminalModels n`. Let `X` be a
smooth projective complex variety with canonical divisor `K` of dimension `n`, and `(X, Δ)` a log
smooth log pair with all coefficients of `Δ` smaller than `1`, such that `K + Δ` is
pseudo-effective and `Δ - A ≥ 0` for an ample `ℚ`-divisor `A ≥ 0`. If for every integer `k ≥ 1`
and every divisor `L = kA` the function `m ↦ h⁰(X, 𝒪_X(⌊mk(K + Δ)⌋ + L))` is bounded, then
`K + Δ ∼_ℝ D` for some `ℝ`-divisor `D ≥ 0`. -/
@[mmp "lem_bnv_bounded"]
public theorem exists_nonneg_rLinearlyEquivalent_of_bddAbove_h0 {n : ℕ}
    (hC : ExistenceOfLogTerminalModels n)
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    (hX : Mori.IsProjectiveVariety ℂ sX) {K : Divisor X} (hK : K.IsCanonicalDivisor sX n)
    {Δ : RDivisor X} (hΔ : IsLogSmooth sX Δ) (hΔ1 : ∀ P, Δ P < 1)
    (hpsef : (Divisor.toRDivisor K + Δ).IsPseudoEffectiveOver sX)
    {A : QDivisor X} (hA0 : 0 ≤ A) (hA : IsRelativelyAmple sX (QDivisor.toRDivisor A))
    (hAΔ : QDivisor.toRDivisor A ≤ Δ)
    (hbdd : ∀ k : ℕ, 1 ≤ k → ∀ L : Divisor X, Divisor.toQDivisor L = (k : ℚ) • A →
      BddAbove (Set.range fun m : ℕ =>
        Divisor.h0 ℂ sX (DivisorWithCoeffs.roundDown (((m : ℝ) * k) • (Divisor.toRDivisor K + Δ))
          + L))) :
    ∃ D : RDivisor X, 0 ≤ D ∧ (Divisor.toRDivisor K + Δ).RLinearlyEquivalent D := by
  classical
  have hXn : IsNormalVariety ℂ sX := hΔ.isLogPair.isNormalVariety
  haveI hXv : AlgebraicGeometry.IsVariety ℂ sX := hXn.1
  haveI hsmv : IsSmoothVariety ℂ sX := hΔ.isSmoothScheme.isSmoothVariety
  haveI hqc : QuasiCompact sX := inferInstance
  have hcart : ∀ D : Divisor X, D.IsCartier :=
    (Divisor.cartier_weil_dictionary_of_isSmoothVariety ℂ sX).1
  have hQ : ∀ D : QDivisor X, D.IsQCartier :=
    (Divisor.cartier_weil_dictionary_of_isSmoothVariety ℂ sX).2.2.2.2.2
  haveI : IsNormal (Spec (.of ℂ)) := AlgebraicGeometry.isNormal_spec_of_isIntegrallyClosed ℂ
  have hUproj : Mori.IsProjectiveVariety ℂ (𝟙 (Spec (.of ℂ))) :=
    (AlgebraicGeometry.isProjectiveVariety_iff ℂ _).mpr
      ⟨(MMP.Mori.isVariety_iff ℂ _).mpr ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩,
        MMP.isProjectiveMorphism_of_isClosedImmersion _⟩
  have hπ0 : sX ≫ 𝟙 (Spec (.of ℂ)) = sX := Category.comp_id _
  obtain ⟨N, hN, -⟩ := hpsef.existsUnique_isSigmaNegativePart
  have hN0 : 0 ≤ N := RDivisor.nonneg_of_isSigmaNegativePart hN
  have hKN : IsWeilNumericallyEquivalentOver ℂ sX sX (Divisor.toRDivisor K + Δ) N :=
    hN.isWeilNumericallyEquivalentOver_of_bddAbove_h0 hA0 hA hbdd
  obtain ⟨A'', hA''⟩ : ∃ A'' : RDivisor X,
      A'' = QDivisor.toRDivisor A + N - (Divisor.toRDivisor K + Δ) := ⟨_, rfl⟩
  have hA''num : IsWeilNumericallyEquivalentOver ℂ sX sX A'' (QDivisor.toRDivisor A) := by
    show IsNumericallyTrivialOver ℂ sX sX (A'' - QDivisor.toRDivisor A)
    have e : A'' - QDivisor.toRDivisor A = (-1 : ℝ) • (Divisor.toRDivisor K + Δ - N) := by
      rw [hA'']; module
    rw [e]
    exact isNumericallyTrivialOver_smul_bnvb hKN _
  have hA''amp : IsRelativelyAmple sX A'' :=
    IsRelativelyAmple.of_isWeilNumericallyEquivalentOver hX hUproj hπ0 hA hA''num
  obtain ⟨ι, _, s, A0, hs, hq0, hamp0, hsum⟩ := exists_decomposition_bnvb (sX := sX) hQ hA''amp
  obtain ⟨τ, hτ⟩ := exists_logResolutionTriple hXn Δ.support
  obtain ⟨A₁, hfam, hAlin⟩ := exists_isGeneralAmpleFamily_qLinearlyEquivalentOver hX hUproj hπ0
    (fun _ : Unit => τ) A0 hq0 hamp0
  have hAR0 : 0 ≤ QDivisor.toRDivisor A := fun P => by
    have h0 := hA0 P
    have h1 : (0 : ℝ) ≤ ((A P : ℚ) : ℝ) := by exact_mod_cast h0
    exact h1
  have hΔ0 : 0 ≤ Δ := hAR0.trans hAΔ
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : RDivisor X, Θ = Δ - QDivisor.toRDivisor A := ⟨_, rfl⟩
  have hΘ0 : 0 ≤ Θ := by rw [hΘ]; exact sub_nonneg.2 hAΔ
  have hΘle : Θ ≤ Δ := by rw [hΘ]; exact sub_le_self _ hAR0
  have hΔlt : ∀ P, Δ.coeff P < 1 := fun P => hΔ1 P
  have hΘlt : ∀ P, Θ.coeff P < 1 := fun P => lt_of_le_of_lt (hΘle P) (hΔlt P)
  have hΘls : IsLogSmooth sX Θ :=
    ⟨⟨hXn, DivisorWithCoeffs.isEffective_iff_nonneg.2 hΘ0, n, K, hK,
      Helpers_lem_bsl_snc_terminal.isCartierCombination_of_forall_isCartier hcart _⟩,
      hΔ.isSmoothScheme, isSNCDivisor_reducedDivisor_of_le_bnvb hΘ0 hΘle hΔ.isSNCDivisor⟩
  have hkltΘ : IsKawamataLogTerminal sX n K Θ :=
    hΘls.isKawamataLogTerminal (roundDown_eq_zero_bnvb hΘ0 hΘlt) hK
  have hkltΔ : IsKawamataLogTerminal sX n K Δ :=
    hΔ.isKawamataLogTerminal (roundDown_eq_zero_bnvb hΔ0 hΔlt) hK
  have hΘG : Θ.support ⊆ ((fun _ : Unit => τ) ()).G.support := by
    intro P hP
    have hΘP : Θ P ≠ 0 := Finsupp.mem_support_iff.1 hP
    have hΔP : Δ P ≠ 0 := fun hc => by
      have h1 := hΘle P
      have h2 := hΘ0 P
      rw [hc] at h1
      exact hΘP (le_antisymm h1 h2)
    have : P ∈ Δ.support := Finsupp.mem_support_iff.2 hΔP
    exact Finsupp.mem_support_iff.2 ((hτ P).2 this)
  have hkltΔ'₀ : IsKawamataLogTerminal sX n K
      (Θ + ∑ i, s i • QDivisor.toRDivisor (A₁ i)) :=
    IsKawamataLogTerminal.add_sum_smul_of_isGeneralAmpleFamily hkltΘ () hΘG hfam hs
  obtain ⟨Δ', hΔ'⟩ : ∃ Δ' : RDivisor X, Δ' = Θ + ∑ i, s i • QDivisor.toRDivisor (A₁ i) :=
    ⟨_, rfl⟩
  have hkltΔ' : IsKawamataLogTerminal sX n K Δ' := by rw [hΔ']; exact hkltΔ'₀
  have hA'lin : (∑ i, s i • QDivisor.toRDivisor (A₁ i)).RLinearlyEquivalent A'' := by
    rw [hsum]
    exact rle_sum_smul_bnvb Finset.univ s fun i _ =>
      rle_of_qLinearlyEquivalentOver_bnvb sX (hAlin i)
  have hrle : (Divisor.toRDivisor K + Δ').RLinearlyEquivalent N := by
    obtain ⟨k, r, φ, h⟩ := hA'lin
    refine ⟨k, r, φ, ?_⟩
    rw [← h, hA'', hΔ', hΘ]
    abel
  have hrleO : RDivisor.RLinearlyEquivalentOver sX (Divisor.toRDivisor K + Δ') N :=
    (RDivisor.rLinearlyEquivalentOver_spec_iff sX _ _).2 hrle
  have hNum : IsWeilNumericallyEquivalentOver ℂ sX sX (Divisor.toRDivisor K + Δ)
      ((1 : ℝ) • (Divisor.toRDivisor K + Δ')) := by
    have h1 : IsWeilNumericallyEquivalentOver ℂ sX sX N (Divisor.toRDivisor K + Δ') :=
      RDivisor.RLinearlyEquivalentOver.isWeilNumericallyEquivalentOver (k := ℂ) (sX := sX)
        ((RDivisor.rLinearlyEquivalentOver_spec_iff sX _ _).2 (rle_symm_bnvb hrle))
    have h2 := isNumericallyTrivialOver_add_smul_bnvb hKN h1 1
    show IsNumericallyTrivialOver ℂ sX sX
      (Divisor.toRDivisor K + Δ - (1 : ℝ) • (Divisor.toRDivisor K + Δ'))
    convert h2 using 1
    module
  have hA'amp : IsRelativelyAmple sX (∑ i, s i • QDivisor.toRDivisor (A₁ i)) := by
    refine IsRelativelyAmple.of_isWeilNumericallyEquivalentOver hX hUproj hπ0 hA''amp ?_
    exact RDivisor.RLinearlyEquivalentOver.isWeilNumericallyEquivalentOver (k := ℂ) (sX := sX)
      ((RDivisor.rLinearlyEquivalentOver_spec_iff sX _ _).2 hA'lin)
  have hbigA' := RDivisor.isBigOver_of_isRelativelyAmple sX hpsef.1 hA'amp
  have hbigΔ' : Δ'.IsBigOver sX := by
    have := hbigA'.add_of_nonneg hΘ0
    rw [hΔ', add_comm]
    exact this
  have hbigA := RDivisor.isBigOver_of_isRelativelyAmple sX hpsef.1 hA
  have hbigΔ : Δ.IsBigOver sX := by
    have := hbigA.add_of_nonneg hΘ0
    rwa [show QDivisor.toRDivisor A + Θ = Δ by rw [hΘ]; abel] at this
  obtain ⟨Y, hYln, hYn, sY, πY, φ, hπY, hltm⟩ := hC (Spec (.of ℂ)) (𝟙 _) hUproj X sX sX hπ0 K Δ'
    hkltΔ' hbigΔ' N (DivisorWithCoeffs.isEffective_iff_nonneg.2 hN0) hrleO
  have hπY' : sY = πY := by simpa using hπY.symm
  subst hπY'
  haveI := hYln
  haveI := hYn
  have hπ0' : sY ≫ 𝟙 (Spec (.of ℂ)) = sY := Category.comp_id _
  have hXq : Mori.IsQuasiProjectiveVariety ℂ sX :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sX
  have hUq : Mori.IsQuasiProjectiveVariety ℂ (𝟙 (Spec (.of ℂ))) :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ _
  have hltmΔ : RationalMap.IsLogTerminalModel sX sY sX sY n K Δ φ :=
    (RationalMap.isLogTerminalModel_iff_of_isWeilNumericallyEquivalentOver hXq hUq hπ0 hπ0'
      hkltΔ hkltΔ' one_pos hNum φ).2 hltm
  have hYv : AlgebraicGeometry.IsVariety ℂ sY :=
    hltmΔ.isQuasiProjectiveVariety_target.toIsVariety
  haveI := hYv
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  have hYnv : IsNormalVariety ℂ sY := ⟨hYv, inferInstance⟩
  have hneg := hltmΔ.isNegative
  have hbc := hneg.isBirationalContractionOver
  have hnp : RationalMap.IsNonPositive sX sY sX sY φ (Divisor.toRDivisor K + Δ) := by
    obtain ⟨W, p, q, hpq, hl, hn, pD, qD', h1, h2, h3, h4, -⟩ := hneg.exists_commonResolution
    exact ⟨hbc, W, p, q, hpq, hl, hn, pD, qD', h1, h2, h3, h4⟩
  have hkltY := hnp.isKawamataLogTerminal_transformDivisor hkltΔ hYnv
  have hbigY : RDivisor.IsBigOver sY (Mori.RationalMap.transformDivisor φ Δ) :=
    hbc.isBigOver_transformDivisor hXn hYnv hbigΔ
  have hKYΔ : Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ) =
      Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ K) +
        Mori.RationalMap.transformDivisor φ Δ := by
    rw [map_add, transformDivisor_toRDivisor_bnvb]
  have hnef : IsRelativelyNef ℂ sY sY (Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ K) +
      Mori.RationalMap.transformDivisor φ Δ) := by
    rw [← hKYΔ]
    exact hltmΔ.isRelativelyNef
  have hexists_ample : ∃ (M : (Spec (.of ℂ)).Modules)
      (hM : Stacks.Ample.IsInvertibleModule (Spec (.of ℂ)) M),
      letI : Stacks.Ample.IsInvertibleModule (Spec (.of ℂ)) M := hM
      Stacks.Ample.IsAmple (Spec (.of ℂ)) M :=
    ⟨Stacks.Ample.unitModule _, inferInstance, Stacks.Ample.isAmple_unitModule_of_isAffine _⟩
  have hYproj : Mori.IsProjectiveVariety ℂ sY :=
    { toIsVariety := hYv
      isProjective := ((isProjective_tfae_seven_of_exists_isAmple sY hexists_ample).out 1 2).mp
        hbc.isGrothendieckProjective_target }
  have hsemi := IsKawamataLogTerminal.isSemiampleOver_of_isBigOver hYproj hUproj hπ0' hkltY hbigY
    hnef
  obtain ⟨G, hG0, hG⟩ := hsemi.exists_nonneg_rLinearlyEquivalent
  refine hnp.exists_nonneg_rLinearlyEquivalent hXn hYnv hG0 ?_
  rw [hKYΔ]
  exact hG

end MMP.BCHM
