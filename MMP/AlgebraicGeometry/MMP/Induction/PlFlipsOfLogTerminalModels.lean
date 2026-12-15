module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Induction.ExistenceOfPlFlips
public import MMP.AlgebraicGeometry.MMP.Induction.ExistenceOfLogTerminalModels
public import MMP.AlgebraicGeometry.MMP.Induction.FiniteGenerationOfLogTerminalModels
public import MMP.AlgebraicGeometry.MMP.Contraction.PicardNumberOneExtremalRay
public import MMP.AlgebraicGeometry.MMP.Flip.RationalPlPerturbation
public import MMP.AlgebraicGeometry.MMP.Flip.FlipOfPlFlippingContraction
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
public import MMP.AlgebraicGeometry.Singularities.Plt.RationalBoundaryDiscrepancy
public import MMP.AlgebraicGeometry.MMP.Flip.PlFlipFromRestrictedAlgebra
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleBasics
public import MMP.AlgebraicGeometry.MMP.MinimalModel.DiscrepancyComparisonCommonBase

/-!
# Log terminal models in dimension `n - 1` give pl-flips in dimension `n`

Let `n ≥ 3` be a natural number. If every klt pair of dimension `n - 1` with big boundary and
effective log canonical class has a log terminal model
(`BCHM.ExistenceOfLogTerminalModels (n - 1)`), then every pl-flipping contraction `f : X ⟶ Z` of
an `n`-dimensional plt pair `(X, Δ)` has a pl-flip (`BCHM.ExistenceOfPlFlips n`).

## Main results

* `BCHM.ExistenceOfLogTerminalModels.existenceOfPlFlips`: for `n ≥ 3`,
  `BCHM.ExistenceOfLogTerminalModels (n - 1)` implies `BCHM.ExistenceOfPlFlips n`.

## Implementation notes

Both `BCHM.ExistenceOfPlFlips` and `BCHM.ExistenceOfLogTerminalModels` are stated for complex
varieties in `Scheme.{0}`. Dimensions are natural numbers, so `n - 1` is truncated subtraction;
under `3 ≤ n` it is the usual predecessor.

## References

* C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of log
  general type*, J. Amer. Math. Soc. 23 (2010), 405–468, arXiv:math/0610203.
* C. Hacon, J. McKernan, *Existence of minimal models for varieties of log general type II*, J.
  Amer. Math. Soc. 23 (2010), 469–490, arXiv:0808.1929.
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

section Aux

/-- A `ℚ`-Cartier `ℚ`-divisor which is `f`-ample as an `ℝ`-divisor has an `f`-ample Cartier
multiple. -/
private theorem hasRelativelyAmpleMultiple_of_isRelativelyAmple_aux {X Y : Scheme.{0}}
    [IsIntegral X] [CompactSpace X] [IsLocallyNoetherian X] [IsNormal X]
    {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)} (hX : IsNormalVariety ℂ sX)
    (hY : IsNormalVariety ℂ sY) {f : X ⟶ Y} [IsProper f] (hf : f ≫ sY = sX) {D : QDivisor X}
    (hD : D.IsQCartier) (h : MMP.Flips.IsRelativelyAmple f (QDivisor.toRDivisor D)) :
    D.HasRelativelyAmpleMultiple f := by
  have : QuasiCompact sX := hX.1.toQuasiCompact
  have : LocallyOfFiniteType sY := hY.1.toLocallyOfFiniteType
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
  have : IsNormal Y := hY.2
  obtain ⟨m, hm, D', hD', hC⟩ := hD.exists_pos
  obtain ⟨n, r, Ls, hn, hr, hLs, hsum⟩ := h
  have hR : MMP.Flips.IsRelativelyAmple f (Divisor.toRDivisor D') := by
    refine ⟨n, fun j => (m : ℝ) * r j, Ls, hn, fun j => mul_pos (by exact_mod_cast hm) (hr j),
      hLs, ?_⟩
    rw [← QDivisor.toRDivisor_toQDivisor, hD', map_zsmul, hsum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast]
  obtain ⟨hC', hamp⟩ := (MMP.Flips.relativelyAmple_basics sX sY hX hY f hf).2.2.2.2.1 D' hC hR
  refine ⟨m, hm, D', hC, hD', fun y => ?_⟩
  obtain ⟨V, hV, hyV, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
    (show y ∈ (⊤ : Y.Opens) from trivial)
  exact ⟨V, hV, hyV, hamp V hV⟩

/-- A small birational contraction is small in the sense of exceptional sets: `f` is an isomorphism
over an open `V` over which lie all points of codimension at most one of `X`. -/
private theorem isSmallMorphism_of_isSmall_aux {X Z : Scheme.{0}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] {sX : X ⟶ Spec (.of ℂ)} {sZ : Z ⟶ Spec (.of ℂ)}
    {f : X ⟶ Z} (hZ : IsNormalVariety ℂ sZ) (hf : MMP.Flips.IsSmall ℂ sZ sX f) :
    MMP.Fourfold.IsSmallMorphism sX sZ f := by
  obtain ⟨V, hV, -, hXV, -⟩ := MMP.Mori.exists_opens_isIso_of_isSmall hf hf
  have hVle : V ≤ biregularLocus f := MMP.Mori.isBiregular_iff_le_biregularLocus.mp hV
  refine
    { isNormalVariety_source := ⟨hf.isVariety_source, inferInstance⟩
      isNormalVariety_target := hZ
      comp_eq := hf.comp_eq
      isProper := hf.isProper
      isBirationalMorphism := hf.isBirationalMorphism
      two_le_codimension := ?_ }
  rw [MMP.Flips.le_closedsCodimension_iff_le_coheight]
  intro x hx
  by_contra h
  have h1 : Order.coheight x ≤ 1 := by
    by_contra h'
    exact h (by simpa [one_add_one_eq_two] using Order.add_one_le_of_lt (not_le.mp h'))
  exact hx (show x ∈ f ⁻¹ᵁ biregularLocus f from hVle (hXV x h1))

end Aux

/-- For `n ≥ 3`, if every klt pair of dimension `n - 1` with big boundary and effective log
canonical class has a log terminal model, then every pl-flipping contraction in dimension `n` has a
pl-flip. -/
@[mmp "thm_bqp_a_of_c"]
public theorem ExistenceOfLogTerminalModels.existenceOfPlFlips {n : ℕ} (hn : 3 ≤ n)
    (hC : ExistenceOfLogTerminalModels (n - 1)) : ExistenceOfPlFlips n := by
  classical
  intro X sX _ _ _ _ _ hdim Z sZ hZ Δ f hf
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hd2 : 2 ≤ d := by omega
  have hF : MMP.Fourfold.BirationalFiniteGenerationProperty d := by
    have := ExistenceOfLogTerminalModels.birationalFiniteGenerationProperty (d := d + 1 - 1)
      (by omega) hC
    simpa using this
  have hpl := hf.isPurelyLogTerminal
  have hXn : IsNormalVariety ℂ sX := hpl.toIsLogPair.isNormalVariety
  have hfs := hf.isSmall
  have hcomp : f ≫ sZ = sX := hfs.comp_eq
  have hZn := hf.isNormalVariety_target
  have hXp : MMP.Mori.IsProjectiveVariety ℂ sX :=
    Mori.IsProjectiveVariety.of_isProjective hZ hf.isGrothendieckProjective hcomp
  have hQ := hf.isQFactorial
  obtain ⟨B', hBsupp, hBcoef, ⟨n0, K, hK, hanti⟩, c, hc, hcb⟩ :=
    hf.exists_qDivisor_perturbation
  obtain ⟨S, hS⟩ := hf.exists_reducedPart_eq_single
  have hn0 : n0 = d + 1 := by
    have h := hK.topologicalKrullDim_eq
    rw [hdim] at h
    exact_mod_cast h.symm
  subst hn0
  have hbd := hpl.isBoundary
  have hredR : Divisor.toRDivisor (reducedPart Δ) = (Finsupp.single S (1 : ℝ) : RDivisor X) := by
    rw [hS]
    refine Finsupp.ext fun Q => ?_
    have h1 := Divisor.coeff_toRDivisor (Finsupp.single S (1 : ℤ) : Divisor X) Q
    rw [DivisorWithCoeffs.coeff_apply, DivisorWithCoeffs.coeff_apply] at h1
    rw [h1]
    by_cases hQ : S = Q
    · subst hQ
      simp
    · simp [Finsupp.single_apply, hQ]
  have hsumQ' : ∀ B : QDivisor X, QDivisor.toRDivisor (Finsupp.single S 1 + B) =
      Divisor.toRDivisor (reducedPart Δ) + QDivisor.toRDivisor B := by
    intro B
    rw [hredR]
    refine Finsupp.ext fun Q => ?_
    have h1 := QDivisor.coeff_toRDivisor (Finsupp.single S 1 + B) Q
    rw [DivisorWithCoeffs.coeff_apply, DivisorWithCoeffs.coeff_apply] at h1
    have h2 := QDivisor.coeff_toRDivisor B Q
    rw [DivisorWithCoeffs.coeff_apply, DivisorWithCoeffs.coeff_apply] at h2
    rw [h1, Finsupp.add_apply, Finsupp.add_apply, h2]
    push_cast
    by_cases hQ : S = Q
    · subst hQ
      simp
    · simp [Finsupp.single_apply, hQ]
  have hsumQ := hsumQ' B'
  have hfloorΔ : ∀ Q, (⌊Δ.coeff Q⌋ : ℤ) = if S = Q then 1 else 0 := by
    intro Q
    have h1 := DivisorWithCoeffs.coeff_roundDown Δ Q
    have h2 : (reducedPart Δ).coeff Q = (Finsupp.single S (1 : ℤ) : Divisor X) Q := by
      rw [hS]
      rfl
    rw [← h1, h2, Finsupp.single_apply]
  have hΔS : Δ.coeff S = 1 := by
    have h1 := hfloorΔ S
    rw [if_pos rfl] at h1
    have h2 := (Int.floor_eq_iff.mp h1).1
    have h3 := (hbd S).2
    push_cast at h2
    linarith
  have hB'S : B' S = 0 := by
    by_contra h
    have hmem : S ∈ B'.support := Finsupp.mem_support_iff.mpr h
    have h2 := Finsupp.mem_support_iff.mp (hBsupp hmem)
    apply h2
    rw [Finsupp.sub_apply, hredR]
    have := hΔS
    rw [DivisorWithCoeffs.coeff_apply] at this
    simp [this]
  have hB'01 : ∀ P, 0 ≤ B' P ∧ B' P < 1 := by
    intro P
    by_cases hP : P ∈ B'.support
    · exact ⟨(hBcoef P hP).1.le, (hBcoef P hP).2⟩
    · rw [Finsupp.notMem_support_iff.mp hP]
      exact ⟨le_rfl, one_pos⟩
  have hB0 : 0 ≤ B' := fun P => (hB'01 P).1
  have hfloor : DivisorWithCoeffs.roundDown (Finsupp.single S 1 + B') = Finsupp.single S 1 := by
    refine DivisorWithCoeffs.ext' fun P => ?_
    rw [DivisorWithCoeffs.coeff_roundDown]
    simp only [DivisorWithCoeffs.coeff_apply, Finsupp.add_apply, Finsupp.single_apply]
    by_cases hP : S = P
    · subst hP
      simp [hB'S]
    · simp only [if_neg hP, zero_add]
      exact Int.floor_eq_zero_iff.mpr ⟨(hB'01 P).1, (hB'01 P).2⟩
  have hKΔ : (Divisor.toQDivisor K + (Finsupp.single S 1 + B')).IsQCartier :=
    MMP.Fourfold.isQCartier_of_isQFactorial sX hQ _
  have hplt : IsPltPair sX (d + 1) K (Finsupp.single S 1 + B') := by
    refine IsPurelyLogTerminal.isPltPair ?_ hK hKΔ hfloor
    have hco : ∀ P, (QDivisor.toRDivisor (Finsupp.single S 1 + B')).coeff P =
        (if S = P then (1 : ℝ) else 0) + (B' P : ℝ) := by
      intro P
      rw [QDivisor.coeff_toRDivisor]
      simp only [DivisorWithCoeffs.coeff_apply, Finsupp.add_apply, Finsupp.single_apply]
      push_cast
      split_ifs <;> simp
    have hnn : ∀ P, 0 ≤ (QDivisor.toRDivisor (Finsupp.single S 1 + B')).coeff P := by
      intro P
      rw [hco]
      have h0 : (0 : ℝ) ≤ B' P := by exact_mod_cast (hB'01 P).1
      split_ifs <;> linarith
    have hle1 : ∀ P, (QDivisor.toRDivisor (Finsupp.single S 1 + B')).coeff P ≤ 1 := by
      intro P
      rw [hco]
      by_cases hP : S = P
      · subst hP
        rw [if_pos rfl, hB'S]
        simp
      · rw [if_neg hP, zero_add]
        exact_mod_cast (hB'01 P).2.le
    refine { toIsLogPair := ⟨hXn, hnn, d + 1, K, hK, hQ.isCartierCombination _⟩,
             isBoundary := fun P => ⟨hnn P, hle1 P⟩, logDiscrepancy_pos := ?_ }
    intro n' K' E hE b hb
    rw [hsumQ] at hb
    exact lt_of_lt_of_le hc (hcb n' K' E hE b hb)
  haveI : IsNormal Z := hZn.2
  haveI : AlgebraicGeometry.IsProjectiveVariety ℂ sX := hXp
  haveI : AlgebraicGeometry.IsProjectiveVariety ℂ sZ := hZ
  obtain ⟨R, hR, hRiff⟩ :=
    MMP.Flips.IsContraction.exists_isExtremalRay_of_relativePicardNumber_eq_one
      hfs.toIsBirationalContraction.toIsContraction hf.isGrothendieckProjective
      hf.relativePicardNumber_eq_one
  haveI : IsProper f := hfs.isProper
  haveI : AlgebraicGeometry.IsQuasiProjectiveVariety ℂ sX :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sX
  haveI : AlgebraicGeometry.IsVariety ℂ sZ := hZn.1
  have hfproj : IsProjectiveMorphism f :=
    MMP.isProjectiveMorphism_of_isProper_of_isQuasiProjectiveVariety sX sZ f hcomp
  have hbf : IsBirationalMorphism f := hfs.surjective_and_isBirational.2
  have hsmallM : MMP.Fourfold.IsSmallMorphism sX sZ f :=
    isSmallMorphism_of_isSmall_aux hZn hfs
  have hRay : MMP.Fourfold.IsContractionOfRay sX sZ R f :=
    ⟨⟨hXn, hZn, hcomp, hfproj, hfs.toIsBirationalContraction.surjective.surj,
      hfs.isIso_app⟩, hRiff⟩
  have hneg : (-(Divisor.toQDivisor K + (Finsupp.single S 1 + B'))).HasRelativelyAmpleMultiple f := by
    refine hasRelativelyAmpleMultiple_of_isRelativelyAmple_aux hXn hZn hcomp
      (MMP.Fourfold.isQCartier_of_isQFactorial sX hQ _) ?_
    have h := hanti
    unfold IsRelativelyAntiAmple at h
    rw [map_neg, map_add, QDivisor.toRDivisor_toQDivisor, hsumQ]
    convert h using 1
  have hSneg : QDivisor.HasRelativelyAmpleMultiple (-(Finsupp.single S 1 : QDivisor X)) f := by
    refine hasRelativelyAmpleMultiple_of_isRelativelyAmple_aux hXn hZn hcomp
      (MMP.Fourfold.isQCartier_of_isQFactorial sX hQ _) ?_
    have h := hf.isRelativelyAntiAmple_reducedPart
    unfold IsRelativelyAntiAmple at h
    have h1 : QDivisor.toRDivisor (Finsupp.single S 1 : QDivisor X) =
        Divisor.toRDivisor (reducedPart Δ) := by
      simpa using hsumQ' 0
    rw [map_neg, h1]
    exact h
  obtain ⟨Xp, hXpc, hXpl, hXpn, sXp, fp, hflip⟩ :=
    MMP.Fourfold.exists_isFlip_of_birationalFiniteGenerationProperty_of_isPltPair hd2 hF sX hXp hQ
      (by rw [hdim]; norm_cast) sZ hZ hK hB0 hfloor hplt hR hRay hsmallM hneg hSneg
  have hbfp : IsBirationalMorphism fp := hflip.isBirationalMorphism
  obtain ⟨φ, -, hφ⟩ := MMP.Mori.exists_isBirational_compHom_eq hbf hbfp
  exact ⟨Xp, hXpl, hXpn, hXpc, sXp, fp, φ,
    IsPlFlippingContraction.isPlFlip_of_isFlip hf hZ hflip hφ⟩

end MMP.BCHM
