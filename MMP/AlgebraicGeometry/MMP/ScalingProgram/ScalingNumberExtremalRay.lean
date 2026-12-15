module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.BaseLocus.AugmentedBaseLocus
public import MMP.AlgebraicGeometry.Singularities.Pair.NonKltCentre
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.MMP.MinimalModel.BigBoundaryToAmple
public import MMP.AlgebraicGeometry.Intersection.LinearEquivalenceNumerical
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.TouchNegativeRay
public import MMP.AlgebraicGeometry.Positivity.Big.AmplePlusEffectiveBigOver
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.TouchThreshold
public import MMP.AlgebraicGeometry.Intersection.ConeOfCurves.RelativeDivisorDegree
public import MMP.AlgebraicGeometry.MMP.MinimalModel.BigBoundaryToAmpleLinearAux

/-!
# The scaling number and its extremal ray

Let `π : X ⟶ U` be a morphism of normal projective complex varieties, and suppose that some pair
`(X, Δ₀)` is Kawamata log terminal. Let `(X, Δ = A + B)` be a log canonical pair with `A ≥ 0` big
over `U` and `B ≥ 0`, such that the augmented base locus `𝐁₊(A/U)` contains no non-klt centre of
`(X, Δ)`, and let `C` be an `ℝ`-divisor such that `K_X + Δ` is not nef over `U` but
`K_X + Δ + C` is nef over `U`. Then there are a `(K_X + Δ)`-negative extremal ray `R` of
`NE̅(X/U)` and a real number `0 < λ ≤ 1` such that `K_X + Δ + λ C` is nef over `U` and zero on
`R`, while `K_X + Δ + t C` is not nef over `U` for every `0 ≤ t < λ`. The number `λ` is the
*nef threshold* of `C`.

## Main results

* `Flips.IsLogCanonical.exists_isExtremalRay_isRelativelyNef_add_smul`: for a log canonical pair
  `(X, A + B)` with `A` big over `U`, `B ≥ 0` and no non-klt centre in `𝐁₊(A/U)`, on a variety `X`
  carrying a klt pair, if `K_X + A + B` is not nef over `U` and `K_X + A + B + C` is nef over `U`,
  then the nef threshold of `C` is attained on a `(K_X + A + B)`-negative extremal ray of
  `NE̅(X/U)`.

## Implementation notes

The varieties are over `ℂ`, in `Scheme.{0}`; `X` and `U` are normal projective varieties and `π`
is a morphism over `ℂ`. The pairs `(X, A + B)` and `(X, Δ₀)` share the canonical divisor `K` of
`X`. "`𝐁₊(A/U)` contains no non-klt centre" says that no non-klt centre `Z` of `(X, A + B)` in
the sense of `BCHM.IsNonKltCentre` is a subset of `𝐁₊(A/U)`.

The value `D · u` of an `ℝ`-Cartier divisor `D` on a class `u ∈ N₁(X/U)` is computed from a
presentation `D = ∑ⱼ rⱼ Lⱼ` by Cartier divisors as `∑ⱼ rⱼ deg_u 𝒪_X(Lⱼ)`; it does not depend on
the presentation. `Flips.IsLogCanonical.exists_isExtremalRay_isRelativelyNef_add_smul` provides
one presentation of `K + Δ` which is negative on the nonzero classes of `R` and one presentation
of `K + Δ + λ C` which vanishes on `R`.

The `ℝ`-Cartier hypothesis on `C` is not assumed: `K + Δ` is `ℝ`-Cartier since `(X, Δ)` is log
canonical, and `K + Δ + C` is `ℝ`-Cartier since it is nef over `U`, so `C` is `ℝ`-Cartier.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §3.10][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori MMP.BCHM
open RelativeNumericalCurveClasses (presentationDegree presentationDegree_relativeClass
  presentationDegree_eq_of_sum_eq presentationDegree_append
  presentationDegree_apply_eq_sum_degree exists_presentation_add_smul)

section Pairing

variable {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsLocallyNoetherian X] [IsNormal X]
  [QuasiCompact sX] (π : X ⟶ U)

/-- The intersection numbers of a presentation with a contracted curve are given by the form of
the presentation on the class of the curve. -/
private theorem isRIntersectionNumber_iff_aux {D : RDivisor X} {m : ℕ} (r : Fin m → ℝ)
    (L : Fin m → Divisor X) (C : ProperCurve sX) (hC : C.IsContractedBy π) (x : ℝ) :
    IsRIntersectionNumber ℂ sX D r L C x ↔
      ∃ hL : ∀ i, (L i).IsCartier, D = ∑ i, r i • Divisor.toRDivisor (L i) ∧
        x = presentationDegree sX π r L hL
          (C.relativeClass π hC) := by
  constructor
  · rintro ⟨hL, d, hD, hd, hx⟩
    refine ⟨hL, hD, ?_⟩
    rw [presentationDegree_relativeClass, hx]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(isCartierIntersectionNumber_iff_eq_degreeOn C (L i) (hL i) (d i)).1 (hd i)]
  · rintro ⟨hL, hD, hx⟩
    refine ⟨hL, fun i => (L i).degreeOn ℂ sX C.ι C.dim_le (hL i), hD, fun i => ?_, ?_⟩
    · exact (isCartierIntersectionNumber_iff_eq_degreeOn C (L i) (hL i) _).2 rfl
    · rw [hx, presentationDegree_relativeClass]

/-- A nef divisor is non-negative on the classes of the contracted curves, for every
presentation. -/
private theorem nonneg_of_isRelativelyNef_aux {D : RDivisor X}
    (hD : IsRelativelyNef ℂ sX π D)
    {m : ℕ} {r : Fin m → ℝ} {L : Fin m → Divisor X} {hL : ∀ j, (L j).IsCartier}
    (hpres : D = ∑ i, r i • Divisor.toRDivisor (L i)) (C : ProperCurve sX)
    (hC : C.IsContractedBy π) :
    0 ≤ presentationDegree sX π r L hL (C.relativeClass π hC) := by
  obtain ⟨m', r', L', hL', hD', hnef⟩ := hD
  have := hnef C hC _ ((isRIntersectionNumber_iff_aux π r' L' C hC _).2 ⟨hL', hD', rfl⟩)
  rwa [presentationDegree_eq_of_sum_eq π (hpres.symm.trans hD')]

/-- A divisor with a presentation that is non-negative on the classes of the contracted curves
is nef. -/
private theorem isRelativelyNef_of_forall_aux {D : RDivisor X} {m : ℕ} {r : Fin m → ℝ}
    {L : Fin m → Divisor X} (hL : ∀ j, (L j).IsCartier)
    (hpres : D = ∑ i, r i • Divisor.toRDivisor (L i))
    (h : ∀ (C : ProperCurve sX) (hC : C.IsContractedBy π),
      0 ≤ presentationDegree sX π r L hL (C.relativeClass π hC)) :
    IsRelativelyNef ℂ sX π D :=
  ⟨m, r, L, hL, hpres, fun C hC x hx => by
    obtain ⟨hL', -, rfl⟩ := (isRIntersectionNumber_iff_aux π r L C hC x).1 hx
    exact h C hC⟩

/-- Numerically equivalent `ℝ`-Cartier divisors have the same form on `N₁(X/U)`, for every
choice of presentations. -/
private theorem presFun_eq_of_isWeilNumericallyEquivalentOver_aux {E E' : RDivisor X}
    (h : IsWeilNumericallyEquivalentOver ℂ sX π E E') {m m' : ℕ} {r : Fin m → ℝ}
    {L : Fin m → Divisor X} {hL : ∀ j, (L j).IsCartier}
    (hE : E = ∑ i, r i • Divisor.toRDivisor (L i)) {r' : Fin m' → ℝ}
    {L' : Fin m' → Divisor X} {hL' : ∀ j, (L' j).IsCartier}
    (hE' : E' = ∑ i, r' i • Divisor.toRDivisor (L' i)) :
    presentationDegree sX π r L hL =
      presentationDegree sX π r' L' hL' := by
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  obtain ⟨⟨n, rn, Ln, hLn, hNeq⟩, -, hnum⟩ := h
  have hNeq : E - E' = ∑ i, rn i • Divisor.toRDivisor (Ln i) := hNeq
  have h0 : presentationDegree sX π rn Ln hLn = 0 := by
    refine RelativeNumericalCurveClasses.linearMap_ext fun C hC => ?_
    have h1 := (isRIntersectionNumber_iff_aux π rn Ln C hC
      (presentationDegree sX π rn Ln hLn
        (C.relativeClass π hC))).2 ⟨hLn, hNeq, rfl⟩
    have h2 : IsRIntersectionNumber ℂ sX (0 : RDivisor X) (Fin.elim0 : Fin 0 → ℝ)
        (Fin.elim0 : Fin 0 → Divisor X) C 0 :=
      (isRIntersectionNumber_iff_aux π _ _ C hC 0).2 ⟨fun i => i.elim0, by simp, by
        simp [presentationDegree]⟩
    rw [hnum C hC n rn Ln _ 0 Fin.elim0 Fin.elim0 0 h1 h2]
    simp
  have hA : ∀ j, (Fin.append L' Ln j).IsCartier := fun j =>
    Fin.addCases (motive := fun j => (Fin.append L' Ln j).IsCartier)
      (fun i => by simpa using hL' i) (fun i => by simpa using hLn i) j
  have hsum : ∑ i, r i • Divisor.toRDivisor (L i) =
      ∑ i, Fin.append r' rn i • Divisor.toRDivisor (Fin.append L' Ln i) := by
    rw [← hE, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [← hE', ← hNeq]
    abel
  rw [presentationDegree_eq_of_sum_eq π hsum (hL' := hA),
    presentationDegree_append π r' L' hL' rn Ln hLn hA, h0, add_zero]

/-- A presentation of `a D + b E` from presentations of `D` and `E`, and its form. -/
private theorem exists_presentation_smul_add_smul_aux {D E : RDivisor X} {m m' : ℕ}
    {r : Fin m → ℝ} {L : Fin m → Divisor X} (hL : ∀ j, (L j).IsCartier) {r' : Fin m' → ℝ}
    {L' : Fin m' → Divisor X} (hL' : ∀ j, (L' j).IsCartier)
    (hD : D = ∑ i, r i • Divisor.toRDivisor (L i))
    (hE : E = ∑ i, r' i • Divisor.toRDivisor (L' i)) (a b : ℝ) :
    ∃ hA : ∀ j, (Fin.append L L' j).IsCartier,
      a • D + b • E =
        ∑ i, Fin.append (a • r) (b • r') i • Divisor.toRDivisor (Fin.append L L' i) ∧
      presentationDegree sX π (Fin.append (a • r) (b • r'))
          (Fin.append L L') hA =
        a • presentationDegree sX π r L hL +
          b • presentationDegree sX π r' L' hL' := by
  have hD' : a • D = ∑ i, (a • r) i • Divisor.toRDivisor (L i) := by
    rw [hD, Finset.smul_sum]
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul]
  obtain ⟨hA, h1, h2⟩ := exists_presentation_add_smul (sX := sX) π hL hL' hD' hE b
  refine ⟨hA, h1, ?_⟩
  rw [h2]
  congr 1
  unfold presentationDegree
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_smul]

end Pairing

/-- **The scaling number and its ray** (BCHM, §3.10). Let `π : X ⟶ U` be a morphism over
`ℂ` of normal projective complex varieties, `K` a canonical divisor of `X` of dimension `n`,
`(X, Δ₀)` klt, and `(X, A + B)` a log canonical pair with `A ≥ 0` big over `U` and `B ≥ 0`, such
that no non-klt centre of `(X, A + B)` is contained in `𝐁₊(A/U)`. Let `C` be an `ℝ`-divisor with
`K + A + B` not nef over `U` and `K + A + B + C` nef over `U`. Then there are an extremal ray `R`
of `NE̅(X/U)` on which `K + A + B` is negative and a real number `0 < λ ≤ 1` such that
`K + A + B + λ C` is nef over `U` and zero on `R`, and `K + A + B + t C` is not nef over `U` for
every `0 ≤ t < λ`. -/
@[mmp "lem_bcv_mmp"]
public theorem IsLogCanonical.exists_isExtremalRay_isRelativelyNef_add_smul
    {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] (hX : Mori.IsProjectiveVariety ℂ sX)
    (hU : Mori.IsProjectiveVariety ℂ sU) [IsNormal U] {π : X ⟶ U} (hπ : π ≫ sU = sX)
    {n : ℕ} {K : Divisor X} {A B C Δ₀ : RDivisor X}
    (hΔ : IsLogCanonical sX n K (A + B)) (hA : 0 ≤ A) (hAbig : A.IsBigOver π) (hB : 0 ≤ B)
    (hZ : ∀ Z : Set X, IsNonKltCentre sX (A + B) Z →
      ¬ Z ⊆ (RDivisor.augmentedBaseLocusOver π A : Set X))
    (hΔ₀ : IsKawamataLogTerminal sX n K Δ₀)
    (hnot : ¬ IsRelativelyNef ℂ sX π (Divisor.toRDivisor K + (A + B)))
    (hnef : IsRelativelyNef ℂ sX π (Divisor.toRDivisor K + (A + B) + C)) :
    ∃ (R : Set (RelativeNumericalCurveClasses sX π)) (l : ℝ),
      IsExtremalRay ℝ
        (relativeClosedConeOfCurves sX π : Set (RelativeNumericalCurveClasses sX π)) R ∧
      (∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X) (hL : ∀ j, (L j).IsCartier),
        Divisor.toRDivisor K + (A + B) = ∑ j, r j • Divisor.toRDivisor (L j) ∧
          ∀ u ∈ R, u ≠ 0 →
            ∑ j, r j * (haveI := (hL j).isInvertibleModule_divisorialSheaf
              RelativeNumericalCurveClasses.degree sX π (L j).divisorialSheaf u) < 0) ∧
      0 < l ∧ l ≤ 1 ∧
      IsRelativelyNef ℂ sX π (Divisor.toRDivisor K + (A + B) + l • C) ∧
      (∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X) (hL : ∀ j, (L j).IsCartier),
        Divisor.toRDivisor K + (A + B) + l • C = ∑ j, r j • Divisor.toRDivisor (L j) ∧
          ∀ u ∈ R,
            ∑ j, r j * (haveI := (hL j).isInvertibleModule_divisorialSheaf
              RelativeNumericalCurveClasses.degree sX π (L j).divisorialSheaf u) = 0) ∧
      ∀ t : ℝ, 0 ≤ t → t < l →
        ¬ IsRelativelyNef ℂ sX π (Divisor.toRDivisor K + (A + B) + t • C) := by
  classical
  have hXv : Mori.IsVariety ℂ sX := hX.toIsVariety
  have hUv : Mori.IsVariety ℂ sU := hU.toIsVariety
  haveI : QuasiCompact sX := quasiCompact_of_compactSpace sX
  obtain ⟨A', B', hA'e, hA'q, hA'amp, hB'0, hklt', hrle⟩ :=
    IsLogCanonical.exists_isKawamataLogTerminal_add_rLinearlyEquivalentOver hX hU hπ hΔ hA
      hAbig hB hZ hΔ₀
  have hA'0 : 0 ≤ QDivisor.toRDivisor A' := by
    have h0 := DivisorWithCoeffs.isEffective_iff_nonneg.1 hA'e
    intro P
    have h1 : (0 : ℝ) ≤ ((A' P : ℚ) : ℝ) := by exact_mod_cast h0 P
    exact h1
  haveI : IsDominant π := hAbig.2.1
  have hA'big : (QDivisor.toRDivisor A').IsBigOver π := by
    refine RDivisor.isBigOver_of_rLinearlyEquivalentOver_add hUv π hAbig.1 hA'amp
      (le_refl (0 : RDivisor X)) ?_
    show QDivisor.toRDivisor A' - (QDivisor.toRDivisor A' + 0) ∈
      MMP.BigBoundaryToAmpleLinear.relSubOver π
    rw [add_zero, sub_self]
    exact Submodule.zero_mem _
  have hnum : IsWeilNumericallyEquivalentOver ℂ sX π
      (Divisor.toRDivisor K + (QDivisor.toRDivisor A' + B'))
      (Divisor.toRDivisor K + (A + B)) :=
    hrle.isWeilNumericallyEquivalentOver (k := ℂ) (sX := sX)
  obtain ⟨m₀, r₀, L₀, hL₀, hE₀⟩ := hΔ.2.2.1
  have hE₀' : Divisor.toRDivisor K + (A + B) = ∑ i, r₀ i • Divisor.toRDivisor (L₀ i) := hE₀
  obtain ⟨m₁, r₁, L₁, hL₁, hE₁⟩ := hklt'.2.2.1
  have hE₁' : Divisor.toRDivisor K + (QDivisor.toRDivisor A' + B') =
      ∑ i, r₁ i • Divisor.toRDivisor (L₁ i) := hE₁
  obtain ⟨mD, rD, LD, hLD, hDeq, -⟩ := id hnef
  have hΦ : presentationDegree sX π r₁ L₁ hL₁ =
      presentationDegree sX π r₀ L₀ hL₀ :=
    presFun_eq_of_isWeilNumericallyEquivalentOver_aux π hnum hE₁' hE₀'
  have hΦx : ∀ z, presentationDegree sX π r₁ L₁ hL₁ z =
      presentationDegree sX π r₀ L₀ hL₀ z := fun z => by rw [hΦ]
  have hnot' : ¬ IsRelativelyNef ℂ sX π
      (Divisor.toRDivisor K + (QDivisor.toRDivisor A' + B')) := fun h =>
    hnot (isRelativelyNef_of_forall_aux π hL₀ hE₀' fun C₀ hC₀ => by
      have := nonneg_of_isRelativelyNef_aux π h (hL := hL₁) hE₁' C₀ hC₀
      rwa [hΦx] at this)
  obtain ⟨l', hl'0, hnef', hnn', R, hRext, hRneg, hRzero⟩ :=
    IsKawamataLogTerminal.exists_isExtremalRay_isRelativelyNef_add_smul hX hU hπ hklt' hA'0
      hA'big hB'0 hnef hnot'
  have hl'1 : 0 < 1 + l' := by linarith
  set l : ℝ := (1 + l')⁻¹ with hl
  have hl0 : 0 < l := inv_pos.2 hl'1
  have hl1 : l ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hll : l * (1 + l') = 1 := inv_mul_cancel₀ hl'1.ne'
  obtain ⟨hA₁, h11, h12⟩ := exists_presentation_smul_add_smul_aux (sX := sX) π hL₀ hLD hE₀'
    hDeq (1 - l) l
  have hEl : Divisor.toRDivisor K + (A + B) + l • C =
      (1 - l) • (Divisor.toRDivisor K + (A + B)) +
        l • (Divisor.toRDivisor K + (A + B) + C) := by module
  rw [← hEl] at h11
  obtain ⟨hA₂, h21, h22⟩ := exists_presentation_add_smul (sX := sX) π hLD hL₁ hDeq hE₁' l'
  refine ⟨R, l, hRext, ⟨m₀, r₀, L₀, hL₀, hE₀', fun u hu hu0 => ?_⟩, hl0, hl1, ?_,
    ⟨_, _, _, hA₁, h11, fun u hu => ?_⟩, ?_⟩
  · have := hRneg m₁ r₁ L₁ hL₁ hE₁' u hu hu0
    rw [← presentationDegree_apply_eq_sum_degree π r₁ L₁ hL₁ u, hΦx] at this
    rwa [← presentationDegree_apply_eq_sum_degree π r₀ L₀ hL₀ u]
  · refine isRelativelyNef_of_forall_aux π hA₁ h11 fun C₀ hC₀ => ?_
    have h3 := nonneg_of_isRelativelyNef_aux π hnef' (hL := hA₂) h21 C₀ hC₀
    rw [h22] at h3
    rw [h12]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h3 ⊢
    rw [hΦx] at h3
    have e : (1 - l) * presentationDegree sX π r₀ L₀ hL₀
        (C₀.relativeClass π hC₀) +
        l * presentationDegree sX π rD LD hLD
          (C₀.relativeClass π hC₀) =
        l * (presentationDegree sX π rD LD hLD
          (C₀.relativeClass π hC₀) + l' *
          presentationDegree sX π r₀ L₀ hL₀
            (C₀.relativeClass π hC₀)) := by
      linear_combination (-(presentationDegree sX π r₀ L₀ hL₀
        (C₀.relativeClass π hC₀))) * hll
    rw [e]
    exact mul_nonneg hl0.le h3
  · have h3 := hRzero _ _ _ hA₂ h21 u hu
    rw [← presentationDegree_apply_eq_sum_degree π _ _ hA₂ u, h22] at h3
    rw [← presentationDegree_apply_eq_sum_degree π _ _ hA₁ u, h12]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h3 ⊢
    rw [hΦx] at h3
    linear_combination l * h3 + (-(presentationDegree sX π r₀ L₀ hL₀
        u)) * hll
  · intro t ht0 htl hnefT
    rcases ht0.eq_or_lt with rfl | htpos
    · rw [zero_smul, add_zero] at hnefT
      exact hnot hnefT
    · set μ : ℝ := 1 / t - 1 with hμ
      have htμ : t * μ = 1 - t := by
        rw [hμ]; field_simp
      have hlt : l' < μ := by
        have h1 : (1 + l') * t < 1 := by
          calc (1 + l') * t < (1 + l') * l := mul_lt_mul_of_pos_left htl hl'1
            _ = 1 := by rw [mul_comm]; exact hll
        have h2 : 1 + l' < 1 / t := by
          rw [lt_div_iff₀ htpos]; exact h1
        rw [hμ]; linarith
      refine hnn' μ hlt ?_
      obtain ⟨hA₃, h31, h32⟩ := exists_presentation_add_smul (sX := sX) π hLD hL₁ hDeq hE₁' μ
      obtain ⟨hA₄, h41, h42⟩ := exists_presentation_smul_add_smul_aux (sX := sX) π hL₀ hLD hE₀'
        hDeq (1 - t) t
      have hEt : Divisor.toRDivisor K + (A + B) + t • C =
          (1 - t) • (Divisor.toRDivisor K + (A + B)) +
            t • (Divisor.toRDivisor K + (A + B) + C) := by module
      rw [← hEt] at h41
      refine isRelativelyNef_of_forall_aux π hA₃ h31 fun C₀ hC₀ => ?_
      have h3 := nonneg_of_isRelativelyNef_aux π hnefT (hL := hA₄) h41 C₀ hC₀
      rw [h42] at h3
      rw [h32]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h3 ⊢
      rw [hΦx]
      by_contra hneg
      have hneg := not_le.1 hneg
      have h5 := mul_neg_of_pos_of_neg htpos hneg
      have e : t * (presentationDegree sX π rD LD hLD
          (C₀.relativeClass π hC₀) + μ *
          presentationDegree sX π r₀ L₀ hL₀
            (C₀.relativeClass π hC₀)) =
          (1 - t) * presentationDegree sX π r₀ L₀ hL₀
            (C₀.relativeClass π hC₀) +
          t * presentationDegree sX π rD LD hLD
            (C₀.relativeClass π hC₀) := by
        linear_combination (presentationDegree sX π r₀ L₀ hL₀
          (C₀.relativeClass π hC₀)) * htμ
      linarith

end MMP.Flips
