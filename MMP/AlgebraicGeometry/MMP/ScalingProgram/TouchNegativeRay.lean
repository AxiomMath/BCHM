module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Singularities.Pair.NonKltCentre
public import MMP.AlgebraicGeometry.MMP.MinimalModel.BigBoundaryToAmple
public import MMP.AlgebraicGeometry.MMP.ConeTheorem.NegativePartFiniteRays
public import MMP.AlgebraicGeometry.Intersection.LinearEquivalenceNumerical
public import MMP.AlgebraicGeometry.Intersection.ConeOfCurves.RelativeDivisorDegree
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.TouchThreshold
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyCanonicalChoice

/-!
# Touching a negative extremal ray

Let `π : X ⟶ U` be a morphism of normal projective complex varieties and `(X, Δ = A + B)` a
Kawamata log terminal pair with `A ≥ 0` big over `U` and `B ≥ 0`. Let `D` be an `ℝ`-Cartier
divisor which is nef over `U`, and suppose that `K_X + Δ` is not nef over `U`. Then there are a
real number `λ ≥ 0` and a `(K_X + Δ)`-negative extremal ray `R` of `NE̅(X/U)` such that
`D + λ (K_X + Δ)` is nef over `U` and vanishes on `R`, while `D + μ (K_X + Δ)` is not nef over `U`
for any `μ > λ`.

After replacing `Δ` by an `ℝ`-linearly equivalent klt boundary `A' + B'` with `A'` ample over `U`,
the cone theorem with an ample part writes `NE̅(X/U)` as its `(K_X + Δ)`-non-negative part plus
finitely many `(K_X + Δ)`-negative extremal rays `R_i = ℝ_{≥0} c_i`, and `λ` is the least of the
ratios `(D · c_i) / (-(K_X + Δ) · c_i)`.

## Main results

* `IsKawamataLogTerminal.exists_isExtremalRay_isRelativelyNef_add_smul`: for a klt pair
  `(X, A + B)` with `A` big over `U` and `K_X + A + B` not nef over `U`, every divisor `D` nef over
  `U` has a nef threshold `λ` attained on a `(K_X + A + B)`-negative extremal ray.

## Implementation notes

The varieties are over `ℂ`, in `Scheme.{0}`; "a morphism of projective varieties" means that `X`
and `U` are normal projective varieties and `π` is a morphism over `ℂ`. The pair `(X, A + B)` has
canonical divisor `K` of dimension `n`, and nefness over `U` is `IsRelativelyNef`, which includes
that the divisor is `ℝ`-Cartier.

The cone `NE(X/U)` is the closed relative cone of curves `Mori.relativeClosedConeOfCurves`.
The value of an `ℝ`-Cartier divisor `G` on a class `u ∈ N₁(X/U)` is computed from a
presentation `G = ∑ᵢ rᵢ Lᵢ` by Cartier divisors `Lᵢ` as `∑ᵢ rᵢ (u · 𝒪_X(Lᵢ))`. It does not depend
on the presentation, and the conclusion asserts both conditions on `R` for every presentation:
`(K_X + Δ) · u < 0` for `0 ≠ u ∈ R`, and `(D + λ (K_X + Δ)) · u = 0` for `u ∈ R`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori Pointwise
open RelativeNumericalCurveClasses (presentationDegree presentationDegree_relativeClass
  presentationDegree_eq_of_sum_eq presentationDegree_append
  presentationDegree_nonneg_of_mem_relativeClosedConeOfCurves
  presentationDegree_apply_eq_sum_degree exists_presentation_add_smul)

section Pairing

variable {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsLocallyNoetherian X] [IsNormal X]
  [QuasiCompact sX] (π : X ⟶ U)

/-- The intersection numbers of a presentation with a contracted curve are given by the form of
the presentation on the class of the curve. -/
private theorem isRIntersectionNumber_iff {D : RDivisor X} {m : ℕ} (r : Fin m → ℝ)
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
private theorem nonneg_of_isRelativelyNef {D : RDivisor X} (hD : IsRelativelyNef ℂ sX π D)
    {m : ℕ} {r : Fin m → ℝ} {L : Fin m → Divisor X} {hL : ∀ j, (L j).IsCartier}
    (hpres : D = ∑ i, r i • Divisor.toRDivisor (L i)) (C : ProperCurve sX)
    (hC : C.IsContractedBy π) :
    0 ≤ presentationDegree sX π r L hL (C.relativeClass π hC) := by
  obtain ⟨m', r', L', hL', hD', hnef⟩ := hD
  have := hnef C hC _ ((isRIntersectionNumber_iff π r' L' C hC _).2 ⟨hL', hD', rfl⟩)
  rwa [presentationDegree_eq_of_sum_eq π (hpres.symm.trans hD')]

/-- A divisor with a presentation that is non-negative on the classes of the contracted curves
is nef. -/
private theorem isRelativelyNef_of_forall {D : RDivisor X} {m : ℕ} {r : Fin m → ℝ}
    {L : Fin m → Divisor X} (hL : ∀ j, (L j).IsCartier)
    (hpres : D = ∑ i, r i • Divisor.toRDivisor (L i))
    (h : ∀ (C : ProperCurve sX) (hC : C.IsContractedBy π),
      0 ≤ presentationDegree sX π r L hL (C.relativeClass π hC)) :
    IsRelativelyNef ℂ sX π D :=
  ⟨m, r, L, hL, hpres, fun C hC x hx => by
    obtain ⟨hL', -, rfl⟩ := (isRIntersectionNumber_iff π r L C hC x).1 hx
    exact h C hC⟩

/-- Numerically equivalent `ℝ`-Cartier divisors have the same form on `N₁(X/U)`, for every
choice of presentations. -/
private theorem presentationDegree_eq_of_isWeilNumericallyEquivalentOver {E E' : RDivisor X}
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
    have h1 := (isRIntersectionNumber_iff π rn Ln C hC
      (presentationDegree sX π rn Ln hLn
        (C.relativeClass π hC))).2 ⟨hLn, hNeq, rfl⟩
    have h2 : IsRIntersectionNumber ℂ sX (0 : RDivisor X) (Fin.elim0 : Fin 0 → ℝ)
        (Fin.elim0 : Fin 0 → Divisor X) C 0 :=
      (isRIntersectionNumber_iff π _ _ C hC 0).2 ⟨fun i => i.elim0, by simp, by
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

end Pairing

/-- **Touching a negative extremal ray** (BCHM). Let `π : X ⟶ U` be a morphism over `ℂ` of
normal projective complex varieties, `K` a canonical divisor of `X` of dimension `n`, and
`(X, A + B)` a Kawamata log terminal pair with `A ≥ 0` big over `U` and `B ≥ 0`. Let `D` be nef
over `U`, and suppose `K + A + B` is not nef over `U`. Then there are `λ ≥ 0` and an extremal ray
`R` of `NE̅(X/U)` such that `D + λ (K + A + B)` is nef over `U`, `D + μ (K + A + B)` is not nef
over `U` for every `μ > λ`, and, for every presentation by Cartier divisors, `K + A + B` is
negative on the nonzero classes of `R` and `D + λ (K + A + B)` vanishes on `R`. -/
@[mmp "lem_bcv_touch"]
public theorem IsKawamataLogTerminal.exists_isExtremalRay_isRelativelyNef_add_smul
    {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] (hX : Mori.IsProjectiveVariety ℂ sX)
    (hU : Mori.IsProjectiveVariety ℂ sU) [IsNormal U] {π : X ⟶ U} (hπ : π ≫ sU = sX)
    {n : ℕ} {K : Divisor X} {A B D : RDivisor X}
    (hΔ : IsKawamataLogTerminal sX n K (A + B)) (hA : 0 ≤ A) (hAbig : A.IsBigOver π)
    (hB : 0 ≤ B) (hD : IsRelativelyNef ℂ sX π D)
    (hnot : ¬ IsRelativelyNef ℂ sX π (Divisor.toRDivisor K + (A + B))) :
    ∃ l : ℝ, 0 ≤ l ∧
      IsRelativelyNef ℂ sX π (D + l • (Divisor.toRDivisor K + (A + B))) ∧
      (∀ μ : ℝ, l < μ → ¬ IsRelativelyNef ℂ sX π (D + μ • (Divisor.toRDivisor K + (A + B)))) ∧
      ∃ R : Set (RelativeNumericalCurveClasses sX π),
        IsExtremalRay ℝ
          (relativeClosedConeOfCurves sX π : Set (RelativeNumericalCurveClasses sX π)) R ∧
        (∀ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X) (hL : ∀ i, (L i).IsCartier),
          Divisor.toRDivisor K + (A + B) = ∑ i, r i • Divisor.toRDivisor (L i) →
          ∀ u ∈ R, u ≠ 0 → ∑ i, r i * (haveI := (hL i).isInvertibleModule_divisorialSheaf
            RelativeNumericalCurveClasses.degree sX π (L i).divisorialSheaf u) < 0) ∧
        (∀ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X) (hL : ∀ i, (L i).IsCartier),
          D + l • (Divisor.toRDivisor K + (A + B)) = ∑ i, r i • Divisor.toRDivisor (L i) →
          ∀ u ∈ R, ∑ i, r i * (haveI := (hL i).isInvertibleModule_divisorialSheaf
            RelativeNumericalCurveClasses.degree sX π (L i).divisorialSheaf u) = 0) := by
  classical
  have hXv : Mori.IsVariety ℂ sX := hX.toIsVariety
  have hUv : Mori.IsVariety ℂ sU := hU.toIsVariety
  haveI : QuasiCompact sX := quasiCompact_of_compactSpace sX
  have hlc : IsLogCanonical sX n K (A + B) :=
    ⟨hΔ.1, hΔ.2.1, hΔ.2.2.1, fun F hF a ha => by
      have := hΔ.2.2.2 F hF (1 + a) ⟨a, ha, rfl⟩
      linarith⟩
  have hZ : ∀ Z : Set X, MMP.BCHM.IsNonKltCentre sX (A + B) Z →
      ¬ Z ⊆ (RDivisor.augmentedBaseLocusOver π A : Set X) := by
    intro Z hZ
    exfalso
    obtain ⟨-, F, n', K', b, -, hb, hb0⟩ := hZ
    have hb' := MMP.Flips.IsLogDiscrepancy.of_isCanonicalDivisor
      hΔ.2.1 hΔ.2.2.1 hb
    exact absurd (hΔ.2.2.2 F.valuation
      (MMP.Flips.ProperDivisorOver.hasNonemptyCenter F) b hb')
      (not_lt.2 hb0)
  obtain ⟨A', B', hA'e, hA'q, hA'amp, hB'0, hklt', hrle⟩ :=
    IsLogCanonical.exists_isKawamataLogTerminal_add_rLinearlyEquivalentOver hX hU hπ hlc hA
      hAbig hB hZ hΔ
  have hA'0 : 0 ≤ QDivisor.toRDivisor A' := by
    have h0 := DivisorWithCoeffs.isEffective_iff_nonneg.1 hA'e
    intro P
    have h1 : (0 : ℝ) ≤ ((A' P : ℚ) : ℝ) := by exact_mod_cast h0 P
    exact h1
  have hlc' : IsLogCanonical sX n K (QDivisor.toRDivisor A' + B') :=
    ⟨hklt'.1, hklt'.2.1, hklt'.2.2.1, fun F hF a ha => by
      have := hklt'.2.2.2 F hF (1 + a) ⟨a, ha, rfl⟩
      linarith⟩
  have hnum : IsWeilNumericallyEquivalentOver ℂ sX π
      (Divisor.toRDivisor K + (QDivisor.toRDivisor A' + B'))
      (Divisor.toRDivisor K + (A + B)) :=
    hrle.isWeilNumericallyEquivalentOver (k := ℂ) (sX := sX)
  obtain ⟨m₀, r₀, L₀, hL₀, hE₀⟩ := hΔ.2.2.1
  have hE₀' : Divisor.toRDivisor K + (A + B) = ∑ i, r₀ i • Divisor.toRDivisor (L₀ i) := hE₀
  obtain ⟨m₁, r₁, L₁, hL₁, hE₁⟩ := hlc'.2.2.1
  have hE₁' : Divisor.toRDivisor K + (QDivisor.toRDivisor A' + B') =
      ∑ i, r₁ i • Divisor.toRDivisor (L₁ i) := hE₁
  obtain ⟨mD, rD, LD, hLD, hDeq, -⟩ := id hD
  let Φ₀ := presentationDegree sX π r₀ L₀ hL₀
  let Φ₁ := presentationDegree sX π r₁ L₁ hL₁
  let Ψ := presentationDegree sX π rD LD hLD
  have hΦ : Φ₁ = Φ₀ := presentationDegree_eq_of_isWeilNumericallyEquivalentOver π hnum hE₁' hE₀'
  obtain ⟨ι, hfin, C, hC, hext, hdec⟩ :=
    IsLogCanonical.exists_isExtremalRay_relativeClosedConeOfCurves_eq_add_hull hX hU
      ⟨hUv, inferInstance⟩ π hπ hlc' hA'amp hA'0 hB'0 hΔ
  obtain ⟨hneg, hcone⟩ := hdec m₁ r₁ L₁ hL₁ hE₁'
  let N : PointedCone ℝ (RelativeNumericalCurveClasses sX π) := relativeClosedConeOfCurves sX π
  let g : ι → RelativeNumericalCurveClasses sX π := fun j => (C j).relativeClass π (hC j)
  have hg : ∀ j, g j ∈ N := fun j => by
    change (C j).relativeClass π (hC j) ∈ relativeClosedConeOfCurves sX π
    rw [← SetLike.mem_coe, coe_relativeClosedConeOfCurves]
    exact subset_closure (relativeClass_mem_relativeConeOfCurves (hC j))
  have hclass : ∀ (C₀ : ProperCurve sX) (hC₀ : C₀.IsContractedBy π),
      C₀.relativeClass π hC₀ ∈ N := fun C₀ hC₀ => by
    change C₀.relativeClass π hC₀ ∈ relativeClosedConeOfCurves sX π
    rw [← SetLike.mem_coe, coe_relativeClosedConeOfCurves]
    exact subset_closure (relativeClass_mem_relativeConeOfCurves hC₀)
  have hΦneg : ∀ j, Φ₁ (g j) < 0 := fun j => by
    rw [presentationDegree_apply_eq_sum_degree]
    exact hneg j
  have hcone' : (N : Set (RelativeNumericalCurveClasses sX π)) =
      {z | z ∈ N ∧ 0 ≤ Φ₁ z} + (PointedCone.hull ℝ (Set.range g) :
        Set (RelativeNumericalCurveClasses sX π)) := by
    have h := hcone
    simp only [← presentationDegree_apply_eq_sum_degree π r₁ L₁ hL₁] at h
    exact h
  have hΨ : ∀ z ∈ N, 0 ≤ Ψ z := fun z hz =>
    presentationDegree_nonneg_of_mem_relativeClosedConeOfCurves π hLD
      (fun C₀ hC₀ => nonneg_of_isRelativelyNef π hD hDeq C₀ hC₀) hz
  haveI : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    apply hnot
    refine isRelativelyNef_of_forall π hL₀ hE₀' fun C₀ hC₀ => ?_
    have hmem := hclass C₀ hC₀
    have hmem' := hmem
    rw [← SetLike.mem_coe, hcone'] at hmem'
    obtain ⟨p, ⟨-, hp⟩, w, hw, hpw⟩ := Set.mem_add.1 hmem'
    have hw0 : w = 0 := by
      have : PointedCone.hull ℝ (Set.range g) = ⊥ := by
        rw [Set.range_eq_empty]
        exact Submodule.span_empty
      have hw' : w ∈ PointedCone.hull ℝ (Set.range g) := hw
      rw [this] at hw'
      exact (Submodule.mem_bot ℝ).1 hw'
    rw [hw0, add_zero] at hpw
    change 0 ≤ Φ₀ (C₀.relativeClass π hC₀)
    rw [← hΦ, ← hpw]
    exact hp
  obtain ⟨l, j₀, hl0, hnefN, hzero, hmax⟩ :=
    PointedCone.exists_threshold_of_coe_eq_add_hull N g Φ₁ Ψ hΨ hg hΦneg hcone'
  have hpres : ∀ μ : ℝ, ∃ (hA : ∀ j, (Fin.append LD L₀ j).IsCartier),
      D + μ • (Divisor.toRDivisor K + (A + B)) =
        ∑ i, Fin.append rD (μ • r₀) i • Divisor.toRDivisor (Fin.append LD L₀ i) ∧
      presentationDegree sX π (Fin.append rD (μ • r₀))
          (Fin.append LD L₀) hA = Ψ + μ • Φ₁ := by
    intro μ
    obtain ⟨hA, h1, h2⟩ := exists_presentation_add_smul (sX := sX) π hLD hL₀ hDeq hE₀' μ
    exact ⟨hA, h1, by rw [h2, hΦ]⟩
  have hformG : ∀ (μ : ℝ) {m : ℕ} {r : Fin m → ℝ} {L : Fin m → Divisor X}
      {hL : ∀ j, (L j).IsCartier},
      D + μ • (Divisor.toRDivisor K + (A + B)) = ∑ i, r i • Divisor.toRDivisor (L i) →
      presentationDegree sX π r L hL = Ψ + μ • Φ₁ := by
    intro μ m r L hL h
    obtain ⟨hA, h1, h2⟩ := hpres μ
    rw [← h2]
    exact presentationDegree_eq_of_sum_eq π (h.symm.trans h1)
  refine ⟨l, hl0, ?_, ?_, {w | ∃ c : ℝ, 0 ≤ c ∧ c • g j₀ = w}, hext j₀, ?_, ?_⟩
  · obtain ⟨hA, h1, h2⟩ := hpres l
    refine isRelativelyNef_of_forall π hA h1 fun C₀ hC₀ => ?_
    rw [h2]
    have := hnefN _ (hclass C₀ hC₀)
    simpa using this
  · intro μ hμ hnef
    obtain ⟨hA, h1, h2⟩ := hpres μ
    have := nonneg_of_isRelativelyNef π hnef (hL := hA) h1 (C j₀) (hC j₀)
    have h3 : presentationDegree sX π (Fin.append rD (μ • r₀))
        (Fin.append LD L₀) hA (g j₀) = Ψ (g j₀) + μ * Φ₁ (g j₀) := by
      rw [h2]; simp
    have h4 := hmax μ hμ
    change 0 ≤ presentationDegree sX π (Fin.append rD (μ • r₀))
      (Fin.append LD L₀) hA (g j₀) at this
    linarith
  · intro m r L hL hpr u hu hu0
    obtain ⟨c, hc, rfl⟩ := hu
    have hc' : c ≠ 0 := fun h => hu0 (by rw [h, zero_smul])
    have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc')
    rw [← presentationDegree_apply_eq_sum_degree π r L hL,
      presentationDegree_eq_of_sum_eq π (hpr.symm.trans hE₀') (hL := hL) (hL' := hL₀)]
    change Φ₀ (c • g j₀) < 0
    rw [← hΦ, map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hcpos (hΦneg j₀)
  · intro m r L hL hpr u hu
    obtain ⟨c, hc, rfl⟩ := hu
    rw [← presentationDegree_apply_eq_sum_degree π r L hL, hformG l (hL := hL) hpr, map_smul,
      smul_eq_mul]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hzero, mul_zero]

end MMP.Flips
