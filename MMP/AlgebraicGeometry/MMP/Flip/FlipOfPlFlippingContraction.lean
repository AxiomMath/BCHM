module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.MMP.Flip.PlFlip
public import MMP.AlgebraicGeometry.MMP.Flip.PlFlippingContraction
public import MMP.AlgebraicGeometry.Singularities.Pair.PurelyLogTerminal
public import MMP.AlgebraicGeometry.MMP.Flip.FlipQFactorial
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
public import MMP.AlgebraicGeometry.Divisor.Birational.SmallContractionTransport
public import MMP.AlgebraicGeometry.MMP.Contraction.PicardNumberOneDescent
public import MMP.AlgebraicGeometry.MMP.Flip.SmallAmpleModel
public import MMP.AlgebraicGeometry.MMP.Flip.DltPreservedKltPerturbation
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Divisor.EffectiveRCartierPositivity
public import MMP.AlgebraicGeometry.MMP.MinimalModel.DiscrepancyComparisonCommonBase
public import MMP.AlgebraicGeometry.MMP.Fourfold.TerminalChain.ComparisonLemmas
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleBasics
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleContractedCurve
public import MMP.AlgebraicGeometry.MMP.Flip.ContractedCurveNormalization
public import MMP.AlgebraicGeometry.MMP.ExceptionalCodimension
public import MMP.AlgebraicGeometry.MMP.Flip.RelativePicardNumberOne

/-!
# Flips of pl-flipping contractions are pl-flips

Let `f : X ⟶ Z` be a pl-flipping contraction of a plt pair `(X, Δ)` onto a normal projective
variety `Z`, let `K` be a canonical divisor of `X` and let `D` be a `ℚ`-divisor on `X`. If
`fp : X' ⟶ Z` is a `(K + D)`-flip of `f`, then `fp`, together with the birational map
`fp⁻¹ ∘ f : X ⤏ X'`, is a pl-flip of `f`.

## Main results

* `IsPlFlippingContraction.isPlFlip_of_isFlip`: a `(K + D)`-flip of a pl-flipping contraction is a
  pl-flip.

## Implementation notes

The birational map `fp⁻¹ ∘ f` is given as a rational map `φ : X ⤏ X'` with `fp ∘ φ = f`, which is
unique since `fp` is birational. The schemes `X`, `X'` and `Z` lie in `Scheme.{0}` over `Spec ℂ`.

In [BCHM, §3.9] the divisor `D` has the form `S + B`, where `S = ⌊Δ⌋` and `B` is an effective
`ℚ`-divisor with `⌊B⌋ = 0` whose support does not contain `S`; here `D` is an arbitrary
`ℚ`-divisor.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.9
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

section Numerics

variable {X Z : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {f : X ⟶ Z}
  [QuasiCompact sX] [IsLocallyNoetherian X] [IsNormal X]

/-- If `-Q` and `-C` are `f`-ample and `ρ(X/Z) = 1`, then `C + c Q` is numerically `f`-trivial for
some `c < 0`. -/
private theorem exists_neg_isNumericallyTrivialOver_add_smul [CompactSpace X] [IsIntegral X]
    (hρ : MMP.Flips.relativePicardNumber sX f = 1) {Q : RDivisor X}
    (hQ : IsRelativelyAntiAmple f Q) {C : RDivisor X} (hC : IsRelativelyAntiAmple f C) :
    ∃ c : ℝ, c < 0 ∧ IsNumericallyTrivialOver ℂ sX f (C + c • Q) := by
  classical
  obtain ⟨m, r, A, hm, hr, hA, hQA⟩ := hQ
  obtain ⟨m₁, s', M, hm₁, hs', hMa, hCs⟩ := hC
  have hAc : ∀ j, (A j).IsCartier := fun j => (hA j).1
  have hM : ∀ i, (M i).IsCartier := fun i => (hMa i).1
  have hCM' : C = ∑ i, (-s' i) • Divisor.toRDivisor (M i) := by
    have h1 : C = -(∑ i, s' i • Divisor.toRDivisor (M i)) := by rw [← hCs, neg_neg]
    rw [h1, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [neg_smul]
  choose E hE using fun i =>
    exists_intersectionNumber_ofCartier_eq_degreeOn (sX := sX) (M i) (hM i)
  choose F hF using fun j =>
    exists_intersectionNumber_ofCartier_eq_degreeOn (sX := sX) (A j) (hAc j)
  set δC : KCartierDivisor ℝ X := ∑ i, (-s' i) • KCartierDivisor.ofCartier ℝ (E i) with hδCdef
  set δA : KCartierDivisor ℝ X := ∑ j, r j • KCartierDivisor.ofCartier ℝ (F j) with hδAdef
  have hδC : ∀ C' : ProperCurve sX, (C'.cycle ℝ).intersectionNumber δC =
      ∑ i, (-s' i) * ((M i).degreeOn ℂ sX C'.ι C'.dim_le (hM i) : ℝ) := fun C' => by
    simp only [hδCdef, OneCycle.intersectionNumber, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := hE i C'
    simp only [OneCycle.intersectionNumber] at h
    rw [h]
  have hδA : ∀ C' : ProperCurve sX, (C'.cycle ℝ).intersectionNumber δA =
      ∑ j, r j * ((A j).degreeOn ℂ sX C'.ι C'.dim_le (hAc j) : ℝ) := fun C' => by
    simp only [hδAdef, OneCycle.intersectionNumber, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := hF j C'
    simp only [OneCycle.intersectionNumber] at h
    rw [h]
  have hApos := sum_mul_degreeOn_pos_of_isContractedBy (f := f) (sX := sX) hm hr hAc hA
  have hMpos := sum_mul_degreeOn_pos_of_isContractedBy (f := f) (sX := sX) hm₁ hs' hM hMa
  obtain ⟨C₀, hC₀⟩ := exists_properCurve_isContractedBy_of_relativePicardNumber_eq_one f hρ
  obtain ⟨c₀, hc₀⟩ := exists_intersectionNumber_eq_mul_of_relativePicardNumber_eq_one_of_ne_zero
    hρ hC₀ (δ := δA) (by rw [hδA]; exact (hApos C₀ hC₀).ne') δC
  have hc₀neg : c₀ < 0 := by
    have h := hc₀ C₀ hC₀
    rw [hδC, hδA] at h
    have h2 : ∑ i, (-s' i) * ((M i).degreeOn ℂ sX C₀.ι C₀.dim_le (hM i) : ℝ) =
        -∑ i, s' i * ((M i).degreeOn ℂ sX C₀.ι C₀.dim_le (hM i) : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h2] at h
    have h3 := hApos C₀ hC₀
    have h4 := hMpos C₀ hC₀
    by_contra hnn
    push Not at hnn
    nlinarith
  refine ⟨c₀, hc₀neg, ?_⟩
  set W : RDivisor X := ∑ j, r j • Divisor.toRDivisor (A j) with hW
  have hQW : Q = -W := by rw [← hQA, neg_neg]
  have hN : C + c₀ • Q = (1 : ℝ) • C + (-c₀) • W := by
    rw [hQW]; simp
  rw [hN]
  have hx : ∀ C' : ProperCurve sX, IsRIntersectionNumber ℂ sX ((1 : ℝ) • C + (-c₀) • W)
      (Fin.append ((1 : ℝ) • fun i => -s' i) ((-c₀) • r)) (Fin.append M A) C'
      (1 * ∑ i, (-s' i) * ((M i).degreeOn ℂ sX C'.ι C'.dim_le (hM i) : ℝ) +
        (-c₀) * ∑ j, r j * ((A j).degreeOn ℂ sX C'.ι C'.dim_le (hAc j) : ℝ)) := fun C' =>
    (IsRIntersectionNumber.eq_and_linear ℂ sX C').2 C W (fun i => -s' i) M r A _ _ 1 (-c₀)
      (isRIntersectionNumber_sum_mul_degreeOn C (fun i => -s' i) M hM hCM' C')
      (isRIntersectionNumber_sum_mul_degreeOn W r A hAc rfl C')
  have hcart : IsCartierCombination ((1 : ℝ) • C + (-c₀) • W) := by
    obtain ⟨hL, d, hD, -, -⟩ := hx C₀
    exact ⟨_, _, _, hL, by simp_rw [← toRDivisor_eq_mapCoeffs]; exact hD⟩
  refine ⟨hcart, ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩,
    fun C' hC' m₁ r₁ L₁ x₁ m₂ r₂ L₂ x₂ h1 h2 => ?_⟩
  rw [(IsRIntersectionNumber.eq_and_linear ℂ sX C').1 _ _ _ _ _ _ _ h1 (hx C'),
    (IsRIntersectionNumber.eq_and_linear ℂ sX C').1 _ _ _ _ _ _ _ h2
      (isRIntersectionNumber_zero C'), ← hδC, ← hδA, hc₀ C' hC']
  ring

/-- Every presentation of an `ℝ`-Cartier divisor computes some value of `D · C`. -/
private theorem exists_isRIntersectionNumber' {D : RDivisor X} (hD : IsCartierCombination D)
    (C : ProperCurve sX) : ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X) (x : ℝ),
      IsRIntersectionNumber ℂ sX D r L C x := by
  obtain ⟨m, r, L, hL, hDeq⟩ := hD
  have hD' : D = ∑ j, r j • Divisor.toRDivisor (L j) := by
    rw [hDeq]; simp only [MMP.Flips.toRDivisor_eq_mapCoeffs]
  exact ⟨m, r, L, _, isRIntersectionNumber_sum_mul_degreeOn D r L hL hD' C⟩

/-- Adding a multiple of a numerically trivial divisor does not change numerical classes. -/
private theorem isNumericallyEquivalentOver_add_smul' {D N : RDivisor X}
    (hD : IsCartierCombination D) (hN : IsNumericallyTrivialOver ℂ sX f N) (c : ℝ) :
    IsNumericallyEquivalentOver ℂ sX f (D + c • N) D := by
  refine ⟨hD.add (hN.1.smul c), hD, fun C hC m₁ r₁ L₁ x₁ m₂ r₂ L₂ x₂ h₁ h₂ => ?_⟩
  obtain ⟨m₃, r₃, L₃, x₃, h₃⟩ := exists_isRIntersectionNumber' hN.1 C
  have h0 := hN.eq_zero_of_isRIntersectionNumber hC h₃
  have hsum := (IsRIntersectionNumber.eq_and_linear ℂ sX C).2 D N r₂ L₂ r₃ L₃ x₂ x₃ 1 c h₂ h₃
  rw [one_smul] at hsum
  rw [(IsRIntersectionNumber.eq_and_linear ℂ sX C).1 _ r₁ L₁ _ _ x₁ _ h₁ hsum, h0]
  ring

/-- If `T` and `N` are numerically trivial over `f`, then so is `T + c N`. -/
private theorem isNumericallyTrivialOver_add_smul' {T N : RDivisor X}
    (hT : IsNumericallyTrivialOver ℂ sX f T) (hN : IsNumericallyTrivialOver ℂ sX f N) (c : ℝ) :
    IsNumericallyTrivialOver ℂ sX f (T + c • N) := by
  refine ⟨hT.1.add (hN.1.smul c), ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩,
    fun C hC m₁ r₁ L₁ x₁ m₂ r₂ L₂ x₂ h₁ h₂ => ?_⟩
  obtain ⟨_, rT, LT, xT, hxT⟩ := exists_isRIntersectionNumber' hT.1 C
  obtain ⟨_, rN, LN, xN, hxN⟩ := exists_isRIntersectionNumber' hN.1 C
  have hsum := (IsRIntersectionNumber.eq_and_linear ℂ sX C).2 T N rT LT rN LN xT xN 1 c hxT hxN
  rw [one_smul] at hsum
  rw [(IsRIntersectionNumber.eq_and_linear ℂ sX C).1 _ r₁ L₁ _ _ x₁ _ h₁ hsum,
    (IsRIntersectionNumber.eq_and_linear ℂ sX C).1 _ r₂ L₂ _ _ x₂ _ h₂
      (isRIntersectionNumber_zero C), hT.eq_zero_of_isRIntersectionNumber hC hxT,
    hN.eq_zero_of_isRIntersectionNumber hC hxN]
  ring

variable [CompactSpace X]

/-- A principal divisor is numerically trivial over any base. -/
private theorem isNumericallyTrivialOver_principalDivisor' (ψ : (RationalFunctions X)ˣ) :
    IsNumericallyTrivialOver ℂ sX f (Divisor.toRDivisor (principalDivisor ψ)) := by
  have hD := Divisor.isCartier_principalDivisor ψ
  have hDc : IsCartierCombination (Divisor.toRDivisor (principalDivisor ψ)) :=
    ⟨1, fun _ => 1, fun _ => principalDivisor ψ, fun _ => hD,
      by simp [MMP.Flips.toRDivisor_eq_mapCoeffs]⟩
  refine ⟨hDc, ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩,
    fun C hC m₁ r₁ L₁ x₁ m₂ r₂ L₂ x₂ h₁ h₂ => ?_⟩
  have h₃ := isRIntersectionNumber_sum_mul_degreeOn (Divisor.toRDivisor (principalDivisor ψ))
    (fun _ : Fin 1 => (1 : ℝ)) (fun _ => principalDivisor ψ) (fun _ => hD) (by simp) C
  have hdeg : (principalDivisor ψ).degreeOn ℂ sX C.ι C.dim_le hD = 0 :=
    MMP.Flips.Divisor.degreeOn_eq_zero_of_linearlyEquivalent sX C.ι C.dim_le hD
      (Divisor.linearlyEquivalent_principalDivisor_zero ψ)
  rw [(IsRIntersectionNumber.eq_and_linear ℂ sX C).1 _ r₁ L₁ _ _ x₁ _ h₁ h₃,
    (IsRIntersectionNumber.eq_and_linear ℂ sX C).1 _ r₂ L₂ _ _ x₂ _ h₂
      (isRIntersectionNumber_zero C)]
  simp [hdeg]

/-- `G + ∑ cᵢ div ψᵢ` is numerically trivial over `f` when `G` is. -/
private theorem isNumericallyTrivialOver_add_sum_principalDivisor {G : RDivisor X}
    (hG : IsNumericallyTrivialOver ℂ sX f G) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (ψ : ι → (RationalFunctions X)ˣ) :
    IsNumericallyTrivialOver ℂ sX f
      (G + ∑ i ∈ s, c i • Divisor.toRDivisor (principalDivisor (ψ i))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hG
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have := isNumericallyTrivialOver_add_smul' ih
      (isNumericallyTrivialOver_principalDivisor' (f := f) (sX := sX) (ψ a)) (c a)
    convert this using 1
    abel

/-- An `ℝ`-Cartier pull-back along `f` has intersection number zero with every proper curve
contracted by `f`, for a suitable presentation. -/
private theorem isRIntersectionNumber_zero_of_isRCartierPullback' [IsIntegral X]
    {sZ : Z ⟶ Spec (.of ℂ)} [IsLocallyNoetherian Z] [IsNormal Z] (hZ : IsNormalVariety ℂ sZ)
    (hf : f ≫ sZ = sX) {D : RDivisor Z} {G : RDivisor X} (hD : IsRCartierPullback f D G)
    (γ : ProperCurve sX) (hγ : γ.IsContractedBy f) :
    ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X),
      IsRIntersectionNumber ℂ sX G r L γ 0 := by
  haveI : IsSeparated sZ := hZ.1.toIsSeparated
  haveI : LocallyOfFiniteType sZ := hZ.1.toLocallyOfFiniteType
  haveI : QuasiCompact sZ := hZ.1.toQuasiCompact
  haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace sZ
  obtain ⟨m, r, L, L', hLc, -, hpb, hG⟩ := hD
  choose hB hpb using hpb
  have hL'c : ∀ j, (L' j).IsCartier := fun j => by
    rw [← (hpb j).pullback_eq (hLc j)]; exact (hLc j).isCartier_pullback f (hB j)
  refine ⟨m, r, L', ?_⟩
  have h := isRIntersectionNumber_sum_mul_degreeOn G r L' hL'c hG γ
  convert h using 1
  symm
  refine Finset.sum_eq_zero fun j _ => ?_
  have h0 := Divisor.degreeOn_pullback_eq_zero_of_isContractedBy f hf (hLc j) (hB j) γ hγ
  have he : (L j).pullback (hLc j) (hB j) = L' j := (hpb j).pullback_eq (hLc j)
  have key : ∀ (E : Divisor X) (hE : E.IsCartier), E = L' j →
      E.degreeOn ℂ sX γ.ι γ.dim_le hE = 0 →
        (L' j).degreeOn ℂ sX γ.ι γ.dim_le (hL'c j) = 0 := by
    rintro E hE rfl h; exact h
  rw [key _ _ he h0]; simp

/-- A pull-back of an `ℝ`-Cartier divisor along `f` is numerically trivial over `f`. -/
private theorem isNumericallyTrivialOver_of_isRCartierPullback' [IsIntegral X]
    {sZ : Z ⟶ Spec (.of ℂ)} [IsLocallyNoetherian Z] [IsNormal Z] (hZ : IsNormalVariety ℂ sZ)
    (hf : f ≫ sZ = sX) {D : RDivisor Z} {G : RDivisor X} (hD : IsRCartierPullback f D G) :
    IsNumericallyTrivialOver ℂ sX f G := by
  have hGc : IsCartierCombination G := by
    obtain ⟨m, r, L, L', hLc, -, hpb, hG⟩ := hD
    refine ⟨m, r, L', fun j => (hpb j).2.isCartier (hLc j), ?_⟩
    rw [hG]; simp only [MMP.Flips.toRDivisor_eq_mapCoeffs]
  refine ⟨hGc, ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩, ?_⟩
  intro γ hγ m₁ r₁ L₁ x₁ m₂ r₂ L₂ x₂ h₁ h₂
  obtain ⟨heq, -⟩ := MMP.Flips.IsRIntersectionNumber.eq_and_linear ℂ sX γ
  obtain ⟨m, r, L, h0⟩ := isRIntersectionNumber_zero_of_isRCartierPullback' hZ hf hD γ hγ
  rw [heq _ _ _ _ _ _ _ h₁ h0, heq _ _ _ _ _ _ _ h₂ (isRIntersectionNumber_zero γ)]

/-- A positive multiple of a relatively ample divisor plus a numerically trivial divisor is
relatively ample. -/
private theorem isRelativelyAmple_smul_add_of_isNumericallyTrivialOver
    {sZ : Z ⟶ Spec (.of ℂ)} (hX : IsNormalVariety ℂ sX) (hZ : IsNormalVariety ℂ sZ)
    [IsProper f] (hf : f ≫ sZ = sX) [IsLocallyNoetherian Z] [IsNormal Z]
    (hproj : IsProjective f) {A W : RDivisor X} (hA : IsRelativelyAmple f A)
    (hW : IsNumericallyTrivialOver ℂ sX f W) {a : ℝ} (ha : 0 < a) :
    IsRelativelyAmple f (a • A + W) := by
  have hamp := hA.smul ha
  have hne := isNumericallyEquivalentOver_add_smul' (f := f) (sX := sX)
    hamp.isCartierCombination hW 1
  rw [one_smul] at hne
  exact (relativelyAmple_basics sX _ hX hZ f hf).2.2.2.2.2 hproj _ _ hne hamp

end Numerics

section Plt

variable {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X]
  [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- A non-exceptional divisor over a normal variety has the valuation of a prime divisor. -/
private theorem exists_primeDivisor_valuation_eq' (hX : IsNormalVariety ℂ sX) {n : ℕ}
    (hn : topologicalKrullDim X = n) (E : ProperDivisorOver ℂ sX) (hE : ¬ E.IsExceptional) :
    ∃ P : MMP.Mori.PrimeDivisor X, E.valuation = P.divisorialValuation := by
  have h1 : ¬ E.toDivisorOver.IsExceptional := by
    rw [DivisorOver.isExceptional_iff_two_le_coheight hX]
    rwa [ProperDivisorOver.isExceptional_iff_two_le_coheight hn] at hE
  obtain ⟨P, hP⟩ := MMP.Threefold.Mori.exists_primeDivisor_valuation_eq_of_not_isExceptional hX
    E.toDivisorOver h1
  refine ⟨P, ?_⟩
  have h2 : (DivisorOver.ofPrimeDivisor ℂ hX P).valuation = P.divisorialValuation :=
    Valuation.ext fun φ => by
      change P.divisorialValuation (functionFieldMap (𝟙 X) φ) = _
      rw [MMP.Mori.functionFieldMap_id_apply]
  exact hP.trans h2

/-- Every pair `(X, Δ)` which is plt is log canonical. -/
private theorem isLogCanonical_of_isPurelyLogTerminal {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
    (hΔ : IsPurelyLogTerminal sX Δ) (hK : K.IsCanonicalDivisor sX n)
    (hC : IsCartierCombination (Divisor.toRDivisor K + Δ)) : IsLogCanonical sX n K Δ := by
  have hX := hΔ.isNormalVariety
  have hn := hK.topologicalKrullDim_eq
  refine ⟨⟨hX, hΔ.isBoundary⟩, hK, hC, ?_⟩
  intro F hF a ha
  obtain ⟨-, -, -, E, ω, m, r, L, hEF, -, -⟩ := id ha
  by_cases hE : E.IsExceptional
  · have h := hΔ.logDiscrepancy_pos n K E hE (1 + a) ⟨a, by rw [hEF]; exact ha, rfl⟩
    linarith
  · obtain ⟨P, hP⟩ := exists_primeDivisor_valuation_eq' hX hn E hE
    have hP' : IsDiscrepancy sX n K Δ P.divisorialValuation a := by
      rw [← hP, hEF]; exact ha
    have := IsDiscrepancy.eq_neg_coeff hP'
    have h1 := (hΔ.isBoundary P).2
    linarith

/-- Lowering the reduced component of a plt boundary by one half gives a klt pair. -/
private theorem isKawamataLogTerminal_sub_single_of_isPurelyLogTerminal {n : ℕ}
    {K : Divisor X} {Δ : RDivisor X} (hΔ : IsPurelyLogTerminal sX Δ)
    (S : MMP.Mori.PrimeDivisor X) (hS : reducedPart Δ = Finsupp.single S 1)
    (hK : K.IsCanonicalDivisor sX n)
    (hC : IsCartierCombination (Divisor.toRDivisor K + Δ))
    (hC' : IsCartierCombination
      (Divisor.toRDivisor K + (Δ - (1 / 2 : ℝ) • (Finsupp.single S (1 : ℝ) : RDivisor X)))) :
    IsKawamataLogTerminal sX n K (Δ - (1 / 2 : ℝ) • (Finsupp.single S (1 : ℝ) : RDivisor X)) := by
  classical
  have hX := hΔ.isNormalVariety
  have hn := hK.topologicalKrullDim_eq
  set Δ₀ : RDivisor X := Δ - (1 / 2 : ℝ) • (Finsupp.single S (1 : ℝ) : RDivisor X) with hΔ₀
  have hle : Δ₀ ≤ Δ := by
    rw [hΔ₀]
    exact sub_le_self _ (smul_nonneg (by norm_num) (Finsupp.single_nonneg.mpr zero_le_one))
  have hcoeff : ∀ P, Δ₀.coeff P = Δ.coeff P - (1 / 2 : ℝ) * (if S = P then 1 else 0) := fun P => by
    simp [hΔ₀, DivisorWithCoeffs.coeff_apply, Finsupp.single_apply]
  have hfl : ∀ P, ⌊Δ.coeff P⌋ = if S = P then 1 else 0 := fun P => by
    have := congrArg (fun D : Divisor X => D.coeff P) hS
    simp only [reducedPart, DivisorWithCoeffs.coeff_roundDown] at this
    rw [this]
    simp [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply]
  have hS1 : 1 ≤ Δ.coeff S := by
    have := hfl S
    rw [if_pos rfl] at this
    have h2 : (1 : ℤ) ≤ ⌊Δ.coeff S⌋ := this.symm.le
    exact_mod_cast Int.le_floor.mp h2
  have hP1 : ∀ P, P ≠ S → Δ.coeff P < 1 := fun P hP => by
    have := hfl P
    rw [if_neg (Ne.symm hP)] at this
    have h2 : ⌊Δ.coeff P⌋ < 1 := by rw [this]; norm_num
    exact_mod_cast Int.floor_lt.mp h2
  have hbd : ∀ P, 0 ≤ Δ₀.coeff P ∧ Δ₀.coeff P ≤ 1 := fun P => by
    rw [hcoeff]
    by_cases hP : P = S
    · subst hP
      have := (hΔ.isBoundary P).2
      simp only [if_true]; constructor <;> linarith
    · have h := hΔ.isBoundary P
      rw [if_neg (Ne.symm hP)]; constructor <;> linarith [h.1, h.2]
  have hlt1 : ∀ P, Δ₀.coeff P < 1 := fun P => by
    rw [hcoeff]
    by_cases hP : P = S
    · subst hP
      have := (hΔ.isBoundary P).2
      simp only [if_true]; linarith
    · rw [if_neg (Ne.symm hP)]; linarith [hP1 P hP]
  refine ⟨⟨hX, hbd⟩, hK, hC', ?_⟩
  intro F hF b hb
  obtain ⟨a', ha', rfl⟩ := hb
  obtain ⟨-, -, -, E, ω, m, r, L, hEF, -, -⟩ := id ha'
  by_cases hE : E.IsExceptional
  · obtain ⟨a, ha⟩ := ha'.exists_isDiscrepancy_of_isCartierCombination hC
    have h1 := hΔ.logDiscrepancy_pos n K E hE (1 + a) ⟨a, by rw [hEF]; exact ha, rfl⟩
    have h2 := IsDiscrepancy.le_of_le ha ha' hle
    linarith
  · obtain ⟨P, hP⟩ := exists_primeDivisor_valuation_eq' hX hn E hE
    have hP' : IsDiscrepancy sX n K Δ₀ P.divisorialValuation a' := by
      rw [← hP, hEF]; exact ha'
    have := IsDiscrepancy.eq_neg_coeff hP'
    have := hlt1 P
    linarith

end Plt

/-- Let `f : X ⟶ Z` be a pl-flipping contraction of the plt pair `(X, Δ)`, with `Z` a normal
projective variety, and let `fp : X' ⟶ Z` be a `(K + D)`-flip of `f`, where `K` is a canonical
divisor of `X` and `D` is a `ℚ`-divisor on `X`. Then `(fp, φ)` is a pl-flip of `f` for every
rational map `φ : X ⤏ X'` with `fp ∘ φ = f`. -/
@[mmp "lem_bqp_pl_flip_from_rational"]
public theorem IsPlFlippingContraction.isPlFlip_of_isFlip {X Z X' : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sZ : Z ⟶ Spec (.of ℂ)} {sX' : X' ⟶ Spec (.of ℂ)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X'] {Δ : RDivisor X} {f : X ⟶ Z}
    (hf : IsPlFlippingContraction sX sZ Δ f) (hZ : Mori.IsProjectiveVariety ℂ sZ)
    {K : Divisor X} {D : QDivisor X} {fp : X' ⟶ Z} (hflip : Mori.IsFlip sX sZ sX' K D f fp)
    {φ : X.RationalMap X'} (hφ : φ.compHom fp = f.toRationalMap) :
    IsPlFlip sX sZ sX' Δ f fp φ := by
  classical
  have hfs := hf.isSmall
  have hXn : IsNormalVariety ℂ sX := hflip.isFlippingContraction.isNormalVariety_source
  have hZn : IsNormalVariety ℂ sZ := hf.isNormalVariety_target
  have hX'n : IsNormalVariety ℂ sX' := hflip.isNormalVariety
  haveI : IsIntegral X' := hX'n.1.toIsIntegral
  haveI : LocallyOfFiniteType sX' := hX'n.1.toLocallyOfFiniteType
  haveI : IsIntegral Z := hZn.1.toIsIntegral
  haveI : LocallyOfFiniteType sZ := hZn.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian sZ
  haveI : IsNormal Z := hZn.2
  haveI : QuasiCompact sX := hXn.1.toQuasiCompact
  haveI : QuasiCompact sX' := hX'n.1.toQuasiCompact
  haveI : QuasiCompact sZ := hZn.1.toQuasiCompact
  haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace sZ
  haveI : IsProper fp := hflip.isProper
  haveI : IsProper f := hfs.isProper
  have hX : Mori.IsProjectiveVariety ℂ sX :=
    Mori.IsProjectiveVariety.of_isProjective hZ hf.isGrothendieckProjective hfs.comp_eq
  have hfpproj : IsProjective fp := hflip.isProjective
  have hbf : IsBirationalMorphism f := hfs.surjective_and_isBirational.2
  have hbfp : IsBirationalMorphism fp := hflip.isBirationalMorphism
  haveI : IsDominant f := hbf.isDominant
  haveI : IsDominant fp := hbfp.isDominant
  have hfps : MMP.Flips.IsSmall ℂ sZ sX' fp :=
    (show MMP.Fourfold.IsSmallMorphism sX' sZ fp from
      ⟨hX'n, hZn, hflip.comp_eq, hflip.isProper, hbfp, hflip.two_le_codimension⟩).isSmall
      (MMP.Resolution.Bridges.isIso_app_and_isConnected_of_isBirationalMorphism sX' sZ hX'n.1 hZn
        fp hbfp).1
  obtain ⟨φ₀, hφ₀b, hφ₀⟩ := MMP.Mori.exists_isBirational_compHom_eq hbf hbfp
  have hφφ₀ : φ = φ₀ := hbfp.rationalMap_eq_of_compHom_eq (π₁ := f) hφ hφ₀
  have hmod : MMP.Flips.IsModificationOf f fp φ := ⟨hφφ₀ ▸ hφ₀b, hφ⟩
  obtain ⟨n₀, K₀, hK₀, hanti₀⟩ := hf.exists_isRelativelyAntiAmple
  have hQf := hf.isQFactorial
  have hKΔc : IsCartierCombination (Divisor.toRDivisor K₀ + Δ) := hQf.isCartierCombination _
  have hlc := isLogCanonical_of_isPurelyLogTerminal hf.isPurelyLogTerminal hK₀ hKΔc
  obtain ⟨S, hS⟩ := hf.exists_reducedPart_eq_single
  have hklt := isKawamataLogTerminal_sub_single_of_isPurelyLogTerminal hf.isPurelyLogTerminal S hS
    hK₀ hKΔc (hQf.isCartierCombination _)
  have hPanti : IsRelativelyAntiAmple f (QDivisor.toRDivisor (Divisor.toQDivisor K + D)) := by
    rw [MMP.Flips.IsRelativelyAntiAmple, ← map_neg]
    exact QDivisor.HasRelativelyAmpleMultiple.isRelativelyAmple_toRDivisor
      hflip.isFlippingContraction.hasRelativelyAmpleMultiple
  obtain ⟨c, hc, hcN⟩ := exists_neg_isNumericallyTrivialOver_add_smul
    hf.relativePicardNumber_eq_one hPanti hanti₀
  have hπ : IsProjectiveSetting ℂ sX sZ f :=
    ⟨inferInstance, inferInstance, hX, hZ, hfs.comp_eq⟩
  obtain ⟨D', G, m, cs, ψ, hG, hNeq⟩ :=
    IsNumericallyTrivialOver.exists_isRCartierPullback_add_sum_smul_principalDivisor hπ hZn
      hfs.toIsContraction hf.relativePicardNumber_eq_one hlc hklt hanti₀ hcN
  have hχ : ∀ i, ∃ (χ : (RationalFunctions Z)ˣ) (h : ∀ W : irreducibleComponents X,
      f (componentGenericPoint X W) ∉ (principalDivisor χ).supp),
      pullbackRationalFunction f χ h = ψ i := fun i =>
    MMP.Fourfold.exists_pullbackRationalFunction_eq hbf (ψ i)
  choose χ hχf hχψ using hχ
  have hχp : ∀ i, ∀ W : irreducibleComponents X',
      fp (componentGenericPoint X' W) ∉ (principalDivisor (χ i)).supp := fun i =>
    MMP.Threefold.Resolution.map_componentGenericPoint_notMem_supp_of_isDominant' fp
      (principalDivisor (χ i))
  obtain ⟨m', r', L, L₁, hLc, hD, hpb, hGeq⟩ := hG
  choose hB₁ hpb₁ using hpb
  choose L₂ hL₂ using fun j => MMP.Threefold.Bridges.exists_isPullback_of_isDominant fp (hLc j)
  have hG' : IsRCartierPullback fp D' (∑ j, r' j • Divisor.toRDivisor (L₂ j)) :=
    ⟨m', r', L, L₂, hLc, hD, fun j => ⟨_, hL₂ j⟩, rfl⟩
  have hG : IsRCartierPullback f D' G :=
    ⟨m', r', L, L₁, hLc, hD, fun j => ⟨hB₁ j, hpb₁ j⟩, hGeq⟩
  have hT := MMP.Flips.IsModificationOf.transformDivisor_add_sum_smul_principalDivisor hfs hfps hmod
    hG hG' Finset.univ cs χ ψ (fun i => pullbackRationalFunction fp (χ i) (hχp i))
    (fun i => ⟨hχf i, hχψ i⟩) (fun i => ⟨hχp i, rfl⟩)
  rw [← hNeq] at hT
  have hsm : RationalMap.transformDivisor φ
      (c • QDivisor.toRDivisor (Divisor.toQDivisor K + D)) =
      c • RationalMap.transformDivisor φ (QDivisor.toRDivisor (Divisor.toQDivisor K + D)) :=
    (RationalMap.transformDivisorₗ ℝ φ).map_smul c _
  rw [map_add, hsm] at hT
  have hP'eq : RationalMap.transformDivisor φ (QDivisor.toRDivisor (Divisor.toQDivisor K + D)) =
      QDivisor.toRDivisor (Divisor.toQDivisor (flipTransform f fp K) + flipTransform f fp D) := by
    rw [IsFlipRationalMap.transformDivisor_eq_flipTransform ⟨hflip, hmod.2⟩,
      ← QDivisor.toRDivisor_flipTransform, map_add, Divisor.toQDivisor_flipTransform]
  have hP'amp : MMP.Flips.IsRelativelyAmple fp
      (RationalMap.transformDivisor φ (QDivisor.toRDivisor (Divisor.toQDivisor K + D))) := by
    rw [hP'eq]
    exact QDivisor.HasRelativelyAmpleMultiple.isRelativelyAmple_toRDivisor
      hflip.hasRelativelyAmpleMultiple
  have hP'c := hP'amp.isCartierCombination
  have hWnum : IsNumericallyTrivialOver ℂ sX' fp
      ((∑ j, r' j • Divisor.toRDivisor (L₂ j)) +
        ∑ i ∈ Finset.univ, cs i • Divisor.toRDivisor
          (principalDivisor (pullbackRationalFunction fp (χ i) (hχp i)))) :=
    isNumericallyTrivialOver_add_sum_principalDivisor
      (isNumericallyTrivialOver_of_isRCartierPullback' hZn hflip.comp_eq hG') _ _ _
  have hTeq : RationalMap.transformDivisor φ (Divisor.toRDivisor K₀ + Δ) =
      (-c) • RationalMap.transformDivisor φ (QDivisor.toRDivisor (Divisor.toQDivisor K + D)) +
        ((∑ j, r' j • Divisor.toRDivisor (L₂ j)) +
          ∑ i ∈ Finset.univ, cs i • Divisor.toRDivisor
            (principalDivisor (pullbackRationalFunction fp (χ i) (hχp i)))) := by
    have h := eq_sub_of_add_eq hT
    rw [h, neg_smul]
    abel
  have hflipE : MMP.Flips.IsFlip ℂ sX sZ sX' (Divisor.toRDivisor K₀ + Δ) f fp φ :=
    { isNormalVariety_source := hXn
      isNormalVariety_target := hZn
      isNormalVariety_flip := hX'n
      isContraction := hfs.toIsContraction
      isCartierCombination := hKΔc
      isRelativelyAntiAmple := hanti₀
      isProper := hflip.isProper
      isModificationOf := hmod
      isMorphismInCodimOne :=
        MMP.Flips.RationalMap.isMorphismInCodimOne_of_isOver hXn f fp φ hmod.2
      isSmall := hfps
      isCartierCombination_transform := by
        rw [hTeq, add_comm]
        exact hWnum.1.add (hP'c.smul (-c))
      isRelativelyAmple_transform := by
        rw [hTeq]
        exact isRelativelyAmple_smul_add_of_isNumericallyTrivialOver hX'n hZn hflip.comp_eq
          hfpproj hP'amp hWnum (neg_pos.mpr hc)
      isSmall_source := hfs }
  exact ⟨hf, hfpproj, n₀, K₀, hK₀, hflipE⟩

end MMP.BCHM
