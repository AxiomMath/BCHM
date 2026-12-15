module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Singularities.KltCrepantCoefficients
public import MMP.AlgebraicGeometry.Singularities.KltOneResolution
public import MMP.AlgebraicGeometry.Divisor.SmallAffineMovingDivisors
public import MMP.Analysis.Complex.CauchyTransformRungeMontel
public import MMP.AlgebraicGeometry.Resolution.Principalization.SimultaneousLogResolution
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties

/-!
# Rational klt perturbations keeping an ample divisor ample

Let `π : X ⟶ U` be a proper morphism of normal complex varieties, `(X, B)` a Kawamata log terminal
pair with real boundary `B`, and `H` a `π`-ample `ℝ`-Cartier divisor on `X`. Then the real boundary
can be replaced by a rational one: there is an effective `ℚ`-divisor `B'` with
`Supp B' ⊆ Supp B`, `K_X + B'` `ℚ`-Cartier and `(X, B')` klt, such that `H + B - B'` is still
`π`-ample.

## Main results

* `Flips.exists_isKawamataLogTerminal_toRDivisor_isRelativelyAmple_add_sub`: the rational
  perturbation `B'` of a real klt boundary `B` keeping `H + B - B'` relatively ample.

## Implementation notes

The klt condition is the real notion `Flips.IsKawamataLogTerminal` (a boundary, `K_X + B`
`ℝ`-Cartier, all log discrepancies positive), applied to the `ℝ`-divisor of `B'` for the rational
boundary. The canonical divisor `K` and the dimension `n` are explicit arguments, shared by both
pairs. The normality of `X` is part of the klt hypothesis; that of `U` is a separate hypothesis,
and `π` is a morphism over `ℂ`.

The `ℝ`-Cartier locus of the coefficient vectors is a rational affine subspace `V ∋ b`
(`Fourfold.exists_rat_affineSubspace_isCartierCombination_and_coeff_pullback_affine`). Its points
are `c = b⁰ + ∑ sⱼ wⱼ`, with boundaries `B_c`. Relative ampleness of `H + B - B_c` is open in `s`
(`Flips.exists_pos_isRelativelyAmple_add_sum_smul`), and so is the klt condition, which is read on
one log resolution where the coefficients of the crepant boundary are affine in `s`
(`Flips.IsKawamataLogTerminal.coeff_lt_one_of_isRCartierPullback` and
`Flips.IsLogResolution.isKawamataLogTerminal_of_forall_coeff_lt_one`). A rational parameter `s`
close to the parameter of `b` gives `B'`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry Topology Filter

namespace MMP.Flips

open MMP.Mori

namespace RationalPerturbation

/-! ### Algebra of the divisors `∑ cᵢ Pᵢ` -/

/-- The `ℝ`-divisor `∑ i, cᵢ Pᵢ` attached to a vector of coefficients, as a linear map. -/
private noncomputable def bdiv {X : Scheme.{0}} {ι : Type*} [Fintype ι]
    (P : ι → MMP.Mori.PrimeDivisor X) : (ι → ℝ) →ₗ[ℝ] RDivisor X :=
  Fintype.linearCombination ℝ fun i => (Finsupp.single (P i) (1 : ℝ) : RDivisor X)

private theorem bdiv_apply {X : Scheme.{0}} {ι : Type*} [Fintype ι]
    (P : ι → MMP.Mori.PrimeDivisor X) (c : ι → ℝ) :
    bdiv P c = ∑ i, Finsupp.single (P i) (c i) := by
  simp [bdiv, Fintype.linearCombination_apply, Finsupp.smul_single]

private theorem bdiv_coeff_support {X : Scheme.{0}} (B : RDivisor X) :
    bdiv (fun i : B.support => i.1) (fun i => B.coeff i.1) = B := by
  rw [bdiv_apply]
  change ∑ i : B.support, Finsupp.single i.1 (B.coeff i.1) = B
  rw [Finset.sum_coe_sort B.support (fun x => Finsupp.single x (B.coeff x))]
  exact Finsupp.sum_single B

/-- The coefficient vector of the divisor `∑ i, cᵢ Pᵢ` with `c = b₀ + ∑ⱼ sⱼ wⱼ`. -/
private def cvec {ι : Type*} {p : ℕ} (b₀ : ι → ℚ) (w : Fin p → ι → ℚ) (s : Fin p → ℝ) : ι → ℝ :=
  fun i => (b₀ i : ℝ) + ∑ j, s j * (w j i : ℝ)

private theorem continuous_cvec {ι : Type*} {p : ℕ} (b₀ : ι → ℚ) (w : Fin p → ι → ℚ) (i : ι) :
    Continuous fun s : Fin p → ℝ => cvec b₀ w s i := by
  unfold cvec
  fun_prop

private theorem cvec_mem {ι : Type*} {p : ℕ} (b₀ : ι → ℚ) (w : Fin p → ι → ℚ)
    {V : AffineSubspace ℝ (ι → ℝ)}
    (hV : V = AffineSubspace.mk' (fun i => (b₀ i : ℝ))
      (Submodule.span ℝ (Set.range fun j i => (w j i : ℝ)))) (s : Fin p → ℝ) :
    cvec b₀ w s ∈ V := by
  rw [hV, AffineSubspace.mem_mk', Submodule.mem_span_range_iff_exists_fun]
  refine ⟨s, funext fun i => ?_⟩
  simp [cvec, Finset.sum_apply]

private theorem exists_cvec_eq_of_mem {ι : Type*} {p : ℕ} (b₀ : ι → ℚ) (w : Fin p → ι → ℚ)
    {V : AffineSubspace ℝ (ι → ℝ)}
    (hV : V = AffineSubspace.mk' (fun i => (b₀ i : ℝ))
      (Submodule.span ℝ (Set.range fun j i => (w j i : ℝ)))) {b : ι → ℝ} (hb : b ∈ V) :
    ∃ t : Fin p → ℝ, cvec b₀ w t = b := by
  rw [hV, AffineSubspace.mem_mk', Submodule.mem_span_range_iff_exists_fun] at hb
  obtain ⟨t, ht⟩ := hb
  refine ⟨t, funext fun i => ?_⟩
  have := congrFun ht i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vsub_eq_sub, Pi.sub_apply] at this
  simp only [cvec]
  linarith

/-- `ℝ`-Cartier divisors form an additive group. -/
private theorem isCartierCombination_sub {X : Scheme.{0}} [IsLocallyNoetherian X] [IsNormal X]
    {D D' : RDivisor X} (h : IsCartierCombination D) (h' : IsCartierCombination D') :
    IsCartierCombination (D - D') := by
  obtain ⟨m, r, L, hL, rfl⟩ := h
  obtain ⟨m', r', L', hL', rfl⟩ := h'
  refine ⟨m + m', Fin.append r (-r'), Fin.append L L', fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL j
    · simpa using hL' j
  · rw [Fin.sum_univ_add]
    simp [sub_eq_add_neg, Finset.sum_neg_distrib, neg_smul]

/-- The coefficient of `∑ i, cᵢ Pᵢ` at `Pᵢ`, for injective `P`. -/
private theorem sum_single_apply {R : Type*} [AddCommMonoid R] {X : Scheme.{0}} {ι : Type*}
    [Fintype ι] {P : ι → MMP.Mori.PrimeDivisor X} (hP : Function.Injective P) (c : ι → R)
    (i : ι) : (∑ j, Finsupp.single (P j) (c j) : DivisorWithCoeffs R X) (P i) = c i := by
  classical
  rw [Finsupp.finset_sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [Finsupp.single_apply, if_neg (fun h => hj (hP h))]
  · simp

/-- The coefficient of `∑ i, cᵢ Pᵢ` away from the `Pᵢ` is `0`. -/
private theorem sum_single_apply_of_notMem {R : Type*} [AddCommMonoid R] {X : Scheme.{0}}
    {ι : Type*} [Fintype ι] {P : ι → MMP.Mori.PrimeDivisor X} (c : ι → R)
    {Q : MMP.Mori.PrimeDivisor X} (hQ : ∀ i, P i ≠ Q) :
    (∑ j, Finsupp.single (P j) (c j) : DivisorWithCoeffs R X) Q = 0 := by
  classical
  rw [Finsupp.finset_sum_apply]
  exact Finset.sum_eq_zero fun j _ => by rw [Finsupp.single_apply, if_neg (hQ j)]

/-! ### Log resolutions and strict transforms -/

private theorem transform_apply_of_eq_some {X Y : Scheme.{0}} [IsReduced X] [IsReduced Y]
    [IsSeparated (X ↘ ⊤_ Scheme)] [IsSeparated (Y ↘ ⊤_ Scheme)] {f : Y ⟶ X}
    (hf : IsBirationalMorphism f) {Q : MMP.Mori.PrimeDivisor X} {E : MMP.Mori.PrimeDivisor Y}
    (h : MMP.Mori.RationalMap.transformPrimeDivisor
      (MMP.Mori.RationalMap.IsBirational.inverse hf) Q = some E) (D : RDivisor X) :
    birationalInverseTransform f hf D E = D Q :=
  MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq h
    (fun Q' hQ' => AlgebraicGeometry.PrimeDivisor.genericPoint_injective
      ((map_genericPoint_eq_of_transformPrimeDivisor_inverse hf hQ').symm.trans
        (map_genericPoint_eq_of_transformPrimeDivisor_inverse hf h))) D

private theorem transform_apply_ne_zero_iff {X Y : Scheme.{0}} [IsReduced X] [IsReduced Y]
    [IsSeparated (X ↘ ⊤_ Scheme)] [IsSeparated (Y ↘ ⊤_ Scheme)] {f : Y ⟶ X}
    (hf : IsBirationalMorphism f) {D D' : RDivisor X}
    (hD : ∀ Q, D Q ≠ 0 ↔ D' Q ≠ 0) (E : MMP.Mori.PrimeDivisor Y) :
    birationalInverseTransform f hf D E ≠ 0 ↔ birationalInverseTransform f hf D' E ≠ 0 := by
  by_cases h : ∃ Q, MMP.Mori.RationalMap.transformPrimeDivisor
      (MMP.Mori.RationalMap.IsBirational.inverse hf) Q = some E
  · obtain ⟨Q, hQ⟩ := h
    rw [transform_apply_of_eq_some hf hQ, transform_apply_of_eq_some hf hQ]
    exact hD Q
  · push Not at h
    have h0 : ∀ D : RDivisor X, birationalInverseTransform f hf D E = 0 := fun D =>
      mapPrimeDivisors_apply_eq_zero_of_forall_ne h D
    simp [h0]

private theorem isSeparated_terminal {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsSeparated sX] :
    IsSeparated (X ↘ ⊤_ Scheme) := by
  rw [show (X ↘ ⊤_ Scheme) = sX ≫ (Spec (.of ℂ) ↘ ⊤_ Scheme) from
    Limits.terminal.hom_ext _ _]
  infer_instance

/-- A log resolution of `(X, D)` is a log resolution of every boundary `D'` with the same
support. -/
private theorem isLogResolution_congr {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {f : Y ⟶ X}
    {D D' : RDivisor X} (hres : MMP.Flips.IsLogResolution sX D f) (hD' : IsBoundary D')
    (hD : ∀ Q, D Q ≠ 0 ↔ D' Q ≠ 0) : MMP.Flips.IsLogResolution sX D' f := by
  obtain ⟨⟨hX, hDb⟩, hYvar, hYsm, hfp, hfb, G, hG01, hGiff, hGsnc⟩ := hres
  have : IsIntegral X := hX.1.toIsIntegral
  have : IsIntegral Y := hYvar.toIsIntegral
  have : IsSeparated sX := hX.1.toIsSeparated
  have : IsSeparated (f ≫ sX) := hYvar.toIsSeparated
  have : IsSeparated (X ↘ ⊤_ Scheme) := isSeparated_terminal (sX := sX)
  have : IsSeparated (Y ↘ ⊤_ Scheme) := isSeparated_terminal (sX := f ≫ sX)
  refine ⟨⟨hX, hD'⟩, hYvar, hYsm, hfp, hfb, G, hG01, fun P => (hGiff P).trans ?_, hGsnc⟩
  rw [DivisorWithCoeffs.coeff_apply, DivisorWithCoeffs.coeff_apply,
    transform_apply_ne_zero_iff hfb hD P]

/-- The strict transform of `∑ i, cᵢ Pᵢ` has coefficient `0` along the prime divisors that are not
strict transforms of one of the `Pᵢ`. -/
private theorem inverseTransform_bdiv_apply_eq_zero {X Y : Scheme.{0}} {f : Y ⟶ X}
    (hf : IsBirationalMorphism f) {ι : Type*} [Fintype ι] (P : ι → MMP.Mori.PrimeDivisor X)
    (c : ι → ℝ) (E : MMP.Mori.PrimeDivisor Y)
    (h : ∀ i, MMP.Mori.RationalMap.transformPrimeDivisor
      (MMP.Mori.RationalMap.IsBirational.inverse hf) (P i) ≠ some E) :
    birationalInverseTransform f hf (bdiv P c) E = 0 := by
  rw [bdiv_apply, map_sum, Finsupp.finset_sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  change (DivisorWithCoeffs.mapPrimeDivisors _ (Finsupp.single (P i) (c i) : RDivisor X)) E = 0
  rw [DivisorWithCoeffs.mapPrimeDivisors_single]
  rcases hφ : MMP.Mori.RationalMap.transformPrimeDivisor
      (MMP.Mori.RationalMap.IsBirational.inverse hf) (P i) with _ | E'
  · rfl
  · have hne : E' ≠ E := fun he => h i (by rw [hφ, he])
    exact Finsupp.single_eq_of_ne' hne

/-- A canonical divisor `K = div(ω)` lifts to the canonical divisor `div(f^*ω)` of a smooth
variety `Y` proper and birational over `X`, with push-forward `K`. -/
private theorem exists_form_data {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    (hX : IsNormalVariety ℂ sX) (f : Y ⟶ X) [IsProper f] [IsDominant f]
    (hY : IsNormalVariety ℂ (f ≫ sX))
    (hs : IsSmoothScheme (f ≫ sX)) (hf : IsBirationalMorphism f) {n : ℕ} {K : Divisor X}
    (hK : K.IsCanonicalDivisor sX n) :
    ∃ ω : RationalPluriForms sX n 1, ω ≠ 0 ∧ divisorOfForm ω = K ∧
      (divisorOfForm (pullbackRationalPluriForms sX f ω)).IsCanonicalDivisor (f ≫ sX) n ∧
      RationalMap.transformDivisor (X := Y) f.toRationalMap
        (divisorOfForm (pullbackRationalPluriForms sX f ω)) = K := by
  obtain ⟨ω, hω0, hω⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hX hK
  haveI : LocallyOfFiniteType (f ≫ sX) := hY.1.toLocallyOfFiniteType
  haveI : AlgebraicGeometry.IsVariety ℂ sX := hX.1
  haveI : AlgebraicGeometry.IsVariety ℂ (f ≫ sX) := hY.1
  have hbij := hf.functionFieldMap_bijective
  have hdim : topologicalKrullDim Y = n := by
    rw [← hK.topologicalKrullDim_eq]
    exact (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX (f ≫ sX) hf).symm
  have hd := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX)
    hK.topologicalKrullDim_eq
  have hτ0 := MMP.Fourfold.SNCWeight.SNCModel.pullbackRationalPluriForms_ne_zero' f hbij hd hω0
  refine ⟨ω, hω0, DivisorWithCoeffs.ext' hω, ?_, ?_⟩
  · obtain ⟨K₀, hK₀⟩ := exists_isCanonicalDivisor_of_isSmoothScheme (f ≫ sX) hs hdim
    exact hK₀.of_linearlyEquivalent <| by
      simpa using MMP.Positivity.linearlyEquivalent_divisorOfForm_zsmul hY hK₀ hτ0
  · refine Finsupp.ext fun Γ => ?_
    obtain ⟨E, heq, hiso, htr⟩ :=
      MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply hX hY hf Γ
    rw [htr]
    change E.ordForm (pullbackRationalPluriForms sX f ω) = K.coeff Γ
    rw [MMP.Positivity.ordForm_pullbackRationalPluriForms_of_isIso f hbij hd E Γ heq ω, hω Γ]

/-! ### Rational points near a point where an open condition holds -/

/-- A property holding eventually near `t ∈ ℝ^p` holds at a rational point. -/
private theorem exists_rat_of_eventually {p : ℕ} {t : Fin p → ℝ} {Q : (Fin p → ℝ) → Prop}
    (h : ∀ᶠ s in 𝓝 t, Q s) : ∃ s : Fin p → ℚ, Q (fun j => (s j : ℝ)) := by
  obtain ⟨U, hU, hUo, htU⟩ := eventually_nhds_iff.1 h
  have hd : DenseRange fun q : Fin p → ℚ => fun j => (q j : ℝ) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨q, hq⟩ := hd.exists_mem_open hUo ⟨t, htU⟩
  exact ⟨q, hU _ hq⟩

/-- The coefficients of a klt boundary are `< 1`. -/
private theorem coeff_lt_one_of_isKawamataLogTerminal {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] {n : ℕ} {K : Divisor X} {B : RDivisor X}
    (hB : IsKawamataLogTerminal sX n K B) (Q : MMP.Mori.PrimeDivisor X) : B.coeff Q < 1 := by
  obtain ⟨hlv, hK, hKB, hpos⟩ := id hB
  obtain ⟨ω, hω0, hω⟩ :=
    MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hlv.isNormalVariety hK
  obtain rfl : divisorOfForm ω = K := DivisorWithCoeffs.ext' hω
  have hQ := isDiscrepancy_divisorialValuation hlv.isNormalVariety ω hω0 hK hKB Q
  have := hpos _ hQ.2.2.1 _ ⟨_, hQ, rfl⟩
  linarith

/-! ### The klt condition is open along the rational Cartier locus -/

private theorem isBoundary_bdiv {X : Scheme.{0}} {ι : Type*} [Fintype ι]
    {P : ι → MMP.Mori.PrimeDivisor X} (hP : Function.Injective P) {c : ι → ℝ}
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) : IsBoundary (bdiv P c) := by
  intro Q
  rw [DivisorWithCoeffs.coeff_apply, bdiv_apply]
  by_cases h : ∃ i, P i = Q
  · obtain ⟨i, rfl⟩ := h
    rw [sum_single_apply hP]
    exact hc i
  · push Not at h
    rw [sum_single_apply_of_notMem c h]
    simp

private theorem bdiv_ne_zero_iff {X : Scheme.{0}} {ι : Type*} [Fintype ι]
    {P : ι → MMP.Mori.PrimeDivisor X} (hP : Function.Injective P) {c c' : ι → ℝ}
    (h : ∀ i, c i ≠ 0 ↔ c' i ≠ 0) (Q : MMP.Mori.PrimeDivisor X) :
    bdiv P c Q ≠ 0 ↔ bdiv P c' Q ≠ 0 := by
  rw [bdiv_apply, bdiv_apply]
  by_cases hQ : ∃ i, P i = Q
  · obtain ⟨i, rfl⟩ := hQ
    rw [sum_single_apply hP, sum_single_apply hP]
    exact h i
  · push Not at hQ
    rw [sum_single_apply_of_notMem c hQ, sum_single_apply_of_notMem c' hQ]

private theorem finite_setOf_exists_eq_some {α β ι : Type*} [Finite ι] (φ : α → Option β)
    (P : ι → α) : {E | ∃ i, φ (P i) = some E}.Finite := by
  have : {E | ∃ i, φ (P i) = some E} = ⋃ i, {E | φ (P i) = some E} := by
    ext E
    simp
  rw [this]
  exact Set.finite_iUnion fun i => Set.Subsingleton.finite fun E₁ h₁ E₂ h₂ =>
    Option.some_injective _ (h₁.symm.trans h₂)

private theorem coeff_sub_toRDivisor {W : Scheme.{0}} (G : RDivisor W) (K : Divisor W)
    (E : MMP.Mori.PrimeDivisor W) :
    (G - Divisor.toRDivisor K).coeff E = G.coeff E - (K.coeff E : ℝ) := by
  rw [DivisorWithCoeffs.coeff_apply, Finsupp.sub_apply]
  exact congrArg _ (Divisor.coeff_toRDivisor _ _)

private theorem eventually_cvec_forall_lt_one {ι E : Type*} [Finite ι] {p : ℕ} (b₀ : ι → ℚ)
    (w : Fin p → ι → ℚ) {t : Fin p → ℝ} {T : Set E} (hT : T.Finite)
    {A : E → (Fin p → ℝ) → ℝ} (hA : ∀ e, Continuous (A e)) (hAt : ∀ e, A e t < 1)
    (hct : ∀ i, 0 < cvec b₀ w t i ∧ cvec b₀ w t i < 1) :
    ∀ᶠ s in 𝓝 t, (∀ i, 0 < cvec b₀ w s i ∧ cvec b₀ w s i < 1) ∧ ∀ e ∈ T, A e s < 1 := by
  refine Filter.eventually_and.2 ⟨Filter.eventually_all.2 fun i => ?_,
    (hT.eventually_all (l := 𝓝 t) (p := fun E s => A E s < 1)).2 fun e _ => ?_⟩
  · exact (((continuous_cvec b₀ w i).tendsto t).eventually (lt_mem_nhds (hct i).1)).and
      (((continuous_cvec b₀ w i).tendsto t).eventually (gt_mem_nhds (hct i).2))
  · exact ((hA e).tendsto t).eventually (gt_mem_nhds (hAt e))

private theorem eventually_isKawamataLogTerminal
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] {n : ℕ} {K : Divisor X} {B : RDivisor X}
    (hB : IsKawamataLogTerminal sX n K B) {ι : Type} [Fintype ι]
    {P : ι → MMP.Mori.PrimeDivisor X} (hP : Function.Injective P) {b : ι → ℝ}
    (hbB : bdiv P b = B) (hb0 : ∀ i, 0 < b i) (hb1 : ∀ i, b i < 1) {b₀ : ι → ℚ} {p : ℕ}
    {w : Fin p → ι → ℚ} {t : Fin p → ℝ} (ht : cvec b₀ w t = b)
    (hVc : ∀ s : Fin p → ℝ,
      IsCartierCombination (Divisor.toRDivisor K + bdiv P (cvec b₀ w s)))
    {W : Scheme.{0}} [IsLocallyNoetherian W] [IsNormal W] [IsIntegral W] {f : W ⟶ X}
    (hres : MMP.Flips.IsLogResolution sX B f) (α : MMP.Mori.PrimeDivisor W → ℚ)
    (β : MMP.Mori.PrimeDivisor W → ι → ℚ)
    (hαβ : ∀ s : Fin p → ℝ, ∀ G : RDivisor W,
      IsRCartierPullback f (Divisor.toRDivisor K + bdiv P (cvec b₀ w s)) G →
        ∀ E, G.coeff E = α E + ∑ i, (β E i : ℝ) * cvec b₀ w s i) :
    ∀ᶠ s in 𝓝 t, IsKawamataLogTerminal sX n K (bdiv P (cvec b₀ w s)) := by
  classical
  have hX : IsNormalVariety ℂ sX := hB.1.isNormalVariety
  have hK : K.IsCanonicalDivisor sX n := hB.2.1
  obtain ⟨-, hYvar, hYsm, hfp, hfb, -⟩ := id hres
  haveI : LocallyOfFiniteType (f ≫ sX) := hYvar.toLocallyOfFiniteType
  haveI : CompactSpace W := hYvar.toQuasiCompact.compactSpace_of_compactSpace
  haveI : IsProper f := hfp
  haveI : IsDominant f := hfb.isDominant
  have hY : IsNormalVariety ℂ (f ≫ sX) := ⟨hYvar, inferInstance⟩
  obtain ⟨ω, hω0, rfl, hKW, hpush⟩ := exists_form_data hX f hY hYsm hfb hK
  set KW := divisorOfForm (pullbackRationalPluriForms sX f ω) with hKWdef
  obtain ⟨Ex₀, a₀, G₀, hEx₀, hG₀, -, -⟩ :=
    discrepancy_formula hX (bdiv P (cvec b₀ w t)) ω hω0 hK (hVc t) f hY hfb
  let φ : MMP.Mori.PrimeDivisor X → Option (MMP.Mori.PrimeDivisor W) := fun Q =>
    MMP.Mori.RationalMap.transformPrimeDivisor (MMP.Mori.RationalMap.IsBirational.inverse hfb) Q
  let T : Set (MMP.Mori.PrimeDivisor W) :=
    {E | IsExceptionalPrimeDivisor sX f E} ∪ {E | ∃ i, φ (P i) = some E}
  have hTfin : T.Finite :=
    Set.Finite.union (Ex₀.finite_toSet.subset fun E hE => (hEx₀ E).2 hE)
      (finite_setOf_exists_eq_some φ P)
  have hvan : ∀ s : Fin p → ℝ, ∃ G : RDivisor W,
      IsRCartierPullback f (Divisor.toRDivisor (divisorOfForm ω) + bdiv P (cvec b₀ w s)) G ∧
        ∀ E, E ∉ T → G.coeff E - (KW.coeff E : ℝ) = 0 := by
    intro s
    obtain ⟨Ex, a, G, hEx, hG, -, hEq⟩ :=
      discrepancy_formula hX (bdiv P (cvec b₀ w s)) ω hω0 hK (hVc s) f hY hfb
    refine ⟨G, hG, fun E hE => ?_⟩
    have hE1 : ¬ IsExceptionalPrimeDivisor sX f E := fun h => hE (Or.inl h)
    have hE2 : ∀ i, φ (P i) ≠ some E := fun i h => hE (Or.inr ⟨i, h⟩)
    have h := DFunLike.congr_fun hEq E
    rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.finset_sum_apply,
      Finset.sum_eq_zero (fun E' hE' => by
        rw [Finsupp.single_apply, if_neg]
        rintro rfl
        exact hE1 ((hEx E').1 hE')),
      inverseTransform_bdiv_apply_eq_zero hfb P _ E hE2, add_zero, add_zero] at h
    rw [DivisorWithCoeffs.coeff_apply, ← h]
    exact sub_eq_zero.2 (Divisor.coeff_toRDivisor _ _)
  let A : MMP.Mori.PrimeDivisor W → (Fin p → ℝ) → ℝ := fun E s =>
    (α E : ℝ) + ∑ i, (β E i : ℝ) * cvec b₀ w s i - (KW.coeff E : ℝ)
  have hAcont : ∀ E, Continuous (A E) := fun E =>
    (continuous_const.add (continuous_finset_sum _ fun i _ =>
      continuous_const.mul (continuous_cvec b₀ w i))).sub continuous_const
  have hAeq : ∀ s G, IsRCartierPullback f
      (Divisor.toRDivisor (divisorOfForm ω) + bdiv P (cvec b₀ w s)) G →
      ∀ E, G.coeff E - (KW.coeff E : ℝ) = A E s := fun s G hG E => by
    simp only [A]
    rw [hαβ s G hG E]
  have hAt : ∀ E, A E t < 1 := by
    intro E
    rw [← hAeq t G₀ hG₀ E, ← coeff_sub_toRDivisor]
    have hΓ : IsRCartierPullback f (Divisor.toRDivisor (divisorOfForm ω) + B)
        (Divisor.toRDivisor KW + (G₀ - Divisor.toRDivisor KW)) := by
      rwa [add_sub_cancel, ← hbB, ← ht]
    exact hB.coeff_lt_one_of_isRCartierPullback f hY hfb hKW hpush hΓ E
  have hct : ∀ i, 0 < cvec b₀ w t i ∧ cvec b₀ w t i < 1 := fun i => by
    rw [ht]
    exact ⟨hb0 i, hb1 i⟩
  have hev := eventually_cvec_forall_lt_one b₀ w hTfin hAcont hAt hct
  refine hev.mono fun s ⟨hs01, hsA⟩ => ?_
  obtain ⟨G, hG, hGvan⟩ := hvan s
  have hbd : IsBoundary (bdiv P (cvec b₀ w s)) :=
    isBoundary_bdiv hP fun i => ⟨(hs01 i).1.le, (hs01 i).2.le⟩
  have hres' : MMP.Flips.IsLogResolution sX (bdiv P (cvec b₀ w s)) f :=
    isLogResolution_congr hres hbd fun Q => by
      rw [← hbB]
      exact bdiv_ne_zero_iff hP (fun i => ⟨fun _ => (hs01 i).1.ne', fun _ => (hb0 i).ne'⟩) Q
  refine MMP.Flips.IsLogResolution.isKawamataLogTerminal_of_forall_coeff_lt_one hres' hK
    (hVc s) hKW hpush (Γ := G - Divisor.toRDivisor KW) ?_ fun E => ?_
  · rwa [add_sub_cancel]
  · rw [coeff_sub_toRDivisor]
    by_cases hE : E ∈ T
    · rw [hAeq s G hG E]
      exact hsA E hE
    · rw [hGvan E hE]
      exact one_pos

/-! ### Affine dependence of `∑ i, cᵢ Pᵢ` on the parameter `s` -/

private theorem toRDivisor_sum_single {X : Scheme.{0}} {ι : Type*} [Fintype ι]
    {P : ι → MMP.Mori.PrimeDivisor X} (hP : Function.Injective P) (c : ι → ℚ) :
    QDivisor.toRDivisor (∑ i, Finsupp.single (P i) (c i) : QDivisor X) =
      bdiv P (fun i => (c i : ℝ)) := by
  refine Finsupp.ext fun Q => ?_
  have h1 := QDivisor.coeff_toRDivisor (∑ i, Finsupp.single (P i) (c i) : QDivisor X) Q
  rw [DivisorWithCoeffs.coeff_apply, DivisorWithCoeffs.coeff_apply] at h1
  rw [h1, bdiv_apply]
  by_cases hQ : ∃ i, P i = Q
  · obtain ⟨i, rfl⟩ := hQ
    rw [sum_single_apply hP, sum_single_apply hP]
  · push Not at hQ
    rw [sum_single_apply_of_notMem _ hQ, sum_single_apply_of_notMem _ hQ]
    simp

private theorem cvec_eq {ι : Type*} {p : ℕ} (b₀ : ι → ℚ) (w : Fin p → ι → ℚ) (s : Fin p → ℝ) :
    cvec b₀ w s = cvec b₀ w 0 + ∑ j, s j • (cvec b₀ w (Pi.single j 1) - cvec b₀ w 0) := by
  funext i
  simp [cvec, Finset.sum_apply, Pi.single_apply]

/-- The difference of two divisors `∑ i, cᵢ Pᵢ` along the parametrisation is the combination of the
`N j = D_{b⁰ + wⱼ} - D_{b⁰}`. -/
private theorem bdiv_cvec_sub {X : Scheme.{0}} {ι : Type*} [Fintype ι]
    (P : ι → MMP.Mori.PrimeDivisor X) {p : ℕ} (b₀ : ι → ℚ) (w : Fin p → ι → ℚ)
    (s s' : Fin p → ℝ) :
    bdiv P (cvec b₀ w s) - bdiv P (cvec b₀ w s') =
      ∑ j, (s j - s' j) •
        (bdiv P (cvec b₀ w (Pi.single j 1)) - bdiv P (cvec b₀ w 0)) := by
  have h : ∀ s : Fin p → ℝ, bdiv P (cvec b₀ w s) = bdiv P (cvec b₀ w 0) +
      ∑ j, s j • (bdiv P (cvec b₀ w (Pi.single j 1)) - bdiv P (cvec b₀ w 0)) := fun s => by
    conv_lhs => rw [cvec_eq b₀ w s]
    simp [map_add, map_sum, map_smul, map_sub]
  rw [h s, h s']
  simp [sub_smul, Finset.sum_sub_distrib]

private theorem exists_qDivisor_toRDivisor_eq_bdiv {X : Scheme.{0}} {ι : Type*} [Fintype ι]
    {P : ι → MMP.Mori.PrimeDivisor X} (hP : Function.Injective P) {p : ℕ} (b₀ : ι → ℚ)
    (w : Fin p → ι → ℚ) (s : Fin p → ℚ) :
    ∃ B' : QDivisor X, QDivisor.toRDivisor B' = bdiv P (cvec b₀ w fun j => (s j : ℝ)) ∧
      ∀ Q, (∀ i, P i ≠ Q) → B' Q = 0 := by
  refine ⟨∑ i, Finsupp.single (P i) (b₀ i + ∑ j, s j * w j i), ?_,
    fun Q hQ => sum_single_apply_of_notMem (fun i => b₀ i + ∑ j, s j * w j i) hQ⟩
  rw [toRDivisor_sum_single hP]
  congr 1
  funext i
  simp [cvec]

private theorem isCartierCombination_bdiv_cvec_sub {X : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] {ι : Type*} [Fintype ι] {P : ι → MMP.Mori.PrimeDivisor X} {K : Divisor X} {p : ℕ}
    {b₀ : ι → ℚ} {w : Fin p → ι → ℚ}
    (hVc : ∀ s, IsCartierCombination (Divisor.toRDivisor K + bdiv P (cvec b₀ w s))) (j : Fin p) :
    IsCartierCombination
      (bdiv P (cvec b₀ w (Pi.single j 1)) - bdiv P (cvec b₀ w 0)) := by
  have := isCartierCombination_sub (hVc (Pi.single j 1)) (hVc 0)
  rwa [add_sub_add_left_eq_sub] at this

private theorem eventually_abs_sub_lt {p : ℕ} (t : Fin p → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ s in 𝓝 t, ∀ j, |t j - s j| < δ := by
  refine Filter.eventually_all.2 fun j => ?_
  have : Continuous fun s : Fin p → ℝ => |t j - s j| := by fun_prop
  exact (this.tendsto t).eventually (gt_mem_nhds (by simpa using hδ))

private theorem exists_qDivisor_isKawamataLogTerminal_sub_eq
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] {n : ℕ} {K : Divisor X} {B : RDivisor X}
    {ι : Type} [Fintype ι] {P : ι → MMP.Mori.PrimeDivisor X} (hP : Function.Injective P)
    (hPB : ∀ i, P i ∈ B.support) {p : ℕ} {b₀ : ι → ℚ} {w : Fin p → ι → ℚ} {t : Fin p → ℝ}
    (hBt : B = bdiv P (cvec b₀ w t))
    (hVc : ∀ s, IsCartierCombination (Divisor.toRDivisor K + bdiv P (cvec b₀ w s)))
    (s : Fin p → ℚ)
    (hs : IsKawamataLogTerminal sX n K (bdiv P (cvec b₀ w fun j => (s j : ℝ)))) :
    ∃ B' : QDivisor X, B'.IsEffective ∧ B'.supp ≤ B.supp ∧
      (Divisor.toQDivisor K + B').IsQCartier ∧
      IsKawamataLogTerminal sX n K (QDivisor.toRDivisor B') ∧
      B - QDivisor.toRDivisor B' = ∑ j, (t j - (s j : ℝ)) •
        (bdiv P (cvec b₀ w (Pi.single j 1)) - bdiv P (cvec b₀ w 0)) := by
  classical
  obtain ⟨B', hB'R, hB'0⟩ := exists_qDivisor_toRDivisor_eq_bdiv hP b₀ w s
  have hsub : B'.support ⊆ B.support := fun Q hQ => by
    by_contra hQ'
    exact (Finsupp.mem_support_iff.1 hQ) (hB'0 Q fun i hi => hQ' (hi ▸ hPB i))
  refine ⟨B', fun Q => ?_, Finset.sup_mono hsub, ?_, ?_, ?_⟩
  · have := (hs.1.isBoundary Q).1
    rw [← hB'R, QDivisor.coeff_toRDivisor] at this
    exact_mod_cast this
  · refine MMP.Flips.QDivisor.isQCartier_of_isCartierCombination ?_
    rw [map_add, QDivisor.toRDivisor_toQDivisor, hB'R]
    exact hVc _
  · rwa [hB'R]
  · rw [hBt, hB'R]
    exact bdiv_cvec_sub P b₀ w t _

end RationalPerturbation

/-- **Rational klt perturbation keeping an ample divisor ample.** Let `π : X ⟶ U` be a proper
morphism of normal complex varieties, `(X, B)` a klt pair (with canonical divisor `K` of
dimension `n`) and `H` a `π`-ample `ℝ`-Cartier divisor on `X`. Then there is an effective
`ℚ`-divisor `B'` with `Supp B' ⊆ Supp B`, `K + B'` `ℚ`-Cartier and `(X, B')` klt, such that
`H + B - B'` is `π`-ample. -/
@[mmp "lem_bfd_rational_perturbation_keeping_ample"]
public theorem exists_isKawamataLogTerminal_toRDivisor_isRelativelyAmple_add_sub
    {X U : Scheme.{0}} (sX : X ⟶ Spec (.of ℂ)) (sU : U ⟶ Spec (.of ℂ)) [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    (hU : IsNormalVariety ℂ sU) (π : X ⟶ U) [IsProper π] (hπ : π ≫ sU = sX)
    (n : ℕ) (K : Divisor X) {B : RDivisor X} (hB : IsKawamataLogTerminal sX n K B)
    {H : RDivisor X} (hH : IsRelativelyAmple π H) :
    ∃ B' : QDivisor X, B'.IsEffective ∧ B'.supp ≤ B.supp ∧
      (Divisor.toQDivisor K + B').IsQCartier ∧
      IsKawamataLogTerminal sX n K (QDivisor.toRDivisor B') ∧
      IsRelativelyAmple π (H + B - QDivisor.toRDivisor B') := by
  classical
  obtain ⟨hlv, hK, hKB, -⟩ := id hB
  have hX : IsNormalVariety ℂ sX := hlv.isNormalVariety
  have hbd : IsBoundary B := hlv.isBoundary
  let P : B.support → MMP.Mori.PrimeDivisor X := Subtype.val
  have hP : Function.Injective P := Subtype.val_injective
  let b : B.support → ℝ := fun i => B.coeff i.1
  have hbB : RationalPerturbation.bdiv P b = B := RationalPerturbation.bdiv_coeff_support B
  have hb0 : ∀ i, 0 < b i := fun i =>
    lt_of_le_of_ne (hbd _).1 (Ne.symm (Finsupp.mem_support_iff.1 i.2))
  have hb1 : ∀ i, b i < 1 := fun i =>
    RationalPerturbation.coeff_lt_one_of_isKawamataLogTerminal hB _
  obtain ⟨V, b₀, p, w, hV, hbV, hVR, -, hVaff⟩ :=
    MMP.Fourfold.exists_rat_affineSubspace_isCartierCombination_and_coeff_pullback_affine sX hX hK
      P b (by rw [← RationalPerturbation.bdiv_apply, hbB]; exact hKB)
  have hcV := RationalPerturbation.cvec_mem b₀ w hV
  obtain ⟨t, ht⟩ := RationalPerturbation.exists_cvec_eq_of_mem b₀ w hV hbV
  have hVc : ∀ s, IsCartierCombination
      (Divisor.toRDivisor K + RationalPerturbation.bdiv P (RationalPerturbation.cvec b₀ w s)) :=
    fun s => by
      rw [RationalPerturbation.bdiv_apply]
      exact hVR _ (hcV s)
  let N : Fin p → RDivisor X := fun j =>
    RationalPerturbation.bdiv P (RationalPerturbation.cvec b₀ w (Pi.single j 1)) -
      RationalPerturbation.bdiv P (RationalPerturbation.cvec b₀ w 0)
  obtain ⟨δ, hδ, hamp⟩ := exists_pos_isRelativelyAmple_add_sum_smul ℂ sX sU hX hU π hπ hH N
    (RationalPerturbation.isCartierCombination_bdiv_cvec_sub hVc)
  have hBt : B = RationalPerturbation.bdiv P (RationalPerturbation.cvec b₀ w t) := by
    rw [ht, hbB]
  have hev_amp := RationalPerturbation.eventually_abs_sub_lt t hδ
  obtain ⟨W, f, hres, hproj⟩ := exists_isLogResolution_isProjectiveMorphism sX hX B hbd
  obtain ⟨-, hYvar, hYsm, hfp, hfb, -⟩ := id hres
  haveI : IsIntegral W := hYvar.toIsIntegral
  haveI : IsLocallyNoetherian W :=
    (MMP.Threefold.Resolution.isLocallyNoetherian_and_isNormal_of_isSmoothScheme hYsm).1
  haveI : IsNormal W :=
    (MMP.Threefold.Resolution.isLocallyNoetherian_and_isNormal_of_isSmoothScheme hYsm).2
  obtain ⟨α, β, hαβ⟩ := hVaff W f hproj.isProjective hfb
  have hev_klt := RationalPerturbation.eventually_isKawamataLogTerminal hB hP hbB hb0 hb1 ht hVc
    hres α β fun s G hG E => hαβ _ (hcV s) G (by
      rw [← RationalPerturbation.bdiv_apply P (RationalPerturbation.cvec b₀ w s)]
      exact hG) E
  obtain ⟨s, hs_klt, hs_amp⟩ := RationalPerturbation.exists_rat_of_eventually
    (hev_klt.and hev_amp)
  obtain ⟨B', hB'e, hB'S, hB'Q, hB'k, hdiff⟩ :=
    RationalPerturbation.exists_qDivisor_isKawamataLogTerminal_sub_eq hP (fun i => i.2) hBt hVc s
      hs_klt
  refine ⟨B', hB'e, hB'S, hB'Q, hB'k, ?_⟩
  rw [add_sub_assoc, hdiff]
  exact hamp _ hs_amp

end MMP.Flips
