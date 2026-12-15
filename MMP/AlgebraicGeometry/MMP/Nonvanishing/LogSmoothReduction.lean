module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Pair.LogSmooth
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalence
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.MMP.MinimalModel.BigBoundaryToAmple
public import MMP.AlgebraicGeometry.Divisor.LinearEquivalence.RLinearEquivalenceOverSpec
public import MMP.AlgebraicGeometry.Positivity.PseudoEffective.LinearEquivalence
public import MMP.AlgebraicGeometry.Positivity.PseudoEffective.BirationalTransfer
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.DescentFromModel
public import MMP.AlgebraicGeometry.Bertini.VeryGeneralSncMember
public import MMP.AlgebraicGeometry.Bertini.VeryGeneralMemberExists
public import MMP.AlgebraicGeometry.Singularities.LogResolution.AntiAmpleLogResolution
public import MMP.AlgebraicGeometry.Singularities.CrepantBoundary.LogPullbackDecomposition
public import MMP.AlgebraicGeometry.Singularities.CrepantBoundary.LogPullbackExceptional
public import MMP.AlgebraicGeometry.Singularities.KltCrepantCoefficients
public import MMP.AlgebraicGeometry.Positivity.Ample.PullbackMinusExceptional
public import MMP.AlgebraicGeometry.Positivity.Ample.PullbackNef
public import MMP.AlgebraicGeometry.Positivity.RelativeNefPlusAmple
public import MMP.AlgebraicGeometry.Singularities.CrepantBoundary.StrictTransform
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackStrictTransform
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackPushforward
public import MMP.AlgebraicGeometry.Divisor.Canonical.CrepantPullback
public import MMP.AlgebraicGeometry.MMP.ExceptionalCodimensionCartier
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyCanonicalChoice
public import MMP.AlgebraicGeometry.Divisor.ExceptionalPushforward
public import MMP.AlgebraicGeometry.MMP.MinimalModel.BigBoundaryToAmpleLinearAux
public import MMP.AlgebraicGeometry.MMP.Fourfold.FixedParts

/-!
# Reduction of non-vanishing to a log smooth pair with an ample part

Let `X` be a normal projective complex variety of dimension `n` and `(X, Δ)` a klt pair with `Δ`
big and `K_X + Δ` pseudo-effective. Then there are a smooth projective variety `Y` of dimension
`n`, an effective ample `ℚ`-divisor `A` and an effective `ℝ`-divisor `B` on `Y` without common
components, such that `(Y, A + B)` is log smooth, every coefficient of `A + B` is smaller than `1`,
`K_Y + A + B` is pseudo-effective, and `K_Y + A + B ∼_ℝ G` for some `G ≥ 0` implies `K_X + Δ ∼_ℝ D`
for some `D ≥ 0`.

## Main results

* `Flips.IsKawamataLogTerminal.exists_isLogSmooth_reduction`: non-vanishing for a klt pair `(X, Δ)`
  with `Δ` big follows from non-vanishing for a log smooth pair `(Y, A + B)` with `A` ample.

## Implementation notes

Varieties are over `ℂ`, in `Scheme.{0}`, with structure morphisms `sX : X ⟶ Spec ℂ` and
`sY : Y ⟶ Spec ℂ`. The canonical divisor `K` of `X` is an explicit divisor of dimension `n`, and
`Flips.IsKawamataLogTerminal sX n K Δ` includes the conditions that `(X, Δ)` is a log variety and
that `K + Δ` is `ℝ`-Cartier. Bigness and pseudo-effectivity are `Mori.RDivisor.IsBigOver` and
`Mori.RDivisor.IsPseudoEffectiveOver` along `sX` on `X` and along `sY` on `Y`.

The divisor `K_Y` on `Y` satisfies `K_Y.IsCanonicalDivisor sY n`, so `Y` has dimension `n`.
Smoothness of `Y` and the condition that `(Y, A + B)` is a log pair are part of
`BCHM.IsLogSmooth sY (A + B)`. Ampleness of the `ℚ`-divisor `A` is `Flips.IsRelativelyAmple sY` of
its image as an `ℝ`-divisor, and "no common components" is disjointness of the supports of `A` and
`B`.

## References

* C. Birkar, P. Cascini, C. D. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, J. Amer. Math. Soc. 23 (2010), 405–468, arXiv:math/0610203.
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori MMP.BCHM

section Aux

private instance uncountable_complex_aux : Uncountable ℂ :=
  Complex.ofReal_injective.uncountable

/-- Adding a small multiple of a finitely supported function to one with values `< 1` keeps the
values `< 1`. -/
private theorem exists_pos_forall_lt_one {ι : Type*} (θ a : ι →₀ ℝ) (hθ : ∀ i, θ i < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ i, (θ + ε • a) i < 1 := by
  classical
  have key : ∀ s : Finset ι, ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ s, δ * (|a i| + 1) ≤ 1 - θ i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | insert j s hj ih =>
      obtain ⟨δ, hδ, h⟩ := ih
      have hpos : 0 < (1 - θ j) / (|a j| + 1) := div_pos (by linarith [hθ j])
        (by positivity)
      refine ⟨min δ ((1 - θ j) / (|a j| + 1)), lt_min hδ hpos, ?_⟩
      intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · calc _ ≤ (1 - θ i) / (|a i| + 1) * (|a i| + 1) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
          _ = 1 - θ i := by field_simp
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (h i hi)
  obtain ⟨δ, hδ, h⟩ := key a.support
  refine ⟨δ, hδ, fun ε hε hεδ i => ?_⟩
  by_cases hi : i ∈ a.support
  · have h1 := h i hi
    have h2 : ε * a i ≤ ε * |a i| := mul_le_mul_of_nonneg_left (le_abs_self _) hε.le
    have h3 : ε * |a i| ≤ δ * |a i| := mul_le_mul_of_nonneg_right hεδ (abs_nonneg _)
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    nlinarith
  · have : a i = 0 := by simpa using hi
    simp [this, hθ i]

/-- A positive multiple of an ample `ℝ`-divisor is ample. -/
private theorem isRelativelyAmple_smul_aux {Y U : Scheme.{0}} [IsLocallyNoetherian Y]
    [IsNormal Y] [CompactSpace Y] {f : Y ⟶ U} {A : RDivisor Y} (hA : IsRelativelyAmple f A)
    {c : ℝ} (hc : 0 < c) : IsRelativelyAmple f (c • A) := by
  obtain ⟨m, r, L, hm, hr, hL, rfl⟩ := hA
  refine ⟨m, fun j => c * r j, L, hm, fun j => mul_pos hc (hr j), hL, ?_⟩
  simp [Finset.smul_sum, mul_smul]

private theorem coeff_inv_smul_toQDivisor_aux {Y : Scheme.{0}} (c : ℕ) (D : Divisor Y)
    (Q : Mori.PrimeDivisor Y) :
    ((c : ℚ)⁻¹ • Divisor.toQDivisor D).coeff Q = (c : ℚ)⁻¹ * (D.coeff Q : ℚ) := by
  change ((c : ℚ)⁻¹ • Divisor.toQDivisor D) Q = _
  simp [Divisor.toQDivisor, DivisorWithCoeffs.mapCoeffs, DivisorWithCoeffs.coeff]

private theorem toRDivisor_inv_smul_toQDivisor_aux {Y : Scheme.{0}} (c : ℕ) (D : Divisor Y) :
    QDivisor.toRDivisor ((c : ℚ)⁻¹ • Divisor.toQDivisor D) =
      (c : ℝ)⁻¹ • Divisor.toRDivisor D := by
  ext Q
  have h' : (((c : ℚ)⁻¹ • Divisor.toQDivisor D) Q) = (c : ℚ)⁻¹ * (D Q : ℚ) :=
    coeff_inv_smul_toQDivisor_aux c D Q
  change ((((c : ℚ)⁻¹ • Divisor.toQDivisor D) Q : ℚ) : ℝ) = (c : ℝ)⁻¹ * ((D Q : ℤ) : ℝ)
  rw [h']; push_cast; ring

/-- Every nonzero rational `1`-canonical form is a nonzero rational top form. -/
private theorem exists_toPluriForms_eq_aux {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
    {sX : X ⟶ Spec (.of k)} {n : ℕ} {τ : RationalPluriForms sX n 1} (hτ : τ ≠ 0) :
    ∃ ω : RationalTopForms sX n, ω ≠ 0 ∧ ω.toPluriForms sX = τ := by
  letI := functionFieldAlgebra sX
  have hω : RationalTopForms.toPluriForms sX (PiTensorProduct.subsingletonEquiv
      (R := X.functionField) (s := fun _ : Fin 1 => ⋀[X.functionField]^n Ω[X.functionField⁄k])
      0 τ : RationalTopForms sX n) = τ := by
    change PiTensorProduct.tprod X.functionField (fun _ : Fin 1 => PiTensorProduct.subsingletonEquiv
      (R := X.functionField) (s := fun _ : Fin 1 => ⋀[X.functionField]^n Ω[X.functionField⁄k])
      0 τ) = τ
    rw [← PiTensorProduct.subsingletonEquiv_symm_apply' (i₀ := (0 : Fin 1))]
    exact LinearEquiv.symm_apply_apply _ _
  refine ⟨_, fun h0 => hτ ?_, hω⟩
  rw [← hω, h0]
  change PiTensorProduct.tprod X.functionField (fun _ : Fin 1 =>
    (0 : ⋀[X.functionField]^n Ω[X.functionField⁄k])) = 0
  exact MultilinearMap.map_coord_zero _ (0 : Fin 1) rfl

/-- A crepant boundary exists as soon as `div_X(σ) + Δ` is `ℝ`-Cartier. -/
private theorem exists_isCrepantBoundaryWith_aux {k : Type} [Field k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    (f : Y ⟶ X) [IsDominant f] [LocallyOfFiniteType (f ≫ sX)] {n : ℕ}
    {σ : RationalTopForms sX n} (hn : topologicalKrullDim X = n) (hσ : σ ≠ 0) {Δ : RDivisor X}
    (hΔ : IsCartierCombination (Divisor.toRDivisor (formDivisor sX σ) + Δ)) :
    ∃ ΔY : RDivisor Y, IsCrepantBoundaryWith sX f σ Δ ΔY := by
  classical
  obtain ⟨m, r, L, hL, hD⟩ := hΔ
  have hgen : ∀ i (Z : irreducibleComponents Y), f (componentGenericPoint Y Z) ∉ (L i).supp :=
    fun i Z => map_componentGenericPoint_notMem_supp_of_isDominant f (L i) Z
  choose L' hL' using fun i => (hL i).exists_isPullback (f := f) (hgen i)
  refine ⟨∑ i, r i • Divisor.toRDivisor (L' i) -
    Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f (σ.toPluriForms sX))),
    hn, hσ, ?_⟩
  rw [add_sub_cancel]
  exact ⟨m, r, L, L', hL, hD, fun i => ⟨hgen i, hL' i⟩, rfl⟩

/-- The strict transform of `D` along a proper birational morphism has, along a prime divisor
`E` over `P`, the coefficient of `D` along `P`. -/
private theorem coeff_birationalInverseTransform_of_map_eq_aux {k : Type} [Field k]
    {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian Y] [IsNormal Y]
    (hX : IsNormalVariety k sX) {R : Type*} [AddCommMonoid R] (D : DivisorWithCoeffs R X)
    {f : Y ⟶ X} [IsProper f] (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f)
    (E : Mori.PrimeDivisor Y) (P : Mori.PrimeDivisor X) (hEP : f E.genericPoint = P.genericPoint) :
    (birationalInverseTransform f hf D).coeff E = D.coeff P := by
  have htr := transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY.1 hf hEP
  have huniq : ∀ Q' : Mori.PrimeDivisor X,
      RationalMap.transformPrimeDivisor (RationalMap.IsBirational.inverse hf) Q' = some E →
        Q' = P := by
    intro Q' h'
    obtain ⟨E', hE', -, -⟩ :=
      MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{0, 0} hX hY hf Q'
    have h'' := transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY.1 hf hE'
    rw [h'] at h''
    obtain rfl := Option.some.inj h''
    exact AlgebraicGeometry.PrimeDivisor.genericPoint_injective (hE'.symm.trans hEP)
  exact MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq htr huniq D

open scoped Classical in
/-- The coefficient of `P` in the reduced divisor on `Supp E` is `1` if `P` is a component of `E`
and `0` otherwise. -/
private theorem coeff_reducedDivisor_eq_aux {R : Type*} [Zero R] {X : Scheme.{0}}
    (E : DivisorWithCoeffs R X) (P : Mori.PrimeDivisor X) :
    (MMP.Intersection.reducedDivisor E).coeff P = if E P ≠ 0 then 1 else 0 := by
  classical
  unfold MMP.Intersection.reducedDivisor
  rw [MMP.Intersection.coeff_reducedDivisorOf]
  by_cases h : E P = 0
  · have : P ∉ E.support := by simpa using h
    simp [this, h]
  · have : P ∈ E.support := by simpa using h
    simp [this, h]

/-- A general member of the class of an ample `ℚ`-divisor, in snc with a given snc divisor. -/
private theorem exists_C_aux {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)}
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [IsIntegral Y]
    (hY : Mori.IsProjectiveVariety ℂ sY) (hsm : IsSmoothScheme sY)
    {S : Divisor Y} (hS : IsSNCDivisor sY S)
    {A₀ : QDivisor Y} (hA₀ : IsRelativelyAmple sY A₀.toRDivisor) :
    ∃ (c : ℕ) (C' : Divisor Y), 2 ≤ c ∧ (∀ Q, C'.coeff Q = 0 ∨ C'.coeff Q = 1) ∧
      IsRelativelyAmple sY ((c : ℝ)⁻¹ • Divisor.toRDivisor C') ∧
      ((c : ℝ)⁻¹ • Divisor.toRDivisor C').QLinearlyEquivalent A₀.toRDivisor ∧
      (∀ Q, S.coeff Q = 1 → C'.coeff Q = 0) ∧ IsSNCDivisor sY (C' + S) := by
  classical
  obtain ⟨A, hA𝒢, -, -, -, -, -, -, -, -, -, hAamp, hAq⟩ :=
    ContainsVeryGeneralMember.exists_mem_isRelativelyAmple hY hA₀
      (containsVeryGeneralMember_isSNCDivisor_add sY hY hsm (Or.inr hS) A₀)
  obtain ⟨c, hc, C', hAC, hred, hdisj, hsnc⟩ := hA𝒢
  have hAR : A.toRDivisor = (c : ℝ)⁻¹ • Divisor.toRDivisor C' := by
    rw [hAC]; exact toRDivisor_inv_smul_toQDivisor_aux c C'
  refine ⟨c, C', hc, hred, hAR ▸ hAamp, hAR ▸ hAq, fun Q hQ => ?_, hsnc⟩
  by_contra hne
  have hQC : Q ∈ C'.support := Finsupp.mem_support_iff.2 hne
  have hQS : Q ∈ S.support := Finsupp.mem_support_iff.2 (by
    have : S.coeff Q = S Q := rfl
    rw [← this, hQ]; exact one_ne_zero)
  exact Finset.disjoint_left.1 hdisj hQC hQS

end Aux

section RLE

variable {X : Scheme.{0}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

private theorem rle_symm_aux {D D' : RDivisor X} (h : D.RLinearlyEquivalent D') :
    D'.RLinearlyEquivalent D := by
  obtain ⟨k, r, φ, h⟩ := h
  refine ⟨k, fun i => - r i, φ, ?_⟩
  simp only [neg_smul, Finset.sum_neg_distrib, ← h]
  abel

private theorem rle_trans_aux {D D' D'' : RDivisor X} (h1 : D.RLinearlyEquivalent D')
    (h2 : D'.RLinearlyEquivalent D'') : D.RLinearlyEquivalent D'' := by
  obtain ⟨k₁, r₁, φ₁, e₁⟩ := h1
  obtain ⟨k₂, r₂, φ₂, e₂⟩ := h2
  refine ⟨k₁ + k₂, Fin.append r₁ r₂, Fin.append φ₁ φ₂, ?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [← e₁, ← e₂]
  abel

private theorem rle_add_left_aux {D D' : RDivisor X} (C : RDivisor X)
    (h : D.RLinearlyEquivalent D') : (C + D).RLinearlyEquivalent (C + D') := by
  obtain ⟨k, r, φ, e⟩ := h
  exact ⟨k, r, φ, by rw [add_sub_add_left_eq_sub]; exact e⟩

private theorem rle_add_right_aux {D D' : RDivisor X} (C : RDivisor X)
    (h : D.RLinearlyEquivalent D') : (D + C).RLinearlyEquivalent (D' + C) := by
  obtain ⟨k, r, φ, e⟩ := h
  exact ⟨k, r, φ, by rw [add_sub_add_right_eq_sub]; exact e⟩

private theorem rle_of_qle_aux {D D' : RDivisor X} (h : D.QLinearlyEquivalent D') :
    D.RLinearlyEquivalent D' := by
  obtain ⟨k, q, φ, e⟩ := h
  exact ⟨k, fun i => (q i : ℝ), φ, e⟩

end RLE

private theorem isRCartierPullback_smul_aux {X Y : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y] {f : Y ⟶ X} {D : RDivisor X}
    {G : RDivisor Y} (h : IsRCartierPullback f D G) (c : ℝ) :
    IsRCartierPullback f (c • D) (c • G) := by
  obtain ⟨m, r, L, L', hL, hD, hpb, hG⟩ := h
  refine ⟨m, c • r, L, L', hL, ?_, hpb, ?_⟩
  · rw [hD, Finset.smul_sum]; simp [smul_smul]
  · rw [hG, Finset.smul_sum]; simp [smul_smul]

section Main

private theorem main_aux
    {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    {sX : X ⟶ Spec (.of ℂ)} [LocallyOfFiniteType sX] (hX : Mori.IsProjectiveVariety ℂ sX)
    {n : ℕ} {K : Divisor X} {A' : QDivisor X} {B' : RDivisor X}
    (hA'0 : 0 ≤ A') (hA'q : A'.IsQCartier)
    (hA'amp : IsRelativelyAmple sX A'.toRDivisor) (hB' : 0 ≤ B')
    (hklt : IsKawamataLogTerminal sX n K (QDivisor.toRDivisor A' + B'))
    (hpseff : (Divisor.toRDivisor K + (QDivisor.toRDivisor A' + B')).IsPseudoEffectiveOver sX) :
    ∃ (Y : Scheme.{0}) (_ : IsIntegral Y) (_ : IsLocallyNoetherian Y) (_ : IsNormal Y)
      (_ : CompactSpace Y) (sY : Y ⟶ Spec (.of ℂ)) (K_Y : Divisor Y) (A : QDivisor Y)
      (B : RDivisor Y),
      Mori.IsProjectiveVariety ℂ sY ∧ K_Y.IsCanonicalDivisor sY n ∧
      0 ≤ A ∧ IsRelativelyAmple sY A.toRDivisor ∧ 0 ≤ B ∧ Disjoint A.support B.support ∧
      IsLogSmooth sY (A.toRDivisor + B) ∧ (∀ P, (A.toRDivisor + B) P < 1) ∧
      (Divisor.toRDivisor K_Y + (A.toRDivisor + B)).IsPseudoEffectiveOver sY ∧
      ∀ G : RDivisor Y, 0 ≤ G →
        (Divisor.toRDivisor K_Y + (A.toRDivisor + B)).RLinearlyEquivalent G →
        ∃ D : RDivisor X, 0 ≤ D ∧
          (Divisor.toRDivisor K + (QDivisor.toRDivisor A' + B')).RLinearlyEquivalent D := by
  classical
  haveI hXv : Mori.IsVariety ℂ sX := hX.toIsVariety
  have hXn : IsNormalVariety ℂ sX := ⟨hXv, inferInstance⟩
  have hprojX' : IsProjective sX := (isProjectiveVariety_iff_isProjective ℂ sX).1 hX
  have hXq : Mori.IsQuasiProjectiveVariety ℂ sX := by
    haveI hprojX : AlgebraicGeometry.IsProjectiveVariety ℂ sX := hX
    exact AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sX
  set Δ' : RDivisor X := QDivisor.toRDivisor A' + B' with hΔ'def
  have hn' : topologicalKrullDim X = n := hklt.2.1.topologicalKrullDim_eq
  have hCC : IsCartierCombination (Divisor.toRDivisor K + Δ') := hklt.2.2.1
  obtain ⟨Y, f, hlog, hfproj, hLN, hNY, hCY, F, hFc, hF0, hFexc, hFamp⟩ :=
    exists_isLogResolution_isRelativelyAmpleCartier_neg hXn hXq Δ'
  haveI := hLN
  haveI := hNY
  haveI := hCY
  haveI hYv : Mori.IsVariety ℂ (f ≫ sX) := hlog.2.1
  haveI hprop : IsProper f := hlog.2.2.2.1
  obtain ⟨hbir, S, hS01, hSiff, hSsnc⟩ := hlog.2.2.2.2
  haveI hdom : IsDominant f := hbir.isDominant
  haveI : IsIntegral Y := hYv.toIsIntegral
  haveI : LocallyOfFiniteType (f ≫ sX) := hYv.toLocallyOfFiniteType
  have hYsm : IsSmoothScheme (f ≫ sX) := hlog.2.2.1
  have hYn : IsNormalVariety ℂ (f ≫ sX) := ⟨hYv, inferInstance⟩
  have hYproj : IsGrothendieckProjective (f ≫ sX) := MMP.isProjective_comp hfproj hprojX'
  have hYprojVar : Mori.IsProjectiveVariety ℂ (f ≫ sX) :=
    (isProjectiveVariety_iff_isProjective ℂ _).2 hYproj
  obtain ⟨ω, hω0, hω⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hXn hklt.2.1
  obtain ⟨σ, hσ0, hσω⟩ := exists_toPluriForms_eq_aux hω0
  have hσω0 : σ.toPluriForms sX ≠ 0 := hσω ▸ hω0
  have hσK : formDivisor sX σ = K := by
    refine Finsupp.ext fun P => ?_
    have : (formDivisor sX σ) P = P.ordForm (σ.toPluriForms sX) := rfl
    rw [this, hσω]; exact hω P
  subst hσK
  have hK' : (divisorOfForm (σ.toPluriForms sX)).IsCanonicalDivisor sX n := hklt.2.1
  obtain ⟨hKYc, hpush⟩ :=
    Helpers_lem_bcv_add_divisor_avoiding_centres_same.isCanonicalDivisor_divisorOfForm_pullback_and_transformDivisor_eq
      hXn hσω0 hK' f hYn hbir
  obtain ⟨ΔY, hΔY⟩ := exists_isCrepantBoundaryWith_aux (sX := sX) f hn' hσ0 hCC
  have hΔYlt : ∀ P, ΔY.coeff P < 1 := fun P =>
    IsKawamataLogTerminal.coeff_lt_one_of_isRCartierPullback hklt f hYn hbir hKYc hpush hΔY.2.2 P
  have hΔ'0 : 0 ≤ Δ' := by
    have : (0 : RDivisor X) ≤ QDivisor.toRDivisor A' :=
      Finsupp.le_def.2 fun P => Rat.cast_nonneg.2 (hA'0 P)
    exact add_nonneg this hB'
  have hA'R0 : (0 : RDivisor X) ≤ QDivisor.toRDivisor A' :=
    Finsupp.le_def.2 fun P => Rat.cast_nonneg.2 (hA'0 P)
  have hA'leΔ : ∀ P, (QDivisor.toRDivisor A') P ≤ Δ' P := fun P => by
    have := hB' P
    simp only [hΔ'def, Finsupp.add_apply]
    simpa using this
  obtain ⟨m, hm, L, hLeq, hLc⟩ := hA'q.exists_pos
  have hgen : ∀ Z : irreducibleComponents Y, f (componentGenericPoint Y Z) ∉ L.supp :=
    map_componentGenericPoint_notMem_supp_of_isDominant f L
  obtain ⟨L', hL'⟩ := hLc.exists_isPullback (f := f) hgen
  have hg : IsRCartierPullback f (QDivisor.toRDivisor A') ((1 / (m : ℝ)) • Divisor.toRDivisor L') :=
    isRCartierPullback_of_zsmul_eq f hm hLc hLeq.symm ⟨hgen, hL'⟩
  set g : RDivisor Y := (1 / (m : ℝ)) • Divisor.toRDivisor L' with hgdef
  have hA'c : MMP.Fourfold.RDivisor.IsRCartier (QDivisor.toRDivisor A') := by
    obtain ⟨m₁, r₁, L₁, L₁', hL₁, hD₁, hpb₁, hG₁⟩ := hg
    exact ⟨m₁, r₁, L₁, hL₁, fun Γ => by rw [hD₁, MMP.Flips.coeff_sum_smul_toRDivisor]⟩
  have hg0 : 0 ≤ g :=
    (MMP.Fourfold.isEffective_of_isRCartierPullback f hA'c hA'R0).2 _ hg
  set Fexc : RDivisor Y := (Divisor.toRDivisor S).filter (IsExceptionalPrimeDivisor sX f)
    with hFexcdef
  have hexcS : ∀ Q, IsExceptionalPrimeDivisor sX f Q → S.coeff Q = 1 := fun Q h =>
    (hSiff Q).2 (Or.inr h)
  have hFexcQ : ∀ Q, Fexc Q = if IsExceptionalPrimeDivisor sX f Q then 1 else 0 := by
    intro Q
    by_cases h : IsExceptionalPrimeDivisor sX f Q
    · rw [if_pos h, hFexcdef, Finsupp.filter_apply_pos _ _ h]
      have h1 := Divisor.coeff_toRDivisor S Q
      have h2 := hexcS Q h
      exact h1.trans (by rw [h2]; norm_num)
    · rw [if_neg h, hFexcdef, Finsupp.filter_apply_neg _ _ h]
  have hΓlt : ∀ Q, (ΔY⁺) Q < 1 := fun Q => by
    have : (ΔY⁺) Q = max (ΔY Q) 0 := by simp [posPart_def, Finsupp.sup_apply]
    rw [this]
    exact max_lt (hΔYlt Q) one_pos
  obtain ⟨c, hc0, hcP⟩ := exists_pos_forall_lt_one (ΔY⁺) Fexc hΓlt
  have hθ₂ : ∀ Q, (ΔY⁺ + c • Fexc) Q < 1 := hcP c hc0 le_rfl
  obtain ⟨δ₂, hδ₂, hδ₂P⟩ := exists_pos_forall_lt_one (ΔY⁺ + c • Fexc) (Divisor.toRDivisor F) hθ₂
  obtain ⟨δ₃, hδ₃, hδ₃P⟩ := exists_pos_forall_lt_one (0 : RDivisor Y) ((1 / c) • g)
    (fun _ => by simp)
  haveI hUv : AlgebraicGeometry.IsVariety ℂ (𝟙 (Spec (CommRingCat.of ℂ))) :=
    { toIsIntegral := inferInstance, toIsSeparated := inferInstance,
      toLocallyOfFiniteType := inferInstance, toQuasiCompact := inferInstance }
  haveI : IsNormal (Spec (CommRingCat.of ℂ)) :=
    AlgebraicGeometry.isNormal_spec_of_isIntegrallyClosed ℂ
  have hUn : IsNormalVariety ℂ (𝟙 (Spec (CommRingCat.of ℂ))) := ⟨hUv, inferInstance⟩
  obtain ⟨ε₀, hε₀, hamp₀⟩ := IsRCartierPullback.exists_isRelativelyAmple_sub_smul
    (𝟙 (Spec (CommRingCat.of ℂ))) sX (f ≫ sX) (Category.comp_id sX) rfl hprojX' hfproj hA'amp hg
    (F := Divisor.toQDivisor F) (e := 1) le_rfl (D := F) (one_nsmul _).symm hFamp
  rw [QDivisor.toRDivisor_toQDivisor] at hamp₀
  obtain ⟨ε, hε0, hεlt⟩ := exists_rat_btwn hε₀
  set t : ℝ := (ε : ℝ) / ε₀ with htdef
  have ht0 : 0 < t := div_pos hε0 hε₀
  have ht1 : t < 1 := (div_lt_one hε₀).2 hεlt
  have hnef : IsRelativelyNef ℂ (f ≫ sX) (f ≫ sX) ((1 - t) • g) :=
    IsRCartierPullback.isRelativelyNef_of_isRelativelyAmple sX (f ≫ sX) hprojX' hYproj
      (f := f) rfl (B := (1 - t) • QDivisor.toRDivisor A')
      (isRelativelyAmple_smul_aux hA'amp (sub_pos.2 ht1)) (isRCartierPullback_smul_aux hg (1 - t))
  have hamp₂ : IsRelativelyAmple (f ≫ sX) (t • (g - ε₀ • Divisor.toRDivisor F)) :=
    isRelativelyAmple_smul_aux hamp₀ ht0
  have hsum := IsRelativelyNef.isRelativelyAmple_add_of_isGrothendieckProjective hUn hYproj
    (Category.comp_id (f ≫ sX)) hnef hamp₂
  have hampε : IsRelativelyAmple (f ≫ sX) (g - (ε : ℝ) • Divisor.toRDivisor F) := by
    convert hsum using 1
    refine Finsupp.ext fun Q => ?_
    simp only [htdef, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    field_simp
    ring
  obtain ⟨δ, hδ0, hδlt⟩ := exists_rat_btwn (lt_min (lt_min one_pos (div_pos hδ₂ hε0)) hδ₃)
  have hδ1 : (δ : ℝ) < 1 := hδlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hδε : (δ : ℝ) * ε ≤ δ₂ := by
    have : (δ : ℝ) < δ₂ / ε := hδlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    rw [lt_div_iff₀ hε0] at this
    exact this.le
  have hδ3 : (δ : ℝ) ≤ δ₃ := (hδlt.trans_le (min_le_right _ _)).le
  let gQ : QDivisor Y := ((m : ℚ)⁻¹) • Divisor.toQDivisor L'
  let A₀ : QDivisor Y := (δ : ℚ) • (gQ - (ε : ℚ) • Divisor.toQDivisor F)
  have hFR : ∀ Q, (Divisor.toRDivisor F) Q = ((F Q : ℤ) : ℝ) := fun Q => rfl
  have hA₀R : QDivisor.toRDivisor A₀ = (δ : ℝ) • (g - (ε : ℝ) • Divisor.toRDivisor F) := by
    refine Finsupp.ext fun Q => ?_
    have h1 := coeff_inv_smul_toQDivisor_aux m L' Q
    have h2 : (Divisor.toRDivisor L') Q = ((L' Q : ℤ) : ℝ) := rfl
    have h4 : (Divisor.toQDivisor F).coeff Q = (F.coeff Q : ℚ) := Divisor.coeff_toQDivisor F Q
    change (((A₀ Q : ℚ)) : ℝ) = _
    have h5 : A₀ Q = (δ : ℚ) * (((m : ℚ)⁻¹ * (L' Q : ℚ)) - (ε : ℚ) * (F Q : ℚ)) := by
      change (δ : ℚ) * ((gQ Q) - (ε : ℚ) * ((Divisor.toQDivisor F) Q)) = _
      have h6 : gQ Q = (m : ℚ)⁻¹ * (L' Q : ℚ) := h1
      rw [h6]
      have h7 : (Divisor.toQDivisor F) Q = (F Q : ℚ) := h4
      rw [h7]
    rw [h5]
    simp only [hgdef, Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul, h2, hFR]
    push_cast
    ring
  have hA₀amp : IsRelativelyAmple (f ≫ sX) (QDivisor.toRDivisor A₀) := by
    rw [hA₀R]
    exact isRelativelyAmple_smul_aux hampε hδ0
  set R : RDivisor Y := ΔY⁺ + c • Fexc - QDivisor.toRDivisor A₀ with hRdef
  have hRQ : ∀ Q, R Q = (ΔY⁺) Q + c * Fexc Q - δ * (g Q - ε * (F Q : ℝ)) := by
    intro Q
    simp only [hRdef, hA₀R, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply,
      smul_eq_mul, hFR]
  have hFnn : ∀ Q, (0 : ℝ) ≤ (F Q : ℝ) := fun Q => by exact_mod_cast hF0 Q
  have hg0Q : ∀ Q, 0 ≤ g Q := fun Q => hg0 Q
  have hΓnn : ∀ Q, 0 ≤ (ΔY⁺) Q := fun Q => posPart_nonneg ΔY Q
  have hFexc0 : ∀ Q, 0 ≤ Fexc Q := fun Q => by
    rw [hFexcQ]; split_ifs <;> norm_num
  have hδg : ∀ Q, (δ : ℝ) * g Q ≤ c := fun Q => by
    have h := hδ₃P δ hδ0 hδ3 Q
    simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply, Finsupp.smul_apply,
      smul_eq_mul, zero_add] at h
    have e : (δ : ℝ) * g Q = c * ((δ : ℝ) * (1 / c * g Q)) := by field_simp
    rw [e]
    exact (mul_lt_of_lt_one_right hc0 h).le
  have hnon : ∀ Q, ¬ IsExceptionalPrimeDivisor sX f Q → ∃ P : Mori.PrimeDivisor X,
      f Q.genericPoint = P.genericPoint ∧ (ΔY⁺) Q = Δ' P ∧
        g Q = (QDivisor.toRDivisor A') P := by
    intro Q hQ
    obtain ⟨P, hPeq, -⟩ := exists_primeDivisor_of_not_isExceptionalPrimeDivisor hXn hn' f hYn hbir hQ
    have hinv := transformPrimeDivisor_inverse_of_map_genericPoint_eq hXn f hYn.1 hbir hPeq
    have h1 := IsCrepantBoundaryWith.coeff_of_transformPrimeDivisor_inverse_eq_some hXn hYn hbir
      hΔY hinv
    have h2 := IsRCartierPullback.coeff_of_transformPrimeDivisor_inverse_eq_some hXn hYn hbir hg
      hinv
    refine ⟨P, hPeq, ?_, h2⟩
    have h3 : (ΔY⁺) Q = max (ΔY Q) 0 := by simp [posPart_def, Finsupp.sup_apply]
    have h1' : ΔY Q = Δ' P := h1
    rw [h3, h1']
    exact max_eq_left (hΔ'0 P)
  have hδpos : (0 : ℝ) < δ := hδ0
  have hεpos : (0 : ℝ) < ε := hε0
  have hR0 : ∀ Q, 0 ≤ R Q := by
    intro Q
    rw [hRQ Q]
    by_cases hQ : IsExceptionalPrimeDivisor sX f Q
    · have h0 := hFexcQ Q
      rw [if_pos hQ] at h0
      rw [h0]
      have h1 := hδg Q
      have h2 := hΓnn Q
      have h3 : 0 ≤ (δ : ℝ) * ε * (F Q : ℝ) := mul_nonneg (mul_nonneg hδpos.le hεpos.le) (hFnn Q)
      nlinarith
    · have hF0Q : F Q = 0 := by
        by_contra h
        exact hQ (hFexc Q h)
      have h0 := hFexcQ Q
      rw [if_neg hQ] at h0
      rw [h0, hF0Q]
      obtain ⟨P, -, h1, h2⟩ := hnon Q hQ
      rw [h1, h2]
      have h3 := hA'R0 P
      have h4 := hA'leΔ P
      have h5 : 0 ≤ (1 - (δ : ℝ)) * (QDivisor.toRDivisor A') P :=
        mul_nonneg (sub_nonneg.2 hδ1.le) h3
      simp only [Int.cast_zero, mul_zero, sub_zero, add_zero]
      nlinarith
  have hR1 : ∀ Q, R Q < 1 := by
    intro Q
    rw [hRQ Q]
    have h := hδ₂P ((δ : ℝ) * ε) (mul_pos hδpos hεpos) hδε Q
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hFR] at h
    have h1 := mul_nonneg hδpos.le (hg0Q Q)
    nlinarith
  have hRS : ∀ Q, R Q ≠ 0 → S.coeff Q = 1 := by
    intro Q hQ
    by_cases hE : IsExceptionalPrimeDivisor sX f Q
    · exact hexcS Q hE
    · obtain ⟨P, hPeq, h1, h2⟩ := hnon Q hE
      have hF0Q : F Q = 0 := by
        by_contra h
        exact hE (hFexc Q h)
      have hRQ' := hRQ Q
      rw [hFexcQ Q, if_neg hE, hF0Q, h1, h2] at hRQ'
      have hΔP : Δ' P ≠ 0 := by
        intro h0
        apply hQ
        have h3 := hA'R0 P
        have h4 := hA'leΔ P
        have h5 : (QDivisor.toRDivisor A') P = 0 := le_antisymm (h0 ▸ h4) h3
        rw [hRQ', h0, h5]
        simp
      refine (hSiff Q).2 (Or.inl ?_)
      rw [coeff_birationalInverseTransform_of_map_eq_aux hXn _ hYn hbir Q P hPeq,
        Divisor.coeff_toRDivisor, coeff_reducedDivisor_eq_aux, if_pos hΔP]
      norm_num
  obtain ⟨c', C', hc2, hC'01, hCamp, hCq, hCS, hCsnc⟩ :=
    exists_C_aux hYprojVar hYsm hSsnc hA₀amp
  set A : QDivisor Y := ((c' : ℚ)⁻¹) • Divisor.toQDivisor C' with hAdef
  have hAR : QDivisor.toRDivisor A = (c' : ℝ)⁻¹ • Divisor.toRDivisor C' :=
    toRDivisor_inv_smul_toQDivisor_aux c' C'
  have hAQ : ∀ Q, A Q = (c' : ℚ)⁻¹ * (C' Q : ℚ) := coeff_inv_smul_toQDivisor_aux c' C'
  have hARQ : ∀ Q, (QDivisor.toRDivisor A) Q = (c' : ℝ)⁻¹ * ((C' Q : ℤ) : ℝ) := fun Q => by
    rw [hAR]; rfl
  have hc'pos : (0 : ℝ) < c' := by exact_mod_cast (by omega : 0 < c')
  have hAR0 : (0 : RDivisor Y) ≤ QDivisor.toRDivisor A := Finsupp.le_def.2 fun Q => by
    rw [Finsupp.coe_zero, Pi.zero_apply, hARQ Q]
    rcases hC'01 Q with h | h
    · have : C' Q = 0 := h
      rw [this]; simp
    · have : C' Q = 1 := h
      rw [this]; simp
  have hA0 : 0 ≤ A := fun Q => by
    rw [Finsupp.coe_zero, Pi.zero_apply, hAQ Q]
    rcases hC'01 Q with h | h
    · have : C' Q = 0 := h
      rw [this]; simp
    · have : C' Q = 1 := h
      rw [this]; simp
  have hRR0 : (0 : RDivisor Y) ≤ R := Finsupp.le_def.2 fun Q => by
    rw [Finsupp.coe_zero, Pi.zero_apply]; exact hR0 Q
  have hcartY : ∀ D : Divisor Y, D.IsCartier := MMP.Fourfold.isCartier_of_isSmoothScheme hYsm
  have hCCY : ∀ D : RDivisor Y, IsCartierCombination D :=
    Helpers_lem_bsl_snc_terminal.isCartierCombination_of_forall_isCartier hcartY
  set KY : Divisor Y := divisorOfForm (pullbackRationalPluriForms sX f (σ.toPluriForms sX))
    with hKYdef
  have hlogsm : IsLogSmooth (f ≫ sX) (QDivisor.toRDivisor A + R) := by
    refine ⟨⟨hYn, DivisorWithCoeffs.isEffective_iff_nonneg.2 (add_nonneg hAR0 hRR0),
      ⟨n, KY, hKYc, hCCY _⟩⟩, hYsm, ?_⟩
    refine Helpers_lem_bcv_linear_ample.isSNCDivisor_of_support_subset' hCsnc ?_ ?_
    · intro P
      rw [coeff_reducedDivisor_eq_aux]
      split_ifs <;> simp
    · intro P hP
      have hP' : (MMP.Intersection.reducedDivisor (QDivisor.toRDivisor A + R)).coeff P ≠ 0 :=
        Finsupp.mem_support_iff.1 hP
      rw [coeff_reducedDivisor_eq_aux] at hP'
      by_cases h : (QDivisor.toRDivisor A + R) P ≠ 0
      · refine Finsupp.mem_support_iff.2 ?_
        have hs := hS01 P
        have hc := hC'01 P
        have hAP := hARQ P
        have hsum : (C' + S) P = C' P + S P := rfl
        rw [hsum]
        by_cases hA1 : (QDivisor.toRDivisor A) P = 0
        · have hRP : R P ≠ 0 := by
            intro hR0'
            apply h
            simp [hA1, hR0']
          have hSP : S.coeff P = 1 := hRS P hRP
          have : S P = 1 := hSP
          rw [this]
          rcases hc with h0 | h1
          · have : C' P = 0 := h0
            rw [this]; norm_num
          · have : C' P = 1 := h1
            rw [this]; norm_num
        · have hC1 : C' P = 1 := by
            rcases hc with h0 | h1
            · have : C' P = 0 := h0
              exfalso; apply hA1; rw [hAP, this]; simp
            · exact h1
          rw [hC1]
          rcases hs with h0 | h1
          · have : S P = 0 := h0
            rw [this]; norm_num
          · have : S P = 1 := h1
            rw [this]; norm_num
      · exfalso
        apply hP'
        rw [if_neg h]
  have hlt1 : ∀ P, (QDivisor.toRDivisor A + R) P < 1 := by
    intro P
    rw [Finsupp.add_apply, hARQ P]
    rcases hC'01 P with h0 | h1
    · have : C' P = 0 := h0
      rw [this]
      simpa using hR1 P
    · have h1' : C' P = 1 := h1
      have hS' : S.coeff P ≠ 1 := fun hS1 => by
        have := hCS P hS1
        rw [this] at h1
        exact zero_ne_one h1
      have hRP : R P = 0 := by
        by_contra h
        exact hS' (hRS P h)
      rw [hRP, h1']
      have hc'2 : (2 : ℝ) ≤ c' := by exact_mod_cast hc2
      have : (c' : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) hc'2
      simp only [Int.cast_one, mul_one, add_zero]
      linarith
  have hdisj : Disjoint A.support R.support := by
    refine Finset.disjoint_left.2 fun Q hQA hQR => ?_
    have h1 : A Q ≠ 0 := Finsupp.mem_support_iff.1 hQA
    have h2 : R Q ≠ 0 := Finsupp.mem_support_iff.1 hQR
    have h3 := hCS Q (hRS Q h2)
    rw [hAQ Q] at h1
    have : C' Q = 0 := h3
    rw [this] at h1
    simp at h1
  obtain ⟨pK, hpK⟩ := (existsUnique_isRCartierPullback f hCC).exists
  have hdec := hΔY.add_posPart_eq_add_negPart hpK
  have hAA₀ : (QDivisor.toRDivisor A).RLinearlyEquivalent (QDivisor.toRDivisor A₀) := by
    rw [hAR]; exact rle_of_qle_aux hCq
  have hrle : (Divisor.toRDivisor KY + (QDivisor.toRDivisor A + R)).RLinearlyEquivalent
      (pK + (ΔY⁻ + c • Fexc)) := by
    have h1 := rle_add_left_aux (Divisor.toRDivisor KY) (rle_add_right_aux R hAA₀)
    have e : Divisor.toRDivisor KY + (QDivisor.toRDivisor A₀ + R) = pK + (ΔY⁻ + c • Fexc) := by
      rw [hRdef, add_sub_cancel, ← add_assoc, hdec]
      abel
    rw [e] at h1
    exact h1
  have hGnn : 0 ≤ ΔY⁻ + c • Fexc :=
    add_nonneg (negPart_nonneg ΔY) (smul_nonneg hc0.le (Finsupp.le_def.2 fun Q => by
      rw [Finsupp.coe_zero, Pi.zero_apply]; exact hFexc0 Q))
  have hpseffY : (Divisor.toRDivisor KY + (QDivisor.toRDivisor A + R)).IsPseudoEffectiveOver
      (f ≫ sX) :=
    RDivisor.IsPseudoEffectiveOver.of_rLinearlyEquivalent_pullback_add hYproj hbir rfl hpseff hpK
      hGnn hrle
  have hfG : RationalMap.transformDivisor (X := Y) f.toRationalMap (ΔY⁻ + c • Fexc) = 0 := by
    refine MMP.Flips.transformDivisor_eq_zero_of_forall_isExceptionalPrimeDivisor hXn ?_
    intro Q hQ
    have h1 : (ΔY⁻) Q = 0 := by
      by_contra h
      exact hQ (IsCrepantBoundaryWith.isExceptionalPrimeDivisor_of_coeff_negPart_ne_zero hXn hYn
        hbir hΔY hΔ'0 h)
    have h2 : Fexc Q = 0 := by rw [hFexcQ Q, if_neg hQ]
    simp [h1, h2]
  refine ⟨Y, inferInstance, hLN, hNY, hCY, f ≫ sX, KY, A, R, hYprojVar, hKYc, hA0,
    ?_, Finsupp.le_def.2 fun Q => by rw [Finsupp.coe_zero, Pi.zero_apply]; exact hR0 Q, hdisj,
    hlogsm, hlt1, hpseffY, ?_⟩
  · rw [hAR]; exact hCamp
  · intro G hG hGrle
    obtain ⟨hrle2, hnn⟩ := MMP.BCHM.rLinearlyEquivalent_transformDivisor_and_nonneg hXn hYn hbir
      hpK hfG hG hrle hGrle
    exact ⟨_, hnn, hrle2⟩

end Main

/-- **Reduction to a log smooth pair with an ample part.** Let `X` be a normal projective complex
variety with canonical divisor `K` of dimension `n`, and `(X, Δ)` a klt pair with `Δ` big and
`K + Δ` pseudo-effective. Then there are a smooth projective variety `Y` with a canonical divisor
`K_Y` of dimension `n`, an effective ample `ℚ`-divisor `A` and an effective `ℝ`-divisor `B` on `Y`
without common components, such that `(Y, A + B)` is log smooth, every coefficient of `A + B` is
smaller than `1`, `K_Y + A + B` is pseudo-effective, and if `K_Y + A + B ∼_ℝ G` for some `G ≥ 0`
then `K + Δ ∼_ℝ D` for some `D ≥ 0`. -/
@[mmp "lem_bnv_log_smooth_reduction"]
public theorem IsKawamataLogTerminal.exists_isLogSmooth_reduction
    {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    {sX : X ⟶ Spec (.of ℂ)} [LocallyOfFiniteType sX] (hX : Mori.IsProjectiveVariety ℂ sX)
    {n : ℕ} {K : Divisor X} {Δ : RDivisor X} (hΔ : IsKawamataLogTerminal sX n K Δ)
    (hbig : Δ.IsBigOver sX) (hpseff : (Divisor.toRDivisor K + Δ).IsPseudoEffectiveOver sX) :
    ∃ (Y : Scheme.{0}) (_ : IsIntegral Y) (_ : IsLocallyNoetherian Y) (_ : IsNormal Y)
      (_ : CompactSpace Y) (sY : Y ⟶ Spec (.of ℂ)) (K_Y : Divisor Y) (A : QDivisor Y)
      (B : RDivisor Y),
      Mori.IsProjectiveVariety ℂ sY ∧ K_Y.IsCanonicalDivisor sY n ∧
      0 ≤ A ∧ IsRelativelyAmple sY A.toRDivisor ∧ 0 ≤ B ∧ Disjoint A.support B.support ∧
      IsLogSmooth sY (A.toRDivisor + B) ∧ (∀ P, (A.toRDivisor + B) P < 1) ∧
      (Divisor.toRDivisor K_Y + (A.toRDivisor + B)).IsPseudoEffectiveOver sY ∧
      ∀ G : RDivisor Y, 0 ≤ G →
        (Divisor.toRDivisor K_Y + (A.toRDivisor + B)).RLinearlyEquivalent G →
        ∃ D : RDivisor X, 0 ≤ D ∧ (Divisor.toRDivisor K + Δ).RLinearlyEquivalent D := by
  classical
  haveI hXv : Mori.IsVariety ℂ sX := hX.toIsVariety
  haveI : IsNormal (Spec (.of ℂ)) := isNormal_spec_of_isIntegrallyClosed ℂ
  have hU : Mori.IsProjectiveVariety ℂ (𝟙 (Spec (.of ℂ))) := by
    rw [Mori.isProjectiveVariety_iff]
    refine ⟨{ }, ?_⟩
    exact isProjectiveMorphism_of_isProjective _ (Stacks.Ample.unitModule (Spec (.of ℂ)))
      (Stacks.Ample.isAmple_unitModule_of_isAffine (Spec (.of ℂ)))
      (Stacks.FiniteMorphismProjective.isProjective_of_isFinite_of_isAffine (𝟙 (Spec (.of ℂ))))
  have hlc : IsLogCanonical sX n K (Δ + 0) := by
    rw [add_zero]
    exact ⟨hΔ.1, hΔ.2.1, hΔ.2.2.1, fun F hF a ha => by
      have := hΔ.2.2.2 F hF (1 + a) ⟨a, ha, rfl⟩
      linarith⟩
  have hΔ0 : 0 ≤ Δ := Finsupp.le_def.2 fun P => (hΔ.1.isBoundary P).1
  have hZ : ∀ Z : Set X, IsNonKltCentre sX (Δ + 0) Z →
      ¬ Z ⊆ (RDivisor.augmentedBaseLocusOver sX Δ : Set X) := by
    intro Z hZ
    exfalso
    obtain ⟨-, F, n', K', b, -, hb, hb0⟩ := hZ
    rw [add_zero] at hb
    have hb' := MMP.Flips.IsLogDiscrepancy.of_isCanonicalDivisor
      hΔ.2.1 hΔ.2.2.1 hb
    exact absurd (hΔ.2.2.2 F.valuation
      (MMP.Flips.ProperDivisorOver.hasNonemptyCenter F) b hb')
      (not_lt.2 hb0)
  obtain ⟨A', B', hA'e, hA'q, hA'amp, hB'0, hklt', hrle⟩ :=
    IsLogCanonical.exists_isKawamataLogTerminal_add_rLinearlyEquivalentOver hX hU
      (π := sX) (Category.comp_id sX) hlc hΔ0 hbig (le_refl (0 : RDivisor X)) hZ hΔ
  have hrle' : (Divisor.toRDivisor K + (QDivisor.toRDivisor A' + B')).RLinearlyEquivalent
      (Divisor.toRDivisor K + Δ) := by
    have := (RDivisor.rLinearlyEquivalentOver_spec_iff sX _ _).1 hrle
    rwa [add_zero] at this
  have hpseff' : (Divisor.toRDivisor K + (QDivisor.toRDivisor A' + B')).IsPseudoEffectiveOver sX :=
    RDivisor.IsPseudoEffectiveOver.of_rLinearlyEquivalent hpseff hrle'
  obtain ⟨Y, hI, hLN, hN, hC, sY, K_Y, A, B, hP, hK, hA, hAamp, hB, hdisj, hls, hlt, hps,
    hlast⟩ := main_aux hX (DivisorWithCoeffs.isEffective_iff_nonneg.1 hA'e) hA'q hA'amp hB'0
      hklt' hpseff'
  refine ⟨Y, hI, hLN, hN, hC, sY, K_Y, A, B, hP, hK, hA, hAamp, hB, hdisj, hls, hlt, hps, ?_⟩
  intro G hG hGrle
  obtain ⟨D, hD0, hDrle⟩ := hlast G hG hGrle
  exact ⟨D, hD0, rle_trans_aux (rle_symm_aux hrle') hDrle⟩

end MMP.Flips
