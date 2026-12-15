module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.Defs
public import MMP.AlgebraicGeometry.MMP.Induction.SpecialFiniteness
public import MMP.AlgebraicGeometry.Singularities.Adjunction.TopFormResidueExists
public import MMP.AlgebraicGeometry.Singularities.Adjunction.TopFormResiduePoleOrder
public import MMP.AlgebraicGeometry.SpreadingOut.CoefficientModelProperties
public import MMP.AlgebraicGeometry.Singularities.LogResolution.ReducedUnion
public import MMP.AlgebraicGeometry.Singularities.LogSmoothPlt
public import MMP.AlgebraicGeometry.Singularities.PltDlt
public import MMP.AlgebraicGeometry.Morphisms.HProjective
public import MMP.Analysis.Complex.CauchyTransformRungeMontel
public import MMP.AlgebraicGeometry.MMP.ExceptionalCodimensionCartier
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrderFinitelyMany
public import MMP.AlgebraicGeometry.Bertini.VeryGeneralSncMember
public import MMP.AlgebraicGeometry.Bertini.VeryGeneralMemberExists
public import MMP.AlgebraicGeometry.Bertini.VeryGeneralMemberInter
public import MMP.AlgebraicGeometry.Bertini.GeneralAmpleVeryGeneral

/-!
# Existence of plt data

Let `n` be a natural number, and suppose that special finiteness `BCHM.SpecialFiniteness` holds in
dimension `n + 1`. Let `X` be a smooth projective complex variety of dimension `n + 1` with
canonical divisor `K` and `S` a prime divisor on `X`; write `coeff_S D` for the coefficient of a
divisor `D` along `S` and `σ_S(D)` for the asymptotic order of vanishing of a pseudo-effective
`ℝ`-divisor `D` along `S`. Assume `coeff_S K = -1`. Let `B ≥ 0` be an `ℝ`-divisor such that
`(X, S + B)` is log smooth, `coeff_S B = 0` and every coefficient of `B` is smaller than `1`, and
`A₀` an ample `ℚ`-divisor such that `K + S + A₀ + B` is pseudo-effective with
`σ_S(K + S + A₀ + B) = 0`. Then a plt datum `BCHM.NonvanishingPltDatum` for `(X, S, B, A₀)` exists.

## Main results

* `BCHM.nonempty_nonvanishingPltDatum`: assuming special finiteness in dimension `n + 1`, if
  `(X, S + B)` is a log smooth pair of dimension `n + 1` with canonical divisor `K` satisfying
  `coeff_S K = -1`, and `A₀` is an ample `ℚ`-divisor with `σ_S(K + S + A₀ + B) = 0`, then a plt
  datum `BCHM.NonvanishingPltDatum` for `(X, S, B, A₀)` exists.

## Implementation notes

`BCHM.SpecialFiniteness` is stated for complex varieties in `Scheme.{0}`, so
`BCHM.nonempty_nonvanishingPltDatum` concerns complex varieties, while `BCHM.NonvanishingPltDatum`
is defined over any field. The dimension of `X` is written `n + 1`, matching the parameter `n` of
`BCHM.NonvanishingPltDatum`, so special finiteness is assumed in dimension `n + 1` and `X` has
positive dimension. The hypotheses of `BCHM.nonempty_nonvanishingPltDatum` other than special
finiteness and `coeff_S K = -1` are also fields of `BCHM.NonvanishingPltDatum`.

A term of `BCHM.NonvanishingPltDatum` carries a nonzero rational top form `σ` on `X` with divisor
`K` and a nonzero residue `ρ` of `σ` along `S`, so `σ` has a simple pole along `S` and
`coeff_S K = -1`. A canonical divisor is determined only up to linear equivalence, so
`coeff_S K = -1` is a hypothesis, corresponding to taking `K` to be the divisor of `σ`. Every
canonical divisor is linearly equivalent to one with coefficient `-1` along `S`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Section 5, on non-vanishing in the purely log terminal case
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

attribute [local instance] AlgebraicGeometry.PrimeDivisor.integral

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- Every nonzero rational `1`-canonical form is a nonzero rational top form. -/
private theorem exists_toPluriForms_eq' {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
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

/-- On a smooth projective complex variety with a canonical divisor `K` of coefficient `-1` along
`S`, there are nonzero rational top forms `σ` on `X` and `ρ` on `S` with `ρ = Res_S σ` and
`div_X(σ) = K`. -/
private theorem exists_residue_formDivisor {n : ℕ} {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    {K : Divisor X} (hK : K.IsCanonicalDivisor sX (n + 1)) {S : Mori.PrimeDivisor X}
    (hKS : K.coeff S = -1) :
    ∃ (σ : RationalTopForms sX (n + 1))
      (ρ : RationalTopForms (S.idealSheaf.subschemeι ≫ sX) n),
      σ ≠ 0 ∧ ρ ≠ 0 ∧ IsTopFormResidue sX S.idealSheaf.subschemeι σ ρ ∧
        formDivisor sX σ = K := by
  classical
  haveI hXv : AlgebraicGeometry.IsVariety ℂ sX := inferInstance
  haveI : IsIntegral X := hXv.toIsIntegral
  haveI : LocallyOfFiniteType sX := hXv.toLocallyOfFiniteType
  have hXn : IsNormalVariety ℂ sX := ⟨hXv, inferInstance⟩
  have hn' : topologicalKrullDim X = ((n + 1 : ℕ) : WithBot ℕ∞) := hK.topologicalKrullDim_eq
  obtain ⟨σ₁, ρ₁, hσ₁, hρ₁, hres⟩ := exists_isTopFormResidue sX S.idealSheaf.subschemeι S rfl
    (n := n) (by exact_mod_cast hn')
  obtain ⟨ω, hω0, hω⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hXn hK
  obtain ⟨σ₀, hσ₀0, hσ₀ω⟩ := exists_toPluriForms_eq' hω0
  have hσ₀K : formDivisor sX σ₀ = K := by
    refine Finsupp.ext fun P => ?_
    have : (formDivisor sX σ₀) P = P.ordForm (σ₀.toPluriForms sX) := rfl
    rw [this, hσ₀ω]; exact hω P
  letI := functionFieldAlgebra sX
  obtain ⟨B⟩ := MMP.Fourfold.exists_basis_topForms (sX := sX) hn'
  have hspan : Submodule.span X.functionField
      {(σ₁ : ⋀[X.functionField]^(n + 1) Ω[X.functionField⁄ℂ])} = ⊤ :=
    MMP.Spreading.span_singleton_eq_top_of_basis_unit B hσ₁
  have hmem : (σ₀ : ⋀[X.functionField]^(n + 1) Ω[X.functionField⁄ℂ]) ∈
      Submodule.span X.functionField {(σ₁ : ⋀[X.functionField]^(n + 1) Ω[X.functionField⁄ℂ])} := by
    rw [hspan]; trivial
  obtain ⟨g, hg⟩ := Submodule.mem_span_singleton.mp hmem
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hg
    exact hσ₀0 hg.symm
  have hcoeff₁ : (formDivisor sX σ₁).coeff S = -1 :=
    hres.coeff_formDivisor_eq_neg_one (P := S) rfl
  have hord : X.ord g S.genericPoint = 0 := by
    have h1 : (formDivisor sX σ₀).coeff S =
        X.ord g S.genericPoint + (formDivisor sX σ₁).coeff S := by
      rw [coeff_topFormDivisor, coeff_topFormDivisor, ← hg]
      have h2 := MMP.Spreading.ordForm_smul_formPow hn' S σ₁ hσ₁ hg0 1
      have h3 := MMP.Fourfold.formPow_smul g (σ₁ : ⋀[X.functionField]^(n + 1) Ω[X.functionField⁄ℂ]) 1
      rw [pow_one] at h3
      have h4 : RationalTopForms.toPluriForms sX (g • σ₁) = g • MMP.Fourfold.formPow
          (σ₁ : ⋀[X.functionField]^(n + 1) Ω[X.functionField⁄ℂ]) 1 := h3
      rw [h4, h2]
      simp
    rw [hσ₀K, hKS, hcoeff₁] at h1
    omega
  have hinv : X.ord g⁻¹ S.genericPoint = 0 := by
    have h1 : X.ord (g * g⁻¹) S.genericPoint = X.ord g S.genericPoint + X.ord g⁻¹ S.genericPoint :=
      Scheme.ord_mul hg0 (inv_ne_zero hg0)
    have h2 : X.ord (1 : X.functionField) S.genericPoint = 0 := by
      rw [Scheme.ord_eq_iff S.coheight_genericPoint one_ne_zero, map_one, ofAdd_zero,
        WithZero.coe_one]
    rw [mul_inv_cancel₀ hg0, h2, hord] at h1
    omega
  have hex : ∀ f : X.functionField, f ≠ 0 → X.ord f S.genericPoint = 0 →
      ∃ a : X.presheaf.stalk (S.idealSheaf.subschemeι (genericPoint S.idealSheaf.subscheme)),
        algebraMap _ X.functionField a = f := by
    intro f hf h0
    refine MMP.Threefold.Mori.Helpers.exists_algebraMap_stalk_eq_of_forall_ord_nonneg
      (S.idealSheaf.subschemeι (genericPoint S.idealSheaf.subscheme)) hf (fun Γ hΓ => ?_)
    have hΓ' : S.genericPoint ∈ Γ.support := hΓ
    have hΓS : Γ = S := MMP.Intersection.primeDivisor_eq_of_genericPoint_mem_support hΓ'
    subst hΓS
    exact h0.ge
  obtain ⟨a, ha⟩ := hex g hg0 hord
  obtain ⟨a', ha'⟩ := hex g⁻¹ (inv_ne_zero hg0) hinv
  have hau : IsUnit a := isUnit_iff_exists_inv.mpr ⟨a', IsFractionRing.injective
    (X.presheaf.stalk (S.idealSheaf.subschemeι (genericPoint S.idealSheaf.subscheme)))
    X.functionField
    (by rw [map_mul, ha, ha', mul_inv_cancel₀ hg0, map_one])⟩
  obtain ⟨t, u, x, hmax, hu, hli, hsp, hσ₁eq, hρ₁eq⟩ := hres
  refine ⟨σ₀, (S.idealSheaf.subschemeι.stalkMap
    (genericPoint S.idealSheaf.subscheme)).hom a • ρ₁, hσ₀0, ?_,
    ⟨t, a * u, x, hmax, hau.mul hu, hli, hsp, ?_, ?_⟩, hσ₀K⟩
  · exact smul_ne_zero (hau.map _).ne_zero hρ₁
  · refine hg.symm.trans ((congrArg (g • ·) hσ₁eq).trans ((smul_smul _ _ _).trans ?_))
    congr 1
    rw [map_mul, ha, mul_assoc]
  · refine (congrArg (fun r => (S.idealSheaf.subschemeι.stalkMap
      (genericPoint S.idealSheaf.subscheme)).hom a • r) hρ₁eq).trans
      ((smul_smul _ _ _).trans ?_)
    congr 1
    rw [map_mul]

open Classical in
private theorem coeff_single_add {X : Scheme.{0}} (S P : Mori.PrimeDivisor X) (B : RDivisor X) :
    DivisorWithCoeffs.coeff (Finsupp.single S (1 : ℝ) + B) P =
      (if S = P then 1 else 0) + B.coeff P := by
  change ((Finsupp.single S (1 : ℝ) + B)) P = _
  rw [Finsupp.add_apply, Finsupp.single_apply]
  rfl

/-- If `(X, S + B)` is log smooth with `0 ≤ B`, `coeff_S B = 0` and all coefficients of `B` below
`1`, then `(X, S + B)` is divisorially log terminal. -/
private theorem isDivisoriallyLogTerminal_single_add {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] {S : Mori.PrimeDivisor X} {B : RDivisor X} (hB0 : 0 ≤ B)
    (hlog : IsLogSmooth sX (Finsupp.single S 1 + B)) (hBS : B.coeff S = 0)
    (hB1 : ∀ P, B.coeff P < 1) :
    IsDivisoriallyLogTerminal sX (Finsupp.single S 1 + B) := by
  classical
  have hB0' : ∀ P, 0 ≤ B.coeff P := fun P => hB0 P
  have hbd : IsBoundary (Finsupp.single S (1 : ℝ) + B : RDivisor X) := by
    intro P
    rw [coeff_single_add]
    by_cases h : S = P
    · subst h
      rw [if_pos rfl, hBS]
      norm_num
    · rw [if_neg h]
      exact ⟨by linarith [hB0' P], by linarith [hB1 P]⟩
  have hrd : DivisorWithCoeffs.roundDown (Finsupp.single S (1 : ℝ) + B : RDivisor X) =
      Finsupp.single S 1 := by
    refine Finsupp.ext fun P => ?_
    have h1 := DivisorWithCoeffs.coeff_roundDown (Finsupp.single S (1 : ℝ) + B : RDivisor X) P
    rw [coeff_single_add] at h1
    change DivisorWithCoeffs.coeff _ P = (Finsupp.single S (1 : ℤ)) P
    rw [h1, Finsupp.single_apply]
    by_cases h : S = P
    · subst h
      rw [if_pos rfl, if_pos rfl, hBS]
      norm_num
    · rw [if_neg h, if_neg h]
      simp only [zero_add]
      exact Int.floor_eq_zero_iff.2 ⟨hB0' P, hB1 P⟩
  exact (hlog.isPurelyLogTerminal hbd (Or.inr ⟨S, hrd⟩)).isDivisoriallyLogTerminal

/-- An `ℝ`-divisor supported on `Supp B` is the sum of its coefficients times the components. -/
private theorem sum_support_smul_single {X : Scheme.{0}} (B v : RDivisor X)
    (hv : v.support ⊆ B.support) :
    ∑ P : B.support, v (P : Mori.PrimeDivisor X) •
      (Finsupp.single (P : Mori.PrimeDivisor X) (1 : ℝ) : RDivisor X) = v := by
  classical
  have h1 : ∀ P : B.support, v (P : Mori.PrimeDivisor X) •
      (Finsupp.single (P : Mori.PrimeDivisor X) (1 : ℝ) : RDivisor X) =
        Finsupp.single (P : Mori.PrimeDivisor X) (v (P : Mori.PrimeDivisor X)) := by
    intro P
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  simp only [h1]
  rw [Finset.sum_coe_sort B.support (fun P => Finsupp.single P (v P))]
  conv_rhs => rw [← Finsupp.sum_single v]
  refine (Finset.sum_subset hv ?_).symm
  intro x _ hx
  have : v x = 0 := by simpa using hx
  simp [this]

open Classical in
/-- The set of `ℝ`-divisors `v + c H'` with `v` supported on `Supp B` is contained in a rational
affine subspace. -/
private theorem exists_rationalAffineSubspace_span {X : Scheme.{0}} (B : RDivisor X)
    (H' : Divisor X) :
    ∃ V : Set (RDivisor X), RDivisor.IsRationalAffineSubspace V ∧
      ∀ (v : RDivisor X) (c : ℝ), v.support ⊆ B.support →
        v + c • Divisor.toRDivisor H' ∈ V := by
  let e : Option B.support ≃ Fin (Fintype.card (Option B.support)) := Fintype.equivFin _
  let D : Fin (Fintype.card (Option B.support)) → QDivisor X := fun i =>
    (e.symm i).elim (Divisor.toQDivisor H')
      (fun P => Finsupp.single (P : Mori.PrimeDivisor X) (1 : ℚ))
  refine ⟨Set.range fun t : Fin (Fintype.card (Option B.support)) → ℝ =>
    QDivisor.toRDivisor 0 + ∑ i, t i • QDivisor.toRDivisor (D i), ⟨_, 0, D, rfl⟩, ?_⟩
  intro v c hv
  refine ⟨fun i => (e.symm i).elim c (fun P => v P), ?_⟩
  simp only [map_zero, zero_add]
  rw [← Equiv.sum_comp e]
  simp only [Equiv.symm_apply_apply, D]
  rw [Fintype.sum_option]
  simp only [Option.elim]
  rw [QDivisor.toRDivisor_toQDivisor, add_comm]
  congr 1
  have h1 : ∀ P : B.support, v (P : Mori.PrimeDivisor X) •
      QDivisor.toRDivisor (Finsupp.single (P : Mori.PrimeDivisor X) (1 : ℚ)) =
        v (P : Mori.PrimeDivisor X) •
          (Finsupp.single (P : Mori.PrimeDivisor X) (1 : ℝ) : RDivisor X) := by
    intro P
    ext E
    change v (P : Mori.PrimeDivisor X) *
      ((Finsupp.single (P : Mori.PrimeDivisor X) (1 : ℚ) E : ℚ) : ℝ) =
        v (P : Mori.PrimeDivisor X) * (Finsupp.single (P : Mori.PrimeDivisor X) (1 : ℝ) E)
    by_cases h : (P : Mori.PrimeDivisor X) = E <;> simp [Finsupp.single_apply, h]
  simp only [h1]
  exact sum_support_smul_single B v hv

private theorem isVariety_specComplex :
    AlgebraicGeometry.IsVariety ℂ (𝟙 (Spec (CommRingCat.of ℂ))) :=
  { toIsIntegral := inferInstance, toIsSeparated := inferInstance,
    toLocallyOfFiniteType := inferInstance, toQuasiCompact := inferInstance }

private theorem isProjectiveVariety_specComplex :
    MMP.Mori.IsProjectiveVariety ℂ (𝟙 (Spec (CommRingCat.of ℂ))) :=
  (AlgebraicGeometry.isProjectiveVariety_iff ℂ _).2
    ⟨isVariety_specComplex, MMP.isProjectiveMorphism_of_isClosedImmersion _⟩

private theorem isNormalVariety_specComplex :
    MMP.Mori.IsNormalVariety ℂ (𝟙 (Spec (CommRingCat.of ℂ))) :=
  haveI : IsNormal (Spec (.of ℂ)) := AlgebraicGeometry.isNormal_spec_of_isIntegrallyClosed ℂ
  ⟨isVariety_specComplex, inferInstance⟩

private theorem exists_pos_le_forall_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) (c : ℝ) (hc : 0 < c) :
    ∃ α : ℝ, 0 < α ∧ α ≤ c ∧ ∀ i ∈ s, α ≤ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨c, hc, le_rfl, by simp⟩
  | insert a s ha ih =>
    obtain ⟨α, hα, hαc, h⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine ⟨min α (f a), lt_min hα (hf a (Finset.mem_insert_self a s)),
      (min_le_left _ _).trans hαc, ?_⟩
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h i hi)

private theorem abs_coeff_le_supNorm {X : Scheme.{0}} (v : RDivisor X) (P : Mori.PrimeDivisor X) :
    |v.coeff P| ≤ DivisorWithCoeffs.supNorm v := by
  unfold DivisorWithCoeffs.supNorm
  by_cases hP : P ∈ v.support
  · have h := Finset.le_sup (f := fun P => ‖v.coeff P‖₊) hP
    have h2 := NNReal.coe_le_coe.mpr h
    simpa [Real.norm_eq_abs] using h2
  · have h0 : v.coeff P = 0 := by
      have : v P = 0 := by simpa using hP
      exact this
    rw [h0, abs_zero]
    exact NNReal.coe_nonneg _

private instance uncountable_complex : Uncountable ℂ := Complex.ofReal_injective.uncountable

/-- A very general member of the class of an ample `ℚ`-divisor `A₀`, lying in a given set `𝒢`
which contains a very general member, with `A' + Z₀` snc. -/
private theorem exists_member {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [IsIntegral X] (hX : Mori.IsProjectiveVariety ℂ sX)
    (hsm : IsSmoothScheme sX) {Z₀ : Divisor X} (hS : Z₀ = 0 ∨ IsSNCDivisor sX Z₀)
    {A₀ : QDivisor X} (hA₀ : IsRelativelyAmple sX A₀.toRDivisor) {𝒢 : Set (QDivisor X)}
    (h𝒢 : ContainsVeryGeneralMember sX A₀ 𝒢) :
    ∃ A : QDivisor X, A ∈ 𝒢 ∧ ∃ (m : ℕ) (A' : Divisor X), 2 ≤ m ∧
      A = (m : ℚ)⁻¹ • Divisor.toQDivisor A' ∧ MMP.Intersection.IsReducedEffective A' ∧
      Disjoint A'.support Z₀.support ∧ IsSNCDivisor sX (A' + Z₀) ∧
      IsRelativelyAmple sX A.toRDivisor ∧ A.toRDivisor.QLinearlyEquivalent A₀.toRDivisor := by
  classical
  let 𝒢₁ : Set (QDivisor X) := {A : QDivisor X | ∃ m : ℕ, 2 ≤ m ∧ ∃ A' : Divisor X,
        A = (m : ℚ)⁻¹ • Divisor.toQDivisor A' ∧ MMP.Intersection.IsReducedEffective A' ∧
          Disjoint A'.support Z₀.support ∧ IsSNCDivisor sX (A' + Z₀)}
  have h1 : ContainsVeryGeneralMember sX A₀ 𝒢₁ :=
    containsVeryGeneralMember_isSNCDivisor_add sX hX hsm hS A₀
  have h12 := containsVeryGeneralMember_iInter sX (A₀ := A₀) (ι := Bool)
    (𝒢 := fun b => cond b 𝒢₁ 𝒢) (fun b => by cases b; exact h𝒢; exact h1)
  obtain ⟨A, hA𝒢, -, -, -, -, -, -, -, -, -, hAamp, hAq⟩ :=
    ContainsVeryGeneralMember.exists_mem_isRelativelyAmple hX hA₀ h12
  obtain ⟨m, hm, A', hAe, hred, hdisj, hsnc⟩ := Set.mem_iInter.1 hA𝒢 true
  exact ⟨A, Set.mem_iInter.1 hA𝒢 false, m, A', hm, hAe, hred, hdisj, hsnc, hAamp, hAq⟩

/-- A very general member of the class of an ample `ℚ`-divisor `A₀`, with `A' + Z₀` snc. -/
private theorem exists_member_snc {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [IsIntegral X]
    (hX : Mori.IsProjectiveVariety ℂ sX) (hsm : IsSmoothScheme sX) {Z₀ : Divisor X}
    (hS : Z₀ = 0 ∨ IsSNCDivisor sX Z₀) {A₀ : QDivisor X}
    (hA₀ : IsRelativelyAmple sX A₀.toRDivisor) :
    ∃ A : QDivisor X, ∃ (m : ℕ) (A' : Divisor X), 2 ≤ m ∧
      A = (m : ℚ)⁻¹ • Divisor.toQDivisor A' ∧ MMP.Intersection.IsReducedEffective A' ∧
      Disjoint A'.support Z₀.support ∧ IsSNCDivisor sX (A' + Z₀) ∧
      IsRelativelyAmple sX A.toRDivisor ∧ A.toRDivisor.QLinearlyEquivalent A₀.toRDivisor := by
  obtain ⟨A, hA𝒢, -, -, -, -, -, -, -, -, -, hAamp, hAq⟩ :=
    ContainsVeryGeneralMember.exists_mem_isRelativelyAmple hX hA₀
      (containsVeryGeneralMember_isSNCDivisor_add sX hX hsm hS A₀)
  obtain ⟨m, hm, A', hAe, hred, hdisj, hsnc⟩ := hA𝒢
  exact ⟨A, m, A', hm, hAe, hred, hdisj, hsnc, hAamp, hAq⟩

/-- For an ample `H` there is `α ∈ (0, 1]` below every `b_k` and `1 - b_k` such that `H + v` is
ample for every `v` supported on `Supp B` of sup norm below `α`. -/
private theorem exists_alpha {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX]
    [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    (hX : Mori.IsProjectiveVariety ℂ sX) {B : RDivisor X} (hB0 : 0 ≤ B)
    (hB1 : ∀ P, B.coeff P < 1) {H : QDivisor X} (hH : IsRelativelyAmple sX H.toRDivisor) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ (∀ P, B.coeff P ≠ 0 → α ≤ B.coeff P ∧ α ≤ 1 - B.coeff P) ∧
      ∀ v : RDivisor X, v.support ⊆ B.support → DivisorWithCoeffs.supNorm v < α →
        IsRelativelyAmple sX (H.toRDivisor + v) := by
  classical
  haveI hXv : AlgebraicGeometry.IsVariety ℂ sX := inferInstance
  haveI : IsIntegral X := hXv.toIsIntegral
  haveI : LocallyOfFiniteType sX := hXv.toLocallyOfFiniteType
  have hXn : IsNormalVariety ℂ sX := ⟨hXv, inferInstance⟩
  have hGP : IsGrothendieckProjective sX := (isProjectiveVariety_iff_isProjective ℂ sX).mp hX
  haveI : IsProper sX := hGP.isProper
  have hcart : ∀ D : Divisor X, D.IsCartier :=
    (Divisor.cartier_weil_dictionary_of_isSmoothVariety ℂ sX).1
  have hCC : ∀ G : RDivisor X, IsCartierCombination G := fun G =>
    Helpers_lem_bsl_snc_terminal.isCartierCombination_of_forall_isCartier hcart G
  obtain ⟨δ, hδ, hamp⟩ := exists_pos_isRelativelyAmple_add_sum_smul ℂ sX (𝟙 (Spec (.of ℂ)))
    hXn isNormalVariety_specComplex sX (Category.comp_id sX) hH (ι := B.support)
    (fun P => Finsupp.single (P : Mori.PrimeDivisor X) (1 : ℝ)) (fun P => hCC _)
  have hpos : ∀ P ∈ B.support, 0 < min (B.coeff P) (1 - B.coeff P) := by
    intro P hP
    have hne : B.coeff P ≠ 0 := Finsupp.mem_support_iff.mp hP
    exact lt_min (lt_of_le_of_ne (hB0 P) (Ne.symm hne)) (by linarith [hB1 P])
  obtain ⟨α, hα, hαc, hαf⟩ := exists_pos_le_forall_finset B.support
    (fun P => min (B.coeff P) (1 - B.coeff P)) hpos (min δ 1) (lt_min hδ one_pos)
  refine ⟨α, hα, hαc.trans (min_le_right _ _), fun P hP => ?_, fun v hv hvα => ?_⟩
  · have := hαf P (Finsupp.mem_support_iff.mpr hP)
    exact ⟨this.trans (min_le_left _ _), this.trans (min_le_right _ _)⟩
  · have hb : ∀ P : B.support, |(fun P : B.support => v (P : Mori.PrimeDivisor X)) P| < δ :=
      fun P => lt_of_le_of_lt (abs_coeff_le_supNorm v P)
        (hvα.trans_le (hαc.trans (min_le_left _ _)))
    have := hamp (fun P : B.support => v (P : Mori.PrimeDivisor X)) hb
    rwa [sum_support_smul_single B v hv] at this

private theorem notMem_support_reducedDivisor_single_add {X : Scheme.{0}}
    {S P : Mori.PrimeDivisor X} {B : RDivisor X} (hB0 : 0 ≤ B)
    (h : P ∉ (MMP.Intersection.reducedDivisor (Finsupp.single S (1 : ℝ) + B)).support) :
    P ≠ S ∧ B.coeff P = 0 := by
  classical
  have h' : P ∉ (Finsupp.single S (1 : ℝ) + B).support := by
    simpa [MMP.Intersection.reducedDivisor, MMP.Intersection.support_reducedDivisorOf] using h
  have h0 : DivisorWithCoeffs.coeff (Finsupp.single S (1 : ℝ) + B) P = 0 :=
    Finsupp.notMem_support_iff.mp h'
  rw [coeff_single_add] at h0
  have h1 : 0 ≤ B.coeff P := hB0 P
  by_cases hSP : S = P
  · rw [if_pos hSP] at h0
    linarith
  · rw [if_neg hSP] at h0
    exact ⟨fun hh => hSP hh.symm, by linarith⟩

private theorem coeff_eq_zero_of_notMem_support_add {X : Scheme.{0}} {H' R : Divisor X}
    (hH : MMP.Intersection.IsReducedEffective H') (hR : MMP.Intersection.IsReducedEffective R)
    {P : Mori.PrimeDivisor X} (h : P ∉ (H' + R).support) : H'.coeff P = 0 ∧ R.coeff P = 0 := by
  have h0 : (H' + R) P = 0 := Finsupp.notMem_support_iff.mp h
  rw [Finsupp.add_apply] at h0
  have h1 : H' P = 0 ∨ H' P = 1 := hH P
  have h2 : R P = 0 ∨ R P = 1 := hR P
  change H' P = 0 ∧ R P = 0
  omega

/-- **Plt data exist.** If special finiteness holds in dimension `n + 1`, then for a smooth
projective complex variety `X` of dimension `n + 1` with canonical divisor `K`, a prime divisor `S`
with `coeff_S K = -1`, an `ℝ`-divisor `B ≥ 0` with `(X, S + B)` log smooth, `coeff_S B = 0` and all
coefficients of `B` below `1`, and an ample `ℚ`-divisor `A₀` with `K + S + A₀ + B` pseudo-effective
and `σ_S(K + S + A₀ + B) = 0`, there is a plt datum for `(X, S, B, A₀)`. -/
@[mmp "lem_bnv_plt_datum_exists"]
public theorem nonempty_nonvanishingPltDatum {n : ℕ} (hB : SpecialFiniteness (n + 1))
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X]
    [CompactSpace X] [IsNormal X] (hX : Mori.IsProjectiveVariety ℂ sX) {K : Divisor X}
    (hK : K.IsCanonicalDivisor sX (n + 1)) {S : Mori.PrimeDivisor X} (hKS : K.coeff S = -1)
    {B : RDivisor X} (hB0 : 0 ≤ B) (hlog : IsLogSmooth sX (Finsupp.single S 1 + B)) (hBS : B.coeff S = 0)
    (hB1 : ∀ P, B.coeff P < 1) {A₀ : QDivisor X} (hA₀ : IsRelativelyAmple sX A₀.toRDivisor)
    (hpsef :
      (Divisor.toRDivisor K + Finsupp.single S 1 + A₀.toRDivisor + B).IsPseudoEffectiveOver sX)
    (hσ : (DivisorOver.ofPrimeDivisor ℂ
      (⟨inferInstance, inferInstance⟩ : Mori.IsNormalVariety ℂ sX) S).sigma
        (Divisor.toRDivisor K + Finsupp.single S 1 + A₀.toRDivisor + B) = 0) :
    Nonempty (NonvanishingPltDatum sX n K S B A₀) := by
  classical
  haveI hXv : AlgebraicGeometry.IsVariety ℂ sX := inferInstance
  haveI : IsIntegral X := hXv.toIsIntegral
  haveI : LocallyOfFiniteType sX := hXv.toLocallyOfFiniteType
  have hXn : IsNormalVariety ℂ sX := ⟨hXv, inferInstance⟩
  have hn' : topologicalKrullDim X = ((n + 1 : ℕ) : WithBot ℕ∞) := hK.topologicalKrullDim_eq
  have hGP : IsGrothendieckProjective sX := (isProjectiveVariety_iff_isProjective ℂ sX).mp hX
  have hcart : ∀ D : Divisor X, D.IsCartier :=
    (Divisor.cartier_weil_dictionary_of_isSmoothVariety ℂ sX).1
  have hQ : Fourfold.IsQFactorial sX := ⟨hXn, fun D => ⟨1, one_pos, by simpa using hcart D⟩⟩
  have hsm : IsSmoothScheme sX := hlog.isSmoothScheme
  obtain ⟨σ, ρ, hσ0, hρ0, hres, hσK⟩ := exists_residue_formDivisor hK hKS
  have hRsnc : IsSNCDivisor sX (MMP.Intersection.reducedDivisor
      (Finsupp.single S (1 : ℝ) + B)) := hlog.isSNCDivisor
  obtain ⟨H, h, H', hh, hHe, hH'red, hHdisj, hHsnc, hHamp, -⟩ :=
    exists_member_snc hX hsm (Or.inr hRsnc) hA₀
  obtain ⟨α, hα0, hα1, hαB, hαH⟩ := exists_alpha hX hB0 hB1 hHamp
  obtain ⟨V, hV, hVmem⟩ := exists_rationalAffineSubspace_span B H'
  have hfin := hpsef.finite_setOf_sigma_pos
  have hdlt := isDivisoriallyLogTerminal_single_add hB0 hlog hBS hB1
  have hdltS : ∑ P ∈ ({S} : Finset (Mori.PrimeDivisor X)), Finsupp.single P (1 : ℝ) ≤
      Finsupp.single S 1 + B := by
    rw [Finset.sum_singleton]
    exact le_add_of_nonneg_right hB0
  have hgen := hB (Spec (.of ℂ)) (𝟙 _) isProjectiveVariety_specComplex
    isNormalVariety_specComplex X sX hQ hn' sX hGP (Category.comp_id sX) V hV {S}
    (Finsupp.single S 1 + B) hdlt hdltS hfin.toFinset
  obtain ⟨A, hA𝒜, m, A', hm, hAe, hAred, hAdisj, hAsnc, hAamp, hAq⟩ :=
    exists_member hX hsm (Or.inr hHsnc) hA₀ (hgen.containsVeryGeneralMember A₀)
  obtain ⟨N, Y, πY, φ, hφ, hmain⟩ := hA𝒜
  have hRred : MMP.Intersection.IsReducedEffective (MMP.Intersection.reducedDivisor
      (Finsupp.single S (1 : ℝ) + B)) := hRsnc.1
  refine ⟨{
    isProjectiveVariety := hX, isCanonicalDivisor := hK, nonneg := hB0, isLogSmooth := hlog,
    coeff_self := hBS, coeff_lt_one := hB1, isRelativelyAmple_A₀ := hA₀,
    isPseudoEffectiveOver := hpsef, sigma_eq_zero := hσ, σ := σ, ρ := ρ, σ_ne_zero := hσ0,
    ρ_ne_zero := hρ0, isTopFormResidue := hres, formDivisor_eq := hσK, h := h, H' := H',
    H := H, two_le_h := hh, H_eq := hHe, coeff_H' := hH'red, isRelativelyAmple_H := hHamp,
    ne_and_coeff_eq_zero_of_coeff_H' := ?_, isSNCDivisor_H' := hHsnc, α := α, α_pos := hα0,
    α_le_one := hα1, α_le_coeff := hαB, isRelativelyAmple_H_add := hαH, a := m, A' := A',
    A := A, two_le_a := hm, A_eq := hAe, coeff_A' := hAred, isRelativelyAmple_A := hAamp,
    qLinearlyEquivalent := hAq, ne_and_coeff_eq_zero_of_coeff_A' := ?_,
    isSNCDivisor_A' := ?_, l := N, Y := Y, sY := πY, φ := φ,
    isBirationalContractionOver := fun i => (hφ i).1,
    isNormalVariety := fun i => by simpa using (hφ i).2, exists_iso := ?_ }⟩
  · intro P hP
    have hPs : P ∈ H'.support := Finsupp.mem_support_iff.mpr hP
    exact notMem_support_reducedDivisor_single_add hB0 (Finset.disjoint_left.mp hHdisj hPs)
  · intro P hP
    have hPs : P ∈ A'.support := Finsupp.mem_support_iff.mpr hP
    have h1 := coeff_eq_zero_of_notMem_support_add hH'red hRred
      (Finset.disjoint_left.mp hAdisj hPs)
    have h2 : P ∉ (MMP.Intersection.reducedDivisor (Finsupp.single S (1 : ℝ) + B)).support := by
      intro hh'
      exact (Finsupp.mem_support_iff.mp hh') h1.2
    obtain ⟨h3, h4⟩ := notMem_support_reducedDivisor_single_add hB0 h2
    exact ⟨h3, h4, h1.1⟩
  · rwa [add_assoc]
  · intro Z sZ _ _ ψ B'' hQZ hB''V hB''0 hwlcm hexc hne
    obtain ⟨v, c, hv, hB''eq⟩ := hB''V
    have hmem : B'' ∈ V := hB''eq ▸ hVmem v c hv
    have := hmain Z sZ sZ ψ K B'' (Category.comp_id sZ) hQZ hmem hB''0
      (by rw [Finset.sum_singleton]; exact hwlcm)
      (fun P hP => hfin.mem_toFinset.mpr (hexc P hP)) ⟨S, Finset.mem_singleton_self S, hne⟩
    simpa only [Finset.sum_singleton] using this

end MMP.BCHM

end
