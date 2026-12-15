module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.SpecialFiniteness.PltDatum
public import MMP.AlgebraicGeometry.MMP.SpecialFiniteness.TerminalDatum
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program
public import MMP.AlgebraicGeometry.MMP.SpecialFiniteness.GeneralAmpleNearPullback
public import MMP.AlgebraicGeometry.MMP.SpecialFiniteness.CrepantBoundaryPositivePart
public import MMP.AlgebraicGeometry.MMP.SpecialFiniteness.LcModelPullbackResolution
public import MMP.AlgebraicGeometry.MMP.SpecialFiniteness.TerminalSncPerturbation
public import MMP.AlgebraicGeometry.Singularities.Plt.RationalBoundaryDiscrepancy
public import MMP.AlgebraicGeometry.Divisor.QFactorialRCartier
public import MMP.AlgebraicGeometry.Singularities.LogSmoothLc
public import MMP.AlgebraicGeometry.Singularities.Snc.SupportSubset
public import MMP.AlgebraicGeometry.MMP.SpecialFiniteness.AntiAmpleContainsExceptional
public import MMP.AlgebraicGeometry.Singularities.Terminal.SncTerminalCoefficients
public import MMP.AlgebraicGeometry.Singularities.Terminal.SncTerminalCriterion
public import MMP.AlgebraicGeometry.Singularities.CrepantBoundary.LogPullbackUnique
public import MMP.AlgebraicGeometry.Singularities.CrepantBoundary.StrictTransform
public import MMP.AlgebraicGeometry.Morphisms.Birational.NoncontractedStrictTransform
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardComp
public import MMP.AlgebraicGeometry.Divisor.Birational.StrictTransform
public import MMP.AlgebraicGeometry.Morphisms.ProjectiveEmbeddingProductBase
public import MMP.AlgebraicGeometry.Singularities.PltTerminalRestriction
public import MMP.AlgebraicGeometry.Singularities.LogCanonicalOneResolution
public import MMP.AlgebraicGeometry.Morphisms.Birational.ExceptionalAntiampleDivisor
public import MMP.AlgebraicGeometry.Singularities.LogResolution.MoriComparison

/-!
# A plt datum gives a terminal datum on a log resolution

Let `U` be a normal projective variety, `π : X ⟶ U` a projective morphism from a `ℚ`-factorial
normal variety, `T` a prime divisor of `X`, `𝔉` a set of prime divisors of `X` and
`(φ_i : X ⤏ Y_i)_{i ≥ 1}` a sequence of birational maps over `U` whose exceptional prime divisors
are exactly the elements of `𝔉`. If `(A, Σ, Δ⁺, β, I, (Θ_i)_{i ∈ I})` is a plt datum of `(φ_i)`
along `T`, then `(φ_i)_{i ∈ I}` has a terminal datum along `T`: there are a projective birational
morphism `f : X' ⟶ X` from a smooth variety and `(a, H', Δ'⁺, β', (Θ'_i)_{i ∈ I})` on `X'` such
that the restricted boundary `(Δ'⁺ - T')|_{T'}` on the strict transform `T'` of `T` is terminal and
`φ_i ∘ f` is a log canonical model of `K_{X'} + Θ'_i` over `U` for every `i ∈ I`.

The morphism `f` is a log resolution of `(X, Δ⁺)` on which the restriction of the log pull-back
boundary to `T'` is terminal; `Θ'_i` is the boundary part of the log pull-back of `Θ_i - A`, plus a
small multiple of an `f`-anti-ample exceptional divisor and a general ample divisor `A' = aH'`
`ℚ`-linearly equivalent over `U` to the difference with `f^* A`.

## Main results

* `BCHM.IsPltDatum.exists_isTerminalDatum`: a plt datum of `(φ_i)` along `T` yields a terminal
  datum of `(φ_i)_{i ∈ I}` along `T`.

## Implementation notes

The varieties are schemes over an algebraically closed field `k` of characteristic zero, in
universe `0`; [BCHM] works over `ℂ`. The structure morphism of `X'` is `f ≫ s_X`.

A prime divisor `P` of `X` is `φ_i`-exceptional when its birational transform `(φ_i)_* P`
vanishes. The exceptional set is only required to be `𝔉` for the indices `i ∈ I`, the only ones
the conclusion involves; for those indices the birationality of `φ_i` over `U` and the projectivity
of `π` are part of the log canonical model condition of the plt datum, and so they are not separate
hypotheses. The finiteness of `𝔉` is not needed.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.IsPltDatum

open MMP.Mori

section Aux

/-- A plt `ℚ`-boundary with `⌊Δ⌋ = T` is `T + B` for an effective `B` with coefficient `0` at `T`
and all coefficients below one. -/
private theorem exists_boundary_split {k : Type} [Field k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] {Δ : QDivisor X} (hΔ : IsPurelyLogTerminal sX (QDivisor.toRDivisor Δ))
    {T : Mori.PrimeDivisor X} (hround : Δ.roundDown = Finsupp.single T 1) :
    ∃ B : QDivisor X, Finsupp.single T 1 + B = Δ ∧ 0 ≤ B ∧ B.coeff T = 0 ∧ ∀ P, B.coeff P < 1 := by
  classical
  refine ⟨Δ - Finsupp.single T 1, add_sub_cancel _ _, ?_⟩
  have hbd := hΔ.isBoundary
  have hcoeffΔ : ∀ P, (QDivisor.toRDivisor Δ).coeff P = (Δ.coeff P : ℝ) := fun P =>
    QDivisor.coeff_toRDivisor Δ P
  have hfl : ∀ P, ⌊Δ.coeff P⌋ = if P = T then 1 else 0 := by
    intro P
    have := congrArg (fun D : Divisor X => D.coeff P) hround
    simp only [DivisorWithCoeffs.coeff_roundDown] at this
    rw [this]
    simp [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply, eq_comm]
  have hBc : ∀ P, (Δ - Finsupp.single T 1 : QDivisor X).coeff P =
      Δ.coeff P - (if P = T then 1 else 0) := by
    intro P
    simp [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply, eq_comm]
  have hBT : (Δ - Finsupp.single T 1 : QDivisor X).coeff T = 0 := by
    have h1 := hfl T
    have h2 := hbd T
    rw [hcoeffΔ] at h2
    simp only [if_true] at h1
    have h4 : (1 : ℚ) ≤ Δ.coeff T := by
      have := (Int.floor_eq_iff.mp h1).1
      simpa using this
    have h5 : (1 : ℝ) ≤ (Δ.coeff T : ℝ) := by exact_mod_cast h4
    rw [hBc]
    simp only [if_true]
    have h6 : (Δ.coeff T : ℝ) = 1 := le_antisymm h2.2 h5
    have h7 : Δ.coeff T = 1 := by exact_mod_cast h6
    rw [h7]; norm_num
  refine ⟨?_, hBT, ?_⟩
  · intro P
    have h2 := hbd P
    rw [hcoeffΔ] at h2
    show (0 : ℚ) ≤ (Δ - Finsupp.single T 1 : QDivisor X).coeff P
    by_cases hPS : P = T
    · subst hPS
      rw [hBT]
    · rw [hBc, if_neg hPS]
      have h3 : (0 : ℚ) ≤ Δ.coeff P := by exact_mod_cast h2.1
      linarith
  · intro P
    by_cases hPS : P = T
    · subst hPS
      rw [hBT]; exact one_pos
    · have h1 := hfl P
      simp only [hPS, if_false] at h1
      have h4 : Δ.coeff P < 1 := by
        have := (Int.floor_eq_iff.mp h1).2
        simpa using this
      rw [hBc, if_neg hPS]
      have h2 := hbd P
      rw [hcoeffΔ] at h2
      have h3 : (0 : ℚ) ≤ Δ.coeff P := by exact_mod_cast h2.1
      linarith

/-- Exceptionality of a prime divisor for the rational map of a morphism is the notion of
exceptionality over `X`. -/
private theorem isExceptionalPrimeDivisor_iff_isExceptional {k : Type} [Field k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    (hX : IsNormalVariety k sX) {f : Y ⟶ X} [IsProper f] (hY : IsNormalVariety k (f ≫ sX))
    (hf : IsBirationalMorphism f) (E : Mori.PrimeDivisor Y) :
    Flips.IsExceptionalPrimeDivisor sX f E ↔
      RationalMap.IsExceptional (X := Y) f.toRationalMap E := by
  rw [Helpers_lem_bqp_exceptional_contracted.isExceptionalPrimeDivisor_iff_two_le_coheight hX hY hf E]
  exact (DivisorOver.isExceptional_iff_two_le_coheight hX (⟨Y, f, hY, hf, E⟩ : DivisorOver k sX)).symm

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

/-- If `M = m • (K + B)` with `m > 0`, then `K + B = (1 / m) • M` as `ℝ`-divisors. -/
private theorem toRDivisor_add_eq_one_div_smul' {X : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] {K M : Divisor X} {B : QDivisor X} {m : ℕ}
    (hm : 0 < m) (hM : Divisor.toQDivisor M = (m : ℤ) • (Divisor.toQDivisor K + B)) :
    Divisor.toRDivisor K + QDivisor.toRDivisor B =
      ∑ _j : Fin 1, (1 / (m : ℝ)) • Divisor.toRDivisor M := by
  ext Γ
  have hMΓ : (M.coeff Γ : ℚ) = m * (K.coeff Γ + B.coeff Γ) := by
    simpa [mul_add] using congrArg (fun G : QDivisor X => G.coeff Γ) hM
  replace hMΓ : (M.coeff Γ : ℝ) = m * (K.coeff Γ + B.coeff Γ) := by exact_mod_cast hMΓ
  rw [Flips.coeff_sum_smul_toRDivisor, DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor,
    QDivisor.coeff_toRDivisor, Fin.sum_univ_one, hMΓ]
  field_simp

/-- The crepant boundary of the discrepancy formalism computes the `ℝ`-Cartier pull-back. -/
private theorem isRCartierPullback_of_isCrepantBoundary {k : Type} [Field k] [PerfectField k]
    {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] {Δ : QDivisor X} {n : ℕ} {K : Divisor X}
    (hP : Mori.IsPair sX Δ) (hK : K.IsCanonicalDivisor sX n)
    (hKQ : (Divisor.toQDivisor K + Δ).IsQCartier)
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    {f : Y ⟶ X} [IsDominant f] [LocallyOfFiniteType (f ≫ sX)]
    (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f)
    {KY : Divisor Y} (hKY : KY.IsCanonicalDivisor (f ≫ sX) n)
    {ω : RationalPluriForms sX n 1} (hω0 : ω ≠ 0) (hωK : divisorOfForm ω = K)
    (hωKY : divisorOfForm (pullbackRationalPluriForms sX f ω) = KY)
    {ΔY : QDivisor Y} (hΔY : IsCrepantBoundary sX n K Δ f hY hf ΔY) :
    Flips.IsRCartierPullback f (Divisor.toRDivisor K + QDivisor.toRDivisor Δ)
      (Divisor.toRDivisor KY + QDivisor.toRDivisor ΔY) := by
  obtain ⟨hpb, -, -⟩ := hP.isPullback_of_isCrepantBoundary f hY hf hK hKY
    (Or.inl ⟨ω, hω0, hωK, hωKY⟩) hΔY
  obtain ⟨m₁, hm₁, D₁, hD₁, hD₁c⟩ := hKQ.exists_pos
  obtain ⟨D₁Y, hD₁Y, hD₁Yc, hB₁, hD₁pb⟩ := hpb m₁ hm₁ D₁ hD₁ hD₁c
  refine ⟨1, fun _ => 1 / (m₁ : ℝ), fun _ => D₁, fun _ => D₁Y, fun _ => hD₁c,
    toRDivisor_add_eq_one_div_smul' hm₁ hD₁, fun _ => ⟨hB₁, hD₁pb⟩,
    (toRDivisor_add_eq_one_div_smul' hm₁ hD₁Y)⟩

/-- A crepant boundary exists as soon as `div_X(σ) + Δ` is `ℝ`-Cartier. -/
private theorem exists_isCrepantBoundaryWith_aux {k : Type} [Field k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    (f : Y ⟶ X) [IsDominant f] [LocallyOfFiniteType (f ≫ sX)] {n : ℕ}
    {σ : RationalTopForms sX n} (hn : topologicalKrullDim X = n) (hσ : σ ≠ 0) {Δ : RDivisor X}
    (hΔ : Flips.IsCartierCombination (Divisor.toRDivisor (formDivisor sX σ) + Δ)) :
    ∃ ΔY : RDivisor Y, Flips.IsCrepantBoundaryWith sX f σ Δ ΔY := by
  classical
  obtain ⟨m, r, L, hL, hD⟩ := hΔ
  have hgen : ∀ i (Z : irreducibleComponents Y), f (componentGenericPoint Y Z) ∉ (L i).supp :=
    fun i Z => Flips.map_componentGenericPoint_notMem_supp_of_isDominant f (L i) Z
  choose L' hL' using fun i => (hL i).exists_isPullback (f := f) (hgen i)
  refine ⟨∑ i, r i • Divisor.toRDivisor (L' i) -
    Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f (σ.toPluriForms sX))),
    hn, hσ, ?_⟩
  rw [add_sub_cancel]
  exact ⟨m, r, L, L', hL, hD, fun i => ⟨hgen i, hL' i⟩, rfl⟩

/-- The `ℝ`-divisor of the integral divisor `E` is `E`. -/
private theorem toRDivisor_single' {X : Scheme.{0}} [IsLocallyNoetherian X] [IsNormal X]
    (E : Mori.PrimeDivisor X) :
    Divisor.toRDivisor (Finsupp.single E (1 : ℤ)) = (Finsupp.single E (1 : ℝ) : RDivisor X) := by
  ext F
  rw [Divisor.coeff_toRDivisor]
  by_cases h : E = F
  · subst h
    simp [DivisorWithCoeffs.coeff_single_self]
  · simp [DivisorWithCoeffs.coeff_single_of_ne h]

/-- **Restriction of a combination of components to a smooth prime divisor.** -/
private theorem exists_isRestriction_coeff {k : Type} [Field k] [PerfectField k]
    {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of k)} [IsSmoothVariety k sY]
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [IsIntegral Y]
    (Q : Mori.PrimeDivisor Y) [Smooth (Q.idealSheaf.subschemeι ≫ sY)]
    [IsLocallyNoetherian Q.idealSheaf.subscheme] [IsNormal Q.idealSheaf.subscheme]
    [IsIntegral Q.idealSheaf.subscheme] [CompactSpace Q.idealSheaf.subscheme]
    (A : RDivisor Y) (s : Finset (Mori.PrimeDivisor Y)) (hQs : Q ∉ s) (hA : A.support ⊆ s) :
    ∃ Ψ : RDivisor Q.idealSheaf.subscheme, A.IsRestriction Q.idealSheaf.subschemeι Q Ψ ∧
      ∀ R : Mori.PrimeDivisor Q.idealSheaf.subscheme, Ψ.coeff R =
        ∑ E ∈ s, (E.intersectionLength Q.idealSheaf.subschemeι R : ℝ) * A.coeff E := by
  classical
  haveI : AlgebraicGeometry.IsNoetherian Y := {}
  set ι := Q.idealSheaf.subschemeι
  have hP : Set.range ι.base = (Q.support : Set Y) := Q.idealSheaf.range_subschemeι
  have hsm : IsSmoothScheme sY := (isSmoothScheme_iff sY).mpr inferInstance
  have hsingle : ∀ E ∈ s, ∃ G : RDivisor Q.idealSheaf.subscheme,
      RDivisor.IsRestriction ι Q (Finsupp.single E (1 : ℝ) : RDivisor Y) G ∧
        ∀ R, G.coeff R = (E.intersectionLength ι R : ℝ) := by
    intro E hE
    have hEQ : E ≠ Q := fun h => hQs (h ▸ hE)
    set B : Divisor Y := Finsupp.single E 1 with hB
    have hBQ : B.coeff Q = 0 := by
      rw [hB, DivisorWithCoeffs.coeff_single_of_ne hEQ]
    obtain ⟨hBB, hpb⟩ := Divisor.isPullback_restrictPrimeDivisor k sY Q B hBQ
    have hc := MMP.Fourfold.isCartier_of_isSmoothScheme hsm B
    have hres := (Divisor.IsPullback.isRestriction_toRDivisor_iff hP hc hpb
      (Divisor.toRDivisor (B.restrictPrimeDivisor Q))).mpr rfl
    refine ⟨Divisor.toRDivisor (B.restrictPrimeDivisor Q), ?_, ?_⟩
    · rw [hB, toRDivisor_single'] at hres
      exact hres
    · intro R
      rw [Divisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_restrictPrimeDivisor B Q hBQ R]
      simp [hB, Finsupp.sum_single_index]
      rfl
  have hkey : ∀ s' : Finset (Mori.PrimeDivisor Y), s' ⊆ s →
      ∃ Ψ : RDivisor Q.idealSheaf.subscheme,
        RDivisor.IsRestriction ι Q (∑ E ∈ s', A.coeff E • (Finsupp.single E (1 : ℝ) : RDivisor Y))
          Ψ ∧
        ∀ R, Ψ.coeff R = ∑ E ∈ s', (E.intersectionLength ι R : ℝ) * A.coeff E := by
    intro s'
    induction s' using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨0, ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0, by simp, fun i => i.elim0, by simp⟩, fun R => by simp⟩
    | insert E s' hE ih =>
      intro hsub
      obtain ⟨G, hG, hGc⟩ := hsingle E (hsub (Finset.mem_insert_self _ _))
      obtain ⟨Ψ', hΨ', hΨc⟩ := ih (fun x hx => hsub (Finset.mem_insert_of_mem hx))
      refine ⟨A.coeff E • G + (1 : ℝ) • Ψ', ?_, fun R => ?_⟩
      · have := RDivisor.IsRestriction.smul_add_smul hG hΨ' (A.coeff E) 1
        rw [Finset.sum_insert hE]
        simpa only [one_smul] using this
      · rw [Finset.sum_insert hE, one_smul]
        change (A.coeff E • G + Ψ').coeff R = _
        simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul, hGc, hΨc, smul_eq_mul]
        ring
  obtain ⟨Ψ, hΨ, hΨc⟩ := hkey s subset_rfl
  have hAeq : A = ∑ E ∈ s, A.coeff E • (Finsupp.single E (1 : ℝ) : RDivisor Y) := by
    ext E'
    change A E' = (∑ E ∈ s, A.coeff E • (Finsupp.single E (1 : ℝ) : RDivisor Y)) E'
    rw [Finsupp.finset_sum_apply]
    simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' s E' (fun x => DivisorWithCoeffs.coeff A x)]
    by_cases hE' : E' ∈ s
    · rw [if_pos hE']; rfl
    · have : A E' = 0 := Finsupp.notMem_support_iff.mp fun h => hE' (hA h)
      rw [if_neg hE']; exact this
  exact ⟨Ψ, hAeq ▸ hΨ, hΨc⟩

/-- The restriction of a `ℚ`-divisor to a smooth prime divisor which is not one of its components
is the `ℝ`-divisor of its restriction `restrictPrimeDivisor`. -/
private theorem isRestriction_toRDivisor_restrictPrimeDivisor {k : Type} [Field k]
    [PerfectField k] {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of k)} [IsSmoothVariety k sY]
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [IsIntegral Y]
    (Q : Mori.PrimeDivisor Y) [Smooth (Q.idealSheaf.subschemeι ≫ sY)]
    [IsLocallyNoetherian Q.idealSheaf.subscheme] [IsNormal Q.idealSheaf.subscheme]
    [IsIntegral Q.idealSheaf.subscheme] [CompactSpace Q.idealSheaf.subscheme]
    (A : QDivisor Y) (hAQ : A.coeff Q = 0) :
    (QDivisor.toRDivisor A).IsRestriction Q.idealSheaf.subschemeι Q
      (QDivisor.toRDivisor (A.restrictPrimeDivisor Q)) := by
  classical
  haveI : AlgebraicGeometry.IsNoetherian Y := {}
  have hQs : Q ∉ A.support := fun h => (Finsupp.mem_support_iff.mp h) hAQ
  have hsupp : (QDivisor.toRDivisor A).support ⊆ A.support := by
    intro P hP
    rw [Finsupp.mem_support_iff] at hP ⊢
    intro h0
    apply hP
    have : (QDivisor.toRDivisor A).coeff P = ((A.coeff P : ℚ) : ℝ) := QDivisor.coeff_toRDivisor A P
    change (QDivisor.toRDivisor A).coeff P = 0
    rw [this]
    have h0' : A.coeff P = 0 := h0
    rw [h0']; simp
  obtain ⟨Ψ, hΨ, hΨc⟩ := exists_isRestriction_coeff (sY := sY) Q (QDivisor.toRDivisor A)
    A.support hQs hsupp
  have hΨeq : Ψ = QDivisor.toRDivisor (A.restrictPrimeDivisor Q) := by
    ext R
    change Ψ.coeff R = _
    rw [hΨc R, QDivisor.coeff_toRDivisor,
      DivisorWithCoeffs.coeff_restrictPrimeDivisor A Q hAQ R]
    simp only [Finsupp.sum, QDivisor.coeff_toRDivisor, nsmul_eq_mul]
    push_cast
    exact Finset.sum_congr rfl fun E _ => rfl
  exact hΨeq ▸ hΨ

section RealTerminal

open scoped WithZero

private lemma toRDivisor_singleℝ {T : Scheme.{0}} [IsLocallyNoetherian T] [IsNormal T]
    (R : Mori.PrimeDivisor T) :
    Divisor.toRDivisor (Finsupp.single R (1 : ℤ)) = (Finsupp.single R (1 : ℝ) : RDivisor T) :=
  toRDivisor_single' R

private lemma isCartierCombination_single_aux {T : Scheme.{0}} {k : Type} [Field k]
    {sT : T ⟶ Spec (.of k)} [IsLocallyNoetherian T] [IsNormal T]
    (hsm : IsSmoothScheme sT) (R : Mori.PrimeDivisor T) :
    MMP.Flips.IsCartierCombination (Finsupp.single R (1 : ℝ) : RDivisor T) :=
  ⟨1, fun _ => 1, fun _ => Finsupp.single R 1,
    fun _ => MMP.Fourfold.isCartier_of_isSmoothScheme hsm _, by
      simp only [Fin.sum_univ_one, one_smul, ← MMP.Flips.toRDivisor_eq_mapCoeffs,
        toRDivisor_singleℝ]⟩

private lemma isCartierCombination_of_isSmoothScheme_aux {T : Scheme.{0}} {k : Type} [Field k]
    {sT : T ⟶ Spec (.of k)} [IsLocallyNoetherian T] [IsNormal T]
    (hsm : IsSmoothScheme sT) (G : RDivisor T) :
    MMP.Flips.IsCartierCombination G := by
  have h : G = ∑ R ∈ G.support, G R • (Finsupp.single R (1 : ℝ) : RDivisor T) := by
    conv_lhs => rw [← Finsupp.sum_single G]
    simp [Finsupp.sum]
  change G ∈ Helpers_lem_bcv_add_divisor_avoiding_centres.cartierSubmodule T
  rw [h]
  exact Submodule.sum_mem _ fun R _ => Submodule.smul_mem _ _
    (isCartierCombination_single_aux hsm R)

/-- The data computing a discrepancy `a(F, B)` compute the log discrepancy `1 + a(F, B)` of a
divisor over `T` with valuation `F`. -/
private theorem exists_properDivisorOver_isLogDiscrepancy_aux {k : Type} [Field k]
    [PerfectField k] {T : Scheme.{0}} {sT : T ⟶ Spec (.of k)}
    [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T] [LocallyOfFiniteType sT]
    {n : ℕ} {K : Divisor T}
    {B : RDivisor T} {F : Valuation T.functionField ℤᵐ⁰} {a : ℝ}
    (h : MMP.Flips.IsDiscrepancy sT n K B F a) :
    ∃ E : MMP.Flips.ProperDivisorOver k sT, E.valuation = F ∧
      MMP.Intersection.IsLogDiscrepancy sT n B E.toDivisorOver (1 + a) := by
  obtain ⟨hK, -, -, E, ω, m, r, L, hEF, hω, hX, -, hω0, hLc, hsum, L', hpb, rfl⟩ := h
  refine ⟨E, hEF, hX, E.isProper, ω, hω0, ⟨K, hK, fun Γ => by rw [← hω]; rfl⟩, m, r, L, L',
    hLc, fun Γ => ?_, hpb, by ring⟩
  have := congrArg (fun D : RDivisor T => D.coeff Γ) hsum
  simpa only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor, coeff_divisorOfForm,
    MMP.Flips.coeff_sum_smul_toRDivisor] using this

/-- A Kollár–Mori discrepancy of a divisor over the smooth variety `T` is the discrepancy of a
divisor with proper model with the same valuation. -/
private theorem isDiscrepancy_of_mori_aux {k : Type} [Field k] [PerfectField k]
    {T : Scheme.{0}} {sT : T ⟶ Spec (.of k)}
    [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T] [LocallyOfFiniteType sT]
    (hX : IsNormalVariety k sT) (hsm : IsSmoothScheme sT)
    {n : ℕ} {K : Divisor T} (hK : K.IsCanonicalDivisor sT n) {Δ : QDivisor T}
    {D : DivisorOver k sT} {q : ℚ} (hq : MMP.Mori.IsDiscrepancy sT n K Δ D q)
    (E₀ : MMP.Flips.ProperDivisorOver k sT) (hE₀ : E₀.valuation = D.valuation) :
    MMP.Flips.IsDiscrepancy sT n K (QDivisor.toRDivisor Δ) E₀.valuation q := by
  have hKc : MMP.Flips.IsCartierCombination
      (Divisor.toRDivisor K + QDivisor.toRDivisor Δ) :=
    isCartierCombination_of_isSmoothScheme_aux hsm _
  obtain ⟨a, ha⟩ :=
    Helpers_lem_bcv_add_divisor_avoiding_centres.exists_isDiscrepancy_of_isCartierCombination
      hX hK hKc E₀
  obtain ⟨E', hE'v, hE'⟩ := exists_properDivisorOver_isLogDiscrepancy_aux ha
  have hP : MMP.Mori.IsPair sT Δ :=
    ⟨hX, n, K, hK, MMP.Fourfold.isQCartier_of_isSmoothScheme hsm _⟩
  obtain ⟨a', ha'⟩ := MMP.Positivity.IsPair.exists_isDiscrepancy hP hK E'.toDivisorOver
  have h1 := MMP.Threefold.Bridges.isLogDiscrepancy_one_add_of_isDiscrepancy ha' E'.isProper
  have h2 := MMP.Threefold.Bridges.IsLogDiscrepancy.unique hE' h1
  have hv : E'.toDivisorOver.valuation = D.valuation := hE'v.trans hE₀
  have h3 : a' = q := MMP.Threefold.Mori.ModelIndependence.isDiscrepancy_eq_of_center_eq hv
    (MMP.Threefold.Mori.ModelIndependence.center_eq_of_valuation_eq hX hv) ha' hq
  have : a = q := by
    rw [← h3]
    linarith
  exact this ▸ ha

/-- **Real terminal snc pairs have small coefficient sums on intersecting components.** -/
private theorem coeff_add_coeff_lt_one_of_isRealTerminalPair {k : Type} [Field k] [PerfectField k]
    {T : Scheme.{0}} {sT : T ⟶ Spec (.of k)} [IsIntegral T]
    [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T] [LocallyOfFiniteType sT]
    (hT : IsSmoothScheme sT) {Ψ : RDivisor T}
    (hsnc : MMP.Flips.IsSNCDivisor sT (MMP.Intersection.reducedDivisor Ψ))
    (hΨ0 : 0 ≤ Ψ) (hΨ : Fourfold.IsRealTerminalPair sT Ψ) {P Q : Mori.PrimeDivisor T}
    (hPQ : P ≠ Q) (hP : Ψ.coeff P ≠ 0) (hQ : Ψ.coeff Q ≠ 0)
    (hmeet : ((P.support : Set T) ∩ Q.support).Nonempty) :
    Ψ.coeff P + Ψ.coeff Q < 1 := by
  classical
  have hX : IsNormalVariety k sT := hΨ.1.1
  obtain ⟨n, K, hK, -⟩ := hΨ.1.2.2.1
  have hn := hK.topologicalKrullDim_eq
  have hsncM : DivisorWithCoeffs.IsSNC sT (∑ E ∈ Ψ.support, Finsupp.single E (1 : ℤ)) :=
    MMP.Flips.IsSNCDivisor.isSNC hX.1 hT hsnc
  have hPS : P ∈ Ψ.support := Finsupp.mem_support_iff.mpr hP
  have hQS : Q ∈ Ψ.support := Finsupp.mem_support_iff.mpr hQ
  obtain ⟨D, hDex, hDc⟩ := MMP.Mori.exists_isExceptional_isDiscrepancy_eq_one_sub_sub hX hT hn
    hsncM hPS hQS hPQ hmeet
  obtain ⟨E₀, hE₀⟩ := MMP.Threefold.Bridges.exists_properDivisorOver_valuation_eq hX D
  have hpair : ∀ Δ : QDivisor T, MMP.Mori.IsPair sT Δ := fun Δ =>
    ⟨hX, n, K, hK, MMP.Fourfold.isQCartier_of_isSmoothScheme hT _⟩
  have hval : ∀ Δ : QDivisor T, Δ.support ⊆ Ψ.support →
      MMP.Flips.IsDiscrepancy sT n K (QDivisor.toRDivisor Δ) E₀.valuation
        ((1 - Δ.coeff P - Δ.coeff Q : ℚ) : ℝ) := fun Δ hΔ => by
    obtain ⟨c, hc⟩ := MMP.Positivity.IsPair.exists_isDiscrepancy (hpair Δ) hK D
    have h := isDiscrepancy_of_mori_aux hX hT hK hc E₀ hE₀
    rw [hDc K Δ hΔ c hc] at h
    exact h
  have h0 : MMP.Flips.IsDiscrepancy sT n K (0 : RDivisor T) E₀.valuation 1 := by
    have h := hval 0 (by simp)
    simpa using h
  obtain ⟨ℓ, hℓ⟩ := Helpers_lem_bcv_add_divisor_avoiding_centres.exists_linearMap_isMultiplicityAlong
    hX (Helpers_lem_bcv_non_klt_centres_strata.hasNonemptyCenter_valuation_aux' E₀) (E := E₀) rfl
  have hsingle : ∀ R : Mori.PrimeDivisor T, (Finsupp.single R (1 : ℝ) : RDivisor T) ∈
      Helpers_lem_bcv_add_divisor_avoiding_centres.cartierSubmodule T := fun R =>
    isCartierCombination_single_aux hT R
  set g : Mori.PrimeDivisor T → ℝ := fun R => ℓ ⟨Finsupp.single R 1, hsingle R⟩ with hg
  have hg0 : ∀ R, 0 ≤ g R := fun R => by
    obtain ⟨m, r, L, h⟩ := hℓ ⟨Finsupp.single R 1, hsingle R⟩
    exact h.nonneg (Finsupp.single_nonneg.mpr zero_le_one)
  have hg1 : ∀ R ∈ Ψ.support, (1 - DivisorWithCoeffs.coeff (Finsupp.single R (1 : ℚ) : QDivisor T) P -
      DivisorWithCoeffs.coeff (Finsupp.single R (1 : ℚ) : QDivisor T) Q : ℚ) = 0 → g R = 1 := by
    intro R hR hR0
    have hd := hval (Finsupp.single R 1)
      (Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr hR))
    rw [hR0] at hd
    have hq : QDivisor.toRDivisor (Finsupp.single R (1 : ℚ) : QDivisor T) =
        (Finsupp.single R (1 : ℝ) : RDivisor T) := by
      ext S
      rw [QDivisor.coeff_toRDivisor]
      simp only [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply]
      split_ifs <;> simp
    rw [hq] at hd
    obtain ⟨m, r, L, h⟩ := hℓ ⟨Finsupp.single R 1, hsingle R⟩
    have h' := h0.sub_of_isMultiplicityAlong (D' := (Finsupp.single R (1 : ℝ) : RDivisor T))
      (by simpa using h)
    have := h'.eq (by simpa using hd)
    simp only [hg]
    linarith
  have hgP : g P = 1 := hg1 P hPS (by simp [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply,
    hPQ.symm])
  have hgQ : g Q = 1 := hg1 Q hQS (by simp [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply,
    hPQ])
  have hΨC : Ψ ∈ Helpers_lem_bcv_add_divisor_avoiding_centres.cartierSubmodule T :=
    isCartierCombination_of_isSmoothScheme_aux hT Ψ
  have hΨdisc : MMP.Flips.IsDiscrepancy sT n K Ψ E₀.valuation (1 - ℓ ⟨Ψ, hΨC⟩) := by
    obtain ⟨m, r, L, h⟩ := hℓ ⟨Ψ, hΨC⟩
    simpa using h0.sub_of_isMultiplicityAlong (D' := Ψ) (by simpa using h)
  obtain ⟨E, hEv, hLD⟩ := exists_properDivisorOver_isLogDiscrepancy_aux hΨdisc
  have hv : E.toDivisorOver.valuation = D.valuation := hEv.trans hE₀
  have hEexc : E.toDivisorOver.IsExceptional := by
    rw [DivisorOver.isExceptional_iff_two_le_codimension hX] at hDex ⊢
    rw [MMP.Positivity.DivisorOver.center_eq_of_valuation_eq hX.1 hv]; exact hDex
  have hlog := hΨ.2 n E.toDivisorOver _ hEexc hLD
  have hsum : ℓ ⟨Ψ, hΨC⟩ = ∑ R ∈ Ψ.support, Ψ R * g R := by
    have : (⟨Ψ, hΨC⟩ : Helpers_lem_bcv_add_divisor_avoiding_centres.cartierSubmodule T) =
        ∑ R ∈ Ψ.support, Ψ R • (⟨Finsupp.single R 1, hsingle R⟩ :
          Helpers_lem_bcv_add_divisor_avoiding_centres.cartierSubmodule T) := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul]
      conv_lhs => rw [← Finsupp.sum_single Ψ]
      simp [Finsupp.sum]
    rw [this, map_sum]
    exact Finset.sum_congr rfl fun R _ => by rw [map_smul, smul_eq_mul]
  have hnn : ∀ R, 0 ≤ Ψ R := fun R => hΨ0 R
  have hlow : Ψ P * g P + Ψ Q * g Q ≤ ∑ R ∈ Ψ.support, Ψ R * g R := by
    rw [← Finset.sum_pair (f := fun R => Ψ R * g R) hPQ]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun R _ _ => mul_nonneg (hnn R) (hg0 R)
    intro R hR
    rcases Finset.mem_insert.mp hR with rfl | hR
    · exact hPS
    · exact (Finset.mem_singleton.mp hR) ▸ hQS
  rw [hgP, hgQ, ← hsum] at hlow
  change Ψ P + Ψ Q < 1
  linarith

/-- A real terminal pair with snc support on a smooth variety is a terminal log pair. -/
private theorem isTerminalPair_of_isRealTerminalPair {k : Type} [Field k] [PerfectField k]
    {T : Scheme.{0}} {sT : T ⟶ Spec (.of k)} [IsIntegral T]
    [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T] [LocallyOfFiniteType sT]
    (hT : IsSmoothScheme sT) {Ψ : RDivisor T}
    (hsnc : MMP.Flips.IsSNCDivisor sT (MMP.Intersection.reducedDivisor Ψ))
    (hΨ0 : 0 ≤ Ψ) (hΨ : Fourfold.IsRealTerminalPair sT Ψ) :
    IsTerminalPair sT Ψ := by
  classical
  have hmem : ∀ P, P ∈ (MMP.Intersection.reducedDivisor Ψ).support ↔ P ∈ Ψ.support := by
    intro P
    rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff]
    change (MMP.Intersection.reducedDivisorOf Ψ.support).coeff P ≠ 0 ↔ _
    rw [MMP.Intersection.coeff_reducedDivisorOf]
    by_cases h : P ∈ Ψ.support
    · rw [if_pos h]
      exact ⟨fun _ => Finsupp.mem_support_iff.mp h, fun _ => one_ne_zero⟩
    · rw [if_neg h]
      exact ⟨fun h0 => absurd rfl h0, fun h0 => absurd (Finsupp.notMem_support_iff.mp h) h0⟩
  refine isTerminalPair_of_isSNCDivisor sT hΨ.1.1.1 hT hsnc hΨ0 (fun P hP => (hmem P).2
    (Finsupp.mem_support_iff.mpr hP)) (fun P hP => ?_) (fun P hP Q hQ hPQ hmeet => ?_)
  · exact (hΨ.1.2.1 P (Finsupp.mem_support_iff.mp ((hmem P).1 hP))).2
  · exact coeff_add_coeff_lt_one_of_isRealTerminalPair hT hsnc hΨ0 hΨ hPQ
      (Finsupp.mem_support_iff.mp ((hmem P).1 hP)) (Finsupp.mem_support_iff.mp ((hmem Q).1 hQ))
      hmeet

/-- The components of the reduced divisor of `Ψ` are those of `Ψ`. -/
private theorem mem_support_reducedDivisor_iff {T : Scheme.{0}} {R : Type*} [Zero R]
    (Ψ : DivisorWithCoeffs R T) (P : Mori.PrimeDivisor T) :
    P ∈ (MMP.Intersection.reducedDivisor Ψ).support ↔ P ∈ Ψ.support := by
  classical
  rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff]
  change (MMP.Intersection.reducedDivisorOf Ψ.support).coeff P ≠ 0 ↔ _
  rw [MMP.Intersection.coeff_reducedDivisorOf]
  by_cases h : P ∈ Ψ.support
  · rw [if_pos h]
    exact ⟨fun _ => Finsupp.mem_support_iff.mp h, fun _ => one_ne_zero⟩
  · rw [if_neg h]
    exact ⟨fun h0 => absurd rfl h0, fun h0 => absurd (Finsupp.notMem_support_iff.mp h) h0⟩

/-- The reduced divisor of an snc divisor with coefficients in `R` is an snc divisor. -/
private theorem flips_isSNCDivisor_reducedDivisor {k : Type} [Field k] {T : Scheme.{0}}
    {sT : T ⟶ Spec (.of k)} [IsLocallyNoetherian T] [IsNormal T] {R : Type*} [Zero R]
    {Ψ : DivisorWithCoeffs R T} (h : Ψ.IsSNC sT) :
    MMP.Flips.IsSNCDivisor sT (MMP.Intersection.reducedDivisor Ψ) := by
  classical
  have h' : (MMP.Intersection.reducedDivisor Ψ).IsSNC sT :=
    h.of_support_subset fun P hP => (mem_support_reducedDivisor_iff Ψ P).1 hP
  exact ⟨MMP.Intersection.isReducedEffective_reducedDivisorOf _, h'.1, fun x _ => h'.2 x⟩

/-- The support of the `ℝ`-divisor of a `ℚ`-divisor is contained in its support. -/
private theorem support_toRDivisor_subset {Y : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormal Y]
    (A : QDivisor Y) : (QDivisor.toRDivisor A).support ⊆ A.support := by
  intro P hP
  rw [Finsupp.mem_support_iff] at hP ⊢
  intro h0
  apply hP
  have : (QDivisor.toRDivisor A).coeff P = ((A.coeff P : ℚ) : ℝ) := QDivisor.coeff_toRDivisor A P
  change (QDivisor.toRDivisor A).coeff P = 0
  rw [this]
  have h0' : A.coeff P = 0 := h0
  rw [h0']; simp

/-- The restriction of the log pull-back boundary to the strict transform of `T` is a restriction
and terminal. -/
private theorem exists_isRestriction_isTerminalPair_aux {k : Type} [Field k] [PerfectField k]
    {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of k)} [IsSmoothVariety k sY]
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [IsIntegral Y]
    (Q : Mori.PrimeDivisor Y) [Smooth (Q.idealSheaf.subschemeι ≫ sY)]
    [IsLocallyNoetherian Q.idealSheaf.subscheme] [IsNormal Q.idealSheaf.subscheme]
    [IsIntegral Q.idealSheaf.subscheme] [CompactSpace Q.idealSheaf.subscheme]
    [LocallyOfFiniteType (Q.idealSheaf.subschemeι ≫ sY)]
    (Γ : QDivisor Y) (hΓQ : Γ.coeff Q = 1)
    (hsm : IsSmoothScheme (Q.idealSheaf.subschemeι ≫ sY))
    (hsnc : DivisorWithCoeffs.IsSNC (Q.idealSheaf.subschemeι ≫ sY)
      ((Γ - Finsupp.single Q 1).restrictPrimeDivisor Q))
    (hΨ0 : 0 ≤ (Γ - Finsupp.single Q 1).restrictPrimeDivisor Q)
    (hterm : Fourfold.IsRealTerminalPair (Q.idealSheaf.subschemeι ≫ sY)
      (QDivisor.toRDivisor ((Γ - Finsupp.single Q 1).restrictPrimeDivisor Q))) :
    ∃ Ψ : RDivisor Q.idealSheaf.subscheme,
      (QDivisor.toRDivisor Γ - Finsupp.single Q 1).IsRestriction Q.idealSheaf.subschemeι Q Ψ ∧
        IsTerminalPair (Q.idealSheaf.subschemeι ≫ sY) Ψ := by
  classical
  have hAQ : (Γ - Finsupp.single Q 1 : QDivisor Y).coeff Q = 0 := by
    rw [DivisorWithCoeffs.coeff_sub, hΓQ]
    simp [DivisorWithCoeffs.coeff_apply]
  refine ⟨QDivisor.toRDivisor ((Γ - Finsupp.single Q 1).restrictPrimeDivisor Q), ?_, ?_⟩
  · have h := isRestriction_toRDivisor_restrictPrimeDivisor (sY := sY) Q _ hAQ
    have heq : QDivisor.toRDivisor (Γ - Finsupp.single Q 1 : QDivisor Y) =
        QDivisor.toRDivisor Γ - Finsupp.single Q 1 := by
      ext P
      rw [QDivisor.coeff_toRDivisor]
      change _ = (QDivisor.toRDivisor Γ).coeff P - (Finsupp.single Q (1 : ℝ) : RDivisor Y) P
      rw [QDivisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_sub]
      simp only [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply]
      split_ifs <;> simp
    rw [heq] at h
    exact h
  · refine isTerminalPair_of_isRealTerminalPair hsm ?_ ?_ hterm
    · exact flips_isSNCDivisor_reducedDivisor
        (hsnc.of_support_subset (support_toRDivisor_subset _))
    · intro P
      have h0 : (0 : ℚ) ≤ ((Γ - Finsupp.single Q 1).restrictPrimeDivisor Q).coeff P := hΨ0 P
      change (0 : ℝ) ≤ (QDivisor.toRDivisor _).coeff P
      rw [QDivisor.coeff_toRDivisor]
      exact_mod_cast h0

end RealTerminal

/-- An effective divisor supported on an snc divisor on a smooth variety is log smooth. -/
private theorem isLogSmooth_of_support_subset {k : Type} [Field k] {Y : Scheme.{0}}
    {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (hY : IsNormalVariety k sY) (hsm : IsSmoothScheme sY) {n : ℕ} {K : Divisor Y}
    (hK : K.IsCanonicalDivisor sY n) {S : Divisor Y} (hS : Flips.IsSNCDivisor sY S)
    {D : RDivisor Y} (hD : D.IsEffective) (hsupp : ∀ P, D.coeff P ≠ 0 → S.coeff P ≠ 0) :
    IsLogSmooth sY D := by
  classical
  refine ⟨⟨hY, hD, n, K, hK, isCartierCombination_of_isSmoothScheme_aux hsm _⟩, hsm, ?_⟩
  refine hS.of_support_subset ?_ ?_
  · intro E
    exact (Intersection.isReducedEffective_reducedDivisorOf _) E
  · intro P hP
    rw [Finsupp.mem_support_iff]
    apply hsupp
    have hP' := (mem_support_reducedDivisor_iff D P).1 hP
    exact Finsupp.mem_support_iff.mp hP'

/-- If `Δ = T + ∑_{P ∈ S} c_P P`, then `Δ - T` is supported in `S`. -/
private theorem support_toRDivisor_sub_single_subset {X : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] (Δ : QDivisor X) (T : Mori.PrimeDivisor X) (S : Finset (Mori.PrimeDivisor X))
    (c : Mori.PrimeDivisor X → ℚ) (hc : Δ = Finsupp.single T 1 + ∑ P ∈ S, Finsupp.single P (c P)) :
    (QDivisor.toRDivisor Δ - Finsupp.single T 1).support ⊆ S := by
  classical
  intro P hP
  by_contra hPS
  apply Finsupp.mem_support_iff.mp hP
  have h1 : Δ P = (Finsupp.single T (1 : ℚ)) P + ∑ x ∈ S, (Finsupp.single x (c x)) P := by
    rw [hc, Finsupp.add_apply, Finsupp.finset_sum_apply]
  have h2 : ∑ x ∈ S, (Finsupp.single x (c x)) P = 0 :=
    Finset.sum_eq_zero fun x hx => by
      rw [Finsupp.single_apply, if_neg]; rintro rfl; exact hPS hx
  rw [h2, add_zero] at h1
  change (QDivisor.toRDivisor Δ).coeff P - (Finsupp.single T (1 : ℝ) : RDivisor X) P = 0
  rw [QDivisor.coeff_toRDivisor]
  change ((Δ P : ℚ) : ℝ) - _ = 0
  rw [h1, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> simp

/-- Two optional elements are equal when the corresponding divisors are. -/
private theorem option_eq_of_elim_eq {α : Type*} {R : Type*} [AddCommMonoid R] [DecidableEq α]
    (r : R) (hr : ∀ a : α, Finsupp.single a r ≠ 0) (o₁ o₂ : Option α)
    (h : o₁.elim 0 (fun a => Finsupp.single a r) = o₂.elim 0 (fun a => Finsupp.single a r)) :
    o₁ = o₂ := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none => rfl
    | some b => exact absurd h.symm (hr b)
  | some a =>
    cases o₂ with
    | none => exact absurd h (hr a)
    | some b =>
      have hne : r ≠ 0 := fun h0 => hr a (by rw [h0]; simp)
      have := (Finsupp.single_left_inj hne).mp h
      rw [this]

/-- The push-forward of a prime divisor along a composite of birational contractions. -/
private theorem transformPrimeDivisor_comp_eq_bind {k : Type} [Field k] {X Y Z U : Scheme.{0}}
    [IsIntegral X] [IsIntegral Y] {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    {sZ : Z ⟶ Spec (.of k)} {π : X ⟶ U} {πY : Y ⟶ U} {πZ : Z ⟶ U}
    {φ : X.RationalMap Y} [φ.IsDominant] {ψ : Y.RationalMap Z}
    (hX : IsNormalVariety k sX) (hY : IsNormalVariety k sY) (hZ : IsNormalVariety k sZ)
    (hφ : RationalMap.IsBirationalContractionOver π πY φ)
    (hψ : RationalMap.IsBirationalContractionOver πY πZ ψ) (P : Mori.PrimeDivisor X)
    [DecidableEq (Mori.PrimeDivisor Z)] [DecidableEq (Mori.PrimeDivisor Y)] :
    Mori.RationalMap.transformPrimeDivisor (φ.comp ψ) P =
      (Mori.RationalMap.transformPrimeDivisor φ P).bind
        (Mori.RationalMap.transformPrimeDivisor ψ) := by
  have h := hφ.transformDivisor_comp hX hY hZ hψ (Finsupp.single P (1 : ℤ))
  rw [Mori.RationalMap.transformDivisor_single, Mori.RationalMap.transformDivisor_single] at h
  have hr : ∀ a : Mori.PrimeDivisor Z, (Finsupp.single a (1 : ℤ) : DivisorWithCoeffs ℤ Z) ≠ 0 :=
    fun a => Finsupp.single_ne_zero.mpr one_ne_zero
  cases hP : Mori.RationalMap.transformPrimeDivisor φ P with
  | none =>
    rw [hP] at h
    simp only [Option.elim_none, map_zero] at h
    rw [Option.bind_none]
    exact option_eq_of_elim_eq (1 : ℤ) hr _ none (by simpa using h)
  | some Q =>
    rw [hP] at h
    simp only [Option.elim_some] at h
    rw [Option.bind_some, Mori.RationalMap.transformDivisor_single] at *
    exact option_eq_of_elim_eq (1 : ℤ) hr _ _ h

/-- A positive lower bound for finitely many positive reals. -/
private theorem exists_pos_le_finset {ι : Type*} [DecidableEq ι] (s : Finset ι) (ε : ι → ℝ)
    (hε : ∀ i ∈ s, 0 < ε i) : ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ ∀ i ∈ s, m ≤ ε i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, le_rfl, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert a s ha ih =>
    obtain ⟨m, hm, hm1, hmle⟩ := ih fun i hi => hε i (Finset.mem_insert_of_mem hi)
    refine ⟨min m (ε a), lt_min hm (hε a (Finset.mem_insert_self a s)),
      (min_le_left _ _).trans hm1, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hmle i hi)

/-- Positive part of a difference of nonnegative numbers with product zero. -/
private theorem eq_max_sub_aux {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a = 0 ∨ b = 0) :
    ((a : ℚ) : ℝ) = max (((a : ℚ) : ℝ) - ((b : ℚ) : ℝ)) 0 := by
  have ha' : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hb' : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  rcases h with h | h
  · subst h; simp [hb]
  · subst h; simp [ha']

/-- A non-exceptional prime divisor along which the crepant boundary is nonzero maps into the
support of the boundary. -/
private theorem map_genericPoint_mem_supp_of_coeff_ne_zero {k : Type} [Field k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    (hXnv : IsNormalVariety k sX) {f : Y ⟶ X} [IsDominant f] [LocallyOfFiniteType (f ≫ sX)]
    [IsProper f] (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f) {n : ℕ}
    (hn : topologicalKrullDim X = n) {σ : RationalTopForms sX n} {Δ : RDivisor X}
    {Ω : RDivisor Y} (hΩ : Flips.IsCrepantBoundaryWith sX f σ Δ Ω) {P : Mori.PrimeDivisor Y}
    (hP : ¬ Flips.IsExceptionalPrimeDivisor sX f P) (h0 : Ω P ≠ 0) :
    f P.genericPoint ∈ (Δ.supp : Set X) := by
  obtain ⟨Q, hGP, -⟩ := Flips.exists_primeDivisor_of_not_isExceptionalPrimeDivisor hXnv hn f hY hf hP
  have htr := Flips.transformPrimeDivisor_inverse_of_map_genericPoint_eq hXnv f hY.1 hf hGP
  have hc := Flips.IsCrepantBoundaryWith.coeff_of_transformPrimeDivisor_inverse_eq_some hXnv hY hf
    hΩ htr
  rw [hGP]
  refine DivisorWithCoeffs.mem_supp_iff.mpr ⟨Q, ?_, ?_⟩
  · rw [← hc]; exact h0
  · rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact subset_closure rfl

/-- The coefficient of the crepant boundary along a non-exceptional prime divisor is a coefficient
of the boundary. -/
private theorem exists_coeff_eq_of_not_isExceptional {k : Type} [Field k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    (hXnv : IsNormalVariety k sX) {f : Y ⟶ X} [IsDominant f] [LocallyOfFiniteType (f ≫ sX)]
    [IsProper f] (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f) {n : ℕ}
    (hn : topologicalKrullDim X = n) {σ : RationalTopForms sX n} {Δ : RDivisor X}
    {Ω : RDivisor Y} (hΩ : Flips.IsCrepantBoundaryWith sX f σ Δ Ω) {P : Mori.PrimeDivisor Y}
    (hP : ¬ Flips.IsExceptionalPrimeDivisor sX f P) :
    ∃ Q : Mori.PrimeDivisor X, Ω.coeff P = Δ.coeff Q := by
  obtain ⟨Q, hGP, -⟩ := Flips.exists_primeDivisor_of_not_isExceptionalPrimeDivisor hXnv hn f hY hf hP
  have htr := Flips.transformPrimeDivisor_inverse_of_map_genericPoint_eq hXnv f hY.1 hf hGP
  exact ⟨Q, Flips.IsCrepantBoundaryWith.coeff_of_transformPrimeDivisor_inverse_eq_some hXnv hY hf
    hΩ htr⟩

/-- Bookkeeping of divisors for the pull-back of a log canonical model. -/
private theorem lin_eq_aux {Y : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormal Y]
    (KY Ω p nn Apb FR H : RDivisor Y) (t a : ℝ) (hpn : Ω = p - nn) :
    (KY + (p + t • FR + a • H)) - ((1 : ℝ) • (KY + Ω) + (1 : ℝ) • Apb + nn) =
      a • H - (Apb - t • FR) := by
  subst hpn
  module

/-- `ℚ`-linear equivalence over the base gives `ℝ`-linear equivalence of divisors with the same
difference. -/
private theorem rLinearlyEquivalentOver_of_q {X U : Scheme.{0}} [IsLocallyNoetherian X]
    [CompactSpace X] [IsNormal X] {π : X ⟶ U} {D D' E E' : RDivisor X}
    (h : RDivisor.QLinearlyEquivalentOver π D D') (heq : E - E' = D - D') :
    RDivisor.RLinearlyEquivalentOver π E E' := by
  obtain ⟨k, l, r, φ, s, L, hL, hD⟩ := h
  exact ⟨k, l, fun i => (r i : ℝ), φ, fun j => (s j : ℝ), L, hL, by rw [heq]; exact hD⟩

/-- Every prime divisor whose generic point lies in `Ex(μ) ∪ μ⁻¹(Supp Δ)` is a component of the
snc divisor of a log resolution `μ` of `(X, Δ)`. -/
private theorem exists_finset_isSNC_of_isLogResolution {k : Type} [Field k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {Δ : MMP.Mori.RDivisor X} {μ : Y ⟶ X}
    (hlog : MMP.Mori.IsLogResolution sX Δ μ) (s₀ : Finset (MMP.Mori.PrimeDivisor Y))
    (hne : s₀.Nonempty)
    (hs₀ : ∀ P ∈ s₀, P.genericPoint ∈ MMP.Mori.exceptionalSet μ ⊔ Δ.supp.preimage μ.continuous) :
    ∃ S₀ : Finset (MMP.Mori.PrimeDivisor Y), s₀ ⊆ S₀ ∧
      MMP.Mori.DivisorWithCoeffs.IsSNC (μ ≫ sX) (∑ P ∈ S₀, Finsupp.single P (1 : ℤ)) := by
  rcases hlog.isSNCSubset with h | ⟨s, hs, hsnc⟩
  · obtain ⟨P, hP⟩ := hne
    have := hs₀ P hP
    rw [h, ← SetLike.mem_coe, TopologicalSpace.Closeds.coe_bot] at this
    exact this.elim
  · refine ⟨s, fun P hP => ?_, hsnc⟩
    have hmem := hs₀ P hP
    rw [← SetLike.mem_coe, ← hs] at hmem
    obtain ⟨E, hE, hPE⟩ := Set.mem_iUnion₂.mp hmem
    have hEP : E = P := (AlgebraicGeometry.PrimeDivisor.genericPoint_injective
      (E.eq_genericPoint_of_mem_support hPE P.coheight_genericPoint)).symm
    exact hEP ▸ hE

end Aux

/-- Let `U` be a normal projective variety over an algebraically closed field `k` of characteristic
zero, `π : X ⟶ U` a morphism over `k` from a `ℚ`-factorial normal variety `X` with canonical
divisor `K` of dimension `n`, `T` a prime divisor of `X`, and `(A, S, Δ, β, I, Θ)` a plt datum of
the sequence `φ_i : X ⤏ Y_i` along `T`. If for every `i ∈ I` the `φ_i`-exceptional prime divisors
of `X` are exactly the elements of a set `𝔉`, then there are a variety `X'` and
`(f, T', a, H', Δ', β', Θ')` forming a terminal datum of `(φ_i)_{i ∈ I}` along `T`, with structure
morphism `f ≫ s_X` on `X'`. -/
@[mmp "lem_bsl_bad_terminal"]
public theorem exists_isTerminalDatum {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {X U : Scheme.{0}} {Y : ℕ → Scheme.{0}} {sX : X ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)}
    {sY : ∀ i, Y i ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] [∀ i, IsLocallyNoetherian (Y i)]
    [∀ i, IsNormal (Y i)] (hU : Mori.IsProjectiveVariety k sU) (hUn : IsNormalVariety k sU)
    (hX : Fourfold.IsQFactorial sX) {π : X ⟶ U} (hπs : π ≫ sU = sX) {πY : ∀ i, Y i ⟶ U}
    {n : ℕ} {K : Divisor X} {φ : ∀ i, X.RationalMap (Y i)} {T : Mori.PrimeDivisor X}
    {A : QDivisor X} {S : Finset (Mori.PrimeDivisor X)} {Δ : QDivisor X} {β : ℝ} {I : Set ℕ}
    {Θ : ℕ → RDivisor X} (h : IsPltDatum sX sY π πY n K φ T A S Δ β I Θ)
    {𝔉 : Set (Mori.PrimeDivisor X)}
    (h𝔉 : ∀ i ∈ I, ∀ P : Mori.PrimeDivisor X,
      Mori.RationalMap.transformDivisor (φ i) (Finsupp.single P (1 : ℝ)) = 0 ↔ P ∈ 𝔉) :
    ∃ (X' : Scheme.{0}) (_ : IsIntegral X') (_ : IsLocallyNoetherian X') (_ : IsNormal X')
      (_ : CompactSpace X') (f : X' ⟶ X) (_ : LocallyOfFiniteType (f ≫ sX))
      (T' : Mori.PrimeDivisor X') (a : ℚ) (H : Divisor X') (Δ' : RDivisor X') (β' : ℝ)
      (Θ' : ℕ → RDivisor X'),
      IsTerminalDatum sX (f ≫ sX) sY π πY φ T I f T' a H Δ' β' Θ' := by
  classical
  obtain ⟨i₀, hi₀⟩ := h.infinite.nonempty
  have hφ₀ := h.isLogCanonicalModel i₀ hi₀
  have hlc₀ := hφ₀.isLogCanonical
  have hXnv : IsNormalVariety k sX := hlc₀.1.isNormalVariety
  have hπp : IsGrothendieckProjective π := hφ₀.isBirationalContractionOver.isGrothendieckProjective
  have hKc : K.IsCanonicalDivisor sX n := hlc₀.2.1
  have hXproj : Mori.IsProjectiveVariety k sX := IsProjectiveVariety.of_isProjective hU hπp hπs
  have hKΔq : (Divisor.toQDivisor K + Δ).IsQCartier :=
    Fourfold.isQCartier_of_isQFactorial sX hX _
  have hroundQ : Δ.roundDown = Finsupp.single T 1 := by
    ext P
    have h1 := congrArg (fun D : Divisor X => D.coeff P) h.roundDown_eq
    simp only [DivisorWithCoeffs.coeff_roundDown, QDivisor.coeff_toRDivisor, Rat.floor_cast] at h1
    simpa only [DivisorWithCoeffs.coeff_roundDown] using h1
  have hplt : IsPltPair sX n K Δ := h.isPurelyLogTerminal.isPltPair hKc hKΔq hroundQ
  obtain ⟨B, hBΔ, hB0, hBT, hB1⟩ := exists_boundary_split h.isPurelyLogTerminal hroundQ
  have hplt' : IsPltPair sX n K (Finsupp.single T 1 + B) := hBΔ ▸ hplt
  obtain ⟨Y, f, hlog, hY, hf, Γ₀, E, T', hΓ₀, hE0, hΓE, hEx, hcrep, hTS, hΓT, hΓlt, hTsm, hΨ0,
    hΨsnc, hTln, hTn, hTterm⟩ :=
    Fourfold.exists_isLogResolution_isRealTerminalPair_restrictPrimeDivisor sX hX n K T B hB0
      hBT hB1 hplt'
  haveI : IsIntegral Y := hY.1.toIsIntegral
  haveI : IsNormal Y := hY.2
  haveI : LocallyOfFiniteType (f ≫ sX) := hY.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (f ≫ sX)
  haveI : QuasiCompact (f ≫ sX) := hY.1.toQuasiCompact
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (f ≫ sX)
  haveI : IsProper f := hlog.isProper
  haveI : IsDominant f := hf.isDominant
  have hAmpleX : HasAmpleInvertibleSheaf X :=
    (hasAmpleInvertibleSheaf_iff X).2
      (Stacks.QuasiProjectiveFieldDescent.hasAmpleModule_of_isQuasiProjective_of_isAffine sX
        ((isQuasiProjectiveVariety_iff k sX).1 hXproj.isQuasiProjectiveVariety).2)
  have hfP : IsGrothendieckProjective f :=
    (isProjective_iff_isProjectiveMorphism_of_hasAmpleInvertibleSheaf f hAmpleX).2
      hlog.isProjectiveMorphism
  have hexcIff := isExceptionalPrimeDivisor_iff_isExceptional hXnv hY hf
  -- an effective exceptional `ℚ`-divisor `F` with `-eF` relatively ample
  obtain ⟨F, e, he, hF0, hFex, D, hDc, hDQ, hDamp⟩ :=
    exists_isRelativelyAmple_neg_smul_of_isExceptional sX (f ≫ sX) hX hY f rfl
      hlog.isProjectiveMorphism hf
  have hDamp' : Flips.IsRelativelyAmpleCartier f (-D) := by
    haveI := hDc.neg.isInvertibleModule_divisorialSheaf
    exact ⟨hDc.neg, fun U hU =>
      (Stacks.RelativeAmpleLocalOnBase.isRelativelyAmple_of_forall_exists_isAmple f _
        inferInstance hDamp).2 U hU⟩
  set FR : RDivisor Y := QDivisor.toRDivisor F with hFR
  have hFR0 : 0 ≤ FR := by
    intro P
    have h0 : (0 : ℚ) ≤ F.coeff P := hF0 P
    change (0 : ℝ) ≤ (QDivisor.toRDivisor F).coeff P
    rw [QDivisor.coeff_toRDivisor]
    exact_mod_cast h0
  have hDF : ∀ P, ((D.coeff P : ℤ) : ℝ) = (e : ℝ) * FR.coeff P := by
    intro P
    have h1 := congrArg (fun G : QDivisor Y => G.coeff P) hDQ
    simp only [Divisor.coeff_toQDivisor, DivisorWithCoeffs.coeff_smul, nsmul_eq_mul] at h1
    rw [hFR, QDivisor.coeff_toRDivisor]
    exact_mod_cast h1
  have hanti : Flips.IsRelativelyAntiAmple f FR := by
    refine ⟨1, fun _ => (e : ℝ)⁻¹, fun _ => -D, le_rfl, fun _ => by positivity,
      fun _ => hDamp', ?_⟩
    have he' : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
    ext P
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      DivisorWithCoeffs.coeff_smul, Divisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_neg,
      Int.cast_neg, smul_eq_mul]
    rw [hDF P]
    change -(FR P) = _
    field_simp
    rfl
  have hFsupp : ∀ G, G ∈ FR.support ↔ Flips.IsExceptionalPrimeDivisor sX f G := by
    intro G
    constructor
    · intro hG
      refine (hexcIff G).2 (hFex G ?_)
      intro h0
      apply Finsupp.mem_support_iff.mp hG
      rw [hFR]
      change ((F G : ℚ) : ℝ) = 0
      rw [h0]; simp
    · intro hG
      exact Finsupp.mem_support_iff.mpr
        (Flips.IsRelativelyAntiAmple.coeff_ne_zero_of_isExceptionalPrimeDivisor hXnv.1 hFR0 hanti hG)
  -- the canonical divisors and the crepant boundary of `Δ`
  haveI : PerfectField k := PerfectField.ofCharZero
  have hn : topologicalKrullDim X = n := hKc.topologicalKrullDim_eq
  obtain ⟨ω, hω0, hω⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hXnv hKc
  have hωK : divisorOfForm ω = K := Finsupp.ext fun Γ => (coeff_divisorOfForm ω Γ).trans (hω Γ)
  obtain ⟨σ, hσ0, hσω⟩ := exists_toPluriForms_eq_aux hω0
  have hσK : formDivisor sX σ = K := by rw [← hωK, ← hσω]; rfl
  have hdimY : topologicalKrullDim Y = n := by
    haveI := hXnv.1
    haveI := hY.1
    rw [← MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX (f ≫ sX) hf, hn]
  have hτ0 : pullbackRationalPluriForms sX f ω ≠ 0 :=
    MMP.Fourfold.SNCWeight.SNCModel.pullbackRationalPluriForms_ne_zero' f
      hf.functionFieldMap_bijective
      (MMP.Mori.toNat_trdeg_functionField_of_topologicalKrullDim_eq hn) hω0
  obtain ⟨K₀, hK₀⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isNormalVariety (f ≫ sX) hY hdimY
  set KY : Divisor Y := divisorOfForm (pullbackRationalPluriForms sX f ω) with hKYdef
  have hKY : KY.IsCanonicalDivisor (f ≫ sX) n := by
    have h := MMP.Positivity.linearlyEquivalent_divisorOfForm_zsmul hY hK₀ hτ0
    rw [one_zsmul] at h
    exact hK₀.of_linearlyEquivalent h
  have hKQ : (Divisor.toQDivisor K + (Finsupp.single T 1 + B)).IsQCartier := hBΔ ▸ hKΔq
  have hP' : Mori.IsPair sX (Finsupp.single T 1 + B) := hplt'.1.isPair
  have hpbΓ := isRCartierPullback_of_isCrepantBoundary hP' hKc hKQ hY hf hKY hω0 hωK rfl hcrep
  set Ω₀ : RDivisor Y := QDivisor.toRDivisor (Γ₀ - E) with hΩ₀def
  have hΩ₀ : Flips.IsCrepantBoundaryWith sX f σ (QDivisor.toRDivisor Δ) Ω₀ := by
    refine ⟨hn, hσ0, ?_⟩
    rw [hσK, hσω]
    rw [hBΔ] at hpbΓ
    exact hpbΓ
  have hΓE0 : ∀ P, Γ₀.coeff P = 0 ∨ E.coeff P = 0 := by
    intro P
    have h := congrArg (fun G : QDivisor Y => G.coeff P) hΓE
    change min (Γ₀.coeff P) (E.coeff P) = 0 at h
    rcases min_choice (Γ₀.coeff P) (E.coeff P) with hm | hm
    · exact Or.inl (hm ▸ h)
    · exact Or.inr (hm ▸ h)
  have hΩ₀c : ∀ P, Ω₀ P = ((Γ₀.coeff P : ℚ) : ℝ) - (E.coeff P : ℚ) := by
    intro P
    have := QDivisor.coeff_toRDivisor (Γ₀ - E) P
    rw [hΩ₀def]
    change (QDivisor.toRDivisor (Γ₀ - E)).coeff P = _
    rw [this]
    push_cast [DivisorWithCoeffs.coeff_sub]
    rfl
  have hΓpos : QDivisor.toRDivisor Γ₀ = posPart Ω₀ := by
    ext P
    rw [QDivisor.coeff_toRDivisor Γ₀ P]
    show _ = (posPart Ω₀) P
    simp only [posPart_def, Finsupp.sup_apply, hΩ₀c, Finsupp.coe_zero, Pi.zero_apply]
    exact eq_max_sub_aux (hΓ₀ P) (hE0 P) (hΓE0 P)
  -- the snc divisor `𝒮`
  have hgenmem : ∀ P : Mori.PrimeDivisor Y, P.genericPoint ∈ (P.support : Set Y) := fun P => by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact subset_closure rfl
  have hEexc : ∀ P : Mori.PrimeDivisor Y, E.coeff P ≠ 0 → Flips.IsExceptionalPrimeDivisor sX f P :=
    fun P hP => (hexcIff P).2 (hEx P hP)
  have hconf : ∀ P : Mori.PrimeDivisor Y, (Γ₀.coeff P ≠ 0 ∨ FR.coeff P ≠ 0) →
      P.genericPoint ∈ Mori.exceptionalSet f ⊔
        (QDivisor.toRDivisor (Finsupp.single T 1 + B)).supp.preimage f.continuous := by
    intro P hP
    rw [← SetLike.mem_coe, TopologicalSpace.Closeds.coe_sup]
    by_cases hex : Flips.IsExceptionalPrimeDivisor sX f P
    · exact Or.inl (MMP.Positivity.support_subset_exceptionalSet P ((hexcIff P).1 hex) (hgenmem P))
    · refine Or.inr ?_
      have hΓP : Γ₀.coeff P ≠ 0 := by
        rcases hP with h | h
        · exact h
        · exact absurd ((hFsupp P).1 (Finsupp.mem_support_iff.mpr h)) hex
      have hEP : E.coeff P = 0 := by
        by_contra h; exact hex (hEexc P h)
      have hΩP : Ω₀ P ≠ 0 := by
        rw [hΩ₀c, hEP]
        simpa using hΓP
      have := map_genericPoint_mem_supp_of_coeff_ne_zero hXnv hY hf hn hΩ₀ hex hΩP
      rw [← hBΔ] at this
      exact this
  have hT'Γ : T' ∈ Γ₀.support := Finsupp.mem_support_iff.mpr (by
    intro h0
    have h1 : Γ₀.coeff T' = 0 := h0
    rw [hΓT] at h1
    exact one_ne_zero h1)
  obtain ⟨S₀, hsub, hS₀snc⟩ := exists_finset_isSNC_of_isLogResolution hlog.toIsLogResolution
    (Γ₀.support ∪ FR.support) ⟨T', Finset.mem_union_left _ hT'Γ⟩ (by
      intro P hP
      rcases Finset.mem_union.mp hP with hP | hP
      · exact hconf P (Or.inl (Finsupp.mem_support_iff.mp hP))
      · exact hconf P (Or.inr (Finsupp.mem_support_iff.mp hP)))
  set 𝒮 : Divisor Y := Intersection.reducedDivisorOf S₀ with h𝒮def
  have hSsnc : Flips.IsSNCDivisor (f ≫ sX) 𝒮 :=
    ⟨Intersection.isReducedEffective_reducedDivisorOf S₀, hS₀snc.1, fun x _ => hS₀snc.2 x⟩
  have h𝒮coeff : ∀ P, 𝒮.coeff P = if P ∈ S₀ then 1 else 0 := Intersection.coeff_reducedDivisorOf S₀
  have h𝒮Γ : ∀ P, Γ₀.coeff P ≠ 0 → 𝒮.coeff P = 1 := fun P hP => by
    rw [h𝒮coeff, if_pos (hsub (Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr hP)))]
  have h𝒮F : ∀ P, FR.coeff P ≠ 0 → 𝒮.coeff P = 1 := fun P hP => by
    rw [h𝒮coeff, if_pos (hsub (Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr hP)))]
  -- the margin
  have hsmY : IsSmoothScheme (f ≫ sX) := hlog.isSmoothScheme
  haveI : AlgebraicGeometry.IsVariety k (f ≫ sX) := hY.1
  haveI : Smooth (f ≫ sX) := hsmY.smooth
  haveI : IsSmoothVariety k (f ≫ sX) := ⟨⟩
  haveI : IsIntegral T'.idealSheaf.subscheme := T'.integral
  haveI : IsLocallyNoetherian T'.idealSheaf.subscheme := hTln
  haveI : IsNormal T'.idealSheaf.subscheme := hTn
  haveI : Smooth (T'.idealSheaf.subschemeι ≫ f ≫ sX) := hTsm.smooth
  haveI : LocallyOfFiniteType (T'.idealSheaf.subschemeι ≫ f ≫ sX) := inferInstance
  haveI : QuasiCompact (T'.idealSheaf.subschemeι ≫ f ≫ sX) := inferInstance
  haveI : CompactSpace T'.idealSheaf.subscheme :=
    QuasiCompact.compactSpace_of_compactSpace (T'.idealSheaf.subschemeι ≫ f ≫ sX)
  have hΓ₀R0 : 0 ≤ QDivisor.toRDivisor Γ₀ := by
    intro P
    have h0 : (0 : ℚ) ≤ Γ₀.coeff P := hΓ₀ P
    change (0 : ℝ) ≤ (QDivisor.toRDivisor Γ₀).coeff P
    rw [QDivisor.coeff_toRDivisor]
    exact_mod_cast h0
  have hΓ₀RS : (QDivisor.toRDivisor Γ₀).support ⊆ 𝒮.support := fun P hP => by
    have h1 := support_toRDivisor_subset Γ₀ hP
    have h2 := h𝒮Γ P (Finsupp.mem_support_iff.mp h1)
    exact Finsupp.mem_support_iff.mpr (by
      show 𝒮.coeff P ≠ 0
      rw [h2]; exact one_ne_zero)
  have hΓ₀RT : (QDivisor.toRDivisor Γ₀).coeff T' = 1 := by
    rw [QDivisor.coeff_toRDivisor, hΓT]; simp
  have hΓ₀R1 : ∀ P, P ≠ T' → (QDivisor.toRDivisor Γ₀).coeff P < 1 := fun P hP => by
    rw [QDivisor.coeff_toRDivisor]
    exact_mod_cast hΓlt P hP
  have hT'𝒮 : T' ∈ 𝒮.support := hΓ₀RS (by
    rw [Finsupp.mem_support_iff]
    intro h0
    have : (QDivisor.toRDivisor Γ₀).coeff T' = 0 := h0
    rw [hΓ₀RT] at this
    exact one_ne_zero this)
  obtain ⟨Ψ₀, hΨ₀res, hΨ₀term⟩ := exists_isRestriction_isTerminalPair_aux (sY := f ≫ sX) T' Γ₀
    hΓT hTsm hΨsnc hΨ0 hTterm
  obtain ⟨μ, hμ, hμmain⟩ := BCHM.exists_pos_forall_isTerminalPair_isRestriction_add hY.1 hsmY
    hSsnc hT'𝒮 T'.idealSheaf.subschemeι (by exact T'.idealSheaf.range_subschemeι) hΓ₀R0 hΓ₀RS
    hΓ₀RT hΓ₀R1 ⟨Ψ₀, hΨ₀res, hΨ₀term⟩
  -- the constant `μ₁`
  obtain ⟨m₁, hm₁, hm₁1, hm₁le⟩ := exists_pos_le_finset (S₀.erase T')
    (fun G => 1 - ((Γ₀.coeff G : ℚ) : ℝ)) (fun G hG => by
      have h1 := hΓlt G (Finset.mem_erase.mp hG).1
      have h2 : ((Γ₀.coeff G : ℚ) : ℝ) < 1 := by exact_mod_cast h1
      linarith)
  set μ₁ : ℝ := min μ m₁ / 2 with hμ₁def
  have hμ₁pos : 0 < μ₁ := by
    have := lt_min hμ hm₁
    rw [hμ₁def]; linarith
  have hμ₁μ : μ₁ < μ := by
    have := min_le_left μ m₁
    rw [hμ₁def]; linarith
  have hμ₁G : ∀ G ∈ S₀, G ≠ T' → μ₁ < 1 - ((Γ₀.coeff G : ℚ) : ℝ) := by
    intro G hG hGT
    have h1 := hm₁le G (Finset.mem_erase.mpr ⟨hGT, hG⟩)
    have h2 := min_le_right μ m₁
    have h3 := lt_min hμ hm₁
    rw [hμ₁def]
    linarith
  -- the general ample divisor
  haveI : IsNormal U := hUn.2
  have hXcc : ∀ D : RDivisor X, Flips.IsCartierCombination D := fun D =>
    Fourfold.IsQFactorial.isCartierCombination hX D
  obtain ⟨Apb, hApb, -⟩ := Flips.existsUnique_isRCartierPullback f (hXcc A.toRDivisor)
  obtain ⟨t, a, H, ht, ha, haμ, htF, hHeff, hHamp, hHS, hHSsnc, hlinA⟩ :=
    Flips.IsRCartierPullback.exists_qLinearlyEquivalentOver_smul_sub_smul hU hπs hπp rfl hfP hf
      hY.1 hsmY h.isQCartier h.isRelativelyAmple hApb he
      (by rw [hDQ]; exact Nat.cast_smul_eq_nsmul ℚ e F) hDamp' hSsnc
      (c := μ₁ / 2) (by positivity)
  -- coefficient facts
  have hμ₁half : μ₁ ≤ 1 / 2 := by
    have := min_le_right μ m₁
    rw [hμ₁def]; linarith
  have hHcoeff0 : ∀ P, 0 ≤ H.coeff P := hHeff
  have hSred : ∀ P, 𝒮.coeff P = 0 ∨ 𝒮.coeff P = 1 := hSsnc.1
  have hHred : ∀ P, H.coeff P = 0 ∨ H.coeff P = 1 := by
    intro P
    have h1 := hHSsnc.1 P
    have h2 := hSred P
    have h3 := hHcoeff0 P
    rw [DivisorWithCoeffs.coeff_add] at h1
    omega
  have hHS' : ∀ P, 𝒮.coeff P = 1 → H.coeff P = 0 := fun P hP => by
    by_contra hne
    have := hHS P hne
    omega
  have hFS : ∀ P, FR.coeff P ≠ 0 → P ∈ S₀ := fun P hP =>
    hsub (Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr hP))
  have hΓS : ∀ P, Γ₀.coeff P ≠ 0 → P ∈ S₀ := fun P hP =>
    hsub (Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr hP))
  have hFRc : ∀ P, FR.coeff P = ((F.coeff P : ℚ) : ℝ) := fun P => QDivisor.coeff_toRDivisor F P
  have hT'nexc : ¬ Flips.IsExceptionalPrimeDivisor sX f T' := by
    rw [Helpers_lem_bqp_exceptional_contracted.isExceptionalPrimeDivisor_iff_two_le_coheight hXnv
      hY hf T', hTS, T.coheight_genericPoint]
    decide
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  set Δ' : RDivisor Y := QDivisor.toRDivisor Γ₀ + (t : ℝ) • FR + (a : ℝ) • Divisor.toRDivisor H
    with hΔ'def
  have hΔ'c : ∀ P, Δ'.coeff P =
      ((Γ₀.coeff P : ℚ) : ℝ) + (t : ℝ) * FR.coeff P + (a : ℝ) * (H.coeff P : ℝ) := by
    intro P
    simp only [hΔ'def, DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul,
      QDivisor.coeff_toRDivisor, Divisor.coeff_toRDivisor, smul_eq_mul]
  have hΓnn : ∀ P, (0 : ℝ) ≤ ((Γ₀.coeff P : ℚ) : ℝ) := fun P => by exact_mod_cast hΓ₀ P
  have hFnn : ∀ P, 0 ≤ FR.coeff P := fun P => hFR0 P
  have hHnn : ∀ P, (0 : ℝ) ≤ (H.coeff P : ℝ) := fun P => by exact_mod_cast hHcoeff0 P
  have hΔ'0 : ∀ P, 0 ≤ Δ'.coeff P := fun P => by
    rw [hΔ'c]
    have := hΓnn P
    have := hFnn P
    have := hHnn P
    positivity
  have hFT' : FR.coeff T' = 0 := by
    by_contra h0
    exact hT'nexc ((hFsupp T').1 (Finsupp.mem_support_iff.mpr h0))
  have hHT' : H.coeff T' = 0 := hHS' T' (h𝒮Γ T' (by rw [hΓT]; exact one_ne_zero))
  have hΔ'T : Δ'.coeff T' = 1 := by
    rw [hΔ'c, hFT', hHT', hΓT]; simp
  have hΔ'1 : ∀ P, P ≠ T' → Δ'.coeff P < 1 := by
    intro P hPT
    rw [hΔ'c]
    have hFlt : (t : ℝ) * FR.coeff P < μ₁ / 2 := by rw [hFRc]; exact htF P
    by_cases hPS : P ∈ S₀
    · have hS1 : 𝒮.coeff P = 1 := by rw [h𝒮coeff, if_pos hPS]
      have hH0 : H.coeff P = 0 := hHS' P hS1
      have := hμ₁G P hPS hPT
      rw [hH0]
      push_cast
      linarith
    · have hΓ0 : Γ₀.coeff P = 0 := by
        by_contra h0; exact hPS (hΓS P h0)
      have hF0 : FR.coeff P = 0 := by
        by_contra h0; exact hPS (hFS P h0)
      have hH1 : (H.coeff P : ℝ) ≤ 1 := by
        rcases hHred P with h0 | h0 <;> rw [h0] <;> norm_num
      rw [hΓ0, hF0]
      have haμ' : (a : ℝ) < μ₁ / 2 := haμ
      have := mul_le_of_le_one_right haR.le hH1
      simp only [Rat.cast_zero, mul_zero, zero_add]
      linarith
  -- the constant `β'`
  obtain ⟨m₂, hm₂, -, hm₂le⟩ := exists_pos_le_finset FR.support
    (fun G => (t : ℝ) * FR.coeff G) (fun G hG => by
      have h0 := hFnn G
      have hne : FR.coeff G ≠ 0 := Finsupp.mem_support_iff.mp hG
      exact mul_pos htR (lt_of_le_of_ne h0 (Ne.symm hne)))
  set β' : ℝ := min (min β (a : ℝ)) m₂ with hβ'def
  have hβ'pos : 0 < β' := lt_min (lt_min h.pos haR) hm₂
  have hβ'β : β' ≤ β := (min_le_left _ _).trans (min_le_left _ _)
  have hβ'a : β' ≤ (a : ℝ) := (min_le_left _ _).trans (min_le_right _ _)
  have hβ'F : ∀ G, Flips.IsExceptionalPrimeDivisor sX f G → β' ≤ (t : ℝ) * FR.coeff G :=
    fun G hG => (min_le_right _ _).trans (hm₂le G ((hFsupp G).2 hG))
  -- the boundaries `Θ'_i`
  have hΩex : ∀ i, ∃ Ω : RDivisor Y,
      Flips.IsCrepantBoundaryWith sX f σ (Θ i - A.toRDivisor) Ω := fun i =>
    exists_isCrepantBoundaryWith_aux f hn hσ0 (hXcc _)
  choose Ωi hΩi using hΩex
  have hT' : Mori.RationalMap.transformPrimeDivisor (Mori.RationalMap.IsBirational.inverse hf) T =
      some T' := Flips.transformPrimeDivisor_inverse_of_map_genericPoint_eq hXnv f hY.1 hf hTS
  obtain ⟨cΔ, hcΔ⟩ := h.exists_eq_single_add_sum
  have hΔS := support_toRDivisor_sub_single_subset Δ T S cΔ hcΔ
  have hA0R : 0 ≤ A.toRDivisor := by
    intro P
    have h0 : (0 : ℚ) ≤ A.coeff P := h.nonneg P
    change (0 : ℝ) ≤ (QDivisor.toRDivisor A).coeff P
    rw [QDivisor.coeff_toRDivisor]
    exact_mod_cast h0
  have hHre : Intersection.IsReducedEffective H := hHred
  have hHexc : ∀ G, H.coeff G ≠ 0 → ¬ Flips.IsExceptionalPrimeDivisor sX f G := by
    intro G hG hex
    have h1 : FR.coeff G ≠ 0 := Finsupp.mem_support_iff.mp ((hFsupp G).2 hex)
    exact hG (hHS' G (h𝒮F G h1))
  have hΔpos : ∀ P, (P = T ∨ P ∈ S) → 0 < (QDivisor.toRDivisor Δ).coeff P := by
    intro P hP
    rw [QDivisor.coeff_toRDivisor]
    rcases hP with rfl | hPS
    · have h1 := congrArg (fun D : QDivisor X => D.coeff P) hBΔ
      simp only [DivisorWithCoeffs.coeff_add] at h1
      rw [← h1, hBT]
      simp [DivisorWithCoeffs.coeff_apply]
    · have h1 := h.le_coeff i₀ hi₀ P hPS
      have h2 := Finsupp.le_def.mp (h.sub_le i₀ hi₀) P
      have h3 := Finsupp.le_def.mp (h.le_sub i₀ hi₀) P
      have hPT : P ≠ T := fun hh => h.not_mem (hh ▸ hPS)
      have h4 : (Finsupp.single T (1 : ℝ) : RDivisor X) P = 0 := by
        rw [Finsupp.single_apply, if_neg (Ne.symm hPT)]
      simp only [DivisorWithCoeffs.coeff_apply, Finsupp.coe_sub, Pi.sub_apply, h4, sub_zero]
        at h1 h2 h3
      have h5 : (0 : ℝ) ≤ A.toRDivisor P := hA0R P
      change (0 : ℝ) < ((Δ.coeff P : ℚ) : ℝ)
      have h6 : (QDivisor.toRDivisor Δ).coeff P = ((Δ.coeff P : ℚ) : ℝ) :=
        QDivisor.coeff_toRDivisor Δ P
      have h7 : ((Δ.coeff P : ℚ) : ℝ) = (QDivisor.toRDivisor Δ) P := h6.symm
      rw [h7]
      linarith [h.pos]
  -- push-forwards along `φ_i ∘ f`
  haveI : Nonempty X := ⟨f (Classical.arbitrary Y)⟩
  haveI hUv : AlgebraicGeometry.IsVariety k sU := hU.toIsVariety
  haveI : LocallyOfFiniteType sU := hUv.toLocallyOfFiniteType
  haveI : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace sU
  haveI : IsSeparated sU := hUv.toIsSeparated
  haveI : QuasiSeparatedSpace U := quasiSeparatedSpace_of_quasiSeparated sU
  have hfπ : IsGrothendieckProjective (f ≫ π) := MMP.isProjective_comp hfP hπp
  have hbcf : BCHM.RationalMap.IsBirationalContractionOver (f ≫ π) π f.toRationalMap :=
    BCHM.RationalMap.isBirationalContractionOver_toRationalMap hY.1 hXnv rfl hf hfπ hπp rfl
  have hYi : ∀ i ∈ I, IsNormalVariety k (sY i) := fun i hi =>
    ⟨(h.isLogCanonicalModel i hi).isQuasiProjectiveVariety_target.toIsVariety, inferInstance⟩
  have hfT' : Mori.RationalMap.transformPrimeDivisor (X := Y) f.toRationalMap T' = some T := by
    obtain ⟨G₀, hG₀, -⟩ := BCHM.existsUnique_transformPrimeDivisor_eq_some hXnv hY.1 hf T
    have h1 := Flips.transformPrimeDivisor_inverse_eq_some_of_transformPrimeDivisor_eq_some hXnv
      hY.1 hf hG₀
    rw [hT'] at h1
    rw [Option.some.inj h1]
    exact hG₀
  have hcompbind : ∀ i ∈ I, ∀ P : Mori.PrimeDivisor Y,
      Mori.RationalMap.transformPrimeDivisor (f.toRationalMap.comp (φ i)) P =
        (Mori.RationalMap.transformPrimeDivisor (X := Y) f.toRationalMap P).bind
          (Mori.RationalMap.transformPrimeDivisor (φ i)) := fun i hi P =>
    transformPrimeDivisor_comp_eq_bind hY (hXnv) (hYi i hi) hbcf
      (h.isLogCanonicalModel i hi).isBirationalContractionOver P
  have hnone : ∀ i ∈ I, ∀ Q : Mori.PrimeDivisor X,
      Mori.RationalMap.transformPrimeDivisor (φ i) Q = none ↔ Q ∈ 𝔉 := by
    intro i hi Q
    rw [← h𝔉 i hi Q, Mori.RationalMap.transformDivisor_single]
    cases hQ : Mori.RationalMap.transformPrimeDivisor (φ i) Q with
    | none => simp
    | some Q' => simp [Finsupp.single_ne_zero]
  have hTr : ∀ i ∈ I, Mori.RationalMap.transformPrimeDivisor (f.toRationalMap.comp (φ i)) T' =
      Mori.RationalMap.transformPrimeDivisor (φ i) T := fun i hi => by
    rw [hcompbind i hi, hfT', Option.bind_some]
  have hNone : ∀ i ∈ I, ∀ j ∈ I, ∀ P : Mori.PrimeDivisor Y,
      Mori.RationalMap.transformPrimeDivisor (f.toRationalMap.comp (φ i)) P = none ↔
        Mori.RationalMap.transformPrimeDivisor (f.toRationalMap.comp (φ j)) P = none := by
    intro i hi j hj P
    rw [hcompbind i hi, hcompbind j hj]
    cases hP : Mori.RationalMap.transformPrimeDivisor (X := Y) f.toRationalMap P with
    | none => simp
    | some Q => rw [Option.bind_some, Option.bind_some, hnone i hi, hnone j hj]
  -- the restricted boundary of `Δ'`
  set Dd : RDivisor Y := (t : ℝ) • FR + (a : ℝ) • Divisor.toRDivisor H with hDddef
  have hΔ'eq : Δ' = QDivisor.toRDivisor Γ₀ + Dd := add_assoc _ _ _
  have hDdc : ∀ P, Dd.coeff P = (t : ℝ) * FR.coeff P + (a : ℝ) * (H.coeff P : ℝ) := by
    intro P
    simp only [hDddef, DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul,
      Divisor.coeff_toRDivisor, smul_eq_mul]
  have hDd0 : 0 ≤ Dd := by
    intro P
    change (0 : ℝ) ≤ Dd.coeff P
    rw [hDdc]
    have := hFnn P
    have := hHnn P
    positivity
  have hDdμ : ∀ P, Dd.coeff P < μ := by
    intro P
    rw [hDdc]
    by_cases hS1 : 𝒮.coeff P = 1
    · rw [hHS' P hS1]
      have := htF P
      rw [← hFRc P] at this
      simp only [Int.cast_zero, mul_zero, add_zero]
      linarith
    · have hF0 : FR.coeff P = 0 := by
        by_contra h0; exact hS1 (h𝒮F P h0)
      have hH1 : (H.coeff P : ℝ) ≤ 1 := by
        rcases hHred P with h0 | h0 <;> rw [h0] <;> norm_num
      have haμ' : (a : ℝ) < μ₁ / 2 := haμ
      have := mul_le_of_le_one_right haR.le hH1
      rw [hF0]
      simp only [mul_zero, zero_add]
      linarith
  have hDdT : Dd.coeff T' = 0 := by rw [hDdc, hFT', hHT']; simp
  have hDdsupp : ∀ P ∈ Dd.support, P ∈ 𝒮.support ∨ P ∈ H.support := by
    intro P hP
    have hne : Dd.coeff P ≠ 0 := Finsupp.mem_support_iff.mp hP
    by_cases hHP : H.coeff P = 0
    · left
      have hF0 : FR.coeff P ≠ 0 := by
        intro h0; apply hne; rw [hDdc, h0, hHP]; simp
      rw [Finsupp.mem_support_iff]
      show 𝒮.coeff P ≠ 0
      rw [h𝒮F P hF0]; exact one_ne_zero
    · right; exact Finsupp.mem_support_iff.mpr hHP
  have hdisjSH : Disjoint 𝒮.support H.support := by
    rw [Finset.disjoint_left]
    intro P hP hP'
    have h1 : 𝒮.coeff P ≠ 0 := Finsupp.mem_support_iff.mp hP
    have h2 : H.coeff P ≠ 0 := Finsupp.mem_support_iff.mp hP'
    rcases hSred P with h0 | h0
    · exact h1 h0
    · exact h2 (hHS' P h0)
  obtain ⟨Ψ, hΨres, hΨterm⟩ := hμmain H hdisjSH (by rw [add_comm]; exact hHSsnc) Dd hDd0 hDdT
    hDdsupp hDdμ
  rw [← hΔ'eq] at hΨres
  -- log smoothness, round down, rationality
  have hsuppΔ' : ∀ P, Δ'.coeff P ≠ 0 → (H + 𝒮).coeff P ≠ 0 := by
    intro P hP
    rw [hΔ'c] at hP
    rw [DivisorWithCoeffs.coeff_add]
    by_cases hHP : H.coeff P = 0
    · have hor : Γ₀.coeff P ≠ 0 ∨ FR.coeff P ≠ 0 := by
        by_contra hc
        rw [not_or, not_not, not_not] at hc
        apply hP
        rw [hc.1, hc.2, hHP]
        simp
      rcases hor with h0 | h0
      · rw [h𝒮Γ P h0, hHP]; norm_num
      · rw [h𝒮F P h0, hHP]; norm_num
    · have h1 := hHcoeff0 P
      rcases hSred P with h | h <;> omega
  have hlsΔ' : IsLogSmooth (f ≫ sX) Δ' :=
    isLogSmooth_of_support_subset hY hsmY hKY hHSsnc (fun P => hΔ'0 P) hsuppΔ'
  have hround : DivisorWithCoeffs.roundDown Δ' = Finsupp.single T' 1 := by
    ext P
    rw [DivisorWithCoeffs.coeff_roundDown]
    by_cases hPT : P = T'
    · subst hPT
      rw [hΔ'T]
      simp [DivisorWithCoeffs.coeff_apply]
    · show ⌊Δ'.coeff P⌋ = (Finsupp.single T' (1 : ℤ)) P
      rw [Finsupp.single_apply, if_neg (Ne.symm hPT)]
      exact Int.floor_eq_zero_iff.mpr ⟨hΔ'0 P, hΔ'1 P hPT⟩
  have hratΔ' : ∀ P, ∃ q : ℚ, Δ'.coeff P = q := fun P =>
    ⟨Γ₀.coeff P + t * F.coeff P + a * (H.coeff P : ℚ), by
      rw [hΔ'c, hFRc]; push_cast; ring⟩
  -- the boundaries `Θ'_i`
  have hHst : ∀ P, (P = T ∨ P ∈ S) → ∀ G,
      Mori.RationalMap.transformPrimeDivisor (Mori.RationalMap.IsBirational.inverse hf) P =
        some G → H.coeff G = 0 := by
    intro P hP G hG
    have hc := Flips.IsCrepantBoundaryWith.coeff_of_transformPrimeDivisor_inverse_eq_some hXnv hY
      hf hΩ₀ hG
    have hpos := hΔpos P hP
    have h1 : 0 < Ω₀ G := lt_of_lt_of_eq hpos hc.symm
    have h2 : (QDivisor.toRDivisor Γ₀) G = Ω₀ G := by
      rw [hΓpos]
      simp [posPart_def, Finsupp.sup_apply, h1.le]
    have h3 : Γ₀.coeff G ≠ 0 := by
      intro h0
      have h4 : (QDivisor.toRDivisor Γ₀).coeff G = ((Γ₀.coeff G : ℚ) : ℝ) :=
        QDivisor.coeff_toRDivisor Γ₀ G
      change (QDivisor.toRDivisor Γ₀) G = Ω₀ G at h2
      have h5 : (QDivisor.toRDivisor Γ₀) G = 0 := by
        have : (QDivisor.toRDivisor Γ₀).coeff G = 0 := by rw [h4, h0]; simp
        exact this
      rw [h5] at h2
      linarith
    exact hHS' G (h𝒮Γ G h3)
  have hbound := fun i (hi : i ∈ I) =>
    Flips.IsCrepantBoundaryWith.smul_le_posPart_add_sub_single_le hXnv hY hf h.not_mem hΔS h.pos
      (sub_nonneg.mpr (h.le_sub i hi)) ((sub_le_self _ hA0R).trans (h.sub_le i hi))
      (h.le_coeff i hi) hΩ₀
      (by
        have e : (Finsupp.single T 1 + (Θ i - Finsupp.single T 1 - A.toRDivisor) : RDivisor X) =
            Θ i - A.toRDivisor := by abel
        rw [e]; exact hΩi i)
      hT' hFR0 hFsupp htR haR hHre hHexc hHst
  obtain ⟨Θ', hΘ'def⟩ : ∃ Θ' : ℕ → RDivisor Y, ∀ i, Θ' i =
      posPart (Ωi i) + (t : ℝ) • FR + (a : ℝ) • Divisor.toRDivisor H := ⟨_, fun _ => rfl⟩
  have hΘ'c : ∀ i P, (Θ' i).coeff P =
      (posPart (Ωi i)).coeff P + (t : ℝ) * FR.coeff P + (a : ℝ) * (H.coeff P : ℝ) := by
    intro i P
    simp only [hΘ'def, DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul,
      Divisor.coeff_toRDivisor, smul_eq_mul]
  have hΘ'nn : ∀ i P, 0 ≤ (Θ' i).coeff P := by
    intro i P
    rw [hΘ'c]
    have h1 : 0 ≤ (posPart (Ωi i)).coeff P := Finsupp.le_def.mp (posPart_nonneg (Ωi i)) P
    have := hFnn P
    have := hHnn P
    positivity
  have hΔ'le1 : ∀ P, Δ'.coeff P ≤ 1 := by
    intro P
    by_cases hP : P = T'
    · subst hP; rw [hΔ'T]
    · exact (hΔ'1 P hP).le
  have hΘ'le : ∀ i ∈ I, ∀ P, (Θ' i).coeff P ≤ Δ'.coeff P := by
    intro i hi P
    have h2 := Finsupp.le_def.mp (hbound i hi).2.1 P
    rw [← hΘ'def i, ← hΓpos, ← hΔ'def] at h2
    simp only [Finsupp.coe_sub, Pi.sub_apply] at h2
    have h3 : (Θ' i).coeff P = (Θ' i) P := rfl
    have h4 : Δ'.coeff P = Δ' P := rfl
    rw [h3, h4]
    linarith
  have hlsΘ' : ∀ i ∈ I, IsLogSmooth (f ≫ sX) (Θ' i) := fun i hi =>
    isLogSmooth_of_support_subset hY hsmY hKY hHSsnc (fun P => hΘ'nn i P) (fun P hP =>
      hsuppΔ' P (by
        intro h0
        apply hP
        exact le_antisymm ((hΘ'le i hi P).trans h0.le) (hΘ'nn i P)))
  have hlcΘ' : ∀ i ∈ I, Flips.IsLogCanonical (f ≫ sX) n KY (Θ' i) := fun i hi =>
    (hlsΘ' i hi).isLogCanonical (fun P => ⟨hΘ'nn i P, (hΘ'le i hi P).trans (hΔ'le1 P)⟩) hKY
  have hlcmodel : ∀ i ∈ I, BCHM.RationalMap.IsLogCanonicalModel (f ≫ sX) (sY i) (f ≫ π) (πY i)
      n KY (Θ' i) (f.toRationalMap.comp (φ i)) := by
    intro i hi
    have hpbi : Flips.IsRCartierPullback f (Divisor.toRDivisor K + (Θ i - A.toRDivisor))
        (Divisor.toRDivisor KY + Ωi i) := by
      have := (hΩi i).2.2
      rwa [hσK, hσω] at this
    have hfD : Flips.IsRCartierPullback f (Divisor.toRDivisor K + Θ i)
        ((1 : ℝ) • (Divisor.toRDivisor KY + Ωi i) + (1 : ℝ) • Apb) := by
      have e : Divisor.toRDivisor K + Θ i =
          (1 : ℝ) • (Divisor.toRDivisor K + (Θ i - A.toRDivisor)) + (1 : ℝ) • A.toRDivisor := by
        module
      rw [e]
      exact Flips.IsRCartierPullback.smul_add_smul hpbi hApb 1 1
    have hEexc : ∀ P ∈ (negPart (Ωi i)).support, Flips.IsExceptionalPrimeDivisor sX f P := by
      intro P hP
      by_contra hex
      obtain ⟨Q, hQ⟩ := exists_coeff_eq_of_not_isExceptional hXnv hY hf hn (hΩi i) hex
      have h1 := Finsupp.le_def.mp (h.le_sub i hi) Q
      have h2 : (0 : ℝ) ≤ (Finsupp.single T (1 : ℝ) : RDivisor X) Q := by
        rw [Finsupp.single_apply]; split_ifs <;> norm_num
      have h3 : (0 : ℝ) ≤ (Θ i - A.toRDivisor).coeff Q := by
        have h4 : (Θ i - A.toRDivisor).coeff Q = Θ i Q - A.toRDivisor Q := rfl
        simp only [Finsupp.coe_sub, Pi.sub_apply] at h1
        rw [h4]
        linarith
      have h5 : negPart (Ωi i) P = 0 := by
        have h6 : 0 ≤ (Ωi i) P := by
          have : (Ωi i).coeff P = (Ωi i) P := rfl
          rw [← this, hQ]; exact h3
        simp only [negPart_def, Finsupp.sup_apply, Finsupp.coe_neg, Pi.neg_apply,
          Finsupp.coe_zero, Pi.zero_apply]
        exact max_eq_right (by linarith)
      exact Finsupp.mem_support_iff.mp hP h5
    have hlin : RDivisor.RLinearlyEquivalentOver (f ≫ π)
        (Divisor.toRDivisor KY + Θ' i)
        ((1 : ℝ) • (Divisor.toRDivisor KY + Ωi i) + (1 : ℝ) • Apb + negPart (Ωi i)) := by
      refine rLinearlyEquivalentOver_of_q hlinA ?_
      rw [hΘ'def i]
      exact lin_eq_aux _ _ _ _ _ _ _ _ _ (posPart_sub_negPart (Ωi i)).symm
    exact BCHM.RationalMap.IsLogCanonicalModel.comp_of_rLinearlyEquivalentOver
      (h.isLogCanonicalModel i hi) hfP hf hfD (negPart_nonneg (Ωi i)) hEexc (hlcΘ' i hi) hlin
  have hbound' : ∀ i ∈ I, (a : ℝ) • Divisor.toRDivisor H ≤ Θ' i - Finsupp.single T' 1 ∧
      Θ' i - Finsupp.single T' 1 ≤ Δ' - Finsupp.single T' 1 ∧
      (Θ' i - Finsupp.single T' 1).support = (Δ' - Finsupp.single T' 1).support ∧
      ∀ b : ℝ, b ≤ β → b ≤ (a : ℝ) →
        (∀ G, Flips.IsExceptionalPrimeDivisor sX f G → b ≤ (t : ℝ) * FR.coeff G) →
        ∀ P ∈ (Θ' i - Finsupp.single T' 1).support,
          b ≤ (Θ' i - Finsupp.single T' 1).coeff P := by
    intro i hi
    obtain ⟨b1, b2, b3, b4⟩ := hbound i hi
    rw [← hΘ'def i] at b1 b2 b3 b4
    rw [← hΓpos, ← hΔ'def] at b2 b3
    exact ⟨b1, b2, b3, b4⟩
  refine ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, f, inferInstance, T', a, H,
    Δ', β', Θ', ?_⟩
  exact
    { comp_eq := rfl
      isGrothendieckProjective := hfP
      isBirationalMorphism := hf
      birationalInverseTransform_eq :=
        Mori.RationalMap.transformDivisor_single_of_eq_some hT' 1
      pos := ha
      isEffective := hHeff
      isRelativelyAmpleCartier := hHamp
      coeff_eq_zero := hHT'
      pos' := hβ'pos
      isLogSmooth := hlsΔ'
      exists_rat := hratΔ'
      roundDown_eq := hround
      exists_isRestriction_isTerminalPair :=
        ⟨T'.idealSheaf.subscheme, inferInstance, hTln, hTn, inferInstance,
          T'.idealSheaf.subschemeι, inferInstance, inferInstance, Ψ,
          T'.idealSheaf.range_subschemeι, hΨres, hΨterm⟩
      support_eq := fun i hi => (hbound' i hi).2.2.1
      le_coeff := fun i hi P hP => (hbound' i hi).2.2.2 β' hβ'β hβ'a hβ'F P hP
      le_sub := fun i hi => (hbound' i hi).1
      sub_le := fun i hi => (hbound' i hi).2.1
      exists_isLogCanonicalModel := ⟨n, KY, hlcmodel⟩
      transformPrimeDivisor_eq := fun i hi => hTr i hi
      transformPrimeDivisor_eq_none_iff := fun i hi j hj P => hNone i hi j hj P }

end MMP.BCHM.IsPltDatum

end
