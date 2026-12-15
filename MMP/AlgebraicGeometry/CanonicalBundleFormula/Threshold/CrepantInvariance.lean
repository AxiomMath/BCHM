module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.Defs
public import MMP.AlgebraicGeometry.FunctionField.ProperModelDivisorTransfer
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackComp
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackLinear
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyWithRestrictOpen
public import MMP.AlgebraicGeometry.Divisor.Canonical.CrepantPullback
public import MMP.AlgebraicGeometry.Singularities.DivisorOverBirationalModel
public import MMP.AlgebraicGeometry.Curves.PluricanonicalSectionsSeparatePoints
public import MMP.AlgebraicGeometry.Singularities.SncDiscrepancy

/-!
# Crepant birational invariance of the threshold sets

Let `f₁ : X₁ ⟶ Y` be a morphism from a normal variety `X₁` over a perfect field `k`, let
`p : X₂ ⟶ X₁` be a proper birational morphism from a normal variety and `f₂ = f₁ ∘ p`. Let
`K_{X₁} = div(Ω)` for a nonzero rational top form `Ω`, `B₁` an `ℝ`-divisor on `X₁` with
`K_{X₁} + B₁` `ℝ`-Cartier and `B₂ = p^*(K_{X₁} + B₁) - div(p^*Ω)` the crepant pull-back. For
every prime divisor `P` of `Y`, the set `S_P(f₂, B₂)` of reals `t` for which there is an open
`U ∋ η_P` with `P|_U` Cartier and `(X₂, B₂|_{f₂⁻¹(U)} + t f₂^*P_U)` sub-lc over `U` equals
`S_P(f₁, B₁)`, and the thresholds `Flips.lcThresholdOver` of `(X₁, B₁)` and `(X₂, B₂)` over
`P` agree.

## Main results

* `Flips.lcThresholdSet_comp_eq_of_isRCartierPullback`: `S_P(f₁ ∘ p, B₂) = S_P(f₁, B₁)`.

## Implementation notes

* The set `S_P(f, B)`, whose supremum is `Flips.lcThresholdOver`, is written out with the data
  of `Flips.lcThresholdOver`: an open `U ∋ η_P` with `f⁻¹(U)` non-empty, the restriction `P|_U`
  Cartier, and a pull-back `P'` of `P|_U` along `f ∣_ U` with `(X, B|_{f⁻¹(U)} + t P')` sub-lc
  over `U`.
* `X₂` is a `k`-scheme through `p ≫ s₁`, and `p^*Ω` is `Mori.pullbackRationalPluriForms`. The
  divisor `B₂` is given by the `ℝ`-Cartier pull-back relation `div(p^*Ω) + B₂ = p^*(div(Ω) + B₁)`
  (`Flips.IsRCartierPullback`). The relation `Flips.IsRCartierPullback` presents `div(Ω) + B₁`
  as a combination of Cartier divisors and contains the `ℝ`-Cartier hypothesis on
  `K_{X₁} + B₁`, which is not stated separately.
* [FujinoMori2000] works over `ℂ` with `f₁` proper and surjective onto a normal variety. The
  proof of `Flips.lcThresholdSet_comp_eq_of_isRCartierPullback` only compares divisors over `X₁`
  and over `X₂` with centres in `f₁⁻¹(U)` and `f₂⁻¹(U)`, so `f₁` is an arbitrary morphism, `Y`
  carries only the instances the divisor theory on it needs, and `k` is any perfect field (where
  log discrepancies are invariant under crepant pull-back).

## References

* [O. Fujino, S. Mori, *A canonical bundle formula*][FujinoMori2000], §4
* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori Helpers_lem_bcv_model_dlt_lc
open scoped WithZero

/-- A valuation is determined by its restriction along a surjective ring homomorphism. -/
private theorem valuation_eq_of_comap_eq' {K L : Type*} [Field K] [Field L] {φ : K →+* L}
    (hφ : Function.Surjective φ) {v w : Valuation L ℤᵐ⁰} (h : v.comap φ = w.comap φ) : v = w := by
  ext x
  obtain ⟨y, rfl⟩ := hφ x
  exact congrArg (fun u : Valuation K ℤᵐ⁰ => u y) h

/-- The two halves of an `ℝ`-Cartier pull-back are combinations of Cartier divisors. -/
private theorem isCartierCombination_of_isRCartierPullback'' {X Y : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : Y ⟶ X} {D : RDivisor X} {G : RDivisor Y} (h : IsRCartierPullback f D G) :
    IsCartierCombination D ∧ IsCartierCombination G := by
  obtain ⟨m, r, L, L', hL, hD, hpb, hG⟩ := h
  exact ⟨⟨m, r, L, hL, by simpa only [toRDivisor_eq_mapCoeffs] using hD⟩,
    ⟨m, r, L', fun j => Divisor.IsPullback.isCartier (hpb j).2 (hL j),
      by simpa only [toRDivisor_eq_mapCoeffs] using hG⟩⟩

/-- **Log discrepancies are invariant under crepant pull-back along a proper birational
morphism of normal varieties.** -/
private theorem isLogDiscrepancy_iff_comap {k : Type u} [Field k] [PerfectField k]
    {W₁ W₂ : Scheme.{u}} {s₁ : W₁ ⟶ Spec (.of k)} {s₂ : W₂ ⟶ Spec (.of k)}
    [IsIntegral W₁] [IsLocallyNoetherian W₁] [IsNormal W₁] [CompactSpace W₁]
    [LocallyOfFiniteType s₁] [IsIntegral W₂] [IsLocallyNoetherian W₂] [IsNormal W₂]
    [CompactSpace W₂] [LocallyOfFiniteType s₂]
    (hW₁ : IsNormalVariety k s₁) {n : ℕ} {ω : RationalPluriForms s₁ n 1} (hω : ω ≠ 0)
    {K₁ : Divisor W₁} (hK₁ : K₁ = divisorOfForm ω) (hK : K₁.IsCanonicalDivisor s₁ n)
    (q : W₂ ⟶ W₁) [IsProper q] [IsDominant q] (hs : q ≫ s₁ = s₂) (hW₂ : IsNormalVariety k s₂)
    (hq : IsBirationalMorphism q) {D₁ : RDivisor W₁} {D₂ : RDivisor W₂} {K₂ : Divisor W₂}
    (hK₂ : K₂ = divisorOfForm (pullbackRationalPluriForms s₁ q ω))
    (hKY : K₂.IsCanonicalDivisor s₂ n)
    (hDY : IsRCartierPullback q (Divisor.toRDivisor K₁ + D₁) (Divisor.toRDivisor K₂ + D₂))
    (F : Valuation W₂.functionField ℤᵐ⁰) (b : ℝ) :
    IsLogDiscrepancy s₂ n K₂ D₂ F b ↔
      IsLogDiscrepancy s₁ n K₁ D₁ (F.comap (functionFieldMap q)) b := by
  subst hs hK₂ hK₁
  have hKD : IsCartierCombination (Divisor.toRDivisor (divisorOfForm ω) + D₁) :=
    (isCartierCombination_of_isRCartierPullback'' hDY).1
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨-, -, ⟨-, E, hE⟩, -⟩ := id ha
    subst hE
    exact ⟨a, (isDiscrepancy_comap_functionFieldMap_iff hW₁ hω hK hKD q hW₂ hq hDY hKY E a).mpr
      ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨-, -, ⟨-, E₁, hE₁⟩, -⟩ := id ha
    obtain ⟨E, hE⟩ := E₁.exists_valuation_comap_eq_of_isBirationalMorphism hW₂ hq
    have hF : E.valuation = F :=
      valuation_eq_of_comap_eq' hq.functionFieldMap_bijective.2 (hE.trans hE₁)
    subst hF
    exact ⟨a, (isDiscrepancy_comap_functionFieldMap_iff hW₁ hω hK hKD q hW₂ hq hDY hKY E a).mp
      ha, rfl⟩

/-- A nonempty open subscheme of a Noetherian scheme is compact. -/
private theorem compactSpace_opens' {Z : Scheme.{u}} [IsLocallyNoetherian Z] [CompactSpace Z]
    (V : Z.Opens) : CompactSpace V := by
  haveI : IsNoetherian Z := {}
  exact isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)

/-- Restricting an `ℝ`-Cartier divisor to a dense open is pulling it back along the inclusion. -/
private theorem isRCartierPullback_restrictOpen' {Z : Scheme.{u}} [IsIntegral Z]
    [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z] (V : Z.Opens) [Nonempty V]
    [IsDominant V.ι] {D : RDivisor Z} (hD : IsCartierCombination D) :
    IsRCartierPullback V.ι D (DivisorWithCoeffs.restrictOpen V D) := by
  haveI : CompactSpace V := compactSpace_opens' V
  obtain ⟨m, r, L, hL, hD'⟩ := hD
  have hD'' : D = ∑ j, r j • Divisor.toRDivisor (L j) := by
    simpa only [toRDivisor_eq_mapCoeffs] using hD'
  refine ⟨m, r, L, fun j => (L j).restrictOpen V, hL, hD'', fun j =>
    ⟨MMP.Threefold.Bridges.map_componentGenericPoint_notMem_supp V.ι (L j),
      isPullback_ι_restrictOpen V (hL j)⟩, ?_⟩
  · ext P
    change (DivisorWithCoeffs.restrictOpen V D).coeff P =
      (∑ j, r j • Divisor.toRDivisor ((L j).restrictOpen V)).coeff P
    rw [DivisorWithCoeffs.coeff_restrictOpen, hD'']
    simp only [DivisorWithCoeffs.coeff_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rfl

/-- An `ℝ`-Cartier pull-back restricts to the open subsets `V₁ ⊆ X₁` and `p⁻¹(V₁) ⊆ X₂`. -/
private theorem isRCartierPullback_restrict {X₁ X₂ : Scheme.{u}} [IsIntegral X₁]
    [IsLocallyNoetherian X₁] [IsNormal X₁] [CompactSpace X₁] [IsIntegral X₂]
    [IsLocallyNoetherian X₂] [IsNormal X₂] [CompactSpace X₂] (p : X₂ ⟶ X₁) [IsDominant p]
    (V₁ : X₁.Opens) [Nonempty V₁] [Nonempty (p ⁻¹ᵁ V₁)] [IsDominant (p ∣_ V₁)]
    {G₁ : RDivisor X₁} {G₂ : RDivisor X₂} (h : IsRCartierPullback p G₁ G₂) :
    IsRCartierPullback (p ∣_ V₁) (DivisorWithCoeffs.restrictOpen V₁ G₁)
      (DivisorWithCoeffs.restrictOpen (p ⁻¹ᵁ V₁) G₂) := by
  haveI : IsDominant V₁.ι := isDominant_ι_of_nonempty V₁
  haveI : IsDominant (p ⁻¹ᵁ V₁).ι := isDominant_ι_of_nonempty _
  haveI : CompactSpace V₁ := compactSpace_opens' V₁
  haveI : CompactSpace (p ⁻¹ᵁ V₁) := compactSpace_opens' _
  obtain ⟨hc₁, hc₂⟩ := isCartierCombination_of_isRCartierPullback'' h
  have h3 : IsRCartierPullback ((p ⁻¹ᵁ V₁).ι ≫ p) G₁ (DivisorWithCoeffs.restrictOpen (p ⁻¹ᵁ V₁) G₂) :=
    (IsRCartierPullback.comp_iff h).mpr (isRCartierPullback_restrictOpen' _ hc₂)
  have h4 : IsRCartierPullback ((p ∣_ V₁) ≫ V₁.ι) G₁
      (DivisorWithCoeffs.restrictOpen (p ⁻¹ᵁ V₁) G₂) := by
    rw [morphismRestrict_ι]
    exact h3
  exact (IsRCartierPullback.comp_iff (isRCartierPullback_restrictOpen' V₁ hc₁)).mp h4

/-- The restriction `p ∣_ f₁⁻¹(U) : (p ≫ f₁)⁻¹(U) ⟶ f₁⁻¹(U)`. -/
private noncomputable abbrev restrictPre {X₁ X₂ Y : Scheme.{u}} (p : X₂ ⟶ X₁) (f₁ : X₁ ⟶ Y) (U : Y.Opens) :
    ((p ≫ f₁) ⁻¹ᵁ U).toScheme ⟶ (f₁ ⁻¹ᵁ U).toScheme :=
  p ∣_ f₁ ⁻¹ᵁ U

/-- Sub-lc-ness over `U` is invariant under crepant pull-back along `p`. -/
private theorem isSubLcOver_comp_iff {k : Type u} [Field k] [PerfectField k]
    {X₁ X₂ Y : Scheme.{u}} {s₁ : X₁ ⟶ Spec (.of k)} [IsIntegral X₁]
    [IsLocallyNoetherian X₁] [IsNormal X₁] [CompactSpace X₁] [LocallyOfFiniteType s₁]
    (hX₁ : IsNormalVariety k s₁) (f₁ : X₁ ⟶ Y)
    [IsIntegral X₂] [IsLocallyNoetherian X₂] [IsNormal X₂] [CompactSpace X₂] (p : X₂ ⟶ X₁)
    [IsProper p] (hp : IsBirationalMorphism p) (hX₂ : IsNormalVariety k (p ≫ s₁)) {n : ℕ}
    (Ω : RationalPluriForms s₁ n 1) (hΩ : Ω ≠ 0)
    (hK : (divisorOfForm Ω).IsCanonicalDivisor s₁ n) (U : Y.Opens)
    [Nonempty (f₁ ⁻¹ᵁ U)] [Nonempty ((p ≫ f₁) ⁻¹ᵁ U)]
    {D₁ : RDivisor (f₁ ⁻¹ᵁ U)} {D₂ : RDivisor ((p ≫ f₁) ⁻¹ᵁ U)}
    (hD : haveI : IsDominant p := hp.isDominant
      IsRCartierPullback (restrictPre p f₁ U)
        (Divisor.toRDivisor ((divisorOfForm Ω).restrictOpen (f₁ ⁻¹ᵁ U)) + D₁)
        (Divisor.toRDivisor ((divisorOfForm (pullbackRationalPluriForms s₁ p Ω)).restrictOpen
          ((p ≫ f₁) ⁻¹ᵁ U)) + D₂)) :
    haveI : IsDominant p := hp.isDominant
    IsSubLcOver (p ≫ s₁) (p ≫ f₁) U n (divisorOfForm (pullbackRationalPluriForms s₁ p Ω)) D₂ ↔
      IsSubLcOver s₁ f₁ U n (divisorOfForm Ω) D₁ := by
  haveI : IsDominant p := hp.isDominant
  have hn := hK.topologicalKrullDim_eq
  have hd := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := s₁) hn
  have hK₂ := (Helpers_lem_bcv_add_divisor_avoiding_centres_same.isCanonicalDivisor_divisorOfForm_pullback_and_transformDivisor_eq
    hX₁ hΩ hK p hX₂ hp).1
  have hn₂ := hK₂.topologicalKrullDim_eq
  haveI : CompactSpace (f₁ ⁻¹ᵁ U) := compactSpace_opens' _
  haveI : CompactSpace ((p ≫ f₁) ⁻¹ᵁ U) := compactSpace_opens' _
  haveI : IsDominant (f₁ ⁻¹ᵁ U).ι := isDominant_ι_of_nonempty _
  haveI : IsDominant ((p ≫ f₁) ⁻¹ᵁ U).ι := isDominant_ι_of_nonempty _
  haveI : Nonempty (p ⁻¹ᵁ f₁ ⁻¹ᵁ U) := ‹Nonempty ((p ≫ f₁) ⁻¹ᵁ U)›
  have hq : IsBirationalMorphism (restrictPre p f₁ U) :=
    isBirationalMorphism_morphismRestrict hp (f₁ ⁻¹ᵁ U)
  haveI : IsDominant (restrictPre p f₁ U) := hq.isDominant
  haveI : IsProper (restrictPre p f₁ U) := inferInstanceAs (IsProper (p ∣_ f₁ ⁻¹ᵁ U))
  have hcomm : restrictPre p f₁ U ≫ (f₁ ⁻¹ᵁ U).ι = ((p ≫ f₁) ⁻¹ᵁ U).ι ≫ p :=
    morphismRestrict_ι p (f₁ ⁻¹ᵁ U)
  have hfun : ∀ x : X₁.functionField,
      functionFieldMap (restrictPre p f₁ U) (functionFieldMap (f₁ ⁻¹ᵁ U).ι x) =
        functionFieldMap ((p ≫ f₁) ⁻¹ᵁ U).ι (functionFieldMap p x) := by
    intro x
    rw [MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply,
      MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply]
    exact congrFun (congrArg DFunLike.coe
      (MMP.Positivity.DivisorOver.functionFieldMap_congr hcomm)) x
  have hkey : ∀ F₂ : Valuation ((p ≫ f₁) ⁻¹ᵁ U).toScheme.functionField ℤᵐ⁰,
      (F₂.comap (functionFieldMap (restrictPre p f₁ U))).comap
          (functionFieldMap (f₁ ⁻¹ᵁ U).ι) =
        (F₂.comap (functionFieldMap ((p ≫ f₁) ⁻¹ᵁ U).ι)).comap (functionFieldMap p) := by
    intro F₂
    ext x
    exact congrArg F₂ (hfun x)
  have hK2eq : (divisorOfForm (pullbackRationalPluriForms s₁ p Ω)).restrictOpen
      ((p ≫ f₁) ⁻¹ᵁ U) = divisorOfForm (pullbackRationalPluriForms ((f₁ ⁻¹ᵁ U).ι ≫ s₁)
        (restrictPre p f₁ U) (pullbackRationalPluriForms s₁ (f₁ ⁻¹ᵁ U).ι Ω)) := by
    rw [← divisorOfForm_pullback_ι ((p ≫ f₁) ⁻¹ᵁ U) hn₂ (pullbackRationalPluriForms s₁ p Ω)]
    ext W
    rw [coeff_divisorOfForm, coeff_divisorOfForm,
      ordForm_pullback_pullback p ((p ≫ f₁) ⁻¹ᵁ U).ι (restrictPre p f₁ U ≫ (f₁ ⁻¹ᵁ U).ι)
        hcomm.symm hp.functionFieldMap_bijective (functionFieldMap_ι_bijective _) hd W Ω,
      ordForm_pullback_pullback (f₁ ⁻¹ᵁ U).ι (restrictPre p f₁ U)
        (restrictPre p f₁ U ≫ (f₁ ⁻¹ᵁ U).ι) rfl (functionFieldMap_ι_bijective _)
        hq.functionFieldMap_bijective hd W Ω]
  obtain ⟨hc₁, hc₂⟩ := isCartierCombination_of_isRCartierPullback'' hD
  have hA : ∀ (F : Valuation ((p ≫ f₁) ⁻¹ᵁ U).toScheme.functionField ℤᵐ⁰) (b : ℝ),
      IsLogDiscrepancy (((p ≫ f₁) ⁻¹ᵁ U).ι ≫ p ≫ s₁) n
        ((divisorOfForm (pullbackRationalPluriForms s₁ p Ω)).restrictOpen ((p ≫ f₁) ⁻¹ᵁ U))
        D₂ F b ↔
      IsLogDiscrepancy ((f₁ ⁻¹ᵁ U).ι ≫ s₁) n ((divisorOfForm Ω).restrictOpen (f₁ ⁻¹ᵁ U)) D₁
        (F.comap (functionFieldMap (restrictPre p f₁ U))) b := by
    intro F b
    have hω0 : pullbackRationalPluriForms s₁ (f₁ ⁻¹ᵁ U).ι Ω ≠ 0 :=
      pullbackRationalPluriForms_ne_zero _ (functionFieldMap_ι_bijective _) hd hΩ
    exact isLogDiscrepancy_iff_comap (hX₁.restrictOpen _) hω0
      (divisorOfForm_pullback_ι _ hn Ω).symm (hK.restrictOpen hX₁ _) (restrictPre p f₁ U)
      (by rw [← Category.assoc, hcomm, Category.assoc]) (hX₂.restrictOpen _) hq hK2eq
      (hK₂.restrictOpen hX₂ _) hD F b
  unfold IsSubLcOver
  refine and_congr (iff_of_true hX₂ hX₁) (and_congr (iff_of_true hK₂ hK)
    (and_congr (iff_of_true hc₂ hc₁) ?_))
  constructor
  · intro h2 E₁ hE₁ F₁ hF₁ b hb
    haveI : AlgebraicGeometry.IsVariety k (p ≫ s₁) := hX₂.1
    letI := functionFieldAlgebra (p ≫ s₁)
    letI := functionFieldAlgebra s₁
    let ψ := (functionFieldAlgEquiv s₁ p hp.functionFieldMap_bijective).symm
    obtain ⟨E₂, hv₂, hc₂'⟩ := ProperDivisorOver.exists_valuation_eq_comap_of_isProper
      (s₁ := s₁) (s₂ := p ≫ s₁) (𝟙 X₁) p ψ (by
        ext x
        rw [functionFieldMap_id_apply]
        exact (functionFieldAlgEquiv s₁ p hp.functionFieldMap_bijective).symm_apply_apply x) E₁
    have hv₂' : E₂.valuation.comap (functionFieldMap p) = E₁.valuation := by
      rw [hv₂]
      ext x
      exact congrArg E₁.valuation
        ((functionFieldAlgEquiv s₁ p hp.functionFieldMap_bijective).symm_apply_apply x)
    have hE₂U : E₂.f E₂.E.genericPoint ∈ (p ≫ f₁) ⁻¹ᵁ U := by
      have h1 : p (E₂.f E₂.E.genericPoint) = E₁.f E₁.E.genericPoint := hc₂'
      change f₁ (p (E₂.f E₂.E.genericPoint)) ∈ U
      rw [h1]
      exact hE₁
    let e₂ := RingEquiv.ofBijective (functionFieldMap ((p ≫ f₁) ⁻¹ᵁ U).ι)
      (functionFieldMap_ι_bijective _)
    let F₂ : Valuation ((p ≫ f₁) ⁻¹ᵁ U).toScheme.functionField ℤᵐ⁰ :=
      E₂.valuation.comap (e₂.symm : _ →+* _)
    have hF₂ : F₂.comap (functionFieldMap ((p ≫ f₁) ⁻¹ᵁ U).ι) = E₂.valuation := by
      ext x
      exact congrArg E₂.valuation (e₂.symm_apply_apply x)
    have hcomap : F₂.comap (functionFieldMap (restrictPre p f₁ U)) = F₁ := by
      refine valuation_eq_of_comap_eq' (functionFieldMap_ι_bijective (f₁ ⁻¹ᵁ U)).2 ?_
      rw [hkey, hF₂, hv₂', hF₁]
    have hb₂ := (hA F₂ b).mpr (by rw [hcomap]; exact hb)
    exact h2 E₂ hE₂U F₂ hF₂ b hb₂
  · intro h1 E₂ hE₂ F₂ hF₂ b hb
    haveI := E₂.isProper
    let E₁ : ProperDivisorOver k s₁ :=
      ⟨compDivisorOver p hX₂ hp E₂.toDivisorOver, (inferInstance : IsProper (E₂.f ≫ p))⟩
    have hE₁v : E₁.valuation = E₂.valuation.comap (functionFieldMap p) :=
      valuation_compDivisorOver p hX₂ hp E₂.toDivisorOver
    have hcentre : E₁.f E₁.E.genericPoint ∈ f₁ ⁻¹ᵁ U := hE₂
    have hF₁ : (F₂.comap (functionFieldMap (restrictPre p f₁ U))).comap
        (functionFieldMap (f₁ ⁻¹ᵁ U).ι) = E₁.valuation := by
      rw [hkey, hF₂, hE₁v]
    exact h1 E₁ hcentre _ hF₁ b ((hA F₂ b).mp hb)

/-- Restriction to an open subscheme is additive and compatible with `toRDivisor`. -/
private theorem restrictOpen_toRDivisor_add {Z : Scheme.{u}} (V : Z.Opens) (K : Divisor Z)
    (B : RDivisor Z) :
    DivisorWithCoeffs.restrictOpen V (Divisor.toRDivisor K + B) =
      Divisor.toRDivisor (K.restrictOpen V) + DivisorWithCoeffs.restrictOpen V B := by
  ext P
  simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor,
    DivisorWithCoeffs.coeff_restrictOpen]

/-- A proper dominant morphism is surjective. -/
private theorem surjective_of_isProper_of_isDominant' {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsProper f] [IsDominant f] : Function.Surjective f := by
  have h1 : Set.range f = Set.univ :=
    (f.isClosedMap.isClosed_range.closure_eq).symm.trans
      (DenseRange.closure_range (IsDominant.denseRange (f := f)))
  exact Set.range_eq_univ.mp h1

/-- The generic-point condition for the pull-back of `P|_U` is the same on `f₁⁻¹(U)` and
`(p ≫ f₁)⁻¹(U)`. -/
private theorem forall_notMem_supp_iff {X₁ X₂ Y : Scheme.{u}} [IsIntegral X₁]
    [IsLocallyNoetherian X₁] [IsNormal X₁] [IsIntegral X₂] [IsLocallyNoetherian X₂]
    [IsNormal X₂] [IsLocallyNoetherian Y] [IsNormal Y] (p : X₂ ⟶ X₁) [IsDominant p]
    (f₁ : X₁ ⟶ Y) (U : Y.Opens) [Nonempty (f₁ ⁻¹ᵁ U)] [Nonempty ((p ≫ f₁) ⁻¹ᵁ U)]
    [IsDominant (restrictPre p f₁ U)] (C : Divisor U) :
    (∀ Z : irreducibleComponents ((p ≫ f₁) ⁻¹ᵁ U),
      ((p ≫ f₁) ∣_ U) (componentGenericPoint ((p ≫ f₁) ⁻¹ᵁ U) Z) ∉
        DivisorWithCoeffs.supp C) ↔
    (∀ Z : irreducibleComponents (f₁ ⁻¹ᵁ U),
      (f₁ ∣_ U) (componentGenericPoint (f₁ ⁻¹ᵁ U) Z) ∉ DivisorWithCoeffs.supp C) := by
  have e : (p ≫ f₁) ∣_ U = restrictPre p f₁ U ≫ f₁ ∣_ U := morphismRestrict_comp p f₁ U
  have hη : restrictPre p f₁ U (genericPoint ((p ≫ f₁) ⁻¹ᵁ U)) = genericPoint (f₁ ⁻¹ᵁ U) :=
    map_genericPoint_of_isDominant _
  constructor
  · intro h Z₁
    have := h (pointComponent (genericPoint ((p ≫ f₁) ⁻¹ᵁ U)))
    rw [MMP.Threefold.Mori.CanonUniq.componentGenericPoint_eq, e, Scheme.Hom.comp_apply,
      hη] at this
    rwa [MMP.Threefold.Mori.CanonUniq.componentGenericPoint_eq]
  · intro h Z₂
    have := h (pointComponent (genericPoint (f₁ ⁻¹ᵁ U)))
    rw [MMP.Threefold.Mori.CanonUniq.componentGenericPoint_eq] at this
    rwa [MMP.Threefold.Mori.CanonUniq.componentGenericPoint_eq, e, Scheme.Hom.comp_apply, hη]

/-- The pull-back of `P|_U` along `(p ≫ f₁) ∣_ U` is the pull-back along `p ∣_ f₁⁻¹(U)` of its
pull-back along `f₁ ∣_ U`. -/
private theorem isPullback_comp_restrict_iff {X₁ X₂ Y : Scheme.{u}} [IsIntegral X₁]
    [IsLocallyNoetherian X₁] [IsNormal X₁] [IsIntegral X₂] [IsLocallyNoetherian X₂]
    [IsNormal X₂] [CompactSpace X₂] [IsLocallyNoetherian Y] [IsNormal Y] (p : X₂ ⟶ X₁)
    [IsDominant p] (f₁ : X₁ ⟶ Y) (U : Y.Opens) [Nonempty (f₁ ⁻¹ᵁ U)]
    [Nonempty ((p ≫ f₁) ⁻¹ᵁ U)] [IsDominant (restrictPre p f₁ U)] {C : Divisor U}
    (hC : C.IsCartier)
    (hP₁ : ∀ Z : irreducibleComponents (f₁ ⁻¹ᵁ U),
      (f₁ ∣_ U) (componentGenericPoint (f₁ ⁻¹ᵁ U) Z) ∉ DivisorWithCoeffs.supp C)
    (hP₂ : ∀ Z : irreducibleComponents ((p ≫ f₁) ⁻¹ᵁ U),
      ((p ≫ f₁) ∣_ U) (componentGenericPoint ((p ≫ f₁) ⁻¹ᵁ U) Z) ∉ DivisorWithCoeffs.supp C)
    {P₁' : Divisor (f₁ ⁻¹ᵁ U)} (h₁ : C.IsPullback (f₁ ∣_ U) hP₁ P₁')
    (P₂' : Divisor ((p ≫ f₁) ⁻¹ᵁ U)) :
    C.IsPullback ((p ≫ f₁) ∣_ U) hP₂ P₂' ↔
      ∃ hB, P₁'.IsPullback (restrictPre p f₁ U) hB P₂' := by
  haveI : CompactSpace ((p ≫ f₁) ⁻¹ᵁ U) := compactSpace_opens' _
  have e : restrictPre p f₁ U ≫ f₁ ∣_ U = (p ≫ f₁) ∣_ U := (morphismRestrict_comp p f₁ U).symm
  have key : ∀ {P₂'' : Divisor ((p ≫ f₁) ⁻¹ᵁ U)}
      {hB : ∀ Z : irreducibleComponents ((p ≫ f₁) ⁻¹ᵁ U),
        restrictPre p f₁ U (componentGenericPoint ((p ≫ f₁) ⁻¹ᵁ U) Z) ∉
          DivisorWithCoeffs.supp P₁'},
      P₁'.IsPullback (restrictPre p f₁ U) hB P₂'' →
        C.IsPullback ((p ≫ f₁) ∣_ U) hP₂ P₂'' := by
    intro P₂'' hB h
    exact isPullback_of_eq_hom e
      (Divisor.IsPullback.comp hC h₁ h (fun W => by rw [e]; exact hP₂ W))
  constructor
  · intro h₂
    obtain ⟨P₂'', hP₂''⟩ := MMP.Threefold.Bridges.exists_isPullback_of_isDominant
      (restrictPre p f₁ U) (h₁.isCartier hC)
    obtain rfl : P₂'' = P₂' := Divisor.IsPullback.eq hC (key hP₂'') h₂
    exact ⟨_, hP₂''⟩
  · rintro ⟨hB, h⟩
    exact key h

/-- Restricting a crepant pull-back to `f₁⁻¹(U)` and adding `t P'`. -/
private theorem isRCartierPullback_restrict_add_smul {X₁ X₂ Y : Scheme.{u}} [IsIntegral X₁]
    [IsLocallyNoetherian X₁] [IsNormal X₁] [CompactSpace X₁] [IsIntegral X₂]
    [IsLocallyNoetherian X₂] [IsNormal X₂] [CompactSpace X₂] (p : X₂ ⟶ X₁) [IsDominant p]
    (f₁ : X₁ ⟶ Y) (U : Y.Opens) [Nonempty (f₁ ⁻¹ᵁ U)] [Nonempty ((p ≫ f₁) ⁻¹ᵁ U)]
    [IsDominant (restrictPre p f₁ U)] {K₁ : Divisor X₁} {K₂ : Divisor X₂} {B₁ : RDivisor X₁}
    {B₂ : RDivisor X₂}
    (hB : IsRCartierPullback p (Divisor.toRDivisor K₁ + B₁) (Divisor.toRDivisor K₂ + B₂))
    {P₁' : Divisor (f₁ ⁻¹ᵁ U)} {P₂' : Divisor ((p ≫ f₁) ⁻¹ᵁ U)} (hP₁c : P₁'.IsCartier)
    (hq : ∃ hB, P₁'.IsPullback (restrictPre p f₁ U) hB P₂') (t : ℝ) :
    IsRCartierPullback (restrictPre p f₁ U)
      (Divisor.toRDivisor (K₁.restrictOpen (f₁ ⁻¹ᵁ U)) +
        (B₁.restrictOpen (f₁ ⁻¹ᵁ U) + t • Divisor.toRDivisor P₁'))
      (Divisor.toRDivisor (K₂.restrictOpen ((p ≫ f₁) ⁻¹ᵁ U)) +
        (B₂.restrictOpen ((p ≫ f₁) ⁻¹ᵁ U) + t • Divisor.toRDivisor P₂')) := by
  haveI : Nonempty (p ⁻¹ᵁ f₁ ⁻¹ᵁ U) := ‹Nonempty ((p ≫ f₁) ⁻¹ᵁ U)›
  haveI : IsDominant (p ∣_ f₁ ⁻¹ᵁ U) := ‹IsDominant (restrictPre p f₁ U)›
  have h1 : IsRCartierPullback (restrictPre p f₁ U)
      (DivisorWithCoeffs.restrictOpen (f₁ ⁻¹ᵁ U) (Divisor.toRDivisor K₁ + B₁))
      (DivisorWithCoeffs.restrictOpen ((p ≫ f₁) ⁻¹ᵁ U) (Divisor.toRDivisor K₂ + B₂)) :=
    isRCartierPullback_restrict p (f₁ ⁻¹ᵁ U) hB
  rw [restrictOpen_toRDivisor_add, restrictOpen_toRDivisor_add] at h1
  have h2 : IsRCartierPullback (restrictPre p f₁ U) (Divisor.toRDivisor P₁')
      (Divisor.toRDivisor P₂') :=
    ⟨1, fun _ => 1, fun _ => P₁', fun _ => P₂', fun _ => hP₁c,
      (by rw [Fin.sum_univ_one]; exact (one_smul ℝ _).symm), fun _ => hq,
      by rw [Fin.sum_univ_one]; exact (one_smul ℝ _).symm⟩
  have h3 := IsRCartierPullback.smul_add_smul h1 h2 1 t
  rwa [one_smul, one_smul, add_assoc, add_assoc] at h3

/-- **Crepant birational invariance of the threshold sets.** Let `f₁ : X₁ ⟶ Y` be a morphism from
a normal variety `X₁` over a perfect field, `p : X₂ ⟶ X₁` a proper birational morphism from a
normal variety, `Ω ≠ 0` a rational top form on `X₁` with `K_{X₁} = div(Ω)` canonical, `B₁` an
`ℝ`-divisor on `X₁` and `B₂` the `ℝ`-divisor on `X₂` with `div(p^*Ω) + B₂ = p^*(div(Ω) + B₁)`.
For every prime divisor `P` of `Y`, the set `S_P(f₁ ∘ p, B₂)` of reals `t` for which there are an
open `U ∋ η_P` with `(f₁ ∘ p)⁻¹(U)` non-empty and `P|_U` Cartier, and a pull-back `P'` of `P|_U`
along `(f₁ ∘ p) ∣_ U` with `(X₂, B₂|_{(f₁ ∘ p)⁻¹(U)} + t P')` sub-lc over `U`, equals the
corresponding set `S_P(f₁, B₁)`. -/
@[mmp "lem_cbf_threshold_set_crepant"]
public theorem lcThresholdSet_comp_eq_of_isRCartierPullback {k : Type u} [Field k]
    [PerfectField k] {X₁ X₂ Y : Scheme.{u}} {s₁ : X₁ ⟶ Spec (.of k)} [IsIntegral X₁]
    [IsLocallyNoetherian X₁] [IsNormal X₁] [CompactSpace X₁] [LocallyOfFiniteType s₁]
    (hX₁ : IsNormalVariety k s₁) [IsLocallyNoetherian Y] [IsNormal Y] (f₁ : X₁ ⟶ Y)
    [IsIntegral X₂] [IsLocallyNoetherian X₂] [IsNormal X₂] [CompactSpace X₂] (p : X₂ ⟶ X₁)
    [IsProper p]
    (hp : IsBirationalMorphism p) (hX₂ : IsNormalVariety k (p ≫ s₁)) {n : ℕ}
    (Ω : RationalPluriForms s₁ n 1) (hΩ : Ω ≠ 0)
    (hK : (divisorOfForm Ω).IsCanonicalDivisor s₁ n) (B₁ : RDivisor X₁) (B₂ : RDivisor X₂)
    (hB₂ : haveI : IsDominant p := hp.isDominant
      IsRCartierPullback p (Divisor.toRDivisor (divisorOfForm Ω) + B₁)
        (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms s₁ p Ω)) + B₂))
    (P : Mori.PrimeDivisor Y) :
    haveI : IsDominant p := hp.isDominant
    {t : ℝ | ∃ (U : Y.Opens) (_ : P.genericPoint ∈ U) (_ : Nonempty ((p ≫ f₁) ⁻¹ᵁ U))
      (_ : Divisor.IsCartier (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor Y)))
      (hP : ∀ Z : irreducibleComponents ((p ≫ f₁) ⁻¹ᵁ U),
        ((p ≫ f₁) ∣_ U) (componentGenericPoint ((p ≫ f₁) ⁻¹ᵁ U) Z) ∉
          DivisorWithCoeffs.supp
            (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor Y)))
      (P' : Divisor ((p ≫ f₁) ⁻¹ᵁ U)),
        Divisor.IsPullback ((p ≫ f₁) ∣_ U)
          (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor Y)) hP P' ∧
          IsSubLcOver (p ≫ s₁) (p ≫ f₁) U n (divisorOfForm (pullbackRationalPluriForms s₁ p Ω))
            (B₂.restrictOpen ((p ≫ f₁) ⁻¹ᵁ U) + t • Divisor.toRDivisor P')} =
    {t : ℝ | ∃ (U : Y.Opens) (_ : P.genericPoint ∈ U) (_ : Nonempty (f₁ ⁻¹ᵁ U))
      (_ : Divisor.IsCartier (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor Y)))
      (hP : ∀ Z : irreducibleComponents (f₁ ⁻¹ᵁ U),
        (f₁ ∣_ U) (componentGenericPoint (f₁ ⁻¹ᵁ U) Z) ∉
          DivisorWithCoeffs.supp
            (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor Y)))
      (P' : Divisor (f₁ ⁻¹ᵁ U)),
        Divisor.IsPullback (f₁ ∣_ U)
          (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor Y)) hP P' ∧
          IsSubLcOver s₁ f₁ U n (divisorOfForm Ω)
            (B₁.restrictOpen (f₁ ⁻¹ᵁ U) + t • Divisor.toRDivisor P')} := by
  haveI : IsDominant p := hp.isDominant
  have hB₂' : IsRCartierPullback p (Divisor.toRDivisor (divisorOfForm Ω) + B₁)
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms s₁ p Ω)) + B₂) := hB₂
  have hsurj : Function.Surjective p := surjective_of_isProper_of_isDominant' p
  ext t
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨U, hηU, hne₂, hCart, hP₂, P₂', hpb₂, hsub₂⟩
    haveI hne₁ : Nonempty (f₁ ⁻¹ᵁ U) := let ⟨x⟩ := hne₂; ⟨⟨p x.1, x.2⟩⟩
    haveI : Nonempty (p ⁻¹ᵁ f₁ ⁻¹ᵁ U) := hne₂
    haveI : CompactSpace (f₁ ⁻¹ᵁ U) := compactSpace_opens' _
    have hq : IsBirationalMorphism (restrictPre p f₁ U) :=
      isBirationalMorphism_morphismRestrict hp (f₁ ⁻¹ᵁ U)
    haveI : IsDominant (restrictPre p f₁ U) := hq.isDominant
    have hP₁ := (forall_notMem_supp_iff p f₁ U _).mp hP₂
    obtain ⟨P₁', hpb₁⟩ := hCart.exists_isPullback hP₁
    have hq' := (isPullback_comp_restrict_iff p f₁ U hCart hP₁ hP₂ hpb₁ P₂').mp hpb₂
    refine ⟨U, hηU, hne₁, hCart, hP₁, P₁', hpb₁, ?_⟩
    exact (isSubLcOver_comp_iff hX₁ f₁ p hp hX₂ Ω hΩ hK U
      (isRCartierPullback_restrict_add_smul p f₁ U hB₂' (hpb₁.isCartier hCart) hq' t)).mp hsub₂
  · rintro ⟨U, hηU, hne₁, hCart, hP₁, P₁', hpb₁, hsub₁⟩
    haveI hne₂ : Nonempty ((p ≫ f₁) ⁻¹ᵁ U) := by
      obtain ⟨x⟩ := hne₁
      obtain ⟨y, hy⟩ := hsurj x.1
      exact ⟨⟨y, by change f₁ (p y) ∈ U; rw [hy]; exact x.2⟩⟩
    haveI : Nonempty (p ⁻¹ᵁ f₁ ⁻¹ᵁ U) := hne₂
    haveI : CompactSpace (f₁ ⁻¹ᵁ U) := compactSpace_opens' _
    haveI : CompactSpace ((p ≫ f₁) ⁻¹ᵁ U) := compactSpace_opens' _
    have hq : IsBirationalMorphism (restrictPre p f₁ U) :=
      isBirationalMorphism_morphismRestrict hp (f₁ ⁻¹ᵁ U)
    haveI : IsDominant (restrictPre p f₁ U) := hq.isDominant
    have hP₂ := (forall_notMem_supp_iff p f₁ U _).mpr hP₁
    obtain ⟨P₂', hqP⟩ := MMP.Threefold.Bridges.exists_isPullback_of_isDominant
      (restrictPre p f₁ U) (hpb₁.isCartier hCart)
    have hq' : ∃ hB, P₁'.IsPullback (restrictPre p f₁ U) hB P₂' := ⟨_, hqP⟩
    have hpb₂ := (isPullback_comp_restrict_iff p f₁ U hCart hP₁ hP₂ hpb₁ P₂').mpr hq'
    refine ⟨U, hηU, hne₂, hCart, hP₂, P₂', hpb₂, ?_⟩
    exact (isSubLcOver_comp_iff hX₁ f₁ p hp hX₂ Ω hΩ hK U
      (isRCartierPullback_restrict_add_smul p f₁ U hB₂' (hpb₁.isCartier hCart) hq' t)).mpr hsub₁

end MMP.Flips
