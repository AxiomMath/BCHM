module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Discriminant.Defs
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibration
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.KltTrivialFibration
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Discriminant.GenericLocusResolution
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Discriminant.SmoothBaseChangeResolution
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Discriminant.SmoothBaseChangeSnc
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Discriminant.ThresholdTransfer
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.Attained
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.KltTrivialSubLcGeneric
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.KltTrivialBaseChange
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibrationContraction
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform
public import MMP.RingTheory.Kaehler.PluriformProduct
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.Discriminant.GenericLocusResolution
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.Discriminant.SmoothBaseChangeResolution
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.FiniteBaseChangeSubLc
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.Discriminant.SmoothBaseChangeSnc
import all MMP.AlgebraicGeometry.Divisor.ExceptionalTransform

/-!
# The positive part of the discriminant lies over a fixed bad locus

Let `f : (X, B) → Y` be a klt-trivial fibration over a field `k` of characteristic zero. There is
a proper closed subset `Z ⊊ Y` with the following property: for every proper, dominant,
generically finite morphism `α : Y' ⟶ Y` of `k`-varieties from a normal variety `Y'`, if `B_{Y'}`
is the discriminant of the fibration `f' : (X', B') → Y'` induced by `α`, then every prime divisor
`P'` of `Y'` whose generic point `η_{P'}` satisfies `α(η_{P'}) ∉ Z` has `coeff_{P'}(B_{Y'}) ≤ 0`.

The set `Z` is the complement of an open `T° ⊆ Y` over which a log resolution `p : X̃ → Y` of
`(X, Supp B)` is smooth and its boundary is relatively snc; over `T°` the induced fibration is,
near `η_{P'}`, a smooth base change of `p`, whose boundary has coefficients `≤ 1` along horizontal
components only, so the pair is sub-lc over `η_{P'}` with the full fibre `P'` added.

## Main results

* `Flips.IsKltTrivialFibration.exists_isClosed_discriminant_nonpos`: there is a proper closed
  `Z ⊊ Y` such that the discriminant of every induced fibration has nonpositive coefficient along
  every prime divisor whose generic point maps outside `Z`.

## Implementation notes

The discriminant `B_{Y'}` is `Flips.discriminant` of `f'` for the structure morphism `ν_X ≫ s_X`
of `X'` and the canonical divisor `K_{X'} = div_{X'}(ν_X^* Ω)`, as in `Flips.IsInducedFibration`;
it does not depend on the data `(φ', D')` of the induced fibration, which are quantified over. The
boundary `B'` of the induced fibration is an `ℝ`-divisor, as in `Flips.IsInducedFibration`, while
`B` is the `ℚ`-divisor of the klt-trivial fibration regarded as an `ℝ`-divisor. That `α` is a
morphism of `k`-varieties is the equation `α ≫ s_Y = s_{Y'}`, and *generically finite* is the
finiteness of `k(Y')` over `k(Y)` through `α^*`. A proper closed subset is a closed set `Z` with
`Z ≠ Set.univ`. Ambro works over `ℂ`; here `k` is any field of characteristic zero.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-- Opens of a Noetherian compact scheme are compact. -/
private theorem compactSpace_opens_bl {Z : Scheme.{u}} [IsLocallyNoetherian Z] [CompactSpace Z]
    (V : Z.Opens) : CompactSpace V := by
  haveI : IsNoetherian Z := {}
  exact isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)

/-- An open immersion from a nonempty scheme into an irreducible scheme is dominant. -/
private theorem isDominant_of_isOpenImmersion_bl {A B : Scheme.{u}} [IrreducibleSpace B]
    (j : A ⟶ B) [IsOpenImmersion j] [Nonempty A] : IsDominant j :=
  ⟨(j.isOpenEmbedding.isOpen_range).dense (Set.range_nonempty _)⟩

/-- Near the generic point of a prime divisor `P'` of a normal variety over a perfect field, there
is an open `U ⊆ O` avoiding a given closed set not containing `η_{P'}`, on which `P'` is a smooth
prime divisor. -/
private theorem exists_open_smooth_primeDivisor {k : Type u} [Field k] [PerfectField k]
    {Y' : Scheme.{u}} {sY' : Y' ⟶ Spec (.of k)} [IsIntegral Y'] [IsLocallyNoetherian Y']
    [IsNormal Y'] (hY' : IsNormalVariety k sY') (P' : Mori.PrimeDivisor Y') (O : Y'.Opens)
    (hO : P'.genericPoint ∈ O) (G : Set Y') (hG : IsClosed G) (hηG : P'.genericPoint ∉ G) :
    ∃ U : Y'.Opens, P'.genericPoint ∈ U ∧ U ≤ O ∧ Disjoint (U : Set Y') G ∧
      ∃ P : Mori.PrimeDivisor U.toScheme, OpenWeilRestriction.primeDivisorMap U.ι P = P' ∧
        IsSmoothScheme (P.idealSheaf.subschemeι ≫ U.ι ≫ sY') := by
  classical
  haveI : LocallyOfFiniteType sY' := hY'.1.toLocallyOfFiniteType
  set η := P'.genericPoint with hη
  set J := P'.idealSheaf with hJ
  haveI : IsIntegral J.subscheme := P'.integral
  have hJgen : J.subschemeι (genericPoint J.subscheme) = η := rfl
  have hgsm : genericPoint J.subscheme ∈ (J.subschemeι ≫ sY').smoothLocus :=
    Scheme.Hom.genericPoint_mem_smoothLocus_of_perfectField _
  let F : Set Y' := J.subschemeι '' ((J.subschemeι ≫ sY').smoothLocus : Set J.subscheme)ᶜ
  have hF : IsClosed F := J.subschemeι.isClosedEmbedding.isClosedMap _
    (J.subschemeι ≫ sY').smoothLocus.isOpen.isClosed_compl
  have hηF : η ∉ F := by
    rintro ⟨z, hz, hzη⟩
    rw [← hJgen] at hzη
    exact hz (J.subschemeι.isClosedEmbedding.injective hzη ▸ hgsm)
  let U : Y'.Opens := O ⊓ ⟨Fᶜ, hF.isOpen_compl⟩ ⊓ ⟨Gᶜ, hG.isOpen_compl⟩
  have hηU : η ∈ U := ⟨⟨hO, hηF⟩, hηG⟩
  have hηE : (⟨η, hηU⟩ : U).1 ∈ P'.support := MMP.Flips.primeDivisor_genericPoint_mem_support P'
  obtain ⟨A, hA⟩ := MMP.Threefold.Mori.OpenRestriction.exists_primeDivisorMap_eq_of_mem_support
    U.ι P' ⟨η, hηU⟩ hηE
  refine ⟨U, hηU, fun y hy => hy.1.1, Set.disjoint_left.2 fun y hy hyG => hy.2 hyG, A, hA, ?_⟩
  have hcomap : J.comap U.ι = A.idealSheaf := by
    rw [← MMP.Threefold.Mori.OpenRestriction.idealSheaf_comap_primeDivisorMap U.ι A, hA]
  refine (MMP.Threefold.Mori.OpenRestriction.isSmoothScheme_comap_iff U.ι sY' J A.idealSheaf
    hcomap).mpr ?_
  intro z hz
  by_contra hzs
  have hzF : J.subschemeι z ∈ F := ⟨z, hzs, rfl⟩
  obtain ⟨y, hy⟩ := hz
  have hyF : U.ι y ∈ F := by
    rw [hy]
    exact hzF
  exact y.2.1.2 hyF

/-- **Restriction of the pull-back of a Weil divisor to a smaller open.** If `D₁` is a pull-back of
`C` along `U₁ ⟶ Y' ⟶ Y` then its restriction to `U₂ ⊆ U₁` is a pull-back along
`U₂ ⟶ Y' ⟶ Y`. -/
private theorem isPullback_comapDomain_of_le {Y Y' : Scheme.{u}} [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] [IsIntegral Y'] [IsLocallyNoetherian Y'] [IsNormal Y']
    (α : Y' ⟶ Y) [IsDominant α] (U₁ U₂ : Y'.Opens) [Nonempty U₁] [Nonempty U₂] (h : U₂ ≤ U₁)
    (C : Divisor Y)
    {hB₁ : ∀ Z : irreducibleComponents U₁, (U₁.ι ≫ α) (componentGenericPoint U₁ Z) ∉ C.supp}
    {D₁ : Divisor U₁} (h₁ : C.IsPullback (U₁.ι ≫ α) hB₁ D₁)
    (hB₂ : ∀ Z : irreducibleComponents U₂, (U₂.ι ≫ α) (componentGenericPoint U₂ Z) ∉ C.supp) :
    haveI : IsDominant (Y'.homOfLE h) := isDominant_of_isOpenImmersion_bl _
    C.IsPullback (U₂.ι ≫ α) hB₂
      (Finsupp.comapDomain (OpenWeilRestriction.primeDivisorMap (Y'.homOfLE h)) D₁
        (OpenWeilRestriction.primeDivisorMap_injective (Y'.homOfLE h)).injOn : Divisor U₂) := by
  haveI hjd : IsDominant (Y'.homOfLE h) := isDominant_of_isOpenImmersion_bl _
  haveI : IsDominant U₁.ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty U₁
  haveI : IsDominant U₂.ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty U₂
  haveI : IsDominant (U₁.ι ≫ α) := inferInstance
  haveI : IsDominant (U₂.ι ≫ α) := inferInstance
  set j := Y'.homOfLE h with hj
  have hjι : j ≫ U₁.ι = U₂.ι := Scheme.homOfLE_ι Y' h
  intro O φ hφ E hE
  obtain ⟨Z0⟩ : Nonempty (irreducibleComponents Y) := ⟨MMP.Mori.pointComponent
    ((U₂.ι ≫ α) E.genericPoint)⟩
  set E₁ := OpenWeilRestriction.primeDivisorMap j E with hE₁
  have hgp : E₁.genericPoint = j E.genericPoint :=
    OpenWeilRestriction.genericPoint_primeDivisorMap j E
  have hE₁mem : (E₁.support ∩ (U₁.ι ≫ α) ⁻¹ᵁ O).Nonempty := by
    have hmem : E.genericPoint ∈ (U₂.ι ≫ α) ⁻¹ᵁ O := (E.genericPoint_mem_iff _).mpr hE
    refine ⟨E₁.genericPoint, MMP.Flips.primeDivisor_genericPoint_mem_support E₁, ?_⟩
    change (U₁.ι ≫ α) E₁.genericPoint ∈ O
    rw [hgp]
    have : (U₂.ι ≫ α) E.genericPoint = (U₁.ι ≫ α) (j E.genericPoint) := by
      rw [← hjι]; rfl
    rw [← this]
    exact hmem
  have e1 := h₁ O φ hφ E₁ hE₁mem
  rw [ordUnit_pullbackComponent_eq_ord_evalFF (C := C) (hC := hB₁) hφ E₁ hE₁mem Z0] at e1
  rw [ordUnit_pullbackComponent_eq_ord_evalFF (C := C) (hC := hB₂) hφ E hE Z0]
  change (D₁.coeff E₁) = _
  rw [e1]
  have hc : functionFieldMap (U₂.ι ≫ α) (MMP.Threefold.Mori.Helpers.evalFF Z0
      (φ : MMP.Mori.RationalFunctions Y)) =
      functionFieldMap j (functionFieldMap (U₁.ι ≫ α) (MMP.Threefold.Mori.Helpers.evalFF Z0
      (φ : MMP.Mori.RationalFunctions Y))) := by
    rw [MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply j (U₁.ι ≫ α)]
    exact DFunLike.congr_fun (MMP.Positivity.DivisorOver.functionFieldMap_congr
      (by rw [← Category.assoc, hjι] : U₂.ι ≫ α = j ≫ (U₁.ι ≫ α))) _
  rw [hc]
  exact (MMP.Positivity.ord_functionFieldMap_of_isIso j E E₁ hgp.symm _).symm

/-- The order along `E ⊆ U₂` of the pull-back of a form to `U₂` is the order along the prime
divisor of `U₁` it induces of the pull-back to `U₁`. -/
private theorem ordForm_pullback_homOfLE {k : Type u} [Field k] [CharZero k]
    {Y Y' : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [LocallyOfFiniteType sY]
    [IsIntegral Y'] [IsLocallyNoetherian Y'] [IsNormal Y']
    (α : Y' ⟶ Y) [IsDominant α] {U₁ U₂ : Y'.Opens} [Nonempty U₁] [Nonempty U₂]
    (h : U₂ ≤ U₁) [LocallyOfFiniteType ((U₁.ι ≫ α) ≫ sY)]
    [LocallyOfFiniteType ((U₂.ι ≫ α) ≫ sY)]
    {l : ℕ} (hl : topologicalKrullDim Y = l) (h₁ : topologicalKrullDim U₁ = l)
    (h₂ : topologicalKrullDim U₂ = l) (ω : RationalPluriForms sY l 1)
    (E : Mori.PrimeDivisor U₂) :
    E.ordForm (pullbackRationalPluriForms sY (U₂.ι ≫ α) ω) =
      MMP.Mori.PrimeDivisor.ordForm (OpenWeilRestriction.primeDivisorMap (Y'.homOfLE h) E)
        (pullbackRationalPluriForms sY (U₁.ι ≫ α) ω) := by
  haveI hjd : IsDominant (Y'.homOfLE h) := isDominant_of_isOpenImmersion_bl _
  haveI : IsDominant U₁.ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty U₁
  haveI : IsDominant U₂.ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty U₂
  haveI : IsDominant (U₁.ι ≫ α) := inferInstance
  haveI : IsDominant (U₂.ι ≫ α) := inferInstance
  set j := Y'.homOfLE h with hj
  have hjι : j ≫ U₁.ι = U₂.ι := Scheme.homOfLE_ι Y' h
  have e : j ≫ (U₁.ι ≫ α) = U₂.ι ≫ α := by rw [← Category.assoc, hjι]
  haveI : IsDominant (j ≫ (U₁.ι ≫ α)) := inferInstance
  haveI : LocallyOfFiniteType (j ≫ (U₁.ι ≫ α) ≫ sY) := inferInstance
  haveI : LocallyOfFiniteType ((j ≫ (U₁.ι ≫ α)) ≫ sY) := by rw [Category.assoc]; infer_instance
  rw [IsSubLcOverGenericPoint.ordForm_pullback_congr' e.symm ω E]
  have hc := IsSubLcOverGenericPoint.pullbackRationalPluriForms_comp' (sX := sY) (U₁.ι ≫ α) j hl
    h₁ h₂ ω
  rw [← hc]
  have hbij : Function.Bijective (functionFieldMap j) :=
    MMP.Mori.functionFieldMap_bijective_of_isOpenImmersion j ⊤ ⟨Classical.arbitrary _, trivial⟩
  have hd : letI := functionFieldAlgebra ((U₁.ι ≫ α) ≫ sY)
      (Algebra.trdeg k U₁.toScheme.functionField).toNat = l :=
    toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := (U₁.ι ≫ α) ≫ sY) h₁
  exact MMP.Positivity.ordForm_pullbackRationalPluriForms_of_isIso j hbij hd E
    (OpenWeilRestriction.primeDivisorMap j E)
    (OpenWeilRestriction.genericPoint_primeDivisorMap j E).symm _

/-- The restriction of a divisor `R` of `U₁` to `U₂ ⊆ U₁` is `R(P₁) P₂`, if `P₂` induces `P₁` and
the other components of `R` do not meet `U₂`. -/
private theorem comapDomain_eq_single_bl {Y' : Scheme.{u}} [IsIntegral Y'] [IsLocallyNoetherian Y']
    [IsNormal Y'] {U₁ U₂ : Y'.Opens} (h : U₂ ≤ U₁) (R : Divisor U₁) (P₁ : Mori.PrimeDivisor U₁)
    (P₂ : Mori.PrimeDivisor U₂) (hP : OpenWeilRestriction.primeDivisorMap (Y'.homOfLE h) P₂ = P₁)
    (G : Set Y') (hdisj : Disjoint (U₂ : Set Y') G)
    (hG : ∀ Q ∈ R.support, Q ≠ P₁ → U₁.ι Q.genericPoint ∈ G) :
    (Finsupp.comapDomain (OpenWeilRestriction.primeDivisorMap (Y'.homOfLE h)) R
      (OpenWeilRestriction.primeDivisorMap_injective (Y'.homOfLE h)).injOn : Divisor U₂) =
      Finsupp.single P₂ (R P₁) := by
  classical
  set j := Y'.homOfLE h with hj
  have hjι : j ≫ U₁.ι = U₂.ι := Scheme.homOfLE_ι Y' h
  ext Q
  change R (OpenWeilRestriction.primeDivisorMap j Q) = (Finsupp.single P₂ (R P₁) : Divisor U₂) Q
  by_cases hQ : Q = P₂
  · subst hQ
    rw [hP, Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne hQ]
    by_contra hne
    have hsupp : OpenWeilRestriction.primeDivisorMap j Q ∈ R.support :=
      Finsupp.mem_support_iff.mpr hne
    have hne1 : OpenWeilRestriction.primeDivisorMap j Q ≠ P₁ := fun heq =>
      hQ (OpenWeilRestriction.primeDivisorMap_injective j (heq.trans hP.symm))
    have hmem := hG _ hsupp hne1
    have hgp : Mori.PrimeDivisor.genericPoint (OpenWeilRestriction.primeDivisorMap j Q) =
        j (Mori.PrimeDivisor.genericPoint Q) := OpenWeilRestriction.genericPoint_primeDivisorMap j Q
    rw [hgp] at hmem
    have : U₁.ι (j Q.genericPoint) = U₂.ι Q.genericPoint := by
      rw [← hjι]; rfl
    rw [this] at hmem
    have hU : U₂.ι Q.genericPoint ∈ (U₂ : Set Y') := by
      have : U₂.ι Q.genericPoint ∈ Set.range U₂.ι := ⟨_, rfl⟩
      rwa [Scheme.Opens.range_ι] at this
    exact Set.disjoint_left.1 hdisj hU hmem

/-- A closed subset of `Y'` containing the generic points of the components of `R` other than
`P₁` but not that of `P₁`. -/
private theorem exists_closed_avoid_bl {Y' : Scheme.{u}} [IsIntegral Y'] [IsLocallyNoetherian Y']
    [IsNormal Y'] (U₁ : Y'.Opens) (R : Divisor U₁) (P₁ : Mori.PrimeDivisor U₁) :
    ∃ G : Set Y', IsClosed G ∧ U₁.ι P₁.genericPoint ∉ G ∧
      ∀ Q ∈ R.support, Q ≠ P₁ → U₁.ι Q.genericPoint ∈ G := by
  classical
  refine ⟨⋃ Q ∈ R.support.filter (· ≠ P₁), closure {U₁.ι Q.genericPoint},
    isClosed_biUnion_finset fun Q _ => isClosed_closure, ?_, ?_⟩
  · intro hmem
    obtain ⟨Q, hQ, hηQ⟩ := Set.mem_iUnion₂.1 hmem
    have hQP : Q ≠ P₁ := (Finset.mem_filter.1 hQ).2
    refine hQP (MMP.Positivity.PrimeDivisor.eq_of_genericPoint_specializes ?_)
    have h1 : U₁.ι Q.genericPoint ⤳ U₁.ι P₁.genericPoint := specializes_iff_mem_closure.2 hηQ
    exact U₁.ι.isOpenEmbedding.isInducing.specializes_iff.1 h1
  · intro Q hQ hQP
    exact Set.mem_iUnion₂.2 ⟨Q, Finset.mem_filter.2 ⟨hQ, hQP⟩, subset_closure rfl⟩

/-- The boundary of the fibration induced on a `ℚ`-Cartier pull-back is rational: if the real
pull-back of a `ℚ`-Cartier `ℚ`-divisor `P` is `K' + G` for a divisor `K'`, then `G` is the
`ℝ`-divisor of a `ℚ`-divisor. -/
private theorem exists_qDivisor_toRDivisor_eq_bl {X X' : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X']
    [CompactSpace X'] (ν : X' ⟶ X) [IsDominant ν] {P : QDivisor X} (hP : P.IsQCartier)
    {K' : Divisor X'} {G : RDivisor X'}
    (h : IsRCartierPullback ν (QDivisor.toRDivisor P) (Divisor.toRDivisor K' + G)) :
    ∃ B' : QDivisor X', QDivisor.toRDivisor B' = G := by
  obtain ⟨N, hN, D₀, hD₀, hD₀c⟩ := QDivisor.IsQCartier.exists_pos hP
  have h2 := isRCartierPullback_of_zsmul_eq ν hN hD₀c hD₀.symm
    ⟨_, Divisor.isPullback_pullback hD₀c (map_componentGenericPoint_notMem_supp_of_isDominant ν D₀)⟩
  have h3 := IsRCartierPullback.eq ν h h2
  refine ⟨(1 / (N : ℚ)) • Divisor.toQDivisor (D₀.pullback hD₀c
    (map_componentGenericPoint_notMem_supp_of_isDominant ν D₀)) - Divisor.toQDivisor K', ?_⟩
  ext E
  have h4 := congrArg (fun G : RDivisor X' => G.coeff E) h3
  simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_smul,
    smul_eq_mul] at h4
  simp only [QDivisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_sub, DivisorWithCoeffs.coeff_smul,
    Divisor.coeff_toQDivisor, smul_eq_mul]
  push_cast
  linarith

/-- **The positive part of the discriminant lies over a fixed bad locus.** Let `f : (X, B) → Y`
be a klt-trivial fibration over a field of characteristic zero, with the form `Ω` and the data
`(r, φ, D)`. There is a proper closed subset `Z ⊊ Y` such that for every proper, dominant,
generically finite morphism `α : Y' ⟶ Y` of `k`-varieties from a normal variety `Y'` and every
fibration `f' : (X', B') → Y'` induced by `α` (with `ν_X : X' ⟶ X`), every prime divisor `P'` of
`Y'` with `α(η_{P'}) ∉ Z` has non-positive coefficient in the discriminant of `f'`, computed with
`K_{X'} = div_{X'}(ν_X^* Ω)`. -/
@[mmp "lem_cbf_discriminant_bad_locus"]
public theorem IsKltTrivialFibration.exists_isClosed_discriminant_nonpos {k : Type u} [Field k]
    [CharZero k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : X ⟶ Y} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : QDivisor X}
    {r : ℕ} {φ : (RationalFunctions X)ˣ} {D : QDivisor Y}
    (h : IsKltTrivialFibration sX sY f n Ω B r φ D) :
    ∃ Z : Set Y, IsClosed Z ∧ Z ≠ Set.univ ∧
      ∀ (Y' : Scheme.{u}) (sY' : Y' ⟶ Spec (.of k)) [IsIntegral Y'] [IsLocallyNoetherian Y']
        [IsNormal Y'] (α : Y' ⟶ Y) [IsProper α] [IsDominant α],
        IsNormalVariety k sY' → α ≫ sY = sY' →
        (letI := functionFieldMapAlgebra α; Module.Finite Y.functionField Y'.functionField) →
        ∀ (X' : Scheme.{u}) [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X']
          [CompactSpace X'] (νX : X' ⟶ X) [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)]
          (f' : X' ⟶ Y') (B' : RDivisor X') (φ' : (RationalFunctions X')ˣ) (D' : QDivisor Y'),
          IsInducedFibration sX f α n Ω (QDivisor.toRDivisor B) φ D νX f' B' φ' D' →
          ∀ P' : Mori.PrimeDivisor Y', α P'.genericPoint ∉ Z →
            discriminant (νX ≫ sX) f' n (divisorOfForm (pullbackRationalPluriForms sX νX Ω))
              B' P' ≤ 0 := by
  classical
  have hc : IsContraction k sY sX f := h.1
  have hXn : IsNormalVariety k sX := h.2.1
  have hYn : IsNormalVariety k sY := h.2.2.1
  have hΩ : Ω ≠ 0 := h.2.2.2.1
  have hK : (divisorOfForm Ω).IsCanonicalDivisor sX n := h.2.2.2.2.1
  have hQC : (Divisor.toQDivisor (divisorOfForm Ω) + B).IsQCartier := h.2.2.2.2.2.1
  have hn : topologicalKrullDim X = n := hK.topologicalKrullDim_eq
  haveI : LocallyOfFiniteType sY := hYn.1.toLocallyOfFiniteType
  haveI := hYn.1.toQuasiCompact
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  obtain ⟨V, hVI, hVL, hVN, μ, hμP, hμ, -, hVvar, hVsm, hrest⟩ :=
    h.exists_resolution_relativeSNC
  haveI : IsDominant μ := hμ.isDominant
  haveI : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace μ
  obtain ⟨Bt, G, T₀, ⟨hBs, hpbB⟩, hGsnc, hdense, hT₀le, hBG, hcontr, hpT, hGT, hrsp⟩ := hrest
  haveI : LocallyOfFiniteType (μ ≫ sX) := hcontr.isVariety_source.toLocallyOfFiniteType
  have hpbR : IsRCartierPullback μ
      (Divisor.toRDivisor (divisorOfForm Ω) + QDivisor.toRDivisor B)
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX μ Ω)) +
        QDivisor.toRDivisor Bt) := by
    have h1 := isRCartierPullback_of_isPullback_res μ hQC hpbB
    simpa only [map_add, QDivisor.toRDivisor_toQDivisor] using h1
  refine ⟨(T₀ : Set Y)ᶜ, T₀.isOpen.isClosed_compl, ?_, ?_⟩
  · intro hZ
    obtain ⟨y, hy⟩ := hdense.nonempty
    have : y ∈ (T₀ : Set Y)ᶜ := by rw [hZ]; trivial
    exact this hy
  intro Y' sY' _ _ _ α _ _ hY'n hαs hα X' _ _ _ _ νX _ _ f' B' φ' D' hind P' hP'
  have hRC' : IsRCartierPullback νX
      (QDivisor.toRDivisor (Divisor.toQDivisor (divisorOfForm Ω) + B))
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) + B') := by
    unfold IsInducedFibration at hind
    obtain ⟨-, -, -, -, hRC, -⟩ := hind
    simpa only [map_add, QDivisor.toRDivisor_toQDivisor] using hRC
  obtain ⟨B'q, rfl⟩ := exists_qDivisor_toRDivisor_eq_bl νX hQC hRC'
  have hY'v : Mori.IsVariety k sY' := hY'n.1
  have hcontr' : IsContraction k sY' (f' ≫ sY') f' := hind.isContraction hc hY'v
  haveI : IsProper f' := hcontr'.isProper
  haveI : Surjective f' := Scheme.Hom.surjective_of_isIso_app f' hcontr'.isIso_app
  haveI : IsDominant f' := inferInstance
  have hKlt := h.of_isInducedFibration hY'n hαs hα hind
  have hsub := hKlt.isSubLcOverGenericPoint
  have hΩ' : pullbackRationalPluriForms sX νX Ω ≠ 0 := hKlt.2.2.2.1
  haveI hlftY' : LocallyOfFiniteType sY' := hY'v.toLocallyOfFiniteType
  haveI := hY'v.toQuasiCompact
  haveI : CompactSpace Y' := QuasiCompact.compactSpace_of_compactSpace sY'
  have hηT : α P'.genericPoint ∈ T₀ := by simpa using hP'
  obtain ⟨l, hl⟩ := Helpers_lem_bqp_exceptional_contracted.exists_nat_topologicalKrullDim sY
  obtain ⟨b⟩ := MMP.Fourfold.exists_basis_topForms (sX := sY) hl
  let ω : RationalPluriForms sY l 1 := ZTensorPower.basis b 1 ()
  have hω : ω ≠ 0 := (ZTensorPower.basis b 1).ne_zero ()
  haveI hlftα : LocallyOfFiniteType (α ≫ sY) := by rw [hαs]; exact hlftY'
  have hdimY' : topologicalKrullDim Y' = topologicalKrullDim Y :=
    IsSubLcOverGenericPoint.topologicalKrullDim_eq_of_finite_functionField' (sW := sY) α hα
  have hUl : ∀ U : Y'.Opens, Nonempty U → topologicalKrullDim U = l := fun U hU => by
    haveI := hU
    haveI := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty U
    exact (Helpers_lem_bcv_model_dlt_lc.topologicalKrullDim_opens_eq (sX := sY') hY'n U).trans
      (hdimY'.trans hl)
  let O : Y'.Opens := α ⁻¹ᵁ T₀ ⊓ Mori.smoothLocus sY'
  have hηO : P'.genericPoint ∈ O := by
    refine ⟨hηT, ?_⟩
    exact MMP.Positivity.PrimeDivisor.genericPoint_mem_smoothLocus hY'n P'
  haveI : Nonempty O := ⟨⟨_, hηO⟩⟩
  haveI : CompactSpace O := compactSpace_opens_bl O
  have hbc₁ := IsContraction.exists_isSmoothScheme_pullback_isRCartierPullback hμ hcontr hVsm
    hT₀le hpT hn hΩ (QDivisor.toRDivisor Bt) hY'v hαs hα (U' := O) le_rfl
  obtain ⟨hW₁, hlnW₁, hnW₁, hcW₁, hdfst₁, hdsnd₁, hsmW₁, hsm₁, hpr₁, hsu₁, hFF₁, hforms₁⟩ := hbc₁
  obtain ⟨R₁, hR₁pos, hR₁pb, -⟩ := hforms₁ l hl ω hω
  obtain ⟨P₁, hP₁⟩ := MMP.Threefold.Mori.OpenRestriction.exists_primeDivisorMap_eq_of_mem_support
    O.ι P' ⟨P'.genericPoint, hηO⟩ (MMP.Flips.primeDivisor_genericPoint_mem_support P')
  have hR₁P : 0 ≤ R₁ P₁ := Finsupp.le_def.1 hR₁pos P₁
  obtain ⟨r, hr⟩ : ∃ r : ℕ, R₁ P₁ = (r : ℤ) := ⟨(R₁ P₁).toNat, (Int.toNat_of_nonneg hR₁P).symm⟩
  obtain ⟨G₁, hG₁cl, hηG₁, hG₁supp⟩ := exists_closed_avoid_bl O R₁ P₁
  have hηG : P'.genericPoint ∉ G₁ := by
    have : O.ι P₁.genericPoint = P'.genericPoint := by
      rw [← hP₁]; exact (OpenWeilRestriction.genericPoint_primeDivisorMap O.ι P₁).symm
    rwa [this] at hηG₁
  obtain ⟨U, hηU, hUO, hUG, P, hP, hPs⟩ :=
    exists_open_smooth_primeDivisor hY'n P' O hηO G₁ hG₁cl hηG
  haveI : Nonempty U := ⟨⟨_, hηU⟩⟩
  haveI : CompactSpace U := compactSpace_opens_bl U
  haveI hUd : IsDominant U.ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty U
  haveI hOd : IsDominant O.ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty O
  have hUU' : U ≤ α ⁻¹ᵁ T₀ ⊓ Mori.smoothLocus sY' := hUO
  set j := Y'.homOfLE hUO with hj
  haveI : IsDominant j := isDominant_of_isOpenImmersion_bl j
  have hjι : j ≫ O.ι = U.ι := Scheme.homOfLE_ι Y' hUO
  have hjP : OpenWeilRestriction.primeDivisorMap j P = P₁ := by
    apply AlgebraicGeometry.PrimeDivisor.genericPoint_injective
    apply O.ι.isOpenEmbedding.injective
    have h1 : O.ι (OpenWeilRestriction.primeDivisorMap j P).genericPoint =
        U.ι P.genericPoint := by
      rw [OpenWeilRestriction.genericPoint_primeDivisorMap j P, ← Scheme.Hom.comp_apply, hjι]
    have h2 : U.ι P.genericPoint = P'.genericPoint := by
      rw [← hP]; exact (OpenWeilRestriction.genericPoint_primeDivisorMap U.ι P).symm
    have h3 : O.ι P₁.genericPoint = P'.genericPoint := by
      rw [← hP₁]; exact (OpenWeilRestriction.genericPoint_primeDivisorMap O.ι P₁).symm
    exact h1.trans (h2.trans h3.symm)
  haveI : LocallyOfFiniteType ((O.ι ≫ α) ≫ sY) := by rw [Category.assoc, hαs]; infer_instance
  haveI : LocallyOfFiniteType ((U.ι ≫ α) ≫ sY) := by rw [Category.assoc, hαs]; infer_instance
  have hpbU := isPullback_comapDomain_of_le α O U hUO (divisorOfForm ω) hR₁pb
    (map_componentGenericPoint_notMem_supp_of_isDominant (U.ι ≫ α) _)
  have hS := comapDomain_eq_single_bl hUO R₁ P₁ P hjP G₁ hUG hG₁supp
  have hdimO := hUl O ‹_›
  have hdimU := hUl U ‹_›
  have hD : (Finsupp.comapDomain (OpenWeilRestriction.primeDivisorMap j)
      (divisorOfForm (pullbackRationalPluriForms sY (O.ι ≫ α) ω) - R₁)
      (OpenWeilRestriction.primeDivisorMap_injective j).injOn : Divisor U) =
      divisorOfForm (pullbackRationalPluriForms sY (U.ι ≫ α) ω) -
        Finsupp.single P (r : ℤ) := by
    ext Q
    have e1 := ordForm_pullback_homOfLE α hUO hl hdimO hdimU ω Q
    have e3 := congrArg (fun D : Divisor U => D Q) hS
    simp only [hr] at e3
    change (divisorOfForm (pullbackRationalPluriForms sY (O.ι ≫ α) ω) - R₁)
        (OpenWeilRestriction.primeDivisorMap j Q) =
      (divisorOfForm (pullbackRationalPluriForms sY (U.ι ≫ α) ω) -
        Finsupp.single P (r : ℤ)) Q
    rw [Finsupp.sub_apply, Finsupp.sub_apply, ← e3]
    have e4 : (divisorOfForm (pullbackRationalPluriForms sY (U.ι ≫ α) ω)).coeff Q =
        (divisorOfForm (pullbackRationalPluriForms sY (O.ι ≫ α) ω)).coeff
          (OpenWeilRestriction.primeDivisorMap j Q) := by
      rw [coeff_divisorOfForm, coeff_divisorOfForm]
      exact e1
    change (divisorOfForm (pullbackRationalPluriForms sY (O.ι ≫ α) ω)).coeff
        (OpenWeilRestriction.primeDivisorMap j Q) - _ =
      (divisorOfForm (pullbackRationalPluriForms sY (U.ι ≫ α) ω)).coeff Q - _
    rw [e4]
    rfl
  have hR : (divisorOfForm ω).IsPullback (U.ι ≫ α)
      (map_componentGenericPoint_notMem_supp_of_isDominant (U.ι ≫ α) _)
      (divisorOfForm (pullbackRationalPluriForms sY (U.ι ≫ α) ω) - Finsupp.single P (r : ℤ)) := by
    rw [← hD]
    exact hpbU
  have hbc := IsContraction.exists_isSmoothScheme_pullback_isRCartierPullback hμ hcontr hVsm
    hT₀le hpT hn hΩ (QDivisor.toRDivisor Bt) hY'v hαs hα (U' := U) hUU'
  obtain ⟨hWv, hlnW, hnW, hcW, hdfst, hdsnd, hsmW, hsmooth, hproper, hsurj, hFF, hforms⟩ := hbc
  obtain ⟨R₂, hR₂pos, hR₂pb, B₁, GR, hB₁, hGR, hmain⟩ := hforms l hl ω hω
  haveI : IsIntegral (pullback (μ ≫ f) (U.ι ≫ α) : Scheme.{u}) := hWv.toIsIntegral
  haveI : LocallyOfFiniteType (pullback.fst (μ ≫ f) (U.ι ≫ α) ≫ μ ≫ sX) :=
    hWv.toLocallyOfFiniteType
  have hBG' : ∀ E, (QDivisor.toRDivisor Bt).coeff E ≠ 0 → E ∈ G.support := fun E hE =>
    hBG E (by rw [QDivisor.coeff_toRDivisor] at hE; exact_mod_cast hE)
  have hGT' : ∀ E ∈ G.support, (∃ x ∈ E.support, (μ ≫ f) x ∈ T₀) →
      (μ ≫ f) E.genericPoint = genericPoint Y ∧ (QDivisor.toRDivisor Bt).coeff E < 1 :=
    fun E hE hx => by
      obtain ⟨h1, h2⟩ := hGT E hE hx
      refine ⟨h1, ?_⟩
      rw [QDivisor.coeff_toRDivisor]
      exact_mod_cast h2
  have hmem := IsContraction.one_add_mem_lcThresholdSet_pullback (sX := sX) (sY := sY) (f := f)
    hμ hcontr hVsm hT₀le hpT hn hΩ (QDivisor.toRDivisor Bt) hGsnc hBG' hGT' hrsp hY'v hαs hα hUU'
    P hPs hl hω r hR (B₁ - GR) hmain
  have hset := IsInducedFibration.lcThresholdSet_eq_pullbackSnd (sX := sX) hXn (sY := sY)
    (f := f) hμ hcontr hVsm hT₀le hpT hn hΩ hpbR hY'v hαs hα hUU' hind (B'' := B₁ - GR) hmain P
  have hmem' : (1 + (r : ℝ)) ∈ {t : ℝ | ∃ (U₀ : Y'.Opens)
      (_ : (OpenWeilRestriction.primeDivisorMap U.ι P).genericPoint ∈ U₀)
      (_ : Nonempty (f' ⁻¹ᵁ U₀))
      (_ : Divisor.IsCartier (DivisorWithCoeffs.restrictOpen U₀
        (Finsupp.single (OpenWeilRestriction.primeDivisorMap U.ι P) 1 : Divisor Y')))
      (hB : ∀ Z : irreducibleComponents (f' ⁻¹ᵁ U₀),
        (f' ∣_ U₀) (componentGenericPoint (f' ⁻¹ᵁ U₀) Z) ∉
          DivisorWithCoeffs.supp (DivisorWithCoeffs.restrictOpen U₀
            (Finsupp.single (OpenWeilRestriction.primeDivisorMap U.ι P) 1 : Divisor Y')))
      (P₁ : Divisor (f' ⁻¹ᵁ U₀)),
        Divisor.IsPullback (f' ∣_ U₀) (DivisorWithCoeffs.restrictOpen U₀
          (Finsupp.single (OpenWeilRestriction.primeDivisorMap U.ι P) 1 : Divisor Y')) hB P₁ ∧
          IsSubLcOver (νX ≫ sX) f' U₀ n (divisorOfForm (pullbackRationalPluriForms sX νX Ω))
            ((QDivisor.toRDivisor B'q).restrictOpen (f' ⁻¹ᵁ U₀) + t • Divisor.toRDivisor P₁)} := by
    rw [hset]
    exact hmem
  subst hP
  have hle := (IsSubLcOverGenericPoint.mem_lcThresholdSet_iff_le f'
    (pullbackRationalPluriForms sX νX Ω) hΩ' (QDivisor.toRDivisor B'q) hsub
    (OpenWeilRestriction.primeDivisorMap U.ι P)
    (1 + (r : ℝ))).mp hmem'
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  unfold discriminant
  linarith

end MMP.Flips
