module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.Defs
public import MMP.AlgebraicGeometry.Toroidal.SncBase.BaseModification
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Defs
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.Defs
public import MMP.AlgebraicGeometry.Toroidal.Saturation.DSaturated
public import MMP.AlgebraicGeometry.Toroidal.SncBase
public import MMP.AlgebraicGeometry.Toroidal.Exactification.Exactification
public import MMP.AlgebraicGeometry.Toroidal.Monomialization.LocalStep
public import MMP.AlgebraicGeometry.Toroidal.Monomialization.BaseModificationPrincipalization
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.Composite
public import MMP.AlgebraicGeometry.Toroidal.SncBase.BaseModificationComp
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.DerivativeIdeal
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.LogSmooth
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.OffNonmonomialLocus
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.OpenBaseChange
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.SmoothPullback
import all MMP.AlgebraicGeometry.Toroidal.Monomialization.LocalStep
import all MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.OffNonmonomialLocus
import all MMP.AlgebraicGeometry.Toroidal.LogDerivation.AbsoluteLogDerivationsEtale

/-!
# Monomialization of `𝒟`-saturated ideals over an SNC base

Let `(W, D_W, f)` be a log smooth `B`-scheme over an SNC base `(B, D_B)` and `𝒦 ⊆ 𝒪_W` a
`𝒟`-saturated coherent ideal, i.e. `𝒟^{(≤ 1)}_{W/B}(𝒦) = 𝒦`. There is a base modification
`β : (B'', D'') ⟶ (B, D_B)` such that the extended ideal `𝒦 𝒪_{W''}` is a monomial ideal on the
base change `(W'', D_{W''}, f'')` of `(W, D_W, f)` along `β`.

## Main results

* `IsLogSmoothOver.exists_isBaseModification_isMonomialIdeal_comap`: a `𝒟`-saturated ideal on a
  log smooth `B`-scheme becomes monomial after base change along some base modification.

## Implementation notes

* The base change is given by the characteristic predicate `IsNormalizedBaseChange`, so the
  conclusion is stated for every `(W'', g, f'', D_{W''})` satisfying it, and the extended ideal
  `𝒦 𝒪_{W''}` is `𝒦.comap g`.
* The ideal is an ideal sheaf `𝒦 : W.IdealSheafData`; such an ideal sheaf is quasi-coherent,
  hence coherent on the locally noetherian `W`, so coherence is not a separate hypothesis.
* Abramovich–Temkin–Włodarczyk [ATW_relative] work over `ℂ`, with schemes of finite type. Here
  `k` is an algebraically closed field of characteristic `0`, and of the finiteness conventions
  only quasi-compactness of `W` is assumed; it is what allows one base modification to serve
  finitely many charts covering `W`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW_relative]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

section MonomializationAux

open CategoryTheory.Limits TopologicalSpace

namespace MonomializationAux

/-- A closed nonempty subset of a quasi-sober `T₀` space has a point with no proper
generization in it. -/
private theorem exists_maximal_point {X : Type*} [TopologicalSpace X] [QuasiSober X]
    [T0Space X] {T : Set X} (hT : IsClosed T) (hne : T.Nonempty) :
    ∃ b ∈ T, ∀ b' ∈ T, b' ⤳ b → b' = b := by
  haveI : QuasiSober T := hT.isClosedEmbedding_subtypeVal.quasiSober
  obtain ⟨t0, ht0⟩ := hne
  let x0 : T := ⟨t0, ht0⟩
  have hirr : IsIrreducible (irreducibleComponent x0) := isIrreducible_irreducibleComponent
  have hcl : IsClosed (irreducibleComponent x0) := isClosed_irreducibleComponent
  let ζ : T := hirr.genericPoint
  have hζ : closure ({ζ} : Set T) = irreducibleComponent x0 := hirr.closure_genericPoint hcl
  refine ⟨ζ.1, ζ.2, fun b' hb' hsp => ?_⟩
  let c' : T := ⟨b', hb'⟩
  have hsp' : c' ⤳ ζ := (subtype_specializes_iff c' ζ).2 hsp
  have h1 : irreducibleComponent x0 ⊆ closure ({c'} : Set T) := by
    rw [← hζ]
    exact closure_minimal (Set.singleton_subset_iff.2 (specializes_iff_mem_closure.1 hsp'))
      isClosed_closure
  have h2 : closure ({c'} : Set T) ⊆ irreducibleComponent x0 :=
    (irreducibleComponent_mem_irreducibleComponents x0).2 isIrreducible_singleton.closure h1
  have h3 : c' ∈ closure ({ζ} : Set T) := by
    rw [hζ]; exact h2 (subset_closure rfl)
  have h4 : ζ ⤳ c' := specializes_iff_mem_closure.2 h3
  exact congrArg Subtype.val (hsp'.antisymm h4).eq

/-- Every log smooth scheme admits a base change along a base modification. -/
private theorem exists_isNormalizedBaseChange {k : Type u} [Field k]
    {B W B'' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {s'' : B'' ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {D'' : Mori.Divisor B''} {f : W ⟶ B} {DW : W.IdealSheafData}
    {β : B'' ⟶ B} (hW : IsLogSmoothOver sB DB f DW)
    (hβ : IsBaseModification sB s'' DB D'' β) :
    ∃ (W'' : Scheme.{u}) (g : W'' ⟶ W) (f'' : W'' ⟶ B'') (DW'' : W''.IdealSheafData),
      IsNormalizedBaseChange f DW β D'' g f'' DW'' := by
  haveI : IsLocallyNoetherian W := ⟨fun V => (hW.noetherian_and_finitePresentation V).1⟩
  have hvar : AlgebraicGeometry.IsVariety k s'' := hβ.isSNCBase_source.isVariety
  haveI : LocallyOfFiniteType s'' := hvar.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (β ≫ sB) := by rw [hβ.comp_eq]; infer_instance
  haveI : LocallyOfFiniteType β := locallyOfFiniteType_of_comp β sB
  haveI : IsLocallyNoetherian (pullback f β) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst f β)
  haveI hqc : QuasiCompact (pullback.snd f β ⁻¹ᵁ D''.supp.compl).ι := inferInstance
  refine ⟨@Scheme.Hom.normalization _ _ (pullback.snd f β ⁻¹ᵁ D''.supp.compl).ι hqc
    (instQuasiSeparatedOfMonoScheme _),
    @Scheme.Hom.fromNormalization _ _ (pullback.snd f β ⁻¹ᵁ D''.supp.compl).ι hqc
      (instQuasiSeparatedOfMonoScheme _) ≫ pullback.fst f β,
    @Scheme.Hom.fromNormalization _ _ (pullback.snd f β ⁻¹ᵁ D''.supp.compl).ι hqc
      (instQuasiSeparatedOfMonoScheme _) ≫ pullback.snd f β, _, hqc, Iso.refl _, ?_, ?_, rfl⟩
  · simp
  · simp

/-- Two base changes of the same log smooth scheme along the same base modification have the same
monomial ideals: the isomorphism between them is compatible with the boundaries. -/
private theorem isMonomialIdeal_of_isNormalizedBaseChange_of_isNormalizedBaseChange
    {k : Type u} [Field k] {B W B'' W₁ W₂ : Scheme.{u}} {sB'' : B'' ⟶ Spec (.of k)}
    {D'' : Mori.Divisor B''} {f : W ⟶ B} {DW : W.IdealSheafData} {β : B'' ⟶ B}
    {g₁ : W₁ ⟶ W} {f₁ : W₁ ⟶ B''} {DW₁ : W₁.IdealSheafData}
    {g₂ : W₂ ⟶ W} {f₂ : W₂ ⟶ B''} {DW₂ : W₂.IdealSheafData}
    (h₁ : IsNormalizedBaseChange f DW β D'' g₁ f₁ DW₁)
    (h₂ : IsNormalizedBaseChange f DW β D'' g₂ f₂ DW₂) (K : W.IdealSheafData)
    (hm : IsMonomialIdeal sB'' D'' f₁ DW₁ (K.comap g₁)) :
    IsMonomialIdeal sB'' D'' f₂ DW₂ (K.comap g₂) := by
  obtain ⟨qc₁, e₁, hg₁, hf₁, hD₁⟩ := h₁
  obtain ⟨qc₂, e₂, hg₂, hf₂, hD₂⟩ := h₂
  let φ : W₂ ≅ W₁ := e₂ ≪≫ e₁.symm
  have hφg : φ.hom ≫ g₁ = g₂ := by
    rw [← hg₁, ← hg₂]
    simp [φ]
  have hφf : φ.hom ≫ f₁ = f₂ := by
    rw [← hf₁, ← hf₂]
    simp [φ]
  have hS : DW₁.support.preimage φ.hom.continuous =
      DW.support.preimage g₂.continuous ⊔ D''.supp.preimage f₂.continuous := by
    have h1 : DW₁.support =
        DW.support.preimage g₁.continuous ⊔ D''.supp.preimage f₁.continuous := by
      refine TopologicalSpace.Closeds.ext ?_
      rw [hD₁]
      exact Scheme.IdealSheafData.coe_support_vanishingIdeal _
    refine TopologicalSpace.Closeds.ext ?_
    rw [h1]
    ext x
    simp only [Closeds.coe_preimage, Closeds.coe_sup, Set.mem_preimage, Set.mem_union]
    rw [← hφg, ← hφf]
    rfl
  have hD : DW₂ = (DW₁.comap φ.hom).radical := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_support, Scheme.IdealSheafData.support_comap,
      hS, hD₂]
  have key := IsMonomialIdeal.comap_of_smooth hm φ.hom
  rw [hφf, ← hD, ← Scheme.IdealSheafData.comap_comp, hφg] at key
  exact key

/-- An ideal that is monomial on an open neighbourhood of each point is monomial. -/
private theorem isMonomialIdeal_of_forall_exists_opens {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW N : W.IdealSheafData}
    (h : ∀ w : W, ∃ O : W.Opens, w ∈ O ∧
      IsMonomialIdeal sB DB (O.ι ≫ f) (DW.comap O.ι) (N.comap O.ι)) :
    IsMonomialIdeal sB DB f DW N := by
  rw [isMonomialIdeal_iff]
  intro w
  obtain ⟨O, hwO, hO⟩ := h w
  obtain ⟨w', rfl⟩ : ∃ w' : O, O.ι.base w' = w := ⟨⟨w, hwO⟩, rfl⟩
  obtain ⟨c, S, hc⟩ := exists_chart_of_etale O.ι f DW N hO w'
  exact ⟨c, S, hc⟩

/-- **Monomialization over an exact base.** Noetherian induction on the closed subset of the base
containing the image of the non-monomial locus. -/
private theorem exists_monomialization_of_isExactAt {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} [QuasiCompact f] (hB : IsSNCBase sB DB)
    (hW : IsLogSmoothOver sB DB f DW) (hexact : ∀ w : W, IsExactAt sB DB f DW w)
    {K : W.IdealSheafData} (hK : IsLogDSaturated f DW K) :
    ∃ (B'' : Scheme.{u}) (sB'' : B'' ⟶ Spec (.of k)) (D'' : Mori.Divisor B'') (β : B'' ⟶ B),
      IsBaseModification sB sB'' DB D'' β ∧
      ∃ (W'' : Scheme.{u}) (g : W'' ⟶ W) (f'' : W'' ⟶ B'') (DW'' : W''.IdealSheafData),
        IsNormalizedBaseChange f DW β D'' g f'' DW'' ∧
          IsMonomialIdeal sB'' D'' f'' DW'' (K.comap g) := by
  classical
  have hvar : AlgebraicGeometry.IsVariety k sB := hB.isVariety
  haveI : IsIntegral B := hvar.toIsIntegral
  haveI : LocallyOfFiniteType sB := hvar.toLocallyOfFiniteType
  haveI : QuasiCompact sB := hvar.toQuasiCompact
  haveI : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian sB
  haveI : CompactSpace B := QuasiCompact.compactSpace_of_compactSpace sB
  haveI : IsNoetherian B := ⟨⟩
  have claim : ∀ T : Closeds B, ∀ (B₀ : Scheme.{u}) (s₀ : B₀ ⟶ Spec (.of k))
      (D₀ : Mori.Divisor B₀) (β₀ : B₀ ⟶ B), IsBaseModification sB s₀ DB D₀ β₀ →
      ∀ (W₀ : Scheme.{u}) (g₀ : W₀ ⟶ W) (f₀ : W₀ ⟶ B₀) (DW₀ : W₀.IdealSheafData),
        IsNormalizedBaseChange f DW β₀ D₀ g₀ f₀ DW₀ →
        nonMonomialLocus s₀ D₀ f₀ DW₀ (K.comap g₀) ⊆ (f₀ ≫ β₀).base ⁻¹' (T : Set B) →
        ∃ (B'' : Scheme.{u}) (sB'' : B'' ⟶ Spec (.of k)) (D'' : Mori.Divisor B'')
          (β : B'' ⟶ B), IsBaseModification sB sB'' DB D'' β ∧
          ∃ (W'' : Scheme.{u}) (g : W'' ⟶ W) (f'' : W'' ⟶ B'') (DW'' : W''.IdealSheafData),
            IsNormalizedBaseChange f DW β D'' g f'' DW'' ∧
              IsMonomialIdeal sB'' D'' f'' DW'' (K.comap g) := by
    intro T
    induction T using WellFoundedLT.induction with
    | ind T ih =>
      intro B₀ s₀ D₀ β₀ hβ₀ W₀ g₀ f₀ DW₀ hbc₀ hN
      by_cases hT : (T : Set B) = ∅
      · refine ⟨B₀, s₀, D₀, β₀, hβ₀, W₀, g₀, f₀, DW₀, hbc₀, ?_⟩
        apply isMonomialIdeal_of_forall_exists_opens
        intro w
        have hw : w ∉ nonMonomialLocus s₀ D₀ f₀ DW₀ (K.comap g₀) := fun hw => by
          have := hN hw
          simp [hT] at this
        simp only [nonMonomialLocus, Set.mem_setOf_eq, not_forall, not_not] at hw
        obtain ⟨O, hwO, hO⟩ := hw
        exact ⟨O, hwO, hO⟩
      · obtain ⟨b, hbT, hbmax⟩ := exists_maximal_point T.2 (Set.nonempty_iff_ne_empty.2 hT)
        have hb : ∀ w₀ ∈ nonMonomialLocus s₀ D₀ f₀ DW₀ (K.comap g₀),
            (f₀ ≫ β₀).base w₀ ⤳ b → (f₀ ≫ β₀).base w₀ = b :=
          fun w₀ hw hsp => hbmax _ (hN hw) hsp
        obtain ⟨V, Z, hbV, hZc, hZne, H⟩ :=
          IsLogDSaturated.exists_forall_isMonomialIdeal_preimage hK hW hexact hβ₀ hbc₀ b hb
        obtain ⟨B₁, s₁, D₁, β₁, hβ₁, hZ, -⟩ :=
          hβ₀.isSNCBase_source.exists_isBaseModification_preimage_subset_isEffectiveCartierDivisor
            hZc hZne (ι := PEmpty.{1}) (fun e => e.elim) (fun e => e.elim)
        have hW₀ : IsLogSmoothOver s₀ D₀ f₀ DW₀ := hbc₀.isLogSmoothOver hW hβ₀
        obtain ⟨W₁, g₁, f₁, DW₁, hbc₁⟩ := exists_isNormalizedBaseChange hW₀ hβ₁
        have hβ₂ : IsBaseModification sB s₁ DB D₁ (β₁ ≫ β₀) := IsBaseModification.comp hβ₀ hβ₁
        have hbc₂ : IsNormalizedBaseChange f DW (β₁ ≫ β₀) D₁ (g₁ ≫ g₀) f₁ DW₁ :=
          IsNormalizedBaseChange.comp hbc₀ hbc₁ hW hβ₀ hβ₁
        have hcomm₁ : g₁ ≫ f₀ = f₁ ≫ β₁ := LocalStepAux.comm_of_isNormalizedBaseChange hbc₁
        have hcomm' : f₁ ≫ β₁ ≫ β₀ = g₁ ≫ f₀ ≫ β₀ := by
          rw [← Category.assoc, ← hcomm₁, Category.assoc]
        let T' : Closeds B := ⟨(T : Set B) \ V, T.2.sdiff V.isOpen⟩
        have hlt : T' < T := by
          refine lt_of_le_of_ne (fun x hx => hx.1) fun h => ?_
          have : b ∈ (T' : Set B) := by rw [h]; exact hbT
          exact this.2 hbV
        refine ih T' hlt B₁ s₁ D₁ (β₁ ≫ β₀) hβ₂ W₁ (g₁ ≫ g₀) f₁ DW₁ hbc₂ ?_
        intro w₁ hw₁
        have himg : (f₀ ≫ β₀).base (g₁.base w₁) = (f₁ ≫ β₁ ≫ β₀).base w₁ := by
          rw [hcomm']; rfl
        refine ⟨?_, ?_⟩
        · by_contra hnT
          obtain ⟨O0, hO0, hO0mono⟩ :=
            exists_opens_eq_compl_nonMonomialLocus_isMonomialIdeal s₀ D₀ f₀ DW₀ (K.comap g₀)
          have hgw : g₁.base w₁ ∈ O0 := by
            have : g₁.base w₁ ∈ (nonMonomialLocus s₀ D₀ f₀ DW₀ (K.comap g₀))ᶜ := fun hmem =>
              hnT (by
                have h : (f₀ ≫ β₀).base (g₁.base w₁) ∈ (T : Set B) := hN hmem
                rwa [himg] at h)
            rw [← hO0] at this
            exact this
          refine hw₁ (g₁ ⁻¹ᵁ O0) hgw ?_
          have := IsMonomialIdeal.comap_preimage_of_isNormalizedBaseChange hO0mono hW₀ hβ₁ hbc₁
          rw [Scheme.IdealSheafData.comap_comp]
          exact this
        · intro hV
          refine hw₁ ((f₁ ≫ β₁ ≫ β₀) ⁻¹ᵁ V) hV ?_
          rw [Scheme.IdealSheafData.comap_comp]
          exact H B₁ s₁ D₁ β₁ hβ₁ hZ W₁ g₁ f₁ DW₁ hbc₁
  obtain ⟨B₀, s₀, D₀, β₀, hβ₀, -⟩ :=
    hB.exists_isBaseModification_preimage_subset_isEffectiveCartierDivisor (Z := ∅)
      isClosed_empty Set.empty_ne_univ (ι := PEmpty.{1}) (fun e => e.elim) (fun e => e.elim)
  obtain ⟨W₀, g₀, f₀, DW₀, hbc₀⟩ := exists_isNormalizedBaseChange hW hβ₀
  exact claim ⊤ B₀ s₀ D₀ β₀ hβ₀ W₀ g₀ f₀ DW₀ hbc₀ (fun _ _ => Set.mem_univ _)

end MonomializationAux

end MonomializationAux

/-- **Monomialization of `𝒟`-saturated ideals.** Let `(W, D_W, f)` be a log smooth `B`-scheme
over an SNC base `(B, D_B)` over an algebraically closed field of characteristic `0`, with `W`
quasi-compact, and let `𝒦 ⊆ 𝒪_W` be a `𝒟`-saturated ideal. There is a base modification
`β : (B'', D'') ⟶ (B, D_B)` such that for every base change `(W'', D_{W''}, f'')`, `g : W'' ⟶ W`,
of `(W, D_W, f)` along `β`, the extended ideal `𝒦 𝒪_{W''}` is a monomial ideal. -/
@[mmp "thm_tzn1_or_monomialization"]
public theorem IsLogSmoothOver.exists_isBaseModification_isMonomialIdeal_comap {k : Type u}
    [Field k] [IsAlgClosed k] [CharZero k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} [CompactSpace W]
    (hB : IsSNCBase sB DB) (hW : IsLogSmoothOver sB DB f DW) {K : W.IdealSheafData}
    (hK : IsLogDSaturated f DW K) :
    ∃ (B'' : Scheme.{u}) (sB'' : B'' ⟶ Spec (.of k)) (D'' : Mori.Divisor B'') (β : B'' ⟶ B),
      IsBaseModification sB sB'' DB D'' β ∧
      ∀ (W'' : Scheme.{u}) (g : W'' ⟶ W) (f'' : W'' ⟶ B'') (DW'' : W''.IdealSheafData),
        IsNormalizedBaseChange f DW β D'' g f'' DW'' →
          IsMonomialIdeal sB'' D'' f'' DW'' (K.comap g) := by
  classical
  obtain ⟨Be, se, De, βe, hβe, hflat⟩ :=
    IsLogSmoothOver.exists_isBaseModification_forall_isExactAt hB hW
  obtain ⟨We, ge, fe, DWe, hbce⟩ := MonomializationAux.exists_isNormalizedBaseChange hW hβe
  have hexact := hflat We ge fe DWe hbce
  have hWe : IsLogSmoothOver se De fe DWe := hbce.isLogSmoothOver hW hβe
  have hKe : IsLogDSaturated fe DWe (K.comap ge) := by
    unfold IsLogDSaturated at hK ⊢
    rw [hbce.logDerivativeIdeal_comap hW hβe K 1, hK]
  haveI : IsLocallyNoetherian We :=
    ⟨fun V => (hWe.noetherian_and_finitePresentation V).1⟩
  haveI : QuasiCompact ge :=
    (LocalStepAux.isClosedMap_of_isNormalizedBaseChange hβe hbce).1
  haveI : CompactSpace We := QuasiCompact.compactSpace_of_compactSpace ge
  haveI : IsNoetherian We := ⟨⟩
  obtain ⟨B'', sB'', D'', β', hβ', W₂, g₂, f₂, DW₂, hbc₂, hmono₂⟩ :=
    MonomializationAux.exists_monomialization_of_isExactAt hβe.isSNCBase_source hWe hexact hKe
  refine ⟨B'', sB'', D'', β' ≫ βe, IsBaseModification.comp hβe hβ', ?_⟩
  intro W₃ g₃ f₃ DW₃ hbc₃
  have hbc₂' := IsNormalizedBaseChange.comp hbce hbc₂ hW hβe hβ'
  refine MonomializationAux.isMonomialIdeal_of_isNormalizedBaseChange_of_isNormalizedBaseChange
    hbc₂' hbc₃ K ?_
  rw [Scheme.IdealSheafData.comap_comp]
  exact hmono₂

end MMP
