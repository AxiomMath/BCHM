module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.Sequence
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.Stages
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.SequenceLabelled
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.CentreSectionsAgree
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.CentreSmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.IsoOfEqualSections
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.StrictTransformPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.HomExt
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.ExceptionalNonZeroDivisor
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.DependsOnlyOnSections
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealSmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.SmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Compose
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.EquivariantIso
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.SequencePullback
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.PullbackIdentification
public import MMP.AlgebraicGeometry.Toroidal.TorifiedModel.DirectSumReductionAux
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.RestrictedAdaptedChartAux
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Compose
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.EquivariantIso
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.SequencePullback
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.PullbackIdentification
public import MMP.AlgebraicGeometry.Morphisms.VarietyFibreDimension
public import MMP.AlgebraicGeometry.Resolution.BlowupChartClosedImmersion
public import MMP.AlgebraicGeometry.Singularities.CyclicCover.Basic
public import MMP.AlgebraicGeometry.StalkValuationRing
public import MMP.AlgebraicGeometry.Variety.SmoothEmbedding
public import MMP.AlgebraicGeometry.Normalization.BlowupActionLift
public import MMP.RingTheory.RegularLocalRing.QuotientRegularIff

/-!
# Pushforwards of labelled cobordant sequences are unique

Over a base scheme of characteristic zero, consider a submanifold of codimension one of a scheme
over the base. Any two pushforwards of a labelled cobordant sequence on this submanifold agree:
the second pushforward, with the same labels, is the reduced pullback of the first along the
identity of the ambient scheme.

## Main results

* `MMP.CobordantSequence.IsPushforward.exists_isIso_isReducedPullback_id`: two pushforwards of the
  same labelled cobordant sequence along the submanifold are related by the reduced pullback along
  the identity of the ambient scheme, with an isomorphism from the last stage of the second
  pushforward to the last stage of the first.

## References

* D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

namespace ContactPushforwardUniqueAux

/-- The radical of an ideal sheaf is radical. -/
private theorem radical_radical {X : Scheme.{u}} (I : X.IdealSheafData) :
    I.radical.radical = I.radical := by
  apply Scheme.IdealSheafData.ext
  funext U
  rw [Scheme.IdealSheafData.radical_ideal, Scheme.IdealSheafData.radical_ideal,
    Ideal.radical_idem]

/-- The boundary `(σ⁻¹(D) ∪ V(s))_red` of a cobordant blow-up pulls back along an isomorphism `φ₁`
of blow-ups lying over `φ` and matching the exceptional coordinates to the boundary of the other
blow-up, formed from `φ^* D`. -/
private theorem comap_boundary {Y Y' Y₁ Y₁' : Scheme.{u}} (φ : Y' ⟶ Y) (φ₁ : Y₁' ⟶ Y₁)
    [IsIso φ₁] {σ : Y₁ ⟶ Y} {σ' : Y₁' ⟶ Y'} {s : Γ(Y₁, ⊤)} {s' : Γ(Y₁', ⊤)}
    (DY : Y.IdealSheafData) (hc : φ₁ ≫ σ = σ' ≫ φ) (hs : φ₁.appTop s = s') :
    (DY.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical.comap φ₁ =
      ((DY.comap φ).comap σ' ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s'})).radical := by
  rw [comap_radical_of_isIso, Helpers_lem_tzn1_qt_model_torific_reduction.comap_inf_of_isIso,
    ← Scheme.IdealSheafData.comap_comp, hc, Scheme.IdealSheafData.comap_comp,
    Helpers_lem_tzn1_cb_restricted_adapted_chart.comap_ofIdealTop_span_image',
    Set.image_singleton, hs]

/-- Two pushforwards of the same sequence along `H` are identified by an isomorphism of last
stages compatible with the structure morphisms, the boundaries, the strict transforms of `H` and
their identifications with the last stage of the sequence on `H`. -/
private theorem main {k : Type u} [Field k] [CharZero k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {H : W.IdealSheafData}
    (hH : IsSubmanifoldOverBase sB DB f DW H 1) {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {actX : ModObj (torus k n).X (Over.mk (fX ≫ sB))} {sX : Fin n → Γ(X, ⊤)}
    {τ : CobordantSequence sB DB (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical n X fX DX
      actX sX}
    {Y : Scheme.{u}} {fY : Y ⟶ B} {DY : Y.IdealSheafData}
    {actY : ModObj (torus k n).X (Over.mk (fY ≫ sB))}
    {sY : Fin n → Γ(Y, ⊤)} {S : CobordantSequence sB DB f DW n Y fY DY actY sY}
    {H₁ : Y.IdealSheafData} {e₁ : H₁.subscheme ≅ X}
    (hS : CobordantSequence.IsPushforward H τ S H₁ e₁) :
    ∀ {fX₂ : X ⟶ B} {DX₂ : X.IdealSheafData}
      {actX₂ : ModObj (torus k n).X (Over.mk (fX₂ ≫ sB))} {sX₂ : Fin n → Γ(X, ⊤)}
      (τ₂ : CobordantSequence sB DB (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical n X fX₂
        DX₂ actX₂ sX₂)
      (_ : (⟨n, X, fX, DX, actX, sX, τ⟩ :
          Packed sB DB (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical) =
        ⟨n, X, fX₂, DX₂, actX₂, sX₂, τ₂⟩)
      {Y' : Scheme.{u}} {fY' : Y' ⟶ B} {DY' : Y'.IdealSheafData}
      {actY' : ModObj (torus k n).X (Over.mk (fY' ≫ sB))} {sY' : Fin n → Γ(Y', ⊤)}
      {S' : CobordantSequence sB DB f DW n Y' fY' DY' actY' sY'}
      {H₂ : Y'.IdealSheafData} {e₂ : H₂.subscheme ≅ X}
      (_ : CobordantSequence.IsPushforward H τ₂ S' H₂ e₂) {l : Fin n → Label}
      (_ : EvIso.LabelOK S' l),
      ∃ φ : Y' ⟶ Y, IsIso φ ∧ CobordantSequence.IsReducedPullback (𝟙 W) S l S' l φ ∧
        φ ≫ fY = fY' ∧ DY.comap φ = DY' ∧ H₁.comap φ = H₂ ∧
        ∀ ψ : H₂.subscheme ⟶ H₁.subscheme, ψ ≫ H₁.subschemeι = H₂.subschemeι ≫ φ →
          ψ ≫ e₁.hom = e₂.hom := by
  induction hS with
  | nil hHl hWl =>
    intro fX₂ DX₂ actX₂ sX₂ τ₂ eτ Y' fY' DY' actY' sY' S' H₂ e₂ hS' l hl
    cases hS' with
    | nil hHl' hWl' =>
      obtain rfl : l = Fin.elim0 := Subsingleton.elim _ _
      refine ⟨𝟙 W, inferInstance, .nil hWl hWl', Category.id_comp f,
        Scheme.IdealSheafData.comap_id _, Scheme.IdealSheafData.comap_id _, fun ψ hψ => ?_⟩
      have : ψ = 𝟙 _ := by
        rw [← cancel_mono H.subschemeι]
        simpa using hψ
      simp [this]
  | @snoc n X fX DX actX sX τ Y fY DY actY sY S H' e h KH d hKH comapKH comapJH X' σH sH actX'
      hcbH smulσH smulsH hX' hactX' K' hK' hK comapK comapJ Y₁ σW sW actY₁ hcbW smulσW smulsW
      hY₁ hactY₁ restrict e' g hg he' hs ih =>
    intro fX₂ DX₂ actX₂ sX₂ τ₂ eτ Y'' fY'' DY'' actY'' sY'' S'' H₂ e₂ hS' l hl
    cases hS' with
    | @snoc n₂ X₂ fX₂' DX₂' actX₂' sX₂' τ₀ Y₂ fY₂ DY₂ actY₂ sY₂ S₂ H₂' e₂₀ h₂ KH₂ d₂ hKH₂
        comapKH₂ comapJH₂ X₂'' σH₂ sH₂ actX₂'' hcbH₂ smulσH₂ smulsH₂ hX₂'' hactX₂'' K'' hK''
        hK₂ comapK₂ comapJ₂ Y₂' σW₂ sW₂ actY₂' hcbW₂ smulσW₂ smulsW₂ hY₂' hactY₂' restrict₂ e₂'
        g₂ hg₂ he₂' hs₂ =>
      have eτ' := congrArg snocData eτ
      simp only [snocData, Option.some.injEq] at eτ'
      cases eτ'
      obtain ⟨l₀, μ, rfl, hl₀, hne, -⟩ := hl
      obtain ⟨φ, hφ, hRP, hf, hD, hHφ, hmap⟩ := ih τ rfl h₂ hl₀
      subst hf hD hHφ
      haveI := hφ
      have hd : 0 < d := hK'.isToroidalCentre.pos
      have hY'log := ppAux_ls_last S₂
      obtain ⟨hH'sub, -, hDX, hB, -, -⟩ := h.stage_spec hH
      obtain ⟨hH₂sub, -⟩ := h₂.stage_spec hH
      have hKHe : IsToroidalCentre sB DB (H'.subschemeι ≫ fY) (DY.comap H'.subschemeι).radical
          (KH.comap e.hom) d := by
        have := hKH.comap_of_smooth e.hom
        rwa [hDX, radical_radical, ← hB] at this
      have hψ₀ : (H'.comap φ).subschemeMap H' φ (H'.le_map_comap φ) ≫ e.hom = e₂₀.hom :=
        hmap _ (Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _)
      have hKJ := ppAux_isCentrePushforward_J hK'
      obtain ⟨-, -, -, -, -, hP⟩ := IsCentrePushforward.comap_of_smooth hH'sub hKHe hKJ φ
      rw [EvIso.radical_eq_of_isReduced hY'log.isReduced, ← Scheme.IdealSheafData.comap_comp,
        hψ₀] at hP
      have hK''J := ppAux_isCentrePushforward_J hK''
      have eK : weightedSectionIdeal K'' d d = (weightedSectionIdeal K' d d).comap φ := by
        have h1 := (weightedSectionIdeal_weightedSectionIdeal_and_isCobordantBlowup_iff sB DB
          (φ ≫ fY) (DY.comap φ) K'' hd).1 d
        have h2 := (weightedSectionIdeal_weightedSectionIdeal_and_isCobordantBlowup_iff sB DB
          fY DY K' hd).1 d
        rw [← h1, ← IsCentrePushforward.weightedSectionIdeal_eq hY'log hH₂sub hP hK''J d,
          weightedSectionIdeal_comap_of_smooth φ _ hd d, h2]
      obtain ⟨inst₁, -, hσ₁⟩ := id hcbW
      obtain ⟨inst₂, -, hσ₂⟩ := id hcbW₂
      have hJ : ∀ i : ℤ, (weightedSectionIdeal (weightedSectionIdeal K' d d) d i).comap φ =
          weightedSectionIdeal (weightedSectionIdeal K'' d d) d i := fun i => by
        rw [eK, weightedSectionIdeal_comap_of_smooth φ _ hd i]
      obtain ⟨⟨φ₁, ⟨hφ₁σ, hφ₁s⟩, -⟩, hiso⟩ :=
        IsCobordantBlowup.existsUnique_iso_of_weightedSectionIdeal_eq φ hd hJ hσ₂ hσ₁
      haveI := hiso φ₁ hφ₁σ hφ₁s
      have hHJ : IsAdmissibleFor (weightedSectionIdeal K' d d) d H' 1 := by
        have : H' ≤ weightedSectionIdeal (weightedSectionIdeal K' d d) d 1 :=
          hKJ.le_weightedSectionIdeal_one
        simpa using this
      have hσ₂' : IsCobordantBlowup ((φ ≫ fY) ≫ sB) ((weightedSectionIdeal K' d d).comap φ) d
          σW₂ sW₂ := by
        rw [← eK]; exact hσ₂
      refine ⟨φ₁, inferInstance, keep' (𝟙 W) _ eK hRP hne μ φ₁ hφ₁σ hφ₁s, ?_, ?_, ?_, ?_⟩
      · rw [← Category.assoc, hφ₁σ, Category.assoc]
      · exact comap_boundary φ φ₁ DY hφ₁σ hφ₁s
      · exact (IsCobordantBlowup.comap_cobordantStrictTransform hd hσ₁ hHJ φ hσ₂' φ₁ hφ₁σ
          hφ₁s).2
      · intro ψ hψ
        obtain ⟨instH, -, hσH⟩ := id hcbH
        have hcomm : ψ ≫ g = g₂ ≫ (H'.comap φ).subschemeMap H' φ (H'.le_map_comap φ) := by
          rw [← cancel_mono H'.subschemeι, Category.assoc, hg, ← Category.assoc, hψ,
            Category.assoc, hφ₁σ, Category.assoc,
            Scheme.IdealSheafData.subschemeMap_subschemeι, reassoc_of% hg₂]
        have happ : (ψ ≫ e'.hom).appTop sH = e₂'.hom.appTop sH := by
          rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hs, hs₂, ← CommRingCat.comp_apply,
            ← Scheme.Hom.comp_appTop, hψ, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
            hφ₁s]
        refine hσH.hom_ext ?_ happ fun O => ?_
        · rw [Category.assoc, he', ← Category.assoc, hcomm, Category.assoc, hψ₀, he₂']
        · rw [happ]
          exact hσH.appLE_mem_nonZeroDivisors e₂'.hom O

end ContactPushforwardUniqueAux

/-- **Pushforwards are unique.** Let `H` be a `B`-submanifold of codimension `1` of the log smooth
`B`-scheme `(W, D_W, f)`, `(τ, l)` a labelled cobordant sequence on `H`, and `S`, `S'` two
pushforwards of `τ` along `H` (with possibly different choices of the pushforwards of the centres
and of the cobordant blow-ups). Then `(S', l)` is the reduced pullback of `(S, l)` along `𝟙 W`,
with an isomorphism `φ` from the last stage of `S'` to that of `S`. -/
@[mmp "lem_tzn1_al_contact_independence_pushforward_unique"]
public theorem CobordantSequence.IsPushforward.exists_isIso_isReducedPullback_id
    {k : Type u} [Field k] [CharZero k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {H : W.IdealSheafData}
    (hH : IsSubmanifoldOverBase sB DB f DW H 1) {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {actX : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {sX : Fin n → Γ(X, ⊤)}
    {τ : CobordantSequence sB DB (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical n X fX DX
      actX sX}
    {l : Fin n → Label} (hl : τ.IsLabelling l)
    {Y : Scheme.{u}} {fY : Y ⟶ B} {DY : Y.IdealSheafData}
    {actY : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fY ≫ sB))}
    {sY : Fin n → Γ(Y, ⊤)} {S : CobordantSequence sB DB f DW n Y fY DY actY sY}
    {H₁ : Y.IdealSheafData} {e₁ : H₁.subscheme ≅ X} (hS : IsPushforward H τ S H₁ e₁)
    {Y' : Scheme.{u}} {fY' : Y' ⟶ B} {DY' : Y'.IdealSheafData}
    {actY' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fY' ≫ sB))}
    {sY' : Fin n → Γ(Y', ⊤)} {S' : CobordantSequence sB DB f DW n Y' fY' DY' actY' sY'}
    {H₂ : Y'.IdealSheafData} {e₂ : H₂.subscheme ≅ X} (hS' : IsPushforward H τ S' H₂ e₂) :
    ∃ φ : Y' ⟶ Y, IsIso φ ∧ IsReducedPullback (𝟙 W) S l S' l φ := by
  obtain ⟨φ, hφ, hRP, -⟩ := ContactPushforwardUniqueAux.main hH hS τ rfl hS'
    (EvIso.labelOK_of_isLabelling (hS'.isLabelling hl))
  exact ⟨φ, hφ, hRP⟩

end MMP

end
