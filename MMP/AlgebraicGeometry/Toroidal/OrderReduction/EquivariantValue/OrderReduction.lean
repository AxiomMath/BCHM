module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Functor.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.Defs
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.OrderReduction
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.Exists
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Full
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Descent.EqualThrough
public import MMP.AlgebraicGeometry.Toroidal.LogOrder.RelativeLogOrderSmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CentreDescent.TorusReductionAux
public import MMP.AlgebraicGeometry.Toroidal.TorifiedModel.DirectSumReductionAux
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.RestrictedAdaptedChartAux
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.Descent.OrderReduction
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.MarkedIdealRestriction
public import MMP.AlgebraicGeometry.Morphisms.VarietyFibreDimension
public import MMP.AlgebraicGeometry.StalkValuationRing
public import MMP.AlgebraicGeometry.Variety.SmoothEmbedding
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.LogSmooth

/-!
# Equivariant values are order reductions

Let `𝓕` be an order reduction functor on `𝒞 ∈ {𝒞_n, 𝒞_n^max}` (`IsLogOrderReductionFunctor`), let
`σ₀` be a cobordant sequence on a log smooth `B`-scheme `W₀` (`CobordantSequence`) and `(W, T)` its
last stage, with the torus `T` acting on `W`. Let `(ℐ', b)` be a marked ideal on `W` with `b ≥ 1`
and `ℐ'` `T`-stable. If the equivariant value `τ = 𝓕^T(W, ℐ', b)` (`equivariantValue`) is a
sequence, then `τ` is an order reduction of `(ℐ', b)` (`MarkedIdeal.IsOrderReduction`).

Take a surjective slice chart `ρ : T × S → W`. The value `τ_ρ = 𝓕(S, ℐ'_ρ, b)` is an order
reduction of `(ℐ'_ρ, b)`, since `𝓕` is an order reduction functor; its reduced pullback along the
surjective smooth projection `pr_S` is the fibre-product pullback, hence an order reduction of
`pr_S^* ℐ'_ρ = ρ^* ℐ'` (the latter being `T`-stable). As `ρ^*τ = pr_S^*τ_ρ`, the order reduction
descends along the surjective étale `ρ` to `τ`.

## Main results

* `CobordantSequence.isOrderReduction_of_equivariantValue_eq_some`: a sequence which is the
  equivariant value of an order reduction functor at a stable marked ideal on the last stage of a
  cobordant sequence is an order reduction of that marked ideal.

## Implementation notes

* The `k`-th stage of a cobordant sequence is the last stage of its truncation to length `k`, so
  the statement is made for the last stage `(X, D_X, f_X)` of a sequence of length `N`, with the
  torus `T_N` of its index acting through `act`.
* `T`-stability of `ℐ'` is the equation `ℐ'.comap act = ℐ'.comap pr`, as for the boundary in
  `IsLogAction`.
* "`τ` is a sequence" is the equation `equivariantValue … = some ⟨…, ⟨(τ, l), _⟩⟩`.
* The references work over `ℂ`; the base field is assumed of characteristic zero, the hypothesis
  under which surjective slice charts exist and reduced pullbacks along smooth morphisms are
  defined.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §7.3
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

section EqOrAux

open Limits

private theorem eqor_dite_choose {A : Prop} {β : Type _} {Q : β → Prop}
    {inst : Decidable (A ∧ ∃ y, Q y)} {x : β}
    (h : @dite _ (A ∧ ∃ y, Q y) inst (fun hM => some (Classical.choose hM.2))
      (fun _ => none) = some x) :
    A ∧ Q x := by
  by_cases hM : A ∧ ∃ y, Q y
  · rw [dif_pos hM] at h
    obtain rfl := Option.some.inj h
    exact ⟨hM.1, Classical.choose_spec hM.2⟩
  · rw [dif_neg hM] at h
    cases h

private theorem eqor_snd_smooth_surjective (k : Type u) [Field k] (N : ℕ)
    (Y : Over (Spec (.of k))) :
    Smooth (snd (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) N).X Y).left ∧
    Surjective (snd (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) N).X Y).left := by
  haveI := smooth_torus_hom k N
  refine ⟨?_, ?_⟩
  · rw [Over.snd_left]
    infer_instance
  · have hι : (lift (toUnit Y ≫ MonObj.one) (𝟙 Y) : Y ⟶ _ ⊗ Y).left ≫
        (snd (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) N).X Y).left =
        𝟙 _ := by
      rw [← Over.comp_left]
      simp
    haveI : Surjective ((lift (toUnit Y ≫ MonObj.one) (𝟙 Y) : Y ⟶ _ ⊗ Y).left ≫
        (snd (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) N).X Y).left) := by
      rw [hι]
      infer_instance
    exact Surjective.of_comp (lift (toUnit Y ≫ MonObj.one) (𝟙 Y) : Y ⟶ _ ⊗ Y).left _

private theorem eqor_radical_comap_eq_comap_of_smooth {X Y : Scheme.{u}} (I : Y.IdealSheafData)
    (g : X ⟶ Y) [Smooth g] [IsReduced I.subscheme] : (I.comap g).radical = I.comap g := by
  haveI : IsReduced (pullback g I.subschemeι) := isReduced_of_smooth (pullback.snd g I.subschemeι)
  haveI : IsReduced (I.comap g).subscheme := isReduced_of_isOpenImmersion (I.comapIso g).hom
  rw [← Scheme.IdealSheafData.vanishingIdeal_support]
  exact (Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme _ _ rfl).symm

/-- The running transforms along the reduced pullback are the pullbacks of those of `S`, and
every step of the reduced pullback is admissible if every step of `S` is. -/
private theorem eqor_main_aux {k : Type u} [Field k] [CharZero k] {B W Y : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {g : Y ⟶ W} [Smooth g] [Surjective g]
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {l : Fin n → Label}
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
    {actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fZ ≫ sB))}
    {t : Fin m → Γ(Z, ⊤)}
    {S' : CobordantSequence sB DB (g ≫ f) (DW.comap g).radical m Z fZ DZ actZ t}
    {l' : Fin m → Label} {h : Z ⟶ X} {I : W.IdealSheafData} {a : ℕ}
    (H : CobordantSequence.IsReducedPullback g S l S' l' h) (hNT : NoTopCentres S)
    (hA : StepsAdm S I a) :
    StepsAdm S' (I.comap g) a ∧ S'.transform (I.comap g) a = (S.transform I a).comap h := by
  induction H with
  | nil hW hY => exact ⟨trivial, rfl⟩
  | @keep n X fX DX act s₀ S l m Z fZ DZ actZ t₀ S' l' h K d hK comap_K comap_weightedSectionIdeal
      X' σ s act' isCobordantBlowup smul_comp_σ smul_s hX' hact' hK' comap_K'
      comap_weightedSectionIdeal' Z' σ' s' actZ' isCobordantBlowup' smul_comp_σ' smul_s' hZ'
      hactZ' H comap_ne_top μ h' comp_σ appTop_s ih =>
    obtain ⟨hNT₀, hKne⟩ := hNT
    obtain ⟨hA₀, hadm⟩ := hA
    obtain ⟨hS₀, E⟩ := ih hNT₀ hA₀
    obtain ⟨hs, hsurj, -, -⟩ := stage_props H (m_eq_n H hNT₀)
    haveI := hs
    haveI := hsurj
    obtain ⟨instG, -, hσ⟩ := isCobordantBlowup
    obtain ⟨instG', -, hσ'⟩ := isCobordantBlowup'
    have hadm' : IsAdmissibleFor (K.comap h) d (S'.transform (I.comap g) a) a := by
      change S'.transform (I.comap g) a ≤ weightedSectionIdeal (K.comap h) d a
      rw [E, weightedSectionIdeal_comap_of_smooth h K hK.pos a]
      exact Scheme.IdealSheafData.comap_mono h hadm
    refine ⟨⟨hS₀, hadm'⟩, ?_⟩
    have hD := MarkedIdeal.isEffectiveCartierDivisor_exceptional hσ a
    have hle := hσ.comap_le_ofIdealTop_span_pow hadm
    have hY := MarkedIdeal.isEffectiveCartierDivisor_exceptional hσ' a
    show cobordantControlledTransform σ' s' (S'.transform (I.comap g) a) a =
      (cobordantControlledTransform σ s (S.transform I a) a).comap h'
    rw [E]
    exact MarkedIdeal.comap_cobordantControlledTransform_of_appTop_eq σ s _ a hD hle σ' s' hY h h'
      comp_σ appTop_s
  | @delete n X fX DX act s₀ S l m Z fZ DZ actZ t₀ S' l' h K d hK comap_K
      comap_weightedSectionIdeal X' σ s act' isCobordantBlowup smul_comp_σ smul_s hX' hact' H
      comap_eq_top μ h' comp_σ appTop_s ih =>
    exfalso
    obtain ⟨hNT₀, hKne⟩ := hNT
    obtain ⟨hs, hsurj, -, -⟩ := stage_props H (m_eq_n H hNT₀)
    haveI := hs
    haveI := hsurj
    exact hKne (comap_eq_top_iff_of_surjective h comap_eq_top)

/-- The reduced pullback along a smooth surjective morphism of an order reduction is an order
reduction of the pulled-back marked ideal. -/
private theorem eqor_pullback {k : Type u} [Field k] [CharZero k] {B W Y : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {f' : Y ⟶ B} {DW' : Y.IdealSheafData} (g : Y ⟶ W) [Smooth g] [Surjective g]
    (hf : g ≫ f = f') (hD : (DW.comap g).radical = DW')
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {l : Fin n → Label} (hl : S.IsLabelling l)
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
    {actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fZ ≫ sB))}
    {t : Fin m → Γ(Z, ⊤)} {S' : CobordantSequence sB DB f' DW' m Z fZ DZ actZ t}
    {l' : Fin m → Label} {h : Z ⟶ X} (hpb : S.IsReducedPullback g l S' l' h)
    (𝔞 : MarkedIdeal W) (hS : 𝔞.IsOrderReduction S) :
    MarkedIdeal.IsOrderReduction ⟨𝔞.I.comap g, 𝔞.m⟩ S' := by
  subst hf hD
  have hNT := noTopCentres_of_isLabelling hl
  obtain ⟨ℐ', hℐ'⟩ := hS.1
  have hℐ'' : S.IsAdmissible 𝔞.I 𝔞.m ℐ' := hℐ'
  obtain ⟨hℐeq, hA⟩ := stepsAdm_of_isAdmissible hℐ''
  obtain ⟨hSA, E⟩ := eqor_main_aux hpb hNT hA
  obtain ⟨hs, hsurj, hbd, hfZ⟩ := stage_props hpb (m_eq_n hpb hNT)
  haveI := hs
  haveI := hsurj
  refine ⟨⟨_, isAdmissible_of_stepsAdm S' hSA⟩, ?_⟩
  have hX := seq_isLogSmoothOver S
  refine Set.eq_empty_iff_forall_notMem.2 fun z hz => ?_
  have h1 := hX.logOrder_comap_of_smooth h (S.transform 𝔞.I 𝔞.m) z
  rw [hbd, hfZ, ← E] at h1
  have hz' : (𝔞.m : ℕ∞) ≤ logOrder fZ DZ (S'.transform (𝔞.I.comap g) 𝔞.m) z := hz
  rw [h1] at hz'
  have h2 : h.base z ∈ MarkedIdeal.logSupport fX DX ⟨S.transform 𝔞.I 𝔞.m, 𝔞.m⟩ := hz'
  have h3 : (MarkedIdeal.transform 𝔞 S).logSupport fX DX = ∅ := hS.2
  have h4 : h.base z ∈ (MarkedIdeal.transform 𝔞 S).logSupport fX DX := h2
  rw [h3] at h4
  exact h4

private lemma eqor_radical_eq_of_isReduced {Y : Scheme.{u}} (I : Y.IdealSheafData)
    (h : AlgebraicGeometry.IsReduced I.subscheme) : I.radical = I := by
  apply Scheme.IdealSheafData.ext
  funext V
  rw [Scheme.IdealSheafData.radical_ideal]
  apply Ideal.IsRadical.radical
  rw [Ideal.isRadical_iff_quotient_reduced]
  haveI : _root_.IsReduced Γ(I.subscheme, I.subschemeι ⁻¹ᵁ V.1) := inferInstance
  let e := (I.subschemeObjIso V).commRingCatIsoToRingEquiv
  exact isReduced_of_injective e.symm.toRingHom e.symm.injective

/-- Invariants of two cobordant sequences equal through `φ`: `φ` is an isomorphism over `B`
matching the boundaries, and the running transforms of a marked ideal correspond. -/
private theorem eqor_core {k : Type u} [Field k] [CharZero k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData}
    {n₁ : ℕ} {X₁ : Scheme.{u}} {fX₁ : X₁ ⟶ B} {DX₁ : X₁.IdealSheafData}
    {act₁ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₁).X
      (Over.mk (fX₁ ≫ sB))}
    {t₁ : Fin n₁ → Γ(X₁, ⊤)} (S₁ : CobordantSequence sB DB f DW n₁ X₁ fX₁ DX₁ act₁ t₁)
    (l₁ : Fin n₁ → Label)
    {n₂ : ℕ} {X₂ : Scheme.{u}} {fX₂ : X₂ ⟶ B} {DX₂ : X₂.IdealSheafData}
    {act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
      (Over.mk (fX₂ ≫ sB))}
    {t₂ : Fin n₂ → Γ(X₂, ⊤)} (S₂ : CobordantSequence sB DB f DW n₂ X₂ fX₂ DX₂ act₂ t₂)
    (l₂ : Fin n₂ → Label) (φ : X₂ ⟶ X₁)
    (hφ : CobordantSequence.rec
      (motive := fun n₁ X₁ _ _ _ _ _ ↦ (Fin n₁ → Label) →
        ∀ (n₂ : ℕ) (X₂ : Scheme.{u}) (fX₂ : X₂ ⟶ B) (DX₂ : X₂.IdealSheafData)
          (act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
            (Over.mk (fX₂ ≫ sB)))
          (t₂ : Fin n₂ → Γ(X₂, ⊤)),
          CobordantSequence sB DB f DW n₂ X₂ fX₂ DX₂ act₂ t₂ → (Fin n₂ → Label) →
            (X₂ ⟶ X₁) → Prop)
      (fun _ _ _ _ _ _ _ _ S₂ _ φ ↦
        CobordantSequence.rec (motive := fun _ X₂ _ _ _ _ _ ↦ (X₂ ⟶ W) → Prop)
          (fun _ φ ↦ φ = 𝟙 W)
          (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} _ _ _ _ _ _ _ _ _ _ ↦ False) S₂ φ)
      (fun {n₁ X₁₀ _ _ _ _} _ K₁ d₁ _ _ _ {X₁} σ₁ s₁ _ _ _ _ _ _ ih l₁ _ _ _ _ _ _ S₂ l₂ φ ↦
        CobordantSequence.rec
          (motive := fun n₂ X₂ _ _ _ _ _ ↦ (Fin n₂ → Label) → (X₂ ⟶ X₁) → Prop)
          (fun _ _ _ ↦ False)
          (fun {m X₂₀ fX₂₀ DX₂₀ act₂₀ t₂₀} S₂₀ K₂ d₂ _ _ _ {_} σ₂ s₂ _ _ _ _ _ _ _ l₂ φ ↦
            l₁ (Fin.last n₁) = l₂ (Fin.last m) ∧
            ∃ φ₀ : X₂₀ ⟶ X₁₀,
              ih (Fin.init l₁) m X₂₀ fX₂₀ DX₂₀ act₂₀ t₂₀ S₂₀ (Fin.init l₂) φ₀ ∧
              (∀ e : ℤ, (weightedSectionIdeal K₁ d₁ e).comap φ₀ = weightedSectionIdeal K₂ d₂ e) ∧
              IsIso φ ∧ φ ≫ σ₁ = σ₂ ≫ φ₀ ∧ φ.appTop s₁ = s₂)
          S₂ l₂ φ)
      S₁ l₁ n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ) :
    IsIso φ ∧ φ ≫ fX₁ = fX₂ ∧ (DX₁.comap φ).radical = DX₂ ∧
      ∀ (I : W.IdealSheafData) (a : ℕ), StepsAdm S₂ I a →
        StepsAdm S₁ I a ∧ S₂.transform I a = (S₁.transform I a).comap φ := by
  induction S₁ generalizing n₂ X₂ fX₂ DX₂ act₂ t₂ l₂ with
  | nil hW =>
    cases S₂ with
    | nil hW' =>
      have h : φ = 𝟙 W := hφ
      subst h
      refine ⟨inferInstance, Category.id_comp _, ?_, fun I a hA => ⟨hA, ?_⟩⟩
      · rw [Scheme.IdealSheafData.comap_id]
        exact eqor_radical_eq_of_isReduced _ hW.isReduced
      · exact (Scheme.IdealSheafData.comap_id _).symm
    | snoc => exact hφ.elim
  | snoc S₀ K₁ d₁ hK comapK compW σ₁ s₁ act' hcb smulσ smuls hX hact ih =>
    cases S₂ with
    | nil hW' => exact hφ.elim
    | snoc S₂₀ K₂ d₂ hK₂ comapK₂ compW₂ σ₂ s₂ act'₂ hcb₂ smulσ₂ smuls₂ hX₂ hact₂ =>
      obtain ⟨hl, φ₀, h0, hws, hiso, hcomm, happ⟩ := hφ
      obtain ⟨hiso₀, hf₀, hD₀, hstep₀⟩ := ih (Fin.init l₁) S₂₀ (Fin.init l₂) φ₀ h0
      haveI := hiso₀
      haveI := hiso
      refine ⟨hiso, ?_, ?_, ?_⟩
      · rw [← Category.assoc, hcomm, Category.assoc, hf₀]
      · rw [Helpers_lem_tzn1_al_centre_descends_torus_reduction.comap_rad_of_isIso,
          Helpers_lem_tzn1_al_centre_descends_torus_reduction.rad_rad,
          Helpers_lem_tzn1_qt_model_torific_reduction.comap_inf_of_isIso,
          ← Scheme.IdealSheafData.comap_comp,
          Helpers_lem_tzn1_cb_restricted_adapted_chart.comap_ofIdealTop_span_image',
          Set.image_singleton, happ, hcomm, Scheme.IdealSheafData.comap_comp,
          Scheme.IdealSheafData.radical_inf, Scheme.IdealSheafData.radical_inf, ← hD₀,
          Helpers_lem_tzn1_al_centre_descends_torus_reduction.rad_comap_rad]
      · intro I a hA
        obtain ⟨hA₀, hadm₂⟩ := hA
        obtain ⟨hS₀, E₀⟩ := hstep₀ I a hA₀
        have hadm₁ : IsAdmissibleFor K₁ d₁ (S₀.transform I a) a := by
          change S₀.transform I a ≤ weightedSectionIdeal K₁ d₁ a
          refine MMP.Resolution.Kollar.le_of_comap_le_of_flat_of_surjective φ₀ ?_
          rw [← E₀, hws a]
          exact hadm₂
        refine ⟨⟨hS₀, hadm₁⟩, ?_⟩
        obtain ⟨_, -, hσ₁⟩ := hcb
        obtain ⟨_, -, hσ₂⟩ := hcb₂
        have hD := MarkedIdeal.isEffectiveCartierDivisor_exceptional hσ₁ a
        have hle := hσ₁.comap_le_ofIdealTop_span_pow hadm₁
        have hY := MarkedIdeal.isEffectiveCartierDivisor_exceptional hσ₂ a
        show cobordantControlledTransform σ₂ s₂ (S₂₀.transform I a) a =
          (cobordantControlledTransform σ₁ s₁ (S₀.transform I a) a).comap φ
        rw [E₀]
        exact MarkedIdeal.comap_cobordantControlledTransform_of_appTop_eq σ₁ s₁ _ a hD hle σ₂ s₂
          hY φ₀ φ hcomm happ

/-- Order reductions transfer along an equality of labelled sequences through `φ`. -/
private theorem eqor_transfer {k : Type u} [Field k] [CharZero k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData}
    {n₁ : ℕ} {X₁ : Scheme.{u}} {fX₁ : X₁ ⟶ B} {DX₁ : X₁.IdealSheafData}
    {act₁ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₁).X
      (Over.mk (fX₁ ≫ sB))}
    {t₁ : Fin n₁ → Γ(X₁, ⊤)} (S₁ : CobordantSequence sB DB f DW n₁ X₁ fX₁ DX₁ act₁ t₁)
    (l₁ : Fin n₁ → Label)
    {n₂ : ℕ} {X₂ : Scheme.{u}} {fX₂ : X₂ ⟶ B} {DX₂ : X₂.IdealSheafData}
    {act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
      (Over.mk (fX₂ ≫ sB))}
    {t₂ : Fin n₂ → Γ(X₂, ⊤)} (S₂ : CobordantSequence sB DB f DW n₂ X₂ fX₂ DX₂ act₂ t₂)
    (l₂ : Fin n₂ → Label) (φ : X₂ ⟶ X₁)
    (hφ : CobordantSequence.rec
      (motive := fun n₁ X₁ _ _ _ _ _ ↦ (Fin n₁ → Label) →
        ∀ (n₂ : ℕ) (X₂ : Scheme.{u}) (fX₂ : X₂ ⟶ B) (DX₂ : X₂.IdealSheafData)
          (act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
            (Over.mk (fX₂ ≫ sB)))
          (t₂ : Fin n₂ → Γ(X₂, ⊤)),
          CobordantSequence sB DB f DW n₂ X₂ fX₂ DX₂ act₂ t₂ → (Fin n₂ → Label) →
            (X₂ ⟶ X₁) → Prop)
      (fun _ _ _ _ _ _ _ _ S₂ _ φ ↦
        CobordantSequence.rec (motive := fun _ X₂ _ _ _ _ _ ↦ (X₂ ⟶ W) → Prop)
          (fun _ φ ↦ φ = 𝟙 W)
          (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} _ _ _ _ _ _ _ _ _ _ ↦ False) S₂ φ)
      (fun {n₁ X₁₀ _ _ _ _} _ K₁ d₁ _ _ _ {X₁} σ₁ s₁ _ _ _ _ _ _ ih l₁ _ _ _ _ _ _ S₂ l₂ φ ↦
        CobordantSequence.rec
          (motive := fun n₂ X₂ _ _ _ _ _ ↦ (Fin n₂ → Label) → (X₂ ⟶ X₁) → Prop)
          (fun _ _ _ ↦ False)
          (fun {m X₂₀ fX₂₀ DX₂₀ act₂₀ t₂₀} S₂₀ K₂ d₂ _ _ _ {_} σ₂ s₂ _ _ _ _ _ _ _ l₂ φ ↦
            l₁ (Fin.last n₁) = l₂ (Fin.last m) ∧
            ∃ φ₀ : X₂₀ ⟶ X₁₀,
              ih (Fin.init l₁) m X₂₀ fX₂₀ DX₂₀ act₂₀ t₂₀ S₂₀ (Fin.init l₂) φ₀ ∧
              (∀ e : ℤ, (weightedSectionIdeal K₁ d₁ e).comap φ₀ = weightedSectionIdeal K₂ d₂ e) ∧
              IsIso φ ∧ φ ≫ σ₁ = σ₂ ≫ φ₀ ∧ φ.appTop s₁ = s₂)
          S₂ l₂ φ)
      S₁ l₁ n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ)
    (𝔟 : MarkedIdeal W) (h₂ : 𝔟.IsOrderReduction S₂) : 𝔟.IsOrderReduction S₁ := by
  obtain ⟨hiso, hf, hD, hstep⟩ := eqor_core S₁ l₁ S₂ l₂ φ hφ
  haveI := hiso
  obtain ⟨ℐ', hℐ'⟩ := h₂.1
  have hℐ'' : S₂.IsAdmissible 𝔟.I 𝔟.m ℐ' := hℐ'
  obtain ⟨-, hA⟩ := stepsAdm_of_isAdmissible hℐ''
  obtain ⟨hSA, E⟩ := hstep 𝔟.I 𝔟.m hA
  refine ⟨⟨_, isAdmissible_of_stepsAdm S₁ hSA⟩, ?_⟩
  have hX := seq_isLogSmoothOver S₁
  refine Set.eq_empty_iff_forall_notMem.2 fun z hz => ?_
  obtain ⟨z', rfl⟩ : ∃ z' : X₂, φ.base z' = z := (inferInstance : Surjective φ).surj z
  have h1 := hX.logOrder_comap_of_smooth φ (S₁.transform 𝔟.I 𝔟.m) z'
  rw [hD, hf, ← E] at h1
  have hz' : (𝔟.m : ℕ∞) ≤ logOrder fX₁ DX₁ (S₁.transform 𝔟.I 𝔟.m) (φ.base z') := hz
  rw [← h1] at hz'
  have h2 : z' ∈ (MarkedIdeal.transform 𝔟 S₂).logSupport fX₂ DX₂ := hz'
  have h3 : (MarkedIdeal.transform 𝔟 S₂).logSupport fX₂ DX₂ = ∅ := h₂.2
  rw [h3] at h2
  exact h2

end EqOrAux

/-- **Equivariant values are order reductions.** Let `F` be an order reduction functor on `𝒞_n`
(`maxOrder = false`) or `𝒞_n^max` (`maxOrder = true`) over a field of characteristic zero, let `σ₀`
be a cobordant sequence of length `N` on the log smooth `B`-scheme `(W₀, D_{W₀}, f₀)` ending at
`(X, D_X, f_X)` with the action `act` of the torus `T_N`, and let `𝔞 = (ℐ', b)` be a marked ideal
on `X` with `b ≥ 1` and `ℐ'` `T_N`-stable. If the equivariant value `F^{T_N}(X, 𝔞)` is a labelled
sequence `(τ, l)`, then `τ` is an order reduction of `𝔞`. -/
@[mmp "lem_tzn1_al_equivariant_order_reduction"]
public theorem CobordantSequence.isOrderReduction_of_equivariantValue_eq_some {k : Type u}
    [Field k] [CharZero k] {n : ℤ} {maxOrder : Bool}
    {F : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})}
    (hF : IsLogOrderReductionFunctor k n maxOrder F)
    {B W₀ : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f₀ : W₀ ⟶ B}
    {DW₀ : W₀.IdealSheafData} {N : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) N).X
      (Over.mk (fX ≫ sB))}
    {s : Fin N → Γ(X, ⊤)} (σ₀ : CobordantSequence sB DB f₀ DW₀ N X fX DX act s)
    (𝔞 : MarkedIdeal X) (h𝔞 : 1 ≤ 𝔞.m)
    (hstable : 𝔞.I.comap act.smul.left =
      𝔞.I.comap (snd (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) N).X
        (Over.mk (fX ≫ sB))).left)
    {m : ℕ} {Y : Scheme.{u}} {fY : Y ⟶ B} {DY : Y.IdealSheafData}
    {actY : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fY ≫ sB))}
    {t : Fin m → Γ(Y, ⊤)} {τ : CobordantSequence sB DB fX DX m Y fY DY actY t}
    {l : Fin m → Label} {hl : τ.IsLabelling l}
    (heq : @equivariantValue k _ n maxOrder F B X sB DB fX DX
      (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) N).X _ act 𝔞 =
      some ⟨m, Y, fY, DY, actY, t, ⟨(τ, l), hl⟩⟩) :
    𝔞.IsOrderReduction τ := by
  unfold equivariantValue at heq
  dsimp only at heq
  obtain ⟨hM1, hP, -⟩ := eqor_dite_choose heq
  obtain ⟨c, hcsurj⟩ := σ₀.exists_sliceChart_surjective
  obtain ⟨hC, hne⟩ := hM1 c
  obtain ⟨⟨m', Xτ, fXτ, DXτ, actτ, sτ, ⟨⟨τρ, lτ⟩, hτ⟩⟩, hFeq⟩ :=
    Option.ne_none_iff_exists'.1 hne
  obtain ⟨-, hOR1, -⟩ := hF
  have hOR := hOR1 sB DB c.fS c.DS _ hC τρ lτ hτ hFeq
  obtain ⟨m₁, Z₁, fZ₁, DZ₁, actZ₁, t₁, S₁, l₁, h₁, m₂, Z₂, fZ₂, DZ₂, actZ₂, t₂, S₂, l₂, h₂,
    H₁, H₂, φ, hφ⟩ := hP c τρ lτ hτ hFeq
  obtain ⟨hsm, hsu⟩ := eqor_snd_smooth_surjective k N (Over.mk (c.fS ≫ sB))
  haveI := hsm
  haveI := hsu
  haveI := c.isLogSmoothOver.isReduced
  have hDpr := eqor_radical_comap_eq_comap_of_smooth c.DS
    (snd (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) N).X
      (Over.mk (c.fS ≫ sB))).left
  have hOR2 := eqor_pullback _ rfl hDpr hτ H₂ _ hOR
  have hOR3 := eqor_transfer S₁ l₁ S₂ l₂ φ hφ _ hOR2
  have hL := comap_eq_comap_snd_comap_lift_one _ (Over.mk (c.fS ≫ sB)) (Over.mk (fX ≫ sB))
    c.ρ c.smul_comp hstable
  have e : (⟨((𝔞.I.comap c.ρ.left).comap
      (lift (toUnit _ ≫ MonObj.one) (𝟙 _) : Over.mk (c.fS ≫ sB) ⟶ _ ⊗ _).left).comap
        (snd (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) N).X
          (Over.mk (c.fS ≫ sB))).left, 𝔞.m⟩ : MarkedIdeal _) = ⟨𝔞.I.comap c.ρ.left, 𝔞.m⟩ := by
    rw [← hL]
  rw [e] at hOR3
  refine CobordantSequence.IsLabelling.isOrderReduction_of_isReducedPullback_of_etale c.ρ.left
    c.comp_eq ?_ hl H₁ 𝔞 hOR3
  rw [c.comap_eq]
  exact hDpr

end MMP

end
