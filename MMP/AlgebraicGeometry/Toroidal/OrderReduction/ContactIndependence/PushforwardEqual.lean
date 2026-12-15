module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.ReducedPullbackUnique
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.Sequence
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ContactIndependence.PushforwardUnique
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ContactIndependence.PushforwardSections
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.CongrWeightedSections
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.ContactIndependence.PushforwardUnique
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.EquivariantIso
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.SequencePullback

/-!
# Pushforwards of equal sequences are equal

Let `(W, D_W, f)` be a log smooth `B`-scheme and `H ⊆ W` a `B`-submanifold of codimension `1`
(`IsSubmanifoldOverBase`), with boundary `(D_W ∩ H)_red` and structure morphism `f|_H`. Let
`(τ, l)` and `(τ', l')` be cobordant sequences with label families on `H`, with last stages `X`,
`X'`, such that `(τ', l')` is equal to `(τ, l)` through `ψ : X' ⟶ X`. Let `S` be a pushforward of
`τ` to `W` (`CobordantSequence.IsPushforward`), with last stage `Y ⊇ H₁` and identification
`e₁ : H₁ ≅ X`, and `S'` a pushforward of `τ'`, with last stage `Y' ⊇ H₂` and identification
`e₂ : H₂ ≅ X'`. Then `(S', l')` is equal to `(S, l)` through some `φ : Y' ⟶ Y` with
`φ⁻¹(H₁) = H₂` and `e₁ ∘ φ|_{H₂} = ψ ∘ e₂`.

Here a labelled cobordant sequence `(S₂, l₂)` is *equal to* `(S₁, l₁)` *through* `φ` when both
have the same length and the same labels, and there are isomorphisms of their stages, ending with
`φ` and starting with the identity, which commute with the blowup morphisms, pull back the
weighted section ideals of each centre to those of the other, and carry the global section
attached to each stage of `S₁` to the corresponding one of `S₂`.

## Main results

* `CobordantSequence.IsPushforward.exists_equalThrough`: pushforwards of two labelled
  sequences on `H` equal through `ψ` are equal through some `φ` which restricts on the strict
  transforms of `H` to `ψ`, read through the identifications `e₁`, `e₂`.

## Implementation notes

* The relation "equal through" is written out by the recursor of `CobordantSequence`, once
  over `H` (for `τ`, `τ'`, starting from `𝟙 H`) and once over `W` (for `S`, `S'`, starting from
  `𝟙 W`). The labels of a pushforward are those of the sequence pushed forward, so the label
  families of `S` and `S'` are `l` and `l'`.
* The compatibilities with the strict transforms of `H` and their identifications are stated at
  the last stage only.
* The restriction `φ|_{H₂}` is a morphism `H₂ ⟶ H₁` commuting with the closed immersions and `φ`;
  it is unique since closed immersions are monomorphisms.
* The label families are arbitrary: they need not be labellings
  (`CobordantSequence.IsLabelling`). The base field has characteristic zero.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

namespace ContactPushforwardEqualAux

/-- The relation "`(S₂, l₂)` is equal to `(S₁, l₁)` through `φ`", written by the recursor. -/
private abbrev EqRel {k : Type u} [Field k] {B W₀ : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f₀ : W₀ ⟶ B} {D₀ : W₀.IdealSheafData}
    {n₁ : ℕ} {X₁ : Scheme.{u}} {fX₁ : X₁ ⟶ B} {DX₁ : X₁.IdealSheafData}
    {act₁ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₁).X
      (Over.mk (fX₁ ≫ sB))} {t₁ : Fin n₁ → Γ(X₁, ⊤)}
    (S₁ : CobordantSequence sB DB f₀ D₀ n₁ X₁ fX₁ DX₁ act₁ t₁) (l₁ : Fin n₁ → Label)
    {n₂ : ℕ} {X₂ : Scheme.{u}} {fX₂ : X₂ ⟶ B} {DX₂ : X₂.IdealSheafData}
    {act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
      (Over.mk (fX₂ ≫ sB))} {t₂ : Fin n₂ → Γ(X₂, ⊤)}
    (S₂ : CobordantSequence sB DB f₀ D₀ n₂ X₂ fX₂ DX₂ act₂ t₂) (l₂ : Fin n₂ → Label)
    (φ : X₂ ⟶ X₁) : Prop :=
  CobordantSequence.rec
    (motive := fun n₁ X₁ _ _ _ _ _ ↦ (Fin n₁ → Label) →
      ∀ (n₂ : ℕ) (X₂ : Scheme.{u}) (fX₂ : X₂ ⟶ B) (DX₂ : X₂.IdealSheafData)
        (act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
          (Over.mk (fX₂ ≫ sB)))
        (t₂ : Fin n₂ → Γ(X₂, ⊤)),
        CobordantSequence sB DB f₀ D₀ n₂ X₂ fX₂ DX₂ act₂ t₂ → (Fin n₂ → Label) →
          (X₂ ⟶ X₁) → Prop)
    (fun _ _ _ _ _ _ _ _ S₂ _ φ ↦
      CobordantSequence.rec (motive := fun _ X₂ _ _ _ _ _ ↦ (X₂ ⟶ W₀) → Prop)
        (fun _ φ ↦ φ = 𝟙 W₀)
        (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} _ _ _ _ _ _ _ _ _ _ ↦ False) S₂ φ)
    (fun {n₁ X₁₀ _ _ _ _} _ K₁ d₁ _ _ _ {X₁} σ₁ s₁ _ _ _ _ _ _ ih l₁ _ _ _ _ _ _ S₂ l₂ φ ↦
      CobordantSequence.rec
        (motive := fun n₂ X₂ _ _ _ _ _ ↦ (Fin n₂ → Label) → (X₂ ⟶ X₁) → Prop)
        (fun _ _ _ ↦ False)
        (fun {m X₂₀ fX₂₀ DX₂₀ act₂₀ t₂₀} S₂₀ K₂ d₂ _ _ _ {_} σ₂ s₂ _ _ _ _ _ _ _ l₂ φ ↦
          l₁ (Fin.last n₁) = l₂ (Fin.last m) ∧
          ∃ φ₀ : X₂₀ ⟶ X₁₀,
            ih (Fin.init l₁) m X₂₀ fX₂₀ DX₂₀ act₂₀ t₂₀ S₂₀ (Fin.init l₂) φ₀ ∧
            (∀ e : ℤ,
              (weightedSectionIdeal K₁ d₁ e).comap φ₀ = weightedSectionIdeal K₂ d₂ e) ∧
            IsIso φ ∧ φ ≫ σ₁ = σ₂ ≫ φ₀ ∧ φ.appTop s₁ = s₂)
        S₂ l₂ φ)
    S₁ l₁ n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ

/-- The morphism through which two sequences are equal is an isomorphism. -/
private theorem EqRel.isIso {k : Type u} [Field k] {B W₀ : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f₀ : W₀ ⟶ B} {D₀ : W₀.IdealSheafData}
    {n₁ : ℕ} {X₁ : Scheme.{u}} {fX₁ : X₁ ⟶ B} {DX₁ : X₁.IdealSheafData}
    {act₁ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₁).X
      (Over.mk (fX₁ ≫ sB))} {t₁ : Fin n₁ → Γ(X₁, ⊤)}
    (S₁ : CobordantSequence sB DB f₀ D₀ n₁ X₁ fX₁ DX₁ act₁ t₁) {l₁ : Fin n₁ → Label}
    {n₂ : ℕ} {X₂ : Scheme.{u}} {fX₂ : X₂ ⟶ B} {DX₂ : X₂.IdealSheafData}
    {act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
      (Over.mk (fX₂ ≫ sB))} {t₂ : Fin n₂ → Γ(X₂, ⊤)}
    (S₂ : CobordantSequence sB DB f₀ D₀ n₂ X₂ fX₂ DX₂ act₂ t₂) {l₂ : Fin n₂ → Label}
    {φ : X₂ ⟶ X₁} (h : EqRel S₁ l₁ S₂ l₂ φ) : IsIso φ := by
  cases S₁ with
  | nil hW =>
    cases S₂ with
    | nil hW' =>
      have : φ = 𝟙 W₀ := h
      subst this; infer_instance
    | snoc => exact h.elim
  | snoc S₀ K d hK cK cJ σ s act' hCB hσ hs hX' hact' =>
    cases S₂ with
    | nil hW' => exact h.elim
    | snoc S₀' K' d' hK' cK' cJ' σ' s' act'' hCB' hσ' hs' hX'' hact'' =>
      exact h.2.choose_spec.2.2.1

/-- Let `S` be a pushforward of `τ`. The pushforward `S'` of a sequence `τ'` equal to `τ` through
`ψ` is equal to `S` through an isomorphism `φ` of log smooth `B`-schemes, which pulls the strict
transform of `H` back to the strict transform of `H` and restricts on it to `ψ`, read through the
identifications. -/
private theorem main {k : Type u} [Field k] [CharZero k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {H : W.IdealSheafData}
    (hH : IsSubmanifoldOverBase sB DB f DW H 1) {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {actX : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))} {sX : Fin n → Γ(X, ⊤)}
    {τ : CobordantSequence sB DB (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical n X fX DX
      actX sX}
    {Y : Scheme.{u}} {fY : Y ⟶ B} {DY : Y.IdealSheafData}
    {actY : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fY ≫ sB))}
    {sY : Fin n → Γ(Y, ⊤)} {S : CobordantSequence sB DB f DW n Y fY DY actY sY}
    {H₁ : Y.IdealSheafData} {e₁ : H₁.subscheme ≅ X}
    (hS : CobordantSequence.IsPushforward H τ S H₁ e₁) :
    ∀ {l : Fin n → Label} {n' : ℕ} {X' : Scheme.{u}} {fX' : X' ⟶ B}
      {DX' : X'.IdealSheafData}
      {actX' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n').X
        (Over.mk (fX' ≫ sB))} {sX' : Fin n' → Γ(X', ⊤)}
      {τ' : CobordantSequence sB DB (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical n' X'
        fX' DX' actX' sX'}
      {l' : Fin n' → Label} {ψ : X' ⟶ X}, EqRel τ l τ' l' ψ →
      ∀ {Y' : Scheme.{u}} {fY' : Y' ⟶ B} {DY' : Y'.IdealSheafData}
      {actY' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n').X
        (Over.mk (fY' ≫ sB))} {sY' : Fin n' → Γ(Y', ⊤)}
      {S' : CobordantSequence sB DB f DW n' Y' fY' DY' actY' sY'}
      {H₂ : Y'.IdealSheafData} {e₂ : H₂.subscheme ≅ X'},
      CobordantSequence.IsPushforward H τ' S' H₂ e₂ →
      ∃ φ : Y' ⟶ Y, IsIso φ ∧ EqRel S l S' l' φ ∧ φ ≫ fY = fY' ∧ DY.comap φ = DY' ∧
        H₁.comap φ = H₂ ∧
        ∀ φH : H₂.subscheme ⟶ H₁.subscheme, φH ≫ H₁.subschemeι = H₂.subschemeι ≫ φ →
          φH ≫ e₁.hom = e₂.hom ≫ ψ := by
  induction hS with
  | nil hHl hWl =>
    intro l n₂ X₂ fX₂ DX₂ actX₂ sX₂ τ₂ l₂ ψ hψ Y₂ fY₂ DY₂ actY₂ sY₂ S₂ H₂ e₂ hS'
    cases hS' with
    | nil hHl' hWl' =>
      have hψ' : ψ = 𝟙 _ := hψ
      subst hψ'
      refine ⟨𝟙 W, inferInstance, rfl, Category.id_comp f,
        Scheme.IdealSheafData.comap_id _, Scheme.IdealSheafData.comap_id _, fun χ hχ => ?_⟩
      have : χ = 𝟙 _ := by
        rw [← cancel_mono H.subschemeι]
        simpa using hχ
      simp [this]
    | snoc => exact hψ.elim
  | @snoc n X fX DX actX sX τ Y fY DY actY sY S H' e h KH d hKH comapKH comapJH X' σH sH actX'
      hcbH smulσH smulsH hX' hactX' K' hK' hK comapK comapJ Y₁ σW sW actY₁ hcbW smulσW smulsW
      hY₁ hactY₁ restrict e' g hg he' hs ih =>
    intro l n₂ X₂ fX₂ DX₂ actX₂ sX₂ τ₂ l₂ ψ hψ Y₂ fY₂ DY₂ actY₂ sY₂ S₂ H₂ e₂ hS'
    cases hS' with
    | nil => exact hψ.elim
    | @snoc n₂ X₂ fX₂ DX₂ actX₂ sX₂ τ₀ Y₂ fY₂ DY₂ actY₂ sY₂ S₂ H₂' e₂₀ h₂ KH₂ d₂ hKH₂
        comapKH₂ comapJH₂ X₂'' σH₂ sH₂ actX₂'' hcbH₂ smulσH₂ smulsH₂ hX₂'' hactX₂'' K'' hK''
        hK₂ comapK₂ comapJ₂ Y₂' σW₂ sW₂ actY₂' hcbW₂ smulσW₂ smulsW₂ hY₂' hactY₂' restrict₂ e₂'
        g₂ hg₂ he₂' hs₂ =>
      obtain ⟨hlab, ψ₀, hψ₀, hJψ, hψiso, hψσ, hψs⟩ := hψ
      obtain ⟨φ, hφ, hRP, hf, hD, hHφ, hmap⟩ := ih hψ₀ h₂
      subst hf hD hHφ
      haveI := hφ
      haveI : IsIso ψ₀ := EqRel.isIso τ τ₀ hψ₀
      have hd : 0 < d := hK'.isToroidalCentre.pos
      have hd₂ : 0 < d₂ := hK''.isToroidalCentre.pos
      have hY'log := ppAux_ls_last S₂
      obtain ⟨hH'sub, -, hDX, hB, -, -⟩ := h.stage_spec hH
      obtain ⟨hH₂sub, -⟩ := h₂.stage_spec hH
      have hKHe : IsToroidalCentre sB DB (H'.subschemeι ≫ fY) (DY.comap H'.subschemeι).radical
          (KH.comap e.hom) d := by
        have := hKH.comap_of_smooth e.hom
        rwa [hDX, ContactPushforwardUniqueAux.radical_radical, ← hB] at this
      have hψ₀' : (H'.comap φ).subschemeMap H' φ (H'.le_map_comap φ) ≫ e.hom = e₂₀.hom ≫ ψ₀ :=
        hmap _ (Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _)
      have hKJ := ppAux_isCentrePushforward_J hK'
      obtain ⟨-, -, -, -, -, hP⟩ := IsCentrePushforward.comap_of_smooth hH'sub hKHe hKJ φ
      rw [EvIso.radical_eq_of_isReduced hY'log.isReduced, ← Scheme.IdealSheafData.comap_comp,
        hψ₀'] at hP
      have hK''J := ppAux_isCentrePushforward_J hK''
      have hL : ∀ i : ℤ, weightedSectionIdeal (KH.comap (e₂₀.hom ≫ ψ₀)) d i =
          weightedSectionIdeal (KH₂.comap e₂₀.hom) d₂ i := fun i => by
        rw [Scheme.IdealSheafData.comap_comp, weightedSectionIdeal_comap_of_smooth e₂₀.hom _ hd,
          weightedSectionIdeal_comap_of_smooth ψ₀ _ hd, hJψ i,
          weightedSectionIdeal_comap_of_smooth e₂₀.hom _ hd₂]
      have hJ : ∀ i : ℤ, (weightedSectionIdeal (weightedSectionIdeal K' d d) d i).comap φ =
          weightedSectionIdeal (weightedSectionIdeal K'' d₂ d₂) d₂ i := fun i => by
        rw [← weightedSectionIdeal_comap_of_smooth φ _ hd i]
        exact IsCentrePushforward.weightedSectionIdeal_eq_of_weightedSectionIdeal_eq hY'log
          hH₂sub hL hP hK''J i
      have hJ' : ∀ i : ℤ, weightedSectionIdeal (weightedSectionIdeal K'' d₂ d₂) d₂ i =
          weightedSectionIdeal ((weightedSectionIdeal K' d d).comap φ) d i := fun i => by
        rw [weightedSectionIdeal_comap_of_smooth φ _ hd i]
        exact (hJ i).symm
      obtain ⟨inst₁, -, hσ₁⟩ := id hcbW
      obtain ⟨inst₂, -, hσ₂⟩ := id hcbW₂
      obtain ⟨-, -, hiff, hiso⟩ := isCobordantBlowup_iff_of_weightedSectionIdeal_eq (k := k) hJ'
      obtain ⟨⟨φ₁, ⟨hφ₁σ, hφ₁s⟩, -⟩, hisoφ₁⟩ :=
        hiso ((φ ≫ fY) ≫ sB) (fY ≫ sB) _ d σW₂ sW₂ σW sW φ hd₂ hJ hσ₂ hσ₁
      haveI := hisoφ₁ φ₁ hφ₁σ hφ₁s
      have hHJ : IsAdmissibleFor (weightedSectionIdeal K' d d) d H' 1 := by
        have : H' ≤ weightedSectionIdeal (weightedSectionIdeal K' d d) d 1 :=
          hKJ.le_weightedSectionIdeal_one
        simpa using this
      have hσ₂' : IsCobordantBlowup ((φ ≫ fY) ≫ sB) ((weightedSectionIdeal K' d d).comap φ) d
          σW₂ sW₂ := (hiff ((φ ≫ fY) ≫ sB) σW₂ sW₂).1 hσ₂
      refine ⟨φ₁, inferInstance, ⟨hlab, φ, hRP, hJ, inferInstance, hφ₁σ, hφ₁s⟩, ?_, ?_, ?_, ?_⟩
      · rw [← Category.assoc, hφ₁σ, Category.assoc]
      · exact ContactPushforwardUniqueAux.comap_boundary φ φ₁ DY hφ₁σ hφ₁s
      · exact (IsCobordantBlowup.comap_cobordantStrictTransform hd hσ₁ hHJ φ hσ₂' φ₁ hφ₁σ
          hφ₁s).2
      · intro χ hχ
        obtain ⟨instH, -, hσH⟩ := id hcbH
        obtain ⟨instH₂, -, hσH₂⟩ := id hcbH₂
        have hcomm : χ ≫ g = g₂ ≫ (H'.comap φ).subschemeMap H' φ (H'.le_map_comap φ) := by
          rw [← cancel_mono H'.subschemeι, Category.assoc, hg, ← Category.assoc, hχ,
            Category.assoc, hφ₁σ, Category.assoc,
            Scheme.IdealSheafData.subschemeMap_subschemeι, reassoc_of% hg₂]
        have happ : (χ ≫ e'.hom).appTop sH = e₂'.hom.appTop sH₂ := by
          rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hs, hs₂, ← CommRingCat.comp_apply,
            ← Scheme.Hom.comp_appTop, hχ, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
            hφ₁s]
        have happ' : (e₂'.hom ≫ ψ).appTop sH = e₂'.hom.appTop sH₂ := by
          rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hψs]
        refine hσH.hom_ext ?_ (happ.trans happ'.symm) fun O => ?_
        · simp only [Category.assoc]
          rw [he', hψσ, ← Category.assoc χ, hcomm, Category.assoc, hψ₀',
            ← Category.assoc e₂'.hom, he₂', Category.assoc]
        · rw [happ]
          exact hσH₂.appLE_mem_nonZeroDivisors e₂'.hom O

end ContactPushforwardEqualAux

/-- **Pushforwards of equal sequences are equal.** Let `H` be a `B`-submanifold of codimension
`1` of the log smooth `B`-scheme `(W, D_W, f)`, and let `(τ, l)`, `(τ', l')` be cobordant
sequences with label families on `H`, with last stages `X`, `X'`, such that `(τ', l')` is equal
to `(τ, l)` through `ψ : X' ⟶ X`. Let `S` be a pushforward of `τ`, with last stage `Y`, strict
transform `H₁ ⊆ Y` of `H` and identification `e₁ : H₁ ≅ X`, and `S'` a pushforward of `τ'`, with
last stage `Y'`, strict transform `H₂ ⊆ Y'` and `e₂ : H₂ ≅ X'`. Then `(S', l')` is equal to
`(S, l)` through some `φ : Y' ⟶ Y` with `φ⁻¹(H₁) = H₂`, whose restriction `H₂ ⟶ H₁` is
`ψ` read through `e₁` and `e₂`. -/
@[mmp "lem_tzn1_al_contact_independence_pushforward_equal"]
public theorem CobordantSequence.IsPushforward.exists_equalThrough {k : Type u} [Field k]
    [CharZero k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {H : W.IdealSheafData}
    (hH : IsSubmanifoldOverBase sB DB f DW H 1)
    -- the sequence `(τ, l)` on `H`, with last stage `X`
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {actX : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {sX : Fin n → Γ(X, ⊤)}
    {τ : CobordantSequence sB DB (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical n X fX DX
      actX sX}
    {l : Fin n → Label}
    -- the sequence `(τ', l')` on `H`, with last stage `X'`
    {n' : ℕ} {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
    {actX' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n').X
      (Over.mk (fX' ≫ sB))}
    {sX' : Fin n' → Γ(X', ⊤)}
    {τ' : CobordantSequence sB DB (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical n' X' fX'
      DX' actX' sX'}
    {l' : Fin n' → Label}
    -- `(τ', l')` is equal to `(τ, l)` through `ψ`
    {ψ : X' ⟶ X}
    (hψ : CobordantSequence.rec
      (motive := fun n₁ X₁ _ _ _ _ _ ↦ (Fin n₁ → Label) →
        ∀ (n₂ : ℕ) (X₂ : Scheme.{u}) (fX₂ : X₂ ⟶ B) (DX₂ : X₂.IdealSheafData)
          (act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
            (Over.mk (fX₂ ≫ sB)))
          (t₂ : Fin n₂ → Γ(X₂, ⊤)),
          CobordantSequence sB DB (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical n₂ X₂ fX₂
            DX₂ act₂ t₂ → (Fin n₂ → Label) → (X₂ ⟶ X₁) → Prop)
      (fun _ _ _ _ _ _ _ _ S₂ _ φ ↦
        CobordantSequence.rec (motive := fun _ X₂ _ _ _ _ _ ↦ (X₂ ⟶ H.subscheme) → Prop)
          (fun _ φ ↦ φ = 𝟙 H.subscheme)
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
      τ l n' X' fX' DX' actX' sX' τ' l' ψ)
    -- the pushforward `S` of `τ`, with last stage `Y ⊇ H₁` and `e₁ : H₁ ≅ X`
    {Y : Scheme.{u}} {fY : Y ⟶ B} {DY : Y.IdealSheafData}
    {actY : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fY ≫ sB))}
    {sY : Fin n → Γ(Y, ⊤)} {S : CobordantSequence sB DB f DW n Y fY DY actY sY}
    {H₁ : Y.IdealSheafData} {e₁ : H₁.subscheme ≅ X} (hS : IsPushforward H τ S H₁ e₁)
    -- the pushforward `S'` of `τ'`, with last stage `Y' ⊇ H₂` and `e₂ : H₂ ≅ X'`
    {Y' : Scheme.{u}} {fY' : Y' ⟶ B} {DY' : Y'.IdealSheafData}
    {actY' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n').X
      (Over.mk (fY' ≫ sB))}
    {sY' : Fin n' → Γ(Y', ⊤)} {S' : CobordantSequence sB DB f DW n' Y' fY' DY' actY' sY'}
    {H₂ : Y'.IdealSheafData} {e₂ : H₂.subscheme ≅ X'} (hS' : IsPushforward H τ' S' H₂ e₂) :
    ∃ φ : Y' ⟶ Y,
      -- `(S', l')` is equal to `(S, l)` through `φ`
      CobordantSequence.rec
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
                (∀ e : ℤ,
                  (weightedSectionIdeal K₁ d₁ e).comap φ₀ = weightedSectionIdeal K₂ d₂ e) ∧
                IsIso φ ∧ φ ≫ σ₁ = σ₂ ≫ φ₀ ∧ φ.appTop s₁ = s₂)
            S₂ l₂ φ)
        S l n' Y' fY' DY' actY' sY' S' l' φ ∧
      -- `φ⁻¹(H₁) = H₂`
      H₁.comap φ = H₂ ∧
      -- the restriction `φ|_{H₂} : H₂ ⟶ H₁` satisfies `e₁ ∘ φ|_{H₂} = ψ ∘ e₂`
      ∃ φH : H₂.subscheme ⟶ H₁.subscheme,
        φH ≫ H₁.subschemeι = H₂.subschemeι ≫ φ ∧ φH ≫ e₁.hom = e₂.hom ≫ ψ := by
  obtain ⟨φ, -, hE, -, -, hH₂, hmap⟩ := ContactPushforwardEqualAux.main hH hS hψ hS'
  subst hH₂
  exact ⟨φ, hE, rfl, _,
    Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ (H₁.le_map_comap φ),
    hmap _ (Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ (H₁.le_map_comap φ))⟩

end MMP

end
