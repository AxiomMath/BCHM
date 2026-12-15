module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.Identifications
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.ReducedPullbackUnique

/-!
# An appended block may be replaced by an equal block

Let `S` be a labelled cobordant sequence on a log smooth scheme over a base, and let `τ` and `τ'`
be labelled cobordant sequences (blocks) on the last stage of `S`. Fix a natural number `n`.
Suppose that a labelled cobordant sequence `S'` is `S` followed by `τ` through an identification
`e` of the last stages of `S'` and `τ`, with `n` prepended to the label of each step of `τ`, and
that `τ` is equal to `τ'` through an identification `f` of the last stages of `τ` and `τ'`. Then
`S'` is `S` followed by `τ'` through the composite of `e` and `f`, with `n` prepended to the label
of each step of `τ'`.

## Main results

* `CobordantSequence.followedThrough_comp_of_equalThrough_block`: an appended block may be
  replaced by an equal block, the identification of the last stages being composed with the
  identification of the blocks.

## Implementation notes

* The relation "followed by" is written out by the recursor of `CobordantSequence` exactly as in
  the hypothesis of `CobordantSequence.isIso_of_followedThrough`, once for each of the two blocks.
* The relation "equal through" is written out exactly as in
  `CobordantSequence.IsReducedPullback.exists_equalThrough`: the identifications of the stages of
  the first block with those of the second start at the identity of their common initial scheme,
  and pull back the `weightedSectionIdeal` of each centre of the second block to that of the
  corresponding centre of the first.
* The label families are arbitrary; that they are labellings is not needed.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §7.3.4
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- **An appended block may be replaced by an equal block.** Let `(S, l)` be a labelled cobordant
sequence on the log smooth `B`-scheme `(W, D_W, f)` with last stage `(X, D_X, f_X)`, let
`(τ, l_τ)` and `(τ', l_τ')` be labelled cobordant sequences on `(X, D_X, f_X)` with last stages
`X_τ` and `X_τ'`, and let `b : ℕ`. Suppose that the labelled cobordant sequence `(S', l')` on `W`,
with last stage `X'`, is `(S, l)` followed by `(τ, l_τ)` through `φ : X' ⟶ X_τ`, the label of each
appended step being that of `τ` with `b` prepended, and that `(τ, l_τ)` is equal to `(τ', l_τ')`
through `χ : X_τ ⟶ X_τ'`. Then `(S', l')` is `(S, l)` followed by `(τ', l_τ')` through `φ ≫ χ`,
with the labels formed in the same way. -/
@[mmp "lem_tzn1_al_general_blocks_pullback_block_equal"]
public theorem CobordantSequence.followedThrough_comp_of_equalThrough_block {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData}
    -- the sequence `(S, l)` on `W`, with last stage `X`
    {r : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) r).X
      (Over.mk (fX ≫ sB))}
    {s : Fin r → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW r X fX DX act s)
    (l : Fin r → Label) (b : ℕ)
    -- the block `(τ, lτ)` on `X`, with last stage `Xτ`
    {j : ℕ} {Xτ : Scheme.{u}} {fXτ : Xτ ⟶ B} {DXτ : Xτ.IdealSheafData}
    {actτ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) j).X
      (Over.mk (fXτ ≫ sB))}
    {tτ : Fin j → Γ(Xτ, ⊤)} (τ : CobordantSequence sB DB fX DX j Xτ fXτ DXτ actτ tτ)
    (lτ : Fin j → Label)
    -- the block `(τ', lτ')` on `X`, with last stage `Xτ'`
    {j' : ℕ} {Xτ' : Scheme.{u}} {fXτ' : Xτ' ⟶ B} {DXτ' : Xτ'.IdealSheafData}
    {actτ' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) j').X
      (Over.mk (fXτ' ≫ sB))}
    {tτ' : Fin j' → Γ(Xτ', ⊤)} (τ' : CobordantSequence sB DB fX DX j' Xτ' fXτ' DXτ' actτ' tτ')
    (lτ' : Fin j' → Label)
    -- the sequence `(S', l')` on `W`, with last stage `X'`
    {n' : ℕ} {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
    {act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n').X
      (Over.mk (fX' ≫ sB))}
    {t' : Fin n' → Γ(X', ⊤)} (S' : CobordantSequence sB DB f DW n' X' fX' DX' act' t')
    (l' : Fin n' → Label) (φ : X' ⟶ Xτ) (χ : Xτ ⟶ Xτ')
    -- `(S', l')` is `(S, l)` followed by `(τ, lτ)` through `φ`, with `b` prepended to the labels
    (hφ : CobordantSequence.rec
      (motive := fun j Xτ _ _ _ _ _ ↦ (Fin j → Label) →
        ∀ (n' : ℕ) (X' : Scheme.{u}) (fX' : X' ⟶ B) (DX' : X'.IdealSheafData)
          (act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n').X
            (Over.mk (fX' ≫ sB)))
          (t' : Fin n' → Γ(X', ⊤)),
          CobordantSequence sB DB f DW n' X' fX' DX' act' t' → (Fin n' → Label) →
            (X' ⟶ Xτ) → Prop)
      -- empty block: `(S', l')` is equal to `(S, l)` through `φ`
      (fun _ _ n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ ↦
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
          (fun {n₁ X₁₀ _ _ _ _} _ K₁ d₁ _ _ _ {X₁} σ₁ s₁ _ _ _ _ _ _ ih l₁ _ _ _ _ _ _ S₂ l₂
              φ ↦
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
          S l n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ)
      -- one more step of the block: the label of `τ` with `b` prepended, centres, blow-downs and
      -- exceptional coordinates identified through `φ₀` and `φ`
      (fun {j Xτ₀ _ _ _ _} _ K d _ _ _ {Xτ} στ sτ _ _ _ _ _ _ ih lτ _ _ _ _ _ _ S' l' φ ↦
        CobordantSequence.rec
          (motive := fun n' X' _ _ _ _ _ ↦ (Fin n' → Label) → (X' ⟶ Xτ) → Prop)
          (fun _ _ _ ↦ False)
          (fun {m' X'₀ fX'₀ DX'₀ act'₀ t'₀} S'₀ K' d' _ _ _ {_} σ' s' _ _ _ _ _ _ _ l' φ ↦
            l' (Fin.last m') =
                ⟨((b : ℚ≥0) : WithTop ℚ≥0) :: (lτ (Fin.last j)).1, List.cons_ne_nil _ _⟩ ∧
            ∃ φ₀ : X'₀ ⟶ Xτ₀,
              ih (Fin.init lτ) m' X'₀ fX'₀ DX'₀ act'₀ t'₀ S'₀ (Fin.init l') φ₀ ∧
              (∀ e : ℤ,
                (weightedSectionIdeal K d e).comap φ₀ = weightedSectionIdeal K' d' e) ∧
              IsIso φ ∧ φ ≫ στ = σ' ≫ φ₀ ∧ φ.appTop sτ = s')
          S' l' φ)
      τ lτ n' X' fX' DX' act' t' S' l' φ)
    -- `(τ, lτ)` is equal to `(τ', lτ')` through `χ`
    (hχ : CobordantSequence.rec
      (motive := fun n₁ X₁ _ _ _ _ _ ↦ (Fin n₁ → Label) →
        ∀ (n₂ : ℕ) (X₂ : Scheme.{u}) (fX₂ : X₂ ⟶ B) (DX₂ : X₂.IdealSheafData)
          (act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
            (Over.mk (fX₂ ≫ sB)))
          (t₂ : Fin n₂ → Γ(X₂, ⊤)),
          CobordantSequence sB DB fX DX n₂ X₂ fX₂ DX₂ act₂ t₂ → (Fin n₂ → Label) →
            (X₂ ⟶ X₁) → Prop)
      (fun _ _ _ _ _ _ _ _ S₂ _ φ ↦
        CobordantSequence.rec (motive := fun _ X₂ _ _ _ _ _ ↦ (X₂ ⟶ X) → Prop)
          (fun _ φ ↦ φ = 𝟙 X)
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
      τ' lτ' j Xτ fXτ DXτ actτ tτ τ lτ χ) :
    -- `(S', l')` is `(S, l)` followed by `(τ', lτ')` through `φ ≫ χ`, with `b` prepended to the
    -- labels
    CobordantSequence.rec
      (motive := fun j Xτ _ _ _ _ _ ↦ (Fin j → Label) →
        ∀ (n' : ℕ) (X' : Scheme.{u}) (fX' : X' ⟶ B) (DX' : X'.IdealSheafData)
          (act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n').X
            (Over.mk (fX' ≫ sB)))
          (t' : Fin n' → Γ(X', ⊤)),
          CobordantSequence sB DB f DW n' X' fX' DX' act' t' → (Fin n' → Label) →
            (X' ⟶ Xτ) → Prop)
      (fun _ _ n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ ↦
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
          (fun {n₁ X₁₀ _ _ _ _} _ K₁ d₁ _ _ _ {X₁} σ₁ s₁ _ _ _ _ _ _ ih l₁ _ _ _ _ _ _ S₂ l₂
              φ ↦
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
          S l n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ)
      (fun {j Xτ₀ _ _ _ _} _ K d _ _ _ {Xτ} στ sτ _ _ _ _ _ _ ih lτ _ _ _ _ _ _ S' l' φ ↦
        CobordantSequence.rec
          (motive := fun n' X' _ _ _ _ _ ↦ (Fin n' → Label) → (X' ⟶ Xτ) → Prop)
          (fun _ _ _ ↦ False)
          (fun {m' X'₀ fX'₀ DX'₀ act'₀ t'₀} S'₀ K' d' _ _ _ {_} σ' s' _ _ _ _ _ _ _ l' φ ↦
            l' (Fin.last m') =
                ⟨((b : ℚ≥0) : WithTop ℚ≥0) :: (lτ (Fin.last j)).1, List.cons_ne_nil _ _⟩ ∧
            ∃ φ₀ : X'₀ ⟶ Xτ₀,
              ih (Fin.init lτ) m' X'₀ fX'₀ DX'₀ act'₀ t'₀ S'₀ (Fin.init l') φ₀ ∧
              (∀ e : ℤ,
                (weightedSectionIdeal K d e).comap φ₀ = weightedSectionIdeal K' d' e) ∧
              IsIso φ ∧ φ ≫ στ = σ' ≫ φ₀ ∧ φ.appTop sτ = s')
          S' l' φ)
      τ' lτ' n' X' fX' DX' act' t' S' l' (φ ≫ χ) := by
  induction τ generalizing n' X' fX' DX' act' t' S' l' j' Xτ' fXτ' DXτ' actτ' tτ' τ' lτ' with
  | nil hX =>
    cases τ' with
    | nil hX' =>
      have h : χ = 𝟙 X := hχ
      subst h
      simpa only [Category.comp_id] using hφ
    | snoc => exact hχ.elim
  | snoc τ₀ K d hK cK cW στ sτ actτ₁ hcb smulσ smuls hX hact ih =>
    cases τ' with
    | nil hX' => exact hχ.elim
    | snoc τ'₀ K' d' hK' cK' cW' σ'' s'' act'' hcb' smulσ' smuls' hX' hact' =>
      cases S' with
      | nil hW => exact hφ.elim
      | snoc S'₀ K'' d'' hK'' cK'' cW'' σ' s' act''' hcb'' smulσ'' smuls'' hX'' hact'' =>
        obtain ⟨hl, φ₀, h0, hJ, hiso, hcomm, hs⟩ := hφ
        obtain ⟨hl', χ₀, hχ₀, hJ', hisoχ, hcommχ, hsχ⟩ := hχ
        refine ⟨?_, φ₀ ≫ χ₀, ih _ τ'₀ _ S'₀ _ φ₀ χ₀ h0 hχ₀, ?_, ?_, ?_, ?_⟩
        · rw [hl, hl']
        · intro e
          rw [Scheme.IdealSheafData.comap_comp, hJ', hJ]
        · infer_instance
        · rw [Category.assoc, hcommχ, ← Category.assoc, hcomm, Category.assoc]
        · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hsχ, hs]

end MMP

end
