module
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.EqualityEquivalence

/-!
# The sequence of an appended block may be replaced by an equal sequence

Let `(S, l)` be a labelled cobordant sequence on a log smooth `B`-scheme `(W, D_W, f)` with last
stage `X`, let `(τ, lτ)` be a labelled cobordant sequence on `X` with last stage `Xτ`, and let
`b : ℕ`. Suppose that the labelled cobordant sequence `(S', l')` on `W`, with last stage `X'`, is
`(S, l)` followed by `(τ, lτ)`, with the labels of `τ` prefixed by `b`, through an isomorphism
`φ : X' ⟶ Xτ`, and that the labelled cobordant sequence `(S'', l'')` on `W`, with last stage
`X''`, is equal to `(S', l')` through `χ : X'' ⟶ X'`. Then `(S'', l'')` is `(S, l)` followed by
`(τ, lτ)`, with the labels of `τ` prefixed by `b`, through `χ ≫ φ`.

## Main results

* `CobordantSequence.followedThrough_comp_of_equalThrough`: the relation "followed by a block
  through `φ`" is transported along an equality of sequences through `χ` to the relation through
  `χ ≫ φ`.

## Implementation notes

* Both relations are written out by the recursor of `CobordantSequence`, as in
  `CobordantSequence.isIso_of_followedThrough` (the relation "followed by") and
  `CobordantSequence.IsReducedPullback.exists_equalThrough` (the relation "equal through").
* The label families are arbitrary; that they are labellings is not needed.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §7.3.4
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- **The sequence of an appended block may be replaced by an equal sequence.** Let `(S, l)` be a
labelled cobordant sequence on the log smooth `B`-scheme `(W, D_W, f)` with last stage `X`, let
`(τ, lτ)` be a labelled cobordant sequence on `(X, D_X, f_X)` with last stage `Xτ`, and let
`b : ℕ`. If the labelled cobordant sequence `(S', l')` on `W`, with last stage `X'`, is `(S, l)`
followed by `(τ, lτ)`, with the labels of `τ` prefixed by `b`, through `φ : X' ⟶ Xτ`, and the
labelled cobordant sequence `(S'', l'')` on `W`, with last stage `X''`, is equal to `(S', l')`
through `χ : X'' ⟶ X'`, then `(S'', l'')` is `(S, l)` followed by `(τ, lτ)`, with the labels of
`τ` prefixed by `b`, through `χ ≫ φ`. -/
@[mmp "lem_tzn1_al_general_blocks_pullback_sequence_equal"]
public theorem CobordantSequence.followedThrough_comp_of_equalThrough {k : Type u} [Field k]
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
    -- the sequence `(S', l')` on `W`, with last stage `X'`
    {n' : ℕ} {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
    {act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n').X
      (Over.mk (fX' ≫ sB))}
    {t' : Fin n' → Γ(X', ⊤)} (S' : CobordantSequence sB DB f DW n' X' fX' DX' act' t')
    (l' : Fin n' → Label) (φ : X' ⟶ Xτ)
    -- `(S', l')` is `(S, l)` followed by `(τ, lτ)` with the labels prefixed by `b` through `φ`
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
      -- one more step of the block: label prefixed by `b`, centres, blow-downs and exceptional
      -- coordinates identified through `φ₀` and `φ`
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
    -- the sequence `(S'', l'')` on `W`, with last stage `X''`
    {n'' : ℕ} {X'' : Scheme.{u}} {fX'' : X'' ⟶ B} {DX'' : X''.IdealSheafData}
    {act'' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n'').X
      (Over.mk (fX'' ≫ sB))}
    {t'' : Fin n'' → Γ(X'', ⊤)} (S'' : CobordantSequence sB DB f DW n'' X'' fX'' DX'' act'' t'')
    (l'' : Fin n'' → Label) (χ : X'' ⟶ X')
    -- `(S'', l'')` is equal to `(S', l')` through `χ`
    (hχ : CobordantSequence.rec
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
      S' l' n'' X'' fX'' DX'' act'' t'' S'' l'' χ) :
    -- `(S'', l'')` is `(S, l)` followed by `(τ, lτ)` with the labels prefixed by `b` through
    -- `χ ≫ φ`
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
      τ lτ n'' X'' fX'' DX'' act'' t'' S'' l'' (χ ≫ φ) := by
  induction τ generalizing n' X' fX' DX' act' t' l' n'' X'' fX'' DX'' act'' t'' l'' with
  | nil hX =>
    exact CobordantSequence.equalThrough_refl_symm_trans.2.2 S l S' l' S'' l'' φ χ hφ hχ
  | snoc τ₀ K d hK cK cW στ sτ actτ' hcb smulσ smuls hX hact ih =>
    cases S' with
    | nil hW' => exact hφ.elim
    | snoc S'₀ K' d' hK' cK' cW' σ' s' act₁ hcb' smulσ' smuls' hX' hact' =>
      cases S'' with
      | nil hW'' => exact hχ.elim
      | snoc S''₀ K'' d'' hK'' cK'' cW'' σ'' s'' act₂ hcb'' smulσ'' smuls'' hX'' hact'' =>
        obtain ⟨hl, φ₀, h0, hJ, hiso, hcomm, hs⟩ := hφ
        obtain ⟨hl', χ₀, hχ0, hJ', hiso', hcomm', hs'⟩ := hχ
        haveI := hiso
        haveI := hiso'
        refine ⟨hl'.symm.trans hl, χ₀ ≫ φ₀,
          ih (Fin.init lτ) S'₀ (Fin.init l') φ₀ h0 S''₀ (Fin.init l'') χ₀ hχ0, fun e => ?_,
          inferInstance, ?_, ?_⟩
        · rw [Scheme.IdealSheafData.comap_comp, hJ e, hJ' e]
        · rw [Category.assoc, hcomm, reassoc_of% hcomm']
        · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hs, hs']

end MMP

end
