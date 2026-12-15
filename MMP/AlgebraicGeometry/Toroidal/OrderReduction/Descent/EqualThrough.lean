module
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.Label
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.Defs

/-!
# Identified last stages of equal labelled cobordant sequences lie over the base

Let `(S₁, λ₁)` and `(S₂, λ₂)` be labelled cobordant sequences on a log smooth `B`-scheme
`(W, D_W, f)`, with last stages `X₁`, `X₂` and `π_k : X_k → W` the composite of the cobordant
blow-ups of `S_k`. The sequences are *equal through* a morphism `φ : X₂ → X₁` if either both are
empty and `φ = 𝟙 W`, or both are nonempty, with last blow-ups `σ_k : X_k → X_k⁰` along
`K_k^{1/d_k}` and exceptional coordinates `s_k`, their last labels agree, their truncations are
equal through some `φ₀ : X₂⁰ → X₁⁰` with `φ₀^* J_e(K₁, d₁) = J_e(K₂, d₂)` for all `e ∈ ℤ`, and `φ`
is an isomorphism with `σ₁ ∘ φ = φ₀ ∘ σ₂` and `φ^* s₁ = s₂`. If the sequences are equal through
`φ`, then they have the same length and the same labels, `φ` is an isomorphism, and `π₁ ∘ φ = π₂`.

## Main results

* `CobordantSequence.comp_eq_of_equalThrough`: two labelled cobordant sequences equal through `φ`
  have the same length and labels, `φ` is an isomorphism, and `φ` commutes with the composites of
  the blow-ups down to the base.

## Implementation notes

* The relation "equal through `φ`" is written out by the recursor of `CobordantSequence`, by
  recursion on both sequences: two empty sequences are equal through `φ = 𝟙`, a sequence of length
  `0` is not equal to one of positive length, and two extended sequences are compared through
  their last labels, last blow-ups and exceptional coordinates, and their truncations.
* The composite `π : X ⟶ W` of the blow-ups of a sequence is also written by the recursor:
  `𝟙 W` for the empty sequence and `σ ≫ π⁰` for an extension by `σ`.
* The conclusion "same labels" reads `λ₁ = λ₂ ∘ Fin.cast h` along the equality `h` of lengths.
* The statement does not use that the label families are labellings
  (`CobordantSequence.IsLabelling`), nor the field or the equality of the ideals of sections, so it
  is stated for arbitrary label families over any field.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- **Identified last stages lie over the base.** Let `(S₁, l₁)` and `(S₂, l₂)` be cobordant
sequences with label families on the log smooth `B`-scheme `(W, D_W, f)`, with last stages `X₁`,
`X₂`, and let `φ : X₂ ⟶ X₁` be a morphism through which they are equal: either both are empty and
`φ = 𝟙 W`, or both are nonempty, with last blow-ups `σ_k` along `K_k^{1/d_k}` and exceptional
coordinates `s_k`, the last labels agree, the truncations are equal through some `φ₀` with
`φ₀^* J_e(K₁, d₁) = J_e(K₂, d₂)` for all `e`, `φ` is an isomorphism, `φ ≫ σ₁ = σ₂ ≫ φ₀` and
`φ^* s₁ = s₂`. Then the lengths are equal, the labels agree, `φ` is an isomorphism and
`φ ≫ π₁ = π₂`, where `π_k : X_k ⟶ W` is the composite of the blow-ups of `S_k`. -/
@[mmp "lem_tzn1_al_descent_equal_through"]
public theorem CobordantSequence.comp_eq_of_equalThrough {k : Type u} [Field k]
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
    ∃ h : n₁ = n₂, l₁ = (fun i ↦ l₂ (Fin.cast h i)) ∧ IsIso φ ∧
      φ ≫ CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
          (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S₁ =
        CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
          (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S₂ := by
  induction S₁ generalizing n₂ X₂ fX₂ DX₂ act₂ t₂ l₂ with
  | nil hW =>
    cases S₂ with
    | nil hW' =>
      have h : φ = 𝟙 W := hφ
      subst h
      exact ⟨rfl, funext fun i ↦ i.elim0, inferInstance, by simp⟩
    | snoc => exact hφ.elim
  | snoc S₀ K₁ d₁ hK comapK compW σ₁ s₁ act' hcb smulσ smuls hX hact ih =>
    cases S₂ with
    | nil hW' => exact hφ.elim
    | snoc S₂₀ K₂ d₂ hK₂ comapK₂ compW₂ σ₂ s₂ act'₂ hcb₂ smulσ₂ smuls₂ hX₂ hact₂ =>
      obtain ⟨hl, φ₀, h0, -, hiso, hcomm, -⟩ := hφ
      obtain ⟨h, hl', -, hcomm0⟩ := ih (Fin.init l₁) S₂₀ (Fin.init l₂) φ₀ h0
      subst h
      refine ⟨rfl, ?_, hiso, ?_⟩
      · funext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa using hl
        · have := congrFun hl' j
          simpa [Fin.init] using this
      · simp only [CobordantSequence.rec]
        rw [← Category.assoc, hcomm, Category.assoc, hcomm0]

end MMP

end
