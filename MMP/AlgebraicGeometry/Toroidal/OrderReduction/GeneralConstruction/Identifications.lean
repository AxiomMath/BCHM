module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.ReducedPullbackUnique
public import MMP.AlgebraicGeometry.Toroidal.TorifiedModel.DirectSumReductionAux
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.RestrictedAdaptedChartAux

/-!
# The identifications of a sequence followed by a block

Let `(S, l)` be a labelled cobordant sequence of length `r` on a log smooth `B`-scheme
`(W, D_W, f)` with last stage `(X, D_X, f_X)`, let `(τ, l_τ)` be a labelled cobordant sequence of
length `j` on `(X, D_X, f_X)` with stages `(V_i, D_{V_i}, f_{V_i})`, centres `K_i^{1/d_i}`,
blow-down maps `σ^τ_i` and exceptional coordinates `s^τ_{i+1}`, and let `b ≥ 0`. A labelled
cobordant sequence `(σ, l')` on `W` is *`S` followed by `τ` with the labels `(b, λ)` through*
`φ : W^σ_{r+j} ⟶ V_j` if it has length `r + j`, its first `r` steps are equal to `S` through some
`φ_0 : W^σ_r ⟶ X`, and there are isomorphisms `φ_i : W^σ_{r+i} ⟶ V_i` with `φ_j = φ` such that,
for every `i < j`, `σ^τ_i ∘ φ_{i+1} = φ_i ∘ σ^σ_{r+i}`, `φ_{i+1}^* s^τ_{i+1} = s^σ_{r+i+1}`,
`φ_i^* J_e(K_i, d_i) = J_e(K^σ_{r+i}, d^σ_{r+i})` for all `e ∈ ℤ`, and the label of the
`(r+i)`-th step of `σ` is `(b, λ^τ_i)`. If `σ` is `S` followed by `τ` through `φ`, then every `φ_i`
is an isomorphism of log smooth `B`-schemes: `f_{V_i} ∘ φ_i = f^σ_{r+i}` and
`φ_i⁻¹(D_{V_i}) = D^σ_{r+i}`.

## Main results

* `CobordantSequence.isIso_of_followedThrough`: if a labelled cobordant sequence on `W` is `(S, l)`
  followed by the block `(τ, l_τ)` through `φ`, then `φ` is an isomorphism matching the structure
  morphisms to `B` and the boundaries.

## Implementation notes

* The relation "followed by" is written out by the recursor of `CobordantSequence`, by recursion
  on the block `τ` and on the sequence `σ`, exactly as the local relation `Cat` of
  `generalConstruction` (with the identification `φ` of the last stages a parameter rather than
  existentially quantified). On an empty block it is the equality of `σ` with `S` through `φ`,
  written as in `CobordantSequence.IsReducedPullback.exists_equalThrough`. The identifications
  `φ_i` are the successive morphisms `φ₀` of the recursion.
* For `i < j`, the truncations of `τ` and `σ` at the stages `V_i` and `W^σ_{r+i}` satisfy the
  relation through `φ_i`; so the statement for the last stage, for all blocks, contains the
  statement for every stage `0 ≤ i ≤ j`.
* The labels are arbitrary label families; that they are labellings is not needed.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §7.3.4
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- The radical of an ideal sheaf commutes with the preimage along an isomorphism. -/
private theorem comap_radical_of_isIso {X Y : Scheme.{u}} (e : X ⟶ Y) [IsIso e]
    (I : Y.IdealSheafData) : I.radical.comap e = (I.comap e).radical := by
  apply Scheme.IdealSheafData.ext
  funext U
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Scheme.IdealSheafData.radical_ideal, Scheme.IdealSheafData.radical_ideal,
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Ideal.comap_radical]

/-- The boundary `(σ⁻¹(D) ∪ V(s))_red` of a cobordant blow-up pulls back along an isomorphism `φ₁`
of blow-ups lying over `φ` and matching the exceptional coordinates to the boundary of the other
blow-up, formed from `φ^* D`. -/
private theorem comap_boundary_of_isIso {Y Y' Y₁ Y₁' : Scheme.{u}} (φ : Y' ⟶ Y) (φ₁ : Y₁' ⟶ Y₁)
    [IsIso φ₁] {σ : Y₁ ⟶ Y} {σ' : Y₁' ⟶ Y'} {s : Γ(Y₁, ⊤)} {s' : Γ(Y₁', ⊤)}
    (DY : Y.IdealSheafData) (hc : φ₁ ≫ σ = σ' ≫ φ) (hs : φ₁.appTop s = s') :
    (DY.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical.comap φ₁ =
      ((DY.comap φ).comap σ' ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s'})).radical := by
  rw [comap_radical_of_isIso, Helpers_lem_tzn1_qt_model_torific_reduction.comap_inf_of_isIso,
    ← Scheme.IdealSheafData.comap_comp, hc, Scheme.IdealSheafData.comap_comp,
    Helpers_lem_tzn1_cb_restricted_adapted_chart.comap_ofIdealTop_span_image',
    Set.image_singleton, hs]

/-- If `(S₂, l₂)` is equal to `(S₁, l₁)` through `φ` (the lengths not assumed equal), then `φ` is
an isomorphism matching the structure morphisms and the boundaries. -/
private theorem isIso_of_equalThrough {k : Type u} [Field k]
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
              (∀ e : ℤ,
                (weightedSectionIdeal K₁ d₁ e).comap φ₀ = weightedSectionIdeal K₂ d₂ e) ∧
              IsIso φ ∧ φ ≫ σ₁ = σ₂ ≫ φ₀ ∧ φ.appTop s₁ = s₂)
          S₂ l₂ φ)
      S₁ l₁ n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ) :
    IsIso φ ∧ φ ≫ fX₁ = fX₂ ∧ DX₁.comap φ = DX₂ := by
  induction S₁ generalizing n₂ X₂ fX₂ DX₂ act₂ t₂ l₂ with
  | nil hW =>
    cases S₂ with
    | nil hW' =>
      have h : φ = 𝟙 W := hφ
      subst h
      exact ⟨inferInstance, by simp, Scheme.IdealSheafData.comap_id _⟩
    | snoc => exact hφ.elim
  | snoc S₀ K₁ d₁ hK comapK compW σ₁ s₁ act' hcb smulσ smuls hX hact ih =>
    cases S₂ with
    | nil hW' => exact hφ.elim
    | snoc S₂₀ K₂ d₂ hK₂ comapK₂ compW₂ σ₂ s₂ act'₂ hcb₂ smulσ₂ smuls₂ hX₂ hact₂ =>
      obtain ⟨-, φ₀, h0, -, hiso, hcomm, hs⟩ := hφ
      obtain ⟨-, hf0, hD0⟩ := ih (Fin.init l₁) S₂₀ (Fin.init l₂) φ₀ h0
      refine ⟨hiso, ?_, ?_⟩
      · rw [← Category.assoc, hcomm, Category.assoc, hf0]
      · rw [comap_boundary_of_isIso φ₀ φ _ hcomm hs, hD0]

/-- **The identifications of a sequence followed by a block.** Let `(S, l)` be a labelled cobordant
sequence on the log smooth `B`-scheme `(W, D_W, f)` with last stage `(X, D_X, f_X)`, let `(τ, l_τ)`
be a labelled cobordant sequence on `(X, D_X, f_X)` with last stage `(V, D_V, f_V)`, and let
`b : ℕ`. If the labelled cobordant sequence `(S', l')` on `W`, with last stage
`(X', D_{X'}, f_{X'})`, is `(S, l)` followed by `(τ, l_τ)` with the labels `(b, λ)` through
`φ : X' ⟶ V`, then `φ` is an isomorphism of log smooth `B`-schemes: `φ ≫ f_V = f_{X'}` and
`φ⁻¹(D_V) = D_{X'}`. -/
@[mmp "lem_tzn1_al_general_blocks_pullback_identifications"]
public theorem CobordantSequence.isIso_of_followedThrough {k : Type u} [Field k]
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
    -- `(S', l')` is `(S, l)` followed by `(τ, lτ)` with the labels `(b, λ)` through `φ`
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
      -- one more step of the block: label `(b, λ)`, centres, blow-downs and exceptional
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
      τ lτ n' X' fX' DX' act' t' S' l' φ) :
    IsIso φ ∧ φ ≫ fXτ = fX' ∧ DXτ.comap φ = DX' := by
  induction τ generalizing n' X' fX' DX' act' t' l' with
  | nil hX => exact isIso_of_equalThrough S l S' l' φ hφ
  | snoc τ₀ K d hK cK cW στ sτ actτ' hcb smulσ smuls hX hact ih =>
    cases S' with
    | nil hW' => exact hφ.elim
    | snoc S'₀ K' d' hK' cK' cW' σ' s' act'' hcb' smulσ' smuls' hX' hact' =>
      obtain ⟨-, φ₀, h0, -, hiso, hcomm, hs⟩ := hφ
      obtain ⟨-, hf0, hD0⟩ := ih (Fin.init lτ) S'₀ (Fin.init l') φ₀ h0
      refine ⟨hiso, ?_, ?_⟩
      · rw [← Category.assoc, hcomm, Category.assoc, hf0]
      · rw [comap_boundary_of_isIso φ₀ φ _ hcomm hs, hD0]

end MMP

end
