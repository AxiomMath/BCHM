module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.ReducedPullbackUnique

/-!
# Equality of labelled sequences is an equivalence relation

Fix a field `k`, a `k`-scheme `B` with a divisor `DB`, and a log smooth `B`-scheme `W` with an
ideal sheaf `DW`. A cobordant sequence `S` over `W` (`CobordantSequence`) is a finite sequence of
cobordant blow-ups starting at `W` and ending at a scheme `X`; a label family `l` on `S` assigns an
element of `Label` to each blow-up of `S`.

Let `(S, l)` and `(S', l')` be labelled cobordant sequences over `W`, ending at `X` and `X'`, and
let `φ : X' ⟶ X`. When `S` and `S'` are both empty, `(S', l')` is *equal to `(S, l)` through `φ`*
if `φ = 𝟙 W`. When `S` and `S'` are both non-empty, let `σ : X ⟶ X₀` be the last blow-up of `S`,
with centre given by an ideal sheaf `K` on `X₀` and `d : ℕ` and with exceptional coordinate `s`,
and let `σ' : X' ⟶ X'₀`, `K'`, `d'` and `s'` be the last blow-up of `S'`, its centre and its
exceptional coordinate. Then `(S', l')` is equal to `(S, l)` through `φ` if `l` and `l'` take the
same value on the last blow-ups of `S` and `S'` and there is `φ₀ : X'₀ ⟶ X₀` such that:

* `S'` without its last blow-up, labelled by the restriction of `l'`, is equal through `φ₀` to `S`
  without its last blow-up, labelled by the restriction of `l`;
* `(weightedSectionIdeal K d e).comap φ₀ = weightedSectionIdeal K' d' e` for all `e : ℤ`;
* `φ` is an isomorphism, `φ ≫ σ = σ' ≫ φ₀`, and `φ.appTop s = s'`.

If exactly one of `S` and `S'` is empty, `(S', l')` is not equal to `(S, l)` through any morphism.

Equality through a morphism is reflexive, symmetric and transitive: `(S, l)` is equal to itself
through `𝟙 X`; if `(S', l')` is equal to `(S, l)` through `φ`, then `φ` is an isomorphism and
`(S, l)` is equal to `(S', l')` through `inv φ`; and if `(S', l')` is equal to `(S, l)` through `φ`
and `(S'', l'')` is equal to `(S', l')` through `φ' : X'' ⟶ X'`, then `(S'', l'')` is equal to
`(S, l)` through `φ' ≫ φ`.

## Main results

* `CobordantSequence.equalThrough_refl_symm_trans`: equality through a morphism is reflexive,
  symmetric and transitive.

## Implementation notes

* Equality through a morphism has no public definition. The statement of
  `CobordantSequence.equalThrough_refl_symm_trans` spells out the relation by recursion on both
  cobordant sequences, using the recursor of `CobordantSequence`.
* The label families are arbitrary; they are not assumed to be labellings
  (`CobordantSequence.IsLabelling`).

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal
  compactification*][wlodarczyk2020]
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW20]
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

namespace EqualThroughRelation

private noncomputable abbrev torK (k : Type u) [Field k] (n : ℕ) : Mon (Over (Spec (.of k))) :=
  Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
    (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n

/-- `(S₂, l₂)` is equal to `(S₁, l₁)` through `φ : X₂ ⟶ X₁`: either `S₁` and `S₂` are both empty
and `φ = 𝟙 W₀`, or both are non-empty, `l₁` and `l₂` agree on their last blow-ups `σ₁` and `σ₂`,
and there is a morphism `φ₀` between the stages before `σ₂` and `σ₁` through which the truncated
labelled sequences are equal, along which the weighted section ideals of the centre of `σ₁` pull
back to those of the centre of `σ₂`, and such that `φ` is an isomorphism, `φ ≫ σ₁ = σ₂ ≫ φ₀`, and
`φ.appTop s₁ = s₂` for the exceptional coordinates `s₁` and `s₂`. -/
private abbrev EqRel {k : Type u} [Field k] {B W₀ : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f₀ : W₀ ⟶ B} {D₀ : W₀.IdealSheafData}
    {n₁ : ℕ} {X₁ : Scheme.{u}} {fX₁ : X₁ ⟶ B} {DX₁ : X₁.IdealSheafData}
    {act₁ : ModObj (torK k n₁).X (Over.mk (fX₁ ≫ sB))} {t₁ : Fin n₁ → Γ(X₁, ⊤)}
    (S₁ : CobordantSequence sB DB f₀ D₀ n₁ X₁ fX₁ DX₁ act₁ t₁) (l₁ : Fin n₁ → Label)
    {n₂ : ℕ} {X₂ : Scheme.{u}} {fX₂ : X₂ ⟶ B} {DX₂ : X₂.IdealSheafData}
    {act₂ : ModObj (torK k n₂).X (Over.mk (fX₂ ≫ sB))} {t₂ : Fin n₂ → Γ(X₂, ⊤)}
    (S₂ : CobordantSequence sB DB f₀ D₀ n₂ X₂ fX₂ DX₂ act₂ t₂) (l₂ : Fin n₂ → Label)
    (φ : X₂ ⟶ X₁) : Prop :=
  CobordantSequence.rec
    (motive := fun n₁ X₁ _ _ _ _ _ ↦ (Fin n₁ → Label) →
      ∀ (n₂ : ℕ) (X₂ : Scheme.{u}) (fX₂ : X₂ ⟶ B) (DX₂ : X₂.IdealSheafData)
        (act₂ : ModObj (torK k n₂).X (Over.mk (fX₂ ≫ sB)))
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

private theorem eqRel_refl {k : Type u} [Field k] {B W₀ : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f₀ : W₀ ⟶ B} {D₀ : W₀.IdealSheafData}
    {n₁ : ℕ} {X₁ : Scheme.{u}} {fX₁ : X₁ ⟶ B} {DX₁ : X₁.IdealSheafData}
    {act₁ : ModObj (torK k n₁).X (Over.mk (fX₁ ≫ sB))} {t₁ : Fin n₁ → Γ(X₁, ⊤)}
    (S₁ : CobordantSequence sB DB f₀ D₀ n₁ X₁ fX₁ DX₁ act₁ t₁) :
    ∀ l₁ : Fin n₁ → Label, EqRel S₁ l₁ S₁ l₁ (𝟙 X₁) := by
  induction S₁ with
  | nil hW => intro l₁; exact rfl
  | snoc S₀ K d hK cK cJ σ s act' hCB hσ hs hX' hact' ih =>
    intro l₁
    refine ⟨rfl, 𝟙 _, ih _, fun e => Scheme.IdealSheafData.comap_id _, inferInstance, ?_, rfl⟩
    rw [Category.id_comp, Category.comp_id]

private theorem eqRel_symm {k : Type u} [Field k] {B W₀ : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f₀ : W₀ ⟶ B} {D₀ : W₀.IdealSheafData}
    {n₁ : ℕ} {X₁ : Scheme.{u}} {fX₁ : X₁ ⟶ B} {DX₁ : X₁.IdealSheafData}
    {act₁ : ModObj (torK k n₁).X (Over.mk (fX₁ ≫ sB))} {t₁ : Fin n₁ → Γ(X₁, ⊤)}
    (S₁ : CobordantSequence sB DB f₀ D₀ n₁ X₁ fX₁ DX₁ act₁ t₁) :
    ∀ (l₁ : Fin n₁ → Label)
    {n₂ : ℕ} {X₂ : Scheme.{u}} {fX₂ : X₂ ⟶ B} {DX₂ : X₂.IdealSheafData}
    {act₂ : ModObj (torK k n₂).X (Over.mk (fX₂ ≫ sB))} {t₂ : Fin n₂ → Γ(X₂, ⊤)}
    (S₂ : CobordantSequence sB DB f₀ D₀ n₂ X₂ fX₂ DX₂ act₂ t₂) (l₂ : Fin n₂ → Label)
    (φ : X₂ ⟶ X₁), EqRel S₁ l₁ S₂ l₂ φ → ∃ _ : IsIso φ, EqRel S₂ l₂ S₁ l₁ (inv φ) := by
  induction S₁ with
  | nil hW =>
    intro l₁ n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ h
    cases S₂ with
    | nil hW' =>
      have e : φ = 𝟙 W₀ := h
      subst e
      exact ⟨inferInstance, IsIso.inv_id⟩
    | snoc => exact h.elim
  | snoc S₀ K d hK cK cJ σ s act' hCB hσ hs hX' hact' ih =>
    intro l₁ n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ h
    cases S₂ with
    | nil hW' => exact h.elim
    | snoc S₀' K' d' hK' cK' cJ' σ' s' act'' hCB' hσ' hs' hX'' hact'' =>
      obtain ⟨hl, φ₀, h₀, hJ, hiso, hc, hsφ⟩ := h
      obtain ⟨hiso₀, h₀'⟩ := ih _ _ _ φ₀ h₀
      haveI := hiso
      refine ⟨hiso, hl.symm, inv φ₀, h₀', fun e => ?_, inferInstance, ?_, ?_⟩
      · rw [← hJ e, ← Scheme.IdealSheafData.comap_comp, IsIso.inv_hom_id,
          Scheme.IdealSheafData.comap_id]
      · rw [IsIso.inv_comp_eq, reassoc_of% hc, IsIso.hom_inv_id, Category.comp_id]
      · rw [← hsφ, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, IsIso.inv_hom_id]
        rfl

private theorem eqRel_trans {k : Type u} [Field k] {B W₀ : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f₀ : W₀ ⟶ B} {D₀ : W₀.IdealSheafData}
    {n₁ : ℕ} {X₁ : Scheme.{u}} {fX₁ : X₁ ⟶ B} {DX₁ : X₁.IdealSheafData}
    {act₁ : ModObj (torK k n₁).X (Over.mk (fX₁ ≫ sB))} {t₁ : Fin n₁ → Γ(X₁, ⊤)}
    (S₁ : CobordantSequence sB DB f₀ D₀ n₁ X₁ fX₁ DX₁ act₁ t₁) :
    ∀ (l₁ : Fin n₁ → Label)
    {n₂ : ℕ} {X₂ : Scheme.{u}} {fX₂ : X₂ ⟶ B} {DX₂ : X₂.IdealSheafData}
    {act₂ : ModObj (torK k n₂).X (Over.mk (fX₂ ≫ sB))} {t₂ : Fin n₂ → Γ(X₂, ⊤)}
    (S₂ : CobordantSequence sB DB f₀ D₀ n₂ X₂ fX₂ DX₂ act₂ t₂) (l₂ : Fin n₂ → Label)
    {n₃ : ℕ} {X₃ : Scheme.{u}} {fX₃ : X₃ ⟶ B} {DX₃ : X₃.IdealSheafData}
    {act₃ : ModObj (torK k n₃).X (Over.mk (fX₃ ≫ sB))} {t₃ : Fin n₃ → Γ(X₃, ⊤)}
    (S₃ : CobordantSequence sB DB f₀ D₀ n₃ X₃ fX₃ DX₃ act₃ t₃) (l₃ : Fin n₃ → Label)
    (φ : X₂ ⟶ X₁) (φ' : X₃ ⟶ X₂), EqRel S₁ l₁ S₂ l₂ φ → EqRel S₂ l₂ S₃ l₃ φ' →
      EqRel S₁ l₁ S₃ l₃ (φ' ≫ φ) := by
  induction S₁ with
  | nil hW =>
    intro l₁ n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ n₃ X₃ fX₃ DX₃ act₃ t₃ S₃ l₃ φ φ' h h'
    cases S₂ with
    | nil hW' =>
      cases S₃ with
      | nil hW'' =>
        have e : φ = 𝟙 W₀ := h
        have e' : φ' = 𝟙 W₀ := h'
        subst e e'
        exact Category.comp_id _
      | snoc => exact h'.elim
    | snoc => exact h.elim
  | snoc S₀ K d hK cK cJ σ s act' hCB hσ hs hX' hact' ih =>
    intro l₁ n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ n₃ X₃ fX₃ DX₃ act₃ t₃ S₃ l₃ φ φ' h h'
    cases S₂ with
    | nil hW' => exact h.elim
    | snoc S₀' K' d' hK' cK' cJ' σ' s' act'' hCB' hσ' hs' hX'' hact'' =>
      cases S₃ with
      | nil hW'' => exact h'.elim
      | snoc S₀'' K'' d'' hK'' cK'' cJ'' σ'' s'' act''' hCB'' hσ'' hs'' hX''' hact''' =>
        obtain ⟨hl, φ₀, h₀, hJ, hiso, hc, hsφ⟩ := h
        obtain ⟨hl', φ₀', h₀', hJ', hiso', hc', hsφ'⟩ := h'
        haveI := hiso
        haveI := hiso'
        refine ⟨hl.trans hl', φ₀' ≫ φ₀, ih _ _ _ _ _ φ₀ φ₀' h₀ h₀', fun e => ?_,
          inferInstance, ?_, ?_⟩
        · rw [Scheme.IdealSheafData.comap_comp, hJ e, hJ' e]
        · rw [Category.assoc, hc, reassoc_of% hc']
        · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hsφ, hsφ']

end EqualThroughRelation

/-- **Equality of labelled sequences is an equivalence relation.** Let `(S, l)`, `(S', l')`,
`(S'', l'')` be cobordant sequences with label families on the log smooth `B`-scheme
`(W, DW, f)`, with last stages `X`, `X'`, `X''`. Then
(i) `(S, l)` is equal to itself through `𝟙 X`;
(ii) if `(S', l')` is equal to `(S, l)` through `φ : X' ⟶ X`, then `φ` is an isomorphism and
`(S, l)` is equal to `(S', l')` through `inv φ`;
(iii) if `(S', l')` is equal to `(S, l)` through `φ` and `(S'', l'')` is equal to `(S', l')`
through `φ' : X'' ⟶ X'`, then `(S'', l'')` is equal to `(S, l)` through `φ' ≫ φ`. -/
@[mmp "lem_tzn1_al_maximal_order_value_equality_relation"]
public theorem CobordantSequence.equalThrough_refl_symm_trans {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} :
    -- (i) reflexivity
    (∀ {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
      {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
        (Over.mk (fX ≫ sB))}
      {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s)
      (l : Fin n → Label),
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
        S l n X fX DX act s S l (𝟙 X)) ∧
    -- (ii) symmetry
    (∀ {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
      {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
        (Over.mk (fX ≫ sB))}
      {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s)
      (l : Fin n → Label)
      {n' : ℕ} {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
      {act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n').X
        (Over.mk (fX' ≫ sB))}
      {s' : Fin n' → Γ(X', ⊤)} (S' : CobordantSequence sB DB f DW n' X' fX' DX' act' s')
      (l' : Fin n' → Label) (φ : X' ⟶ X),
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
        S l n' X' fX' DX' act' s' S' l' φ →
      ∃ _ : IsIso φ,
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
          S' l' n X fX DX act s S l (inv φ)) ∧
    -- (iii) transitivity
    (∀ {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
      {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
        (Over.mk (fX ≫ sB))}
      {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s)
      (l : Fin n → Label)
      {n' : ℕ} {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
      {act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n').X
        (Over.mk (fX' ≫ sB))}
      {s' : Fin n' → Γ(X', ⊤)} (S' : CobordantSequence sB DB f DW n' X' fX' DX' act' s')
      (l' : Fin n' → Label)
      {n'' : ℕ} {X'' : Scheme.{u}} {fX'' : X'' ⟶ B} {DX'' : X''.IdealSheafData}
      {act'' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n'').X
        (Over.mk (fX'' ≫ sB))}
      {s'' : Fin n'' → Γ(X'', ⊤)} (S'' : CobordantSequence sB DB f DW n'' X'' fX'' DX'' act'' s'')
      (l'' : Fin n'' → Label) (φ : X' ⟶ X) (φ' : X'' ⟶ X'),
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
        S l n' X' fX' DX' act' s' S' l' φ →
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
        S' l' n'' X'' fX'' DX'' act'' s'' S'' l'' φ' →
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
        S l n'' X'' fX'' DX'' act'' s'' S'' l'' (φ' ≫ φ)) :=
  ⟨fun S l ↦ EqualThroughRelation.eqRel_refl S l,
    fun S l _ _ _ _ _ _ S' l' φ h ↦ EqualThroughRelation.eqRel_symm S l S' l' φ h,
    fun S l _ _ _ _ _ _ S' l' _ _ _ _ _ _ S'' l'' φ φ' h h' ↦
      EqualThroughRelation.eqRel_trans S l S' l' S'' l'' φ φ' h h'⟩

end MMP

end
