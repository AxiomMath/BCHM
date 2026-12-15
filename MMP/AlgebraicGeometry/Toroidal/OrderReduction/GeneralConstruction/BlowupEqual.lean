module
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.EqualityEquivalence
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.ReducedPullbackUnique
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.EqualityEquivalence

/-!
# Blow-ups with the same sections give equal sequences

Let `(W, D_W, f)` be a log smooth `B`-scheme and `S`, `S'` labelled cobordant sequences on `W` with
last stages `X`, `X'`, `S'` being equal to `S` through `φ : X' ⟶ X`. Let `K`, `K'` be ideal sheaves
on `X`, `X'` and `d, d'` integers with `φ^* J_e(K, d) = J_e(K', d')` for all `e ∈ ℤ`
(`weightedSectionIdeal`), and `μ` a label. Let `ρ` be `S` followed by a blow-up of `(K, d)` with
label `μ`, up to sections: `ρ` has positive length, its last label is `μ`, its truncation `ρ₀` is
equal to `S` through some `φ₀`, and its last centre `(K_ρ, d_ρ)` satisfies
`φ₀^* J_e(K, d) = J_e(K_ρ, d_ρ)` for all `e`. Let `ρ'` be `S'` followed by a blow-up of `(K', d')`
with label `μ`, up to sections. Then `ρ'` is equal to `ρ` through some isomorphism of their last
stages.

Indeed `ρ'₀` is equal to `ρ₀` through `χ = φ₀⁻¹ ∘ φ ∘ φ'₀`, which carries the ideals of sections of
the last centre of `ρ` to those of the last centre of `ρ'`; since a cobordant blow-up only depends
on the ideals of sections of its centre, `χ` lifts to an isomorphism of the blow-ups compatible
with the exceptional coordinates.

## Main results

* `CobordantSequence.exists_equalThrough_of_followedByBlowup`: `ρ'` is equal to `ρ` through some
  morphism `ψ` of the last stages (which the relation forces to be an isomorphism).

## Implementation notes

* The relation "equal through `φ`" is written out by the recursor of `CobordantSequence`, verbatim
  as in `CobordantSequence.IsReducedPullback.exists_equalThrough`; for sequences of positive length
  it contains `IsIso φ`, so the isomorphism of the conclusion is not stated separately.
* The relation "`ρ` is `S` followed by a blow-up of `(K, d)` with label `μ`, up to sections" is
  written out by the recursor of `CobordantSequence`: no sequence of length `0` satisfies it, and
  `snoc ρ₀ K_ρ d_ρ …` with labels `l_ρ` satisfies it if `l_ρ (last) = μ` and `ρ₀` with the labels
  `Fin.init l_ρ` is equal to `S` through some `φ₀` with `φ₀^* J_e(K, d) = J_e(K_ρ, d_ρ)` for all
  `e`.
* The bounds `d, d' ≥ 1` on the auxiliary centres `(K, d)`, `(K', d')` only enter through their
  ideals of sections and are omitted; the label families are arbitrary, not required to be
  labellings.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §7.3.4
* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- **Blow-ups with the same sections give equal sequences.** Let `(S, l)` and `(S', l')` be
cobordant sequences with label families on `(W, D_W, f)`, with last stages `X`, `X'`, and let
`(S', l')` be equal to `(S, l)` through `φ : X' ⟶ X`. Let `K`, `K'` be ideal sheaves on `X`, `X'`
with `φ^* J_e(K, d) = J_e(K', d')` for all `e ∈ ℤ`, and `μ` a label. If `(ρ, lρ)` is `(S, l)`
followed by a blow-up of `(K, d)` with label `μ`, up to sections, and `(ρ', lρ')` is `(S', l')`
followed by a blow-up of `(K', d')` with label `μ`, up to sections, then `(ρ', lρ')` is equal to
`(ρ, lρ)` through some (iso)morphism `ψ` of their last stages. -/
@[mmp "prop_tzn1_al_general_case_blow_equal"]
public theorem CobordantSequence.exists_equalThrough_of_followedByBlowup {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData}
    -- the sequence `(S, l)` on `W`, with last stage `X`
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {l : Fin n → Label}
    -- the sequence `(S', l')` on `W`, with last stage `X'`
    {n' : ℕ} {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
    {act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n').X
      (Over.mk (fX' ≫ sB))}
    {s' : Fin n' → Γ(X', ⊤)} {S' : CobordantSequence sB DB f DW n' X' fX' DX' act' s'}
    {l' : Fin n' → Label}
    -- `(S', l')` is equal to `(S, l)` through `φ`
    {φ : X' ⟶ X}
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
      S l n' X' fX' DX' act' s' S' l' φ)
    -- the centres `(K, d)` on `X` and `(K', d')` on `X'`, with the same sections through `φ`
    {K : X.IdealSheafData} {d : ℕ} {K' : X'.IdealSheafData} {d' : ℕ}
    (hK : ∀ e : ℤ, (weightedSectionIdeal K d e).comap φ = weightedSectionIdeal K' d' e)
    (μ : Label)
    -- the sequence `(ρ, lρ)` on `W`, with last stage `Y`
    {m : ℕ} {Y : Scheme.{u}} {fY : Y ⟶ B} {DY : Y.IdealSheafData}
    {actY : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fY ≫ sB))}
    {t : Fin m → Γ(Y, ⊤)} {ρ : CobordantSequence sB DB f DW m Y fY DY actY t}
    {lρ : Fin m → Label}
    -- `(ρ, lρ)` is `(S, l)` followed by a blow-up of `(K, d)` with label `μ`, up to sections
    (hρ : CobordantSequence.rec (motive := fun n₀ _ _ _ _ _ _ ↦ (Fin n₀ → Label) → Prop)
      (fun _ _ ↦ False)
      (fun {m₀ X₀ fX₀ DX₀ act₀ t₀} ρ₀ Kρ dρ _ _ _ {_} _ _ _ _ _ _ _ _ _ l₀ ↦
        l₀ (Fin.last m₀) = μ ∧
        ∃ φ₀ : X₀ ⟶ X,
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
            S l m₀ X₀ fX₀ DX₀ act₀ t₀ ρ₀ (Fin.init l₀) φ₀ ∧
          ∀ e : ℤ, (weightedSectionIdeal K d e).comap φ₀ = weightedSectionIdeal Kρ dρ e)
      ρ lρ)
    -- the sequence `(ρ', lρ')` on `W`, with last stage `Y'`
    {m' : ℕ} {Y' : Scheme.{u}} {fY' : Y' ⟶ B} {DY' : Y'.IdealSheafData}
    {actY' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m').X
      (Over.mk (fY' ≫ sB))}
    {t' : Fin m' → Γ(Y', ⊤)} {ρ' : CobordantSequence sB DB f DW m' Y' fY' DY' actY' t'}
    {lρ' : Fin m' → Label}
    -- `(ρ', lρ')` is `(S', l')` followed by a blow-up of `(K', d')` with label `μ`, up to sections
    (hρ' : CobordantSequence.rec (motive := fun n₀ _ _ _ _ _ _ ↦ (Fin n₀ → Label) → Prop)
      (fun _ _ ↦ False)
      (fun {m₀ X₀ fX₀ DX₀ act₀ t₀} ρ₀ Kρ dρ _ _ _ {_} _ _ _ _ _ _ _ _ _ l₀ ↦
        l₀ (Fin.last m₀) = μ ∧
        ∃ φ₀ : X₀ ⟶ X',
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
            S' l' m₀ X₀ fX₀ DX₀ act₀ t₀ ρ₀ (Fin.init l₀) φ₀ ∧
          ∀ e : ℤ, (weightedSectionIdeal K' d' e).comap φ₀ = weightedSectionIdeal Kρ dρ e)
      ρ' lρ') :
    ∃ ψ : Y' ⟶ Y,
      -- `(ρ', lρ')` is equal to `(ρ, lρ)` through `ψ`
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
        ρ lρ m' Y' fY' DY' actY' t' ρ' lρ' ψ := by
  open ReducedPullbackUnique EqualThroughRelation in
  cases ρ with
  | nil => exact hρ.elim
  | snoc ρ₀ Kρ dρ hKρ cKρ cJρ σρ sρ actρ hCBρ hσρ hsρ hYρ hactρ =>
    cases ρ' with
    | nil => exact hρ'.elim
    | snoc ρ'₀ Kρ' dρ' hKρ' cKρ' cJρ' σρ' sρ' actρ' hCBρ' hσρ' hsρ' hYρ' hactρ' =>
      obtain ⟨hlρ, φ₀, h₀, hJ₀⟩ := hρ
      obtain ⟨hlρ', φ'₀, h'₀, hJ'₀⟩ := hρ'
      obtain ⟨iso₀, h₀s⟩ := eqRel_symm S l ρ₀ _ φ₀ h₀
      have h1 := eqRel_trans ρ₀ _ S l S' l' (inv φ₀) φ h₀s hφ
      have h2 := eqRel_trans ρ₀ _ S' l' ρ'₀ _ (φ ≫ inv φ₀) φ'₀ h1 h'₀
      haveI : IsIso φ := EqRel.isIso S S' hφ
      haveI : IsIso φ'₀ := EqRel.isIso S' ρ'₀ h'₀
      have hJχ : ∀ e : ℤ, (weightedSectionIdeal Kρ dρ e).comap (φ'₀ ≫ φ ≫ inv φ₀) =
          weightedSectionIdeal Kρ' dρ' e := by
        intro e
        rw [← hJ₀ e, ← Scheme.IdealSheafData.comap_comp, ← hJ'₀ e, ← hK e,
          ← Scheme.IdealSheafData.comap_comp]
        simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      have hd := hKρ.pos
      have hd' := hKρ'.pos
      obtain ⟨i₁, -, hb⟩ := hCBρ
      obtain ⟨i₂, -, hb'⟩ := hCBρ'
      have hJ1 : ∀ e : ℤ, weightedSectionIdeal Kρ' dρ' e =
          weightedSectionIdeal (Kρ.comap (φ'₀ ≫ φ ≫ inv φ₀)) dρ e := fun e => by
        rw [weightedSectionIdeal_comap_of_smooth _ Kρ hd e, hJχ e]
      obtain ⟨ψ, hψσ, hψs⟩ := blowup_map_exists hd hb hb' hJ1
      obtain ⟨ψ', hψ'σ, hψ's⟩ := blowup_map_exists hd' hb' hb (sec_inv hd hd' _ hJ1)
      haveI := blowup_isIso_of_maps hb hb' _ ψ ψ' hψσ hψ'σ hψs hψ's
      exact ⟨ψ, hlρ.trans hlρ'.symm, φ'₀ ≫ φ ≫ inv φ₀, h2, hJχ, inferInstance, hψσ, hψs⟩

end MMP

end
