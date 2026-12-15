module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.Labelling
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.HomExt
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.ExceptionalNonZeroDivisor
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.SectionsPullbackEqual
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.InducedMap
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealSmoothPullback

/-!
# Reduced pullbacks respect the equality of labelled sequences

Let `σ` and `σ'` be labelled cobordant sequences on a log smooth `B`-scheme `(W, D_W, f)`, with
stages `W_i`, `W'_i`, centres `K_i^{1/d_i}`, `K'_i^{1/d'_i}`, blow-down maps `σ_i`, `σ'_i` and
exceptional coordinates `s_{i+1}`, `s'_{i+1}`. The sequence `σ'` is *equal to `σ` through* a
morphism `φ : W'_n → W_n` if the lengths and the labels agree and there are isomorphisms
`φ_i : W'_i → W_i` with `φ_0 = 𝟙 W`, `φ_n = φ`, `σ_i ∘ φ_{i+1} = φ_i ∘ σ'_i`,
`φ_{i+1}^* s_{i+1} = s'_{i+1}` and `φ_i^* J_e(K_i, d_i) = J_e(K'_i, d'_i)` for all `i < n` and
`e ∈ ℤ`. Let `g : Y → W` be a morphism from a log smooth `B'`-scheme, and `τ`, `τ'` reduced
pullbacks of `σ`, `σ'` along `g`, with last morphisms `h : Y^{(n)} → W_n` and
`h' : Y'^{(n)} → W'_n`. If `σ'` is equal to `σ` through `φ`, then `τ'` is equal to `τ` through some
`ψ : Y'^{(n)} → Y^{(n)}` with `h ∘ ψ = φ ∘ h'`. In particular, any two reduced pullbacks of `σ`
along `g` are equal (take `σ' = σ` and `φ = 𝟙`).

## Main results

* `CobordantSequence.IsReducedPullback.exists_equalThrough`: reduced pullbacks along the same
  morphism of two labelled cobordant sequences equal through `φ` are equal through some `ψ`
  compatible with `φ` and the last morphisms of the two constructions.

## Implementation notes

* The relation "equal through `φ`" is written out by the recursor of `CobordantSequence`, by
  recursion on both sequences: two empty sequences are equal through `φ = 𝟙`, a sequence of
  length `0` is not equal to one of positive length, and two extended sequences are equal through
  `φ` if their last labels agree, their truncations are equal through some `φ₀` with
  `φ₀^* J_e(K, d) = J_e(K', d')` for all `e`, `φ` is an isomorphism, `φ ≫ σ = σ' ≫ φ₀` and
  `φ^* s = s'`. The isomorphisms `φ_i` above are the successive `φ₀`. The relation is used once
  on `W` (for `σ`, `σ'`) and once on `Y` (for `τ`, `τ'`).
* The reduced pullbacks are given by the relation `CobordantSequence.IsReducedPullback`, which
  records the last morphisms `h`, `h'`.
* The argument never uses that the label families are labellings (`CobordantSequence.IsLabelling`),
  so the statement is for arbitrary label families.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

namespace ReducedPullbackUnique

private noncomputable abbrev torK (k : Type u) [Field k] (n : ℕ) : Mon (Over (Spec (.of k))) :=
  Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
    (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n

/-- The relation "`(S₂, l₂)` is equal to `(S₁, l₁)` through `φ`", written by the recursor. -/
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

private theorem EqRel.isIso {k : Type u} [Field k] {B W₀ : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f₀ : W₀ ⟶ B} {D₀ : W₀.IdealSheafData}
    {n₁ : ℕ} {X₁ : Scheme.{u}} {fX₁ : X₁ ⟶ B} {DX₁ : X₁.IdealSheafData}
    {act₁ : ModObj (torK k n₁).X (Over.mk (fX₁ ≫ sB))} {t₁ : Fin n₁ → Γ(X₁, ⊤)}
    (S₁ : CobordantSequence sB DB f₀ D₀ n₁ X₁ fX₁ DX₁ act₁ t₁) {l₁ : Fin n₁ → Label}
    {n₂ : ℕ} {X₂ : Scheme.{u}} {fX₂ : X₂ ⟶ B} {DX₂ : X₂.IdealSheafData}
    {act₂ : ModObj (torK k n₂).X (Over.mk (fX₂ ≫ sB))} {t₂ : Fin n₂ → Γ(X₂, ⊤)}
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

/-- A cobordant blow-up depends only on the ideals of sections of its centre. -/
private theorem isCobordantBlowup_of_sections_eq {k : Type u} [Field k] {W W' : Scheme.{u}}
    (p : W ⟶ Spec (.of k)) {K K' : W.IdealSheafData} {d d' : ℕ} (σ : W' ⟶ W) (s : Γ(W', ⊤))
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]
    (hJ : ∀ e : ℤ, weightedSectionIdeal K d e = weightedSectionIdeal K' d' e)
    (h : IsCobordantBlowup p K d σ s) : IsCobordantBlowup p K' d' σ s := by
  have hR : ∀ U : W.affineOpens, weightedReesAlgebra K d U = weightedReesAlgebra K' d' U := by
    intro U
    refine Submodule.ext fun g => ?_
    change (∀ e : ℤ, _ ∈ _) ↔ (∀ e : ℤ, _ ∈ _)
    simp only [hJ]
  refine ⟨h.smul_comp, fun U => ?_⟩
  have := h.exists_chart U
  have hV : weightedReesVertexIdeal K d U = weightedReesVertexIdeal K' d' U := by
    unfold weightedReesVertexIdeal
    rw [hR U]
  rwa [hR U, hV] at this

private theorem blowup_map_exists {k : Type u} [Field k]
    {X X' Z Z' : Scheme.{u}} {pX : X ⟶ Spec (.of k)} {pZ : Z ⟶ Spec (.of k)}
    {K : X.IdealSheafData} {L : Z.IdealSheafData} {d d' : ℕ} {σ : X' ⟶ X} {s : Γ(X', ⊤)}
    {h : Z ⟶ X} {σ' : Z' ⟶ Z} {s' : Γ(Z', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX))]
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ))]
    (hd : 0 < d) (hσ : IsCobordantBlowup pX K d σ s) (hσ' : IsCobordantBlowup pZ L d' σ' s')
    (hJ : ∀ e : ℤ, weightedSectionIdeal L d' e = weightedSectionIdeal (K.comap h) d e) :
    ∃ h' : Z' ⟶ X', h' ≫ σ = σ' ≫ h ∧ h'.appTop s = s' :=
  (IsCobordantBlowup.existsUnique_map hd hσ
    (isCobordantBlowup_of_sections_eq pZ σ' s' hJ hσ')).1.exists

private theorem blowup_map_unique {k : Type u} [Field k]
    {X X' Z Z' : Scheme.{u}} {pX : X ⟶ Spec (.of k)} {pZ : Z ⟶ Spec (.of k)}
    {K : X.IdealSheafData} {L : Z.IdealSheafData} {d d' : ℕ} {σ : X' ⟶ X} {s : Γ(X', ⊤)}
    {σ' : Z' ⟶ Z} {s' : Γ(Z', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX))]
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ))]
    (hσ : IsCobordantBlowup pX K d σ s) (hσ' : IsCobordantBlowup pZ L d' σ' s')
    {u v : Z' ⟶ X'} (huv : u ≫ σ = v ≫ σ) (hu : u.appTop s = s') (hv : v.appTop s = s') :
    u = v := by
  refine hσ.hom_ext huv (hu.trans hv.symm) fun O => ?_
  have h1 : u.appTop s = Scheme.Hom.appTop (𝟙 Z') s' := by rw [hu]; rfl
  rw [h1]
  exact hσ'.appLE_mem_nonZeroDivisors (𝟙 Z') O

private theorem blowup_map_unique_one {k : Type u} [Field k]
    {X X' Z : Scheme.{u}} {pX : X ⟶ Spec (.of k)}
    {K : X.IdealSheafData} {d : ℕ} {σ : X' ⟶ X} {s : Γ(X', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX))]
    (hσ : IsCobordantBlowup pX K d σ s)
    {u v : Z ⟶ X'} (huv : u ≫ σ = v ≫ σ) (hu : u.appTop s = 1) (hv : v.appTop s = 1) :
    u = v := by
  refine hσ.hom_ext huv (hu.trans hv.symm) fun O => ?_
  rw [hu]
  have h1 : ((1 : Γ(Z, ⊤)) |_ O) = 1 := map_one _
  rw [h1]
  exact one_mem _

private theorem blowup_isIso_of_maps {k : Type u} [Field k]
    {X X' Z Z' : Scheme.{u}} {pX : X ⟶ Spec (.of k)} {pZ : Z ⟶ Spec (.of k)}
    {K : X.IdealSheafData} {L : Z.IdealSheafData} {d d' : ℕ} {σ : X' ⟶ X} {s : Γ(X', ⊤)}
    {σ' : Z' ⟶ Z} {s' : Γ(Z', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX))]
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ))]
    (hσ : IsCobordantBlowup pX K d σ s) (hσ' : IsCobordantBlowup pZ L d' σ' s')
    (ψ₀ : Z ⟶ X) [IsIso ψ₀] (ψ : Z' ⟶ X') (ψ' : X' ⟶ Z')
    (h1 : ψ ≫ σ = σ' ≫ ψ₀) (h2 : ψ' ≫ σ' = σ ≫ inv ψ₀)
    (s1 : ψ.appTop s = s') (s2 : ψ'.appTop s' = s) : IsIso ψ := by
  refine ⟨ψ', ?_, ?_⟩
  · refine blowup_map_unique hσ' hσ' (u := ψ ≫ ψ') (v := 𝟙 Z') ?_ ?_ ?_
    · rw [Category.assoc, h2, ← Category.assoc, h1, Category.assoc]
      simp
    · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, s2, s1]
    · simp
  · refine blowup_map_unique hσ hσ (u := ψ' ≫ ψ) (v := 𝟙 X') ?_ ?_ ?_
    · rw [Category.assoc, h1, ← Category.assoc, h2, Category.assoc]
      simp
    · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, s1, s2]
    · simp

private theorem comap_eq_top_iff_of_isIso {X Y : Scheme.{u}} (ψ : Y ⟶ X) [IsIso ψ]
    (I : X.IdealSheafData) : I.comap ψ = ⊤ ↔ I = ⊤ := by
  refine ⟨fun h => ?_, fun h => by rw [h, Scheme.IdealSheafData.comap_top]⟩
  have : (I.comap ψ).comap (inv ψ) = I := by
    rw [← Scheme.IdealSheafData.comap_comp, IsIso.inv_hom_id, Scheme.IdealSheafData.comap_id]
  rw [← this, h, Scheme.IdealSheafData.comap_top]

private theorem sec_aux {X₁ X₂ Z₁ Z₂ : Scheme.{u}} {K₁ : X₁.IdealSheafData}
    {K₂ : X₂.IdealSheafData} {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (φ₀ : X₂ ⟶ X₁)
    [IsIso φ₀]
    (hJ : ∀ e : ℤ, (weightedSectionIdeal K₁ d₁ e).comap φ₀ = weightedSectionIdeal K₂ d₂ e)
    (h₁ : Z₁ ⟶ X₁) (h₂ : Z₂ ⟶ X₂) (ψ₀ : Z₂ ⟶ Z₁) [IsIso ψ₀] (hc : ψ₀ ≫ h₁ = h₂ ≫ φ₀) :
    (∀ e : ℤ, weightedSectionIdeal (K₂.comap h₂) d₂ e =
      weightedSectionIdeal ((K₁.comap h₁).comap ψ₀) d₁ e) ∧
    (K₂.comap h₂ = ⊤ ↔ K₁.comap h₁ = ⊤) := by
  have hJ' : ∀ e : ℤ, weightedSectionIdeal K₂ d₂ e = weightedSectionIdeal (K₁.comap φ₀) d₁ e := by
    intro e
    rw [weightedSectionIdeal_comap_of_smooth φ₀ K₁ hd₁ e, hJ e]
  obtain ⟨h1, h2⟩ := weightedSectionIdeal_comap_eq_of_weightedSectionIdeal_eq h₂ hd₂ hd₁ hJ'
  have hK : (K₁.comap φ₀).comap h₂ = (K₁.comap h₁).comap ψ₀ := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hc]
  rw [hK] at h1 h2
  exact ⟨h1, h2.trans (comap_eq_top_iff_of_isIso ψ₀ _)⟩

private theorem sec_inv {X Z : Scheme.{u}} {K : X.IdealSheafData} {L : Z.IdealSheafData}
    {d d' : ℕ} (hd : 0 < d) (hd' : 0 < d') (ψ₀ : Z ⟶ X) [IsIso ψ₀]
    (hJ : ∀ e : ℤ, weightedSectionIdeal L d' e = weightedSectionIdeal (K.comap ψ₀) d e) :
    ∀ e : ℤ, weightedSectionIdeal K d e = weightedSectionIdeal (L.comap (inv ψ₀)) d' e := by
  intro e
  rw [weightedSectionIdeal_comap_of_smooth (inv ψ₀) L hd' e, hJ e,
    weightedSectionIdeal_comap_of_smooth ψ₀ K hd e, ← Scheme.IdealSheafData.comap_comp,
    IsIso.inv_hom_id, Scheme.IdealSheafData.comap_id]

open CobordantSequence in
/-- Reduced pullbacks along `g` of two labelled sequences equal through `φ` are equal through an
isomorphism `ψ` compatible with `φ` and the last morphisms. -/
private theorem rp_aux {k : Type u} [Field k] {B W B' Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {sB' : B' ⟶ Spec (.of k)}
    {DB' : Mori.Divisor B'} {fY : Y ⟶ B'} {DY : Y.IdealSheafData} (g : Y ⟶ W)
    {n₁ : ℕ} {X₁ : Scheme.{u}} {fX₁ : X₁ ⟶ B} {DX₁ : X₁.IdealSheafData}
    {act₁ : ModObj (torK k n₁).X (Over.mk (fX₁ ≫ sB))} {t₁ : Fin n₁ → Γ(X₁, ⊤)}
    {S₁ : CobordantSequence sB DB f DW n₁ X₁ fX₁ DX₁ act₁ t₁} {l₁ : Fin n₁ → Label}
    {m₁ : ℕ} {Z₁ : Scheme.{u}} {fZ₁ : Z₁ ⟶ B'} {DZ₁ : Z₁.IdealSheafData}
    {actZ₁ : ModObj (torK k m₁).X (Over.mk (fZ₁ ≫ sB'))} {tZ₁ : Fin m₁ → Γ(Z₁, ⊤)}
    {A₁ : CobordantSequence sB' DB' fY DY m₁ Z₁ fZ₁ DZ₁ actZ₁ tZ₁} {lA₁ : Fin m₁ → Label}
    {h₁ : Z₁ ⟶ X₁}
    (H₁ : IsReducedPullback g S₁ l₁ A₁ lA₁ h₁) :
    ∀ {n₂ : ℕ} {X₂ : Scheme.{u}} {fX₂ : X₂ ⟶ B} {DX₂ : X₂.IdealSheafData}
    {act₂ : ModObj (torK k n₂).X (Over.mk (fX₂ ≫ sB))} {t₂ : Fin n₂ → Γ(X₂, ⊤)}
    {S₂ : CobordantSequence sB DB f DW n₂ X₂ fX₂ DX₂ act₂ t₂} {l₂ : Fin n₂ → Label}
    {φ : X₂ ⟶ X₁}
    {m₂ : ℕ} {Z₂ : Scheme.{u}} {fZ₂ : Z₂ ⟶ B'} {DZ₂ : Z₂.IdealSheafData}
    {actZ₂ : ModObj (torK k m₂).X (Over.mk (fZ₂ ≫ sB'))} {tZ₂ : Fin m₂ → Γ(Z₂, ⊤)}
    {A₂ : CobordantSequence sB' DB' fY DY m₂ Z₂ fZ₂ DZ₂ actZ₂ tZ₂} {lA₂ : Fin m₂ → Label}
    {h₂ : Z₂ ⟶ X₂},
    EqRel S₁ l₁ S₂ l₂ φ → IsReducedPullback g S₂ l₂ A₂ lA₂ h₂ →
    ∃ ψ : Z₂ ⟶ Z₁, IsIso ψ ∧ EqRel A₁ lA₁ A₂ lA₂ ψ ∧ ψ ≫ h₁ = h₂ ≫ φ := by
  induction H₁ with
  | nil hW hY =>
    intro n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ m₂ Z₂ fZ₂ DZ₂ actZ₂ tZ₂ A₂ lA₂ h₂' hE H₂
    cases H₂ with
    | nil hW' hY' =>
      have e : φ = 𝟙 W := hE
      subst e
      refine ⟨𝟙 _, inferInstance, ?_, by simp⟩
      exact rfl
    | keep => exact hE.elim
    | delete => exact hE.elim
  | @keep n₁ X₁ fX₁ DX₁ act₁ s₀₁ S₁ l₁ m₁ Z₁ fZ₁ DZ₁ actZ₁ t₀₁ A₁ lA₁ h₁ K₁ d₁ hK₁ cK₁ cJ₁
      X₁' σ₁ s₁ act₁' hCB₁ hσ₁ hs₁ hX₁ hact₁ hK₁' cK₁' cJ₁' Z₁' σ₁' s₁' actZ₁' hCB₁' hσ₁'
      hs₁' hZ₁ hactZ₁ H₁ hne₁ μ₁ h₁' comp₁ app₁ ih =>
    intro n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ m₂ Z₂ fZ₂ DZ₂ actZ₂ tZ₂ A₂ lA₂ h₂' hE H₂
    cases H₂ with
    | nil => exact hE.elim
    | @keep n₂ X₂ fX₂ DX₂ act₂ s₀₂ S₂ l₂ m₂ Z₂ fZ₂ DZ₂ actZ₂ t₀₂ A₂ lA₂ h₂ K₂ d₂ hK₂ cK₂ cJ₂
        X₂' σ₂ s₂ act₂' hCB₂ hσ₂ hs₂ hX₂ hact₂ hK₂' cK₂' cJ₂' Z₂' σ₂' s₂' actZ₂' hCB₂' hσ₂'
        hs₂' hZ₂ hactZ₂ H₂ hne₂ μ₂ hh₂ comp₂ app₂ =>
      obtain ⟨hl, φ₀, hφ₀, hJ, hφiso, hσφ, hsφ⟩ := hE
      rw [Fin.init_snoc, Fin.init_snoc] at hφ₀
      obtain ⟨ψ₀, hψ₀, hEψ₀, hcψ₀⟩ := ih hφ₀ H₂
      haveI := hφiso
      haveI := hψ₀
      haveI : IsIso φ₀ := EqRel.isIso S₁ S₂ hφ₀
      have hd₁ := hK₁.pos
      have hd₂ := hK₂.pos
      obtain ⟨hJ', -⟩ := sec_aux hd₁ hd₂ φ₀ hJ h₁ h₂ ψ₀ hcψ₀
      obtain ⟨i₁, -, hb₁⟩ := hCB₁
      obtain ⟨i₂, -, hb₂⟩ := hCB₂
      obtain ⟨j₁, -, hbA₁⟩ := hCB₁'
      obtain ⟨j₂, -, hbA₂⟩ := hCB₂'
      obtain ⟨ψ, hψσ, hψs⟩ := blowup_map_exists hd₁ hbA₁ hbA₂ hJ'
      obtain ⟨ψ', hψ'σ, hψ's⟩ := blowup_map_exists hd₂ hbA₂ hbA₁ (sec_inv hd₁ hd₂ ψ₀ hJ')
      have hψiso : IsIso ψ := blowup_isIso_of_maps hbA₁ hbA₂ ψ₀ ψ ψ' hψσ hψ'σ hψs hψ's
      refine ⟨ψ, hψiso, ⟨?_, ψ₀, ?_, fun e => ?_, hψiso, hψσ, hψs⟩, ?_⟩
      · simpa only [Fin.snoc_last] using hl
      · rw [Fin.init_snoc, Fin.init_snoc]
        exact hEψ₀
      · rw [← weightedSectionIdeal_comap_of_smooth ψ₀ _ hd₁ e]
        exact (hJ' e).symm
      · refine blowup_map_unique hb₁ hbA₂ (u := ψ ≫ h₁') (v := h₂' ≫ φ) ?_ ?_ ?_
        · calc (ψ ≫ h₁') ≫ σ₁ = ψ ≫ σ₁' ≫ h₁ := by rw [Category.assoc, comp₁]
            _ = σ₂' ≫ ψ₀ ≫ h₁ := by rw [← Category.assoc, hψσ, Category.assoc]
            _ = σ₂' ≫ h₂ ≫ φ₀ := by rw [hcψ₀]
            _ = (σ₂' ≫ h₂) ≫ φ₀ := (Category.assoc _ _ _).symm
            _ = (h₂' ≫ σ₂) ≫ φ₀ := by rw [comp₂]
            _ = h₂' ≫ φ ≫ σ₁ := by rw [Category.assoc, hσφ]
            _ = (h₂' ≫ φ) ≫ σ₁ := (Category.assoc _ _ _).symm
        · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, app₁, hψs]
        · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hsφ, app₂]
    | @delete n₂ X₂ fX₂ DX₂ act₂ s₀₂ S₂ l₂ m₂ Z₂ fZ₂ DZ₂ actZ₂ t₀₂ A₂ lA₂ h₂ K₂ d₂ hK₂ cK₂ cJ₂
        X₂' σ₂ s₂ act₂' hCB₂ hσ₂ hs₂ hX₂ hact₂ H₂ htop₂ μ₂ hh₂ comp₂ app₂ =>
      obtain ⟨hl, φ₀, hφ₀, hJ, hφiso, hσφ, hsφ⟩ := hE
      rw [Fin.init_snoc, Fin.init_snoc] at hφ₀
      obtain ⟨ψ₀, hψ₀, hEψ₀, hcψ₀⟩ := ih hφ₀ H₂
      haveI := hφiso
      haveI := hψ₀
      haveI : IsIso φ₀ := EqRel.isIso S₁ S₂ hφ₀
      obtain ⟨-, htop⟩ := sec_aux hK₁.pos hK₂.pos φ₀ hJ h₁ h₂ ψ₀ hcψ₀
      exact absurd (htop.1 htop₂) hne₁
  | @delete n₁ X₁ fX₁ DX₁ act₁ s₀₁ S₁ l₁ m₁ Z₁ fZ₁ DZ₁ actZ₁ t₀₁ A₁ lA₁ h₁ K₁ d₁ hK₁ cK₁ cJ₁
      X₁' σ₁ s₁ act₁' hCB₁ hσ₁ hs₁ hX₁ hact₁ H₁ htop₁ μ₁ h₁' comp₁ app₁ ih =>
    intro n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ m₂ Z₂ fZ₂ DZ₂ actZ₂ tZ₂ A₂ lA₂ h₂' hE H₂
    cases H₂ with
    | nil => exact hE.elim
    | @keep n₂ X₂ fX₂ DX₂ act₂ s₀₂ S₂ l₂ m₂ Z₂ fZ₂ DZ₂ actZ₂ t₀₂ A₂ lA₂ h₂ K₂ d₂ hK₂ cK₂ cJ₂
        X₂' σ₂ s₂ act₂' hCB₂ hσ₂ hs₂ hX₂ hact₂ hK₂' cK₂' cJ₂' Z₂' σ₂' s₂' actZ₂' hCB₂' hσ₂'
        hs₂' hZ₂ hactZ₂ H₂ hne₂ μ₂ hh₂ comp₂ app₂ =>
      obtain ⟨hl, φ₀, hφ₀, hJ, hφiso, hσφ, hsφ⟩ := hE
      rw [Fin.init_snoc, Fin.init_snoc] at hφ₀
      obtain ⟨ψ₀, hψ₀, hEψ₀, hcψ₀⟩ := ih hφ₀ H₂
      haveI := hφiso
      haveI := hψ₀
      haveI : IsIso φ₀ := EqRel.isIso S₁ S₂ hφ₀
      obtain ⟨-, htop⟩ := sec_aux hK₁.pos hK₂.pos φ₀ hJ h₁ h₂ ψ₀ hcψ₀
      exact absurd (htop.2 htop₁) hne₂
    | @delete n₂ X₂ fX₂ DX₂ act₂ s₀₂ S₂ l₂ m₂ Z₂ fZ₂ DZ₂ actZ₂ t₀₂ A₂ lA₂ h₂ K₂ d₂ hK₂ cK₂ cJ₂
        X₂' σ₂ s₂ act₂' hCB₂ hσ₂ hs₂ hX₂ hact₂ H₂ htop₂ μ₂ hh₂ comp₂ app₂ =>
      obtain ⟨hl, φ₀, hφ₀, hJ, hφiso, hσφ, hsφ⟩ := hE
      rw [Fin.init_snoc, Fin.init_snoc] at hφ₀
      obtain ⟨ψ₀, hψ₀, hEψ₀, hcψ₀⟩ := ih hφ₀ H₂
      refine ⟨ψ₀, hψ₀, hEψ₀, ?_⟩
      obtain ⟨i₁, -, hb₁⟩ := hCB₁
      refine blowup_map_unique_one hb₁ (u := ψ₀ ≫ h₁') (v := h₂' ≫ φ) ?_ ?_ ?_
      · calc (ψ₀ ≫ h₁') ≫ σ₁ = ψ₀ ≫ h₁ := by rw [Category.assoc, comp₁]
          _ = h₂ ≫ φ₀ := hcψ₀
          _ = (h₂' ≫ σ₂) ≫ φ₀ := by rw [comp₂]
          _ = h₂' ≫ φ ≫ σ₁ := by rw [Category.assoc, hσφ]
          _ = (h₂' ≫ φ) ≫ σ₁ := (Category.assoc _ _ _).symm
      · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, app₁, map_one]
      · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hsφ, app₂]

end ReducedPullbackUnique

/-- **Reduced pullbacks respect the equality of labelled sequences.** Let `(S, l)` and `(S', l')`
be cobordant sequences with label families on the log smooth `B`-scheme `(W, D_W, f)`, with last
stages `X`, `X'`, and let `(S', l')` be equal to `(S, l)` through `φ : X' ⟶ X`. Let `g : Y ⟶ W` be
a morphism from a log smooth `B'`-scheme `(Y, D_Y, f_Y)`, and let `(T, lT)`, `(T', lT')` be the
reduced pullbacks of `(S, l)`, `(S', l')` along `g`, with last stages `Z`, `Z'` and last
morphisms `h : Z ⟶ X`, `h' : Z' ⟶ X'`. Then `(T', lT')` is equal to `(T, lT)` through some
`ψ : Z' ⟶ Z` with `ψ ≫ h = h' ≫ φ`. -/
@[mmp "lem_tzn1_al_reduced_pullback_equivariant_unique"]
public theorem CobordantSequence.IsReducedPullback.exists_equalThrough {k : Type u} [Field k]
    {B W B' Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {fY : Y ⟶ B'}
    {DY : Y.IdealSheafData} {g : Y ⟶ W}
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
    -- the reduced pullback `(T, lT)` of `(S, l)` along `g`, with last morphism `h`
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B'} {DZ : Z.IdealSheafData}
    {actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fZ ≫ sB'))}
    {t : Fin m → Γ(Z, ⊤)} {T : CobordantSequence sB' DB' fY DY m Z fZ DZ actZ t}
    {lT : Fin m → Label} {h : Z ⟶ X} (hT : S.IsReducedPullback g l T lT h)
    -- the reduced pullback `(T', lT')` of `(S', l')` along `g`, with last morphism `h'`
    {m' : ℕ} {Z' : Scheme.{u}} {fZ' : Z' ⟶ B'} {DZ' : Z'.IdealSheafData}
    {actZ' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m').X
      (Over.mk (fZ' ≫ sB'))}
    {t' : Fin m' → Γ(Z', ⊤)} {T' : CobordantSequence sB' DB' fY DY m' Z' fZ' DZ' actZ' t'}
    {lT' : Fin m' → Label} {h' : Z' ⟶ X'} (hT' : S'.IsReducedPullback g l' T' lT' h') :
    ∃ ψ : Z' ⟶ Z,
      -- `(T', lT')` is equal to `(T, lT)` through `ψ`
      CobordantSequence.rec
        (motive := fun n₁ X₁ _ _ _ _ _ ↦ (Fin n₁ → Label) →
          ∀ (n₂ : ℕ) (X₂ : Scheme.{u}) (fX₂ : X₂ ⟶ B') (DX₂ : X₂.IdealSheafData)
            (act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
              (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
              (Over.mk (fX₂ ≫ sB')))
            (t₂ : Fin n₂ → Γ(X₂, ⊤)),
            CobordantSequence sB' DB' fY DY n₂ X₂ fX₂ DX₂ act₂ t₂ → (Fin n₂ → Label) →
              (X₂ ⟶ X₁) → Prop)
        (fun _ _ _ _ _ _ _ _ S₂ _ φ ↦
          CobordantSequence.rec (motive := fun _ X₂ _ _ _ _ _ ↦ (X₂ ⟶ Y) → Prop)
            (fun _ φ ↦ φ = 𝟙 Y)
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
        T lT m' Z' fZ' DZ' actZ' t' T' lT' ψ ∧
      ψ ≫ h = h' ≫ φ := by
  obtain ⟨ψ, -, hE, hc⟩ := ReducedPullbackUnique.rp_aux g hT hφ hT'
  exact ⟨ψ, hE, hc⟩

end MMP

end
