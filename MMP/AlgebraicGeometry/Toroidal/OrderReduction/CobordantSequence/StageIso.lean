module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.ReducedPullbackUnique
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Equivariance
public import MMP.AlgebraicGeometry.Toroidal.TorifiedModel.DirectSumReductionAux
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.RestrictedAdaptedChartAux

/-!
# Stagewise isomorphisms between equal labelled cobordant sequences

Let `σ` and `σ'` be labelled cobordant sequences on a log smooth `B`-scheme `(W, D_W, f)`, and let
`σ'` be equal to `σ` through `φ : W'_n ⟶ W_n`, with stagewise morphisms `φ_i : W'_i ⟶ W_i`
(`φ_0 = 𝟙 W`, `φ_n = φ`, `σ_i ∘ φ_{i+1} = φ_i ∘ σ'_i`, `φ_{i+1}^* s_{i+1} = s'_{i+1}`).
Write `(W_i, D_{W_i}, f_i)`, `(W'_i, D_{W'_i}, f'_i)` for the stages, `T_i` for the tori acting
on them and `π_i : W_i ⟶ W`, `π'_i : W'_i ⟶ W` for the composites of the blow-down maps. Then
for every `i ≤ n`, `π_i ∘ φ_i = π'_i`, `f_i ∘ φ_i = f'_i`, `φ_i⁻¹(D_{W_i}) = D_{W'_i}` and `φ_i` is
a `T_i`-equivariant isomorphism. In particular `φ` is a `T_n`-equivariant isomorphism of log smooth
`B`-schemes over `W`.

## Main results

* `CobordantSequence.exists_isModHom_of_equalThrough`: if two labelled cobordant sequences are
  equal through `φ`, then `φ` is a `T_n`-equivariant isomorphism over `W` and over `B` matching
  the boundaries.

## Implementation notes

* The relation "equal through `φ`" is written out by the recursor of `CobordantSequence` exactly
  as in `CobordantSequence.IsReducedPullback.exists_equalThrough`; the stagewise morphisms `φ_i`
  are the successive morphisms `φ₀` of the recursion, and the truncations of two sequences equal
  through `φ` are equal through `φ₀`. So the statement for the last stage, for all pairs of
  sequences, contains the statement for every stage `i ≤ n`.
* The relation forces the two sequences to have the same length, so both are taken of length `n`;
  then the same torus `T_n` acts on both last stages.
* The composite `π : X ⟶ W` of the blow-ups is written by the recursor, as in
  `CobordantSequence.comp_eq_of_equalThrough`.
* `T_n`-equivariance of `φ` is `CategoryTheory.IsModHom` for a morphism
  `α : (X', f_{X'} ∘ s_B) ⟶ (X, f_X ∘ s_B)` of `Over (Spec k)` with underlying morphism `φ`, the
  form in which `equivariantValue_comap_eq_some_of_isIso` takes an equivariant isomorphism.
* Labelling hypotheses are not needed and are not assumed.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- The radical of an ideal sheaf commutes with the preimage along an isomorphism. -/
private theorem comap_radical_of_isIso' {X Y : Scheme.{u}} (e : X ⟶ Y) [IsIso e]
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
  rw [comap_radical_of_isIso', Helpers_lem_tzn1_qt_model_torific_reduction.comap_inf_of_isIso,
    ← Scheme.IdealSheafData.comap_comp, hc, Scheme.IdealSheafData.comap_comp,
    Helpers_lem_tzn1_cb_restricted_adapted_chart.comap_ofIdealTop_span_image',
    Set.image_singleton, hs]

/-- **The identifications of equal labelled sequences.** Let `(S, l)` and `(S', l')` be cobordant
sequences of length `n` with label families on the log smooth `B`-scheme `(W, D_W, f)`, with last
stages `(X, D_X, f_X)` and `(X', D_{X'}, f_{X'})` carrying the actions `act`, `act'` of `T_n`, and
let `(S', l')` be equal to `(S, l)` through `φ : X' ⟶ X`. Then `φ ≫ π = π'` for the composites
`π : X ⟶ W`, `π' : X' ⟶ W` of the blow-ups, `φ ≫ f_X = f_{X'}`, `φ⁻¹(D_X) = D_{X'}`, `φ` is an
isomorphism, and `φ` is `T_n`-equivariant: it underlies a morphism of `T_n`-module objects
`(X', f_{X'} ≫ s_B) ⟶ (X, f_X ≫ s_B)` of `Over (Spec k)`. -/
@[mmp "lem_tzn1_al_reduced_pullback_equivariant_stage_iso"]
public theorem CobordantSequence.exists_isModHom_of_equalThrough {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {n : ℕ}
    -- the sequence `(S, l)` on `W`, with last stage `X`
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s)
    (l : Fin n → Label)
    -- the sequence `(S', l')` on `W`, with last stage `X'`
    {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
    {act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX' ≫ sB))}
    {s' : Fin n → Γ(X', ⊤)} (S' : CobordantSequence sB DB f DW n X' fX' DX' act' s')
    (l' : Fin n → Label) (φ : X' ⟶ X)
    -- `(S', l')` is equal to `(S, l)` through `φ`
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
      S l n X' fX' DX' act' s' S' l' φ) :
    -- `π ∘ φ = π'`
    φ ≫ CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
        (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S =
      CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
        (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S' ∧
    -- `f_X ∘ φ = f_{X'}` and `φ⁻¹(D_X) = D_{X'}`
    φ ≫ fX = fX' ∧ DX.comap φ = DX' ∧ IsIso φ ∧
    -- `φ` is `T_n`-equivariant
    ∃ α : Over.mk (fX' ≫ sB) ⟶ Over.mk (fX ≫ sB), α.left = φ ∧
      @IsModHom _ _ _ _ _ _ (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X _ _ _
        act' act α := by
  induction S generalizing X' fX' DX' with
  | nil hW =>
    cases S' with
    | nil hW' =>
      have h : φ = 𝟙 W := hφ
      subst h
      refine ⟨by simp, by simp, Scheme.IdealSheafData.comap_id _, inferInstance, 𝟙 _, rfl, ?_⟩
      infer_instance
  | @snoc n₀ X₀ fX₀ DX₀ act₀ t₀ S₀ K₁ d₁ hK comapK compW X₁ σ₁ s₁ act₁ hcb smulσ smuls hX hact
      ih =>
    cases S' with
    | @snoc m Z₀ fZ₀ DZ₀ actZ₀ tZ₀ S₂₀ K₂ d₂ hK₂ comapK₂ compW₂ Z₁ σ₂ s₂ act₂ hcb₂ smulσ₂ smuls₂
        hX₂ hact₂ =>
      obtain ⟨-, φ₀, h0, -, hiso, hcomm, hs⟩ := hφ
      obtain ⟨hπ0, hf0, hD0, hiso0, α₀, hα₀, hmod0⟩ := ih (Fin.init l) S₂₀ (Fin.init l') φ₀ h0
      subst hα₀
      have hf : φ ≫ σ₁ ≫ fX₀ = σ₂ ≫ fZ₀ := by rw [← Category.assoc, hcomm, Category.assoc, hf0]
      refine ⟨?_, hf, ?_, hiso, ?_⟩
      · simp only [CobordantSequence.rec]
        rw [← Category.assoc, hcomm, Category.assoc, hπ0]
      · rw [comap_boundary_of_isIso α₀.left φ _ hcomm hs, hD0]
      · obtain ⟨inst₁, -, hcb₁⟩ := hcb
        obtain ⟨inst₂, -, hcb₂'⟩ := hcb₂
        let α : Over.mk ((σ₂ ≫ fZ₀) ≫ sB) ⟶ Over.mk ((σ₁ ≫ fX₀) ≫ sB) :=
          Over.homMk φ (by simp only [Over.mk_hom]; rw [← Category.assoc, hf])
        have hh := hmod0.smul_hom
        have key := IsCobordantBlowup.smul_comp_eq_of_comp_eq (𝟙 _) _ _ α₀
          (by rw [id_tensorHom]; exact hh) hcb₁ act₁ smulσ smuls hcb₂' act₂ smulσ₂ smuls₂ α
          hcomm hs
        rw [MonoidalCategory.id_whiskerRight] at key
        exact ⟨α, rfl, ⟨key.trans (congrArg (fun g ↦ g ≫ _) (id_tensorHom _ α))⟩⟩

end MMP

end
