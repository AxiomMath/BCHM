module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ContactIndependence.LocalLabels
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.ReducedPullbackUnique
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.CongrWeightedSections
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.LocalEquality
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.LocalEquality
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.ReducedPullbackUnique

/-!
# Extending by one step an identification of two sequences with equal reduced pullbacks

Let `σ` and `σ'` be cobordant sequences on a log smooth `B`-scheme `(W, D_W, f)`, and let
`g_j : Y_j → W` be a family of morphisms, `Y_j` carrying the morphism `f ∘ g_j` and the boundary
`g_j⁻¹(D_W)_red`. Suppose that the first `i` steps of `σ'` are equal to the first `i` steps of `σ`
through an isomorphism `φ_i : W'_i → W_i`, that the `i`-th labels agree, that
`φ_i^* J_e(K_i, d_i) = J_e(K'_i, d'_i)` for every `e ∈ ℤ` (`weightedSectionIdeal`), and that,
along every `g_j`, the index `i` is kept for the reduced pullback of `σ` if and only if it is kept
for that of `σ'`, while the morphisms `h_i`, `h'_i` from the `i`-th stages of these reduced
pullbacks satisfy `h_i ∘ ψ = φ_i ∘ h'_i` for every identification `ψ` of those stages. Then the
cobordant blow-ups `σ_i : W_{i+1} → W_i` and `σ'_i : W'_{i+1} → W'_i` are identified by an
isomorphism `φ_{i+1}` with `σ_i ∘ φ_{i+1} = φ_i ∘ σ'_i` and `φ_{i+1}^* s_{i+1} = s'_{i+1}`, so that
the first `i + 1` steps of `σ'` are equal to those of `σ` through `φ_{i+1}`, and along every `g_j`
the `(i+1)`-th morphisms satisfy `h_{i+1} ∘ ψ = φ_{i+1} ∘ h'_{i+1}`.

## Main results

* `CobordantSequence.exists_equalThrough_snoc_of_comp_eq`: the identification of the first `i`
  steps extends to the first `i + 1` steps, compatibly with the reduced pullbacks along every
  `g_j`.

## Implementation notes

* The `i`-th stages `W_i`, `W'_i` are the last stages of the truncations `S₀`, `S'₀` of length
  `i`, and the first `i + 1` steps are their extensions `CobordantSequence.snoc` by the steps
  number `i`, with blow-ups `σ : X₁ ⟶ X`, `σ' : X₁' ⟶ X'` and exceptional coordinates `s`, `s'`.
  The common `i`-th label is `μ`.
* The relation "`(S', l')` is equal to `(S, l)` through `φ`" is written out by the recursor of
  `CobordantSequence`, as in `CobordantSequence.IsReducedPullback.exists_equalThrough`; it is
  used on `W` for the first `i` and `i + 1` steps, and on `Y_j` for the corresponding stages of
  the reduced pullbacks.
* The `i`-th (resp. `(i+1)`-th) stage of the construction of a reduced pullback of `σ` along
  `g_j`, with its morphism `h_i` (resp. `h_{i+1}`), is the last stage of a reduced pullback of the
  truncation of `σ` of length `i` (resp. `i + 1`), `CobordantSequence.IsReducedPullback`, and
  the identification `ψ_{j, k_j(i)}` of the stages is a morphism through which the two are equal.
  The hypotheses and conclusions along `g_j` are stated for all such reduced pullbacks and all such
  identifications. The index `i` is kept along `g_j` when `K_i 𝒪_{Y_j^{(i)}} ≠ 𝒪`, i.e.
  `K.comap h ≠ ⊤`; the agreement of the kept indices `< i` is part of the equality of the `i`-th
  stages.
* That `φ_i` is an isomorphism is part of the equality of the first `i` steps through `φ_i`. In
  [Włodarczyk] the family `g_j` is smooth and jointly surjective; neither property is needed, and
  the `g_j` are arbitrary morphisms.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- **Extending by one step an identification of two sequences with equal reduced pullbacks.**
Let `S₀`, `S'₀` be cobordant sequences of length `i` on `(W, D_W, f)` with labels `l₀`, `l'₀` and
last stages `X`, `X'`, such that `(S'₀, l'₀)` is equal to `(S₀, l₀)` through `φ : X' ⟶ X`, and
extend them by steps with centres `K^{1/d}`, `K'^{1/d'}`, blow-ups `σ : X₁ ⟶ X`, `σ' : X₁' ⟶ X'`,
exceptional coordinates `s`, `s'` and the same label `μ`, where `φ^* J_e(K, d) = J_e(K', d')` for
all `e`. Let `g j : Y j ⟶ W` be a family of morphisms such that, for all reduced pullbacks of `S₀`
and `S'₀` along `g j` with last morphisms `h`, `h'`, the extension `K.comap h` is the unit ideal
iff `K'.comap h'` is, and `ψ ≫ h = h' ≫ φ` whenever the second is equal to the first through `ψ`.
Then there is an isomorphism `φ₁ : X₁' ⟶ X₁` with `φ₁ ≫ σ = σ' ≫ φ` and `φ₁^* s = s'`, the
extended sequences are equal through `φ₁`, and for all reduced pullbacks of the extended sequences
along `g j`, with last morphisms `h₁`, `h₁'`, equal through `ψ₁`, we have `ψ₁ ≫ h₁ = h₁' ≫ φ₁`. -/
@[mmp "lem_tzn1_al_contact_independence_local_next_stage"]
public theorem CobordantSequence.exists_equalThrough_snoc_of_comp_eq
    {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    -- the first `i` steps `(S₀, l₀)` of `σ`, with last stage `X = W_i`
    {i : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X
      (Over.mk (fX ≫ sB))}
    {s₀ : Fin i → Γ(X, ⊤)} {S₀ : CobordantSequence sB DB f DW i X fX DX act s₀}
    {l₀ : Fin i → Label}
    -- the step number `i` of `σ`: the centre `K^{1/d}`, the blow-up `σ : X₁ ⟶ X`, the
    -- exceptional coordinate `s`
    {K : X.IdealSheafData} {d : ℕ} {hK : IsToroidalCentre sB DB fX DX K d}
    {comap_K : K.comap act.smul.left = K.comap (snd _ (Over.mk (fX ≫ sB))).left}
    {comap_J : ∀ e : ℤ,
      (weightedSectionIdeal K d e).comap act.smul.left =
        (weightedSectionIdeal K d e).comap (snd _ (Over.mk (fX ≫ sB))).left}
    {X₁ : Scheme.{u}} {σ : X₁ ⟶ X} {s : Γ(X₁, ⊤)}
    {act₁ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (i + 1)).X
      (Over.mk ((σ ≫ fX) ≫ sB))}
    {hCB : ∃ _ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ fX ≫ sB)),
      ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := Over.mk (σ ≫ fX ≫ sB)) =
        (lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ _) ≫ act₁.smul ∧
      IsCobordantBlowup (fX ≫ sB) K d σ s}
    {smul_σ : act₁.smul.left ≫ σ =
      ((fst _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ Over.homMk σ) ≫ act.smul).left}
    {smul_s : act₁.smul.left.appTop s =
      (fst _ _ ≫ snd _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd _ (Over.mk ((σ ≫ fX) ≫ sB))).left.appTop s}
    {hX₁ : IsLogSmoothOver sB DB (σ ≫ fX)
      (DX.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical}
    {hact₁ : IsLogAction (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (i + 1)).X sB
        (σ ≫ fX)
      (DX.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical}
    -- the first `i` steps `(S'₀, l'₀)` of `σ'`, with last stage `X' = W'_i`
    {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
    {act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X
      (Over.mk (fX' ≫ sB))}
    {s'₀ : Fin i → Γ(X', ⊤)} {S'₀ : CobordantSequence sB DB f DW i X' fX' DX' act' s'₀}
    {l'₀ : Fin i → Label}
    -- the step number `i` of `σ'`: the centre `K'^{1/d'}`, the blow-up `σ' : X₁' ⟶ X'`, the
    -- exceptional coordinate `s'`
    {K' : X'.IdealSheafData} {d' : ℕ} {hK' : IsToroidalCentre sB DB fX' DX' K' d'}
    {comap_K' : K'.comap act'.smul.left = K'.comap (snd _ (Over.mk (fX' ≫ sB))).left}
    {comap_J' : ∀ e : ℤ,
      (weightedSectionIdeal K' d' e).comap act'.smul.left =
        (weightedSectionIdeal K' d' e).comap (snd _ (Over.mk (fX' ≫ sB))).left}
    {X₁' : Scheme.{u}} {σ' : X₁' ⟶ X'} {s' : Γ(X₁', ⊤)}
    {act₁' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (i + 1)).X
      (Over.mk ((σ' ≫ fX') ≫ sB))}
    {hCB' : ∃ _ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ fX' ≫ sB)),
      ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := Over.mk (σ' ≫ fX' ≫ sB)) =
        (lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ _) ≫ act₁'.smul ∧
      IsCobordantBlowup (fX' ≫ sB) K' d' σ' s'}
    {smul_σ' : act₁'.smul.left ≫ σ' =
      ((fst _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ Over.homMk σ') ≫ act'.smul).left}
    {smul_s' : act₁'.smul.left.appTop s' =
      (fst _ _ ≫ snd _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd _ (Over.mk ((σ' ≫ fX') ≫ sB))).left.appTop s'}
    {hX₁' : IsLogSmoothOver sB DB (σ' ≫ fX')
      (DX'.comap σ' ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s'})).radical}
    {hact₁' : IsLogAction (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (i + 1)).X sB
        (σ' ≫ fX')
      (DX'.comap σ' ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s'})).radical}
    -- the common label `μ = λ_i = λ'_i`
    (μ : Label)
    -- the first `i` steps of `(S'₀, l'₀)` are equal to those of `(S₀, l₀)` through `φ`
    (φ : X' ⟶ X)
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
      S₀ l₀ i X' fX' DX' act' s'₀ S'₀ l'₀ φ)
    -- `φ^* J_e(K, d) = J_e(K', d')` for all `e`
    (hJ : ∀ e : ℤ, (weightedSectionIdeal K d e).comap φ = weightedSectionIdeal K' d' e)
    -- the family of morphisms `g j : Y j ⟶ W`
    {ι : Type*} {Y : ι → Scheme.{u}} (g : ∀ j, Y j ⟶ W)
    -- along every `g j`, the index `i` is kept for `S₀` iff it is kept for `S'₀`
    (hkept : ∀ j {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
      {actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
        (Over.mk (fZ ≫ sB))}
      {t : Fin m → Γ(Z, ⊤)}
      (τ : CobordantSequence sB DB (g j ≫ f) (DW.comap (g j)).radical m Z fZ DZ actZ t)
      (lτ : Fin m → Label) (h : Z ⟶ X)
      {m' : ℕ} {Z' : Scheme.{u}} {fZ' : Z' ⟶ B} {DZ' : Z'.IdealSheafData}
      {actZ' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m').X
        (Over.mk (fZ' ≫ sB))}
      {t' : Fin m' → Γ(Z', ⊤)}
      (τ' : CobordantSequence sB DB (g j ≫ f) (DW.comap (g j)).radical m' Z' fZ' DZ' actZ' t')
      (lτ' : Fin m' → Label) (h' : Z' ⟶ X'),
      S₀.IsReducedPullback (g j) l₀ τ lτ h → S'₀.IsReducedPullback (g j) l'₀ τ' lτ' h' →
        (K.comap h = ⊤ ↔ K'.comap h' = ⊤))
    -- along every `g j`, `h_i ψ = φ h'_i` for the identifications `ψ` of the `i`-th stages
    (hcomp : ∀ j {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
      {actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
        (Over.mk (fZ ≫ sB))}
      {t : Fin m → Γ(Z, ⊤)}
      (τ : CobordantSequence sB DB (g j ≫ f) (DW.comap (g j)).radical m Z fZ DZ actZ t)
      (lτ : Fin m → Label) (h : Z ⟶ X)
      {m' : ℕ} {Z' : Scheme.{u}} {fZ' : Z' ⟶ B} {DZ' : Z'.IdealSheafData}
      {actZ' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m').X
        (Over.mk (fZ' ≫ sB))}
      {t' : Fin m' → Γ(Z', ⊤)}
      (τ' : CobordantSequence sB DB (g j ≫ f) (DW.comap (g j)).radical m' Z' fZ' DZ' actZ' t')
      (lτ' : Fin m' → Label) (h' : Z' ⟶ X') (ψ : Z' ⟶ Z),
      S₀.IsReducedPullback (g j) l₀ τ lτ h → S'₀.IsReducedPullback (g j) l'₀ τ' lτ' h' →
      -- `(τ', lτ')` is equal to `(τ, lτ)` through `ψ`
      CobordantSequence.rec
        (motive := fun n₁ X₁ _ _ _ _ _ ↦ (Fin n₁ → Label) →
          ∀ (n₂ : ℕ) (X₂ : Scheme.{u}) (fX₂ : X₂ ⟶ B) (DX₂ : X₂.IdealSheafData)
            (act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
              (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
              (Over.mk (fX₂ ≫ sB)))
            (t₂ : Fin n₂ → Γ(X₂, ⊤)),
            CobordantSequence sB DB (g j ≫ f) (DW.comap (g j)).radical n₂ X₂ fX₂ DX₂ act₂ t₂ →
              (Fin n₂ → Label) → (X₂ ⟶ X₁) → Prop)
        (fun _ _ _ _ _ _ _ _ S₂ _ φ ↦
          CobordantSequence.rec (motive := fun _ X₂ _ _ _ _ _ ↦ (X₂ ⟶ Y j) → Prop)
            (fun _ φ ↦ φ = 𝟙 (Y j))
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
        τ lτ m' Z' fZ' DZ' actZ' t' τ' lτ' ψ →
      ψ ≫ h = h' ≫ φ) :
    ∃ φ₁ : X₁' ⟶ X₁,
      IsIso φ₁ ∧ φ₁ ≫ σ = σ' ≫ φ ∧ φ₁.appTop s = s' ∧
      -- the first `i + 1` steps of `σ'` are equal to those of `σ` through `φ₁`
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
        (.snoc S₀ K d hK comap_K comap_J σ s act₁ hCB smul_σ smul_s hX₁ hact₁)
        (Fin.snoc (α := fun _ ↦ Label) l₀ μ) (i + 1) X₁' (σ' ≫ fX')
        (DX'.comap σ' ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s'})).radical act₁'
        (Fin.snoc (α := fun _ ↦ Γ(X₁', ⊤)) (fun j ↦ σ'.appTop (s'₀ j)) s')
        (.snoc S'₀ K' d' hK' comap_K' comap_J' σ' s' act₁' hCB' smul_σ' smul_s' hX₁' hact₁')
        (Fin.snoc (α := fun _ ↦ Label) l'₀ μ) φ₁ ∧
      -- along every `g j`, `h_{i+1} ψ₁ = φ₁ h'_{i+1}` for the identifications `ψ₁` of the
      -- `(i+1)`-th stages
      ∀ j {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
        {actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fZ ≫ sB))}
        {t : Fin m → Γ(Z, ⊤)}
        (τ : CobordantSequence sB DB (g j ≫ f) (DW.comap (g j)).radical m Z fZ DZ actZ t)
        (lτ : Fin m → Label) (h₁ : Z ⟶ X₁)
        {m' : ℕ} {Z' : Scheme.{u}} {fZ' : Z' ⟶ B} {DZ' : Z'.IdealSheafData}
        {actZ' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m').X
          (Over.mk (fZ' ≫ sB))}
        {t' : Fin m' → Γ(Z', ⊤)}
        (τ' : CobordantSequence sB DB (g j ≫ f) (DW.comap (g j)).radical m' Z' fZ' DZ' actZ' t')
        (lτ' : Fin m' → Label) (h₁' : Z' ⟶ X₁') (ψ₁ : Z' ⟶ Z),
        (CobordantSequence.snoc S₀ K d hK comap_K comap_J σ s act₁ hCB smul_σ smul_s hX₁
          hact₁).IsReducedPullback (g j) (Fin.snoc (α := fun _ ↦ Label) l₀ μ) τ lτ h₁ →
        (CobordantSequence.snoc S'₀ K' d' hK' comap_K' comap_J' σ' s' act₁' hCB' smul_σ'
          smul_s' hX₁' hact₁').IsReducedPullback (g j) (Fin.snoc (α := fun _ ↦ Label) l'₀ μ)
          τ' lτ' h₁' →
        -- `(τ', lτ')` is equal to `(τ, lτ)` through `ψ₁`
        CobordantSequence.rec
          (motive := fun n₁ X₁ _ _ _ _ _ ↦ (Fin n₁ → Label) →
            ∀ (n₂ : ℕ) (X₂ : Scheme.{u}) (fX₂ : X₂ ⟶ B) (DX₂ : X₂.IdealSheafData)
              (act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
                (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
                (Over.mk (fX₂ ≫ sB)))
              (t₂ : Fin n₂ → Γ(X₂, ⊤)),
              CobordantSequence sB DB (g j ≫ f) (DW.comap (g j)).radical n₂ X₂ fX₂ DX₂ act₂ t₂ →
                (Fin n₂ → Label) → (X₂ ⟶ X₁) → Prop)
          (fun _ _ _ _ _ _ _ _ S₂ _ φ ↦
            CobordantSequence.rec (motive := fun _ X₂ _ _ _ _ _ ↦ (X₂ ⟶ Y j) → Prop)
              (fun _ φ ↦ φ = 𝟙 (Y j))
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
          τ lτ m' Z' fZ' DZ' actZ' t' τ' lτ' ψ₁ →
        ψ₁ ≫ h₁ = h₁' ≫ φ₁ := by
  obtain ⟨inst₁, -, hb⟩ := id hCB
  obtain ⟨inst₁', -, hb'⟩ := id hCB'
  haveI : IsIso φ := ReducedPullbackUnique.EqRel.isIso S₀ S'₀ hφ
  have key := (isCobordantBlowup_iff_of_weightedSectionIdeal_eq (K := K') (K' := K') (d := d')
    (d' := d') (fun _ => rfl)).2.2.2 (fX' ≫ sB) (fX ≫ sB) K d σ' s' σ s φ hK'.pos hJ hb' hb
  obtain ⟨φ₁, ⟨hc₁, hs₁⟩, -⟩ := key.1
  have hφ₁ : IsIso φ₁ := key.2 φ₁ hc₁ hs₁
  refine ⟨φ₁, hφ₁, hc₁, hs₁, ⟨by simp, φ, ?_, hJ, hφ₁, hc₁, hs₁⟩, ?_⟩
  · rw [Fin.init_snoc, Fin.init_snoc]; exact hφ
  intro j m Z fZ DZ actZ t τ lτ h₁ m' Z' fZ' DZ' actZ' t' τ' lτ' h₁' ψ₁ H₁ H₁' hψ
  have L := LocalEqAux.lastStep_of_isReducedPullback H₁
  have L' := LocalEqAux.lastStep_of_isReducedPullback H₁'
  clear H₁ H₁'
  rcases L with ⟨h₀, H₀, hK0, hc0, hs0⟩ | L
  · rcases L' with ⟨h₀', H₀', hK0', hc0', hs0'⟩ | L'
    · have e := hcomp j τ lτ h₀ τ' lτ' h₀' ψ₁ (by simpa using H₀) (by simpa using H₀') hψ
      refine ReducedPullbackUnique.blowup_map_unique_one hb ?_ ?_ ?_
      · rw [Category.assoc, hc0, Category.assoc, hc₁, ← Category.assoc, hc0', e]
      · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hs0, map_one]
      · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hs₁, hs0']
    · cases τ' with
      | nil => exact L'.elim
      | snoc τ₀' =>
        obtain ⟨h₀', H₀', hK0', -⟩ := L'
        exact absurd ((hkept j τ lτ h₀ τ₀' (Fin.init lτ') h₀' (by simpa using H₀)
          (by simpa using H₀')).1 hK0) hK0'
  · cases τ with
    | nil => exact L.elim
    | snoc τ₀ Kτ dτ hKτ cKτ cJτ σY sY actY hCBY hσY hsY hXY hactY =>
      obtain ⟨h₀, H₀, hK0, -, -, -, hc0, hs0⟩ := L
      rcases L' with ⟨h₀', H₀', hK0', hc0', hs0'⟩ | L'
      · exact absurd ((hkept j τ₀ (Fin.init lτ) h₀ τ' lτ' h₀' (by simpa using H₀)
          (by simpa using H₀')).2 hK0') hK0
      · cases τ' with
        | nil => exact L'.elim
        | snoc τ₀' Kτ' dτ' hKτ' cKτ' cJτ' σY' sY' actY' hCBY' hσY' hsY' hXY' hactY' =>
          obtain ⟨h₀', H₀', hK0', -, -, -, hc0', hs0'⟩ := L'
          obtain ⟨-, ψ₀, hψ₀, -, -, hψc, hψs⟩ := hψ
          have e := hcomp j τ₀ (Fin.init lτ) h₀ τ₀' (Fin.init lτ') h₀' ψ₀
            (by simpa using H₀) (by simpa using H₀') hψ₀
          obtain ⟨instY', -, hbY'⟩ := id hCBY'
          refine LocalEqAux.hom_ext_of_blowup hb hbY' ?_ ?_ ?_
          · rw [Category.assoc, hc0, ← Category.assoc, hψc, Category.assoc, e, Category.assoc,
              hc₁, ← Category.assoc h₁', hc0', Category.assoc]
          · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hs0, hψs]
          · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hs₁, hs0']

end MMP

end
