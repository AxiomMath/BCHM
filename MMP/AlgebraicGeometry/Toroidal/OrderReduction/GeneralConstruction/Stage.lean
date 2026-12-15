module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Functor.Defs
public import MMP.AlgebraicGeometry.Toroidal.Saturation.Balanced
public import MMP.AlgebraicGeometry.Toroidal.Saturation.LogClean
public import MMP.AlgebraicGeometry.Toroidal.Action.TorusAction
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.TorusStable.CleanPart
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.OrderReduction
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.BalancedTransform
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.AdmissibleCleanPart
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.CleaningLogClean
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.WeightedMonomialPartAdmissible
public import MMP.AlgebraicGeometry.Toroidal.Saturation.DifferentialLeMonomialSaturation
public import MMP.AlgebraicGeometry.Toroidal.Saturation.LogCleanPullback
public import MMP.AlgebraicGeometry.Toroidal.Saturation.LogCleanSaturationPullback
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.SmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.ExceptionalDivisibility
public import MMP.AlgebraicGeometry.Normalization.BlowupActionLiftAux
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.Descent.OrderReduction
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.Exists
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.OrderReduction
import all MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.TransformPullback

/-!
# Stages of `generalConstruction`

Let `𝓜'` be a logarithmic order reduction functor (`IsLogOrderReductionFunctor`), let `(W, D_W, f)`
be a log smooth `B`-scheme and `(ℐ, a)` a marked ideal on `W` with `a ≥ 1` and `ℐ` logarithmically
clean (`IsLogClean`). Consider a stage `(W_k, T_k)` of the construction `generalConstruction`
attached to `𝓜'` and `(W, ℐ, a)`, obtained from the first stage by appending blocks
`τ_0, …, τ_{k-1}` which are all sequences, and let `ℐ_k` be its running transform. Then `ℐ_k` is
balanced (`IsBalanced`) and `T_k`-stable: `act* ℐ_k · 𝒪 = pr* ℐ_k · 𝒪` for the action
`act : T_k × W_k ⟶ W_k` and the projection `pr`.

The proof is by induction on `k`. The first stage is `W` or the cobordant blow-up of the weighted
monomial part `𝒲(ℐ, a)`; the transform there is clean, hence balanced with trivial monomial
saturation, and it is `T_0`-stable, being the pullback of `ℐ` along an invariant map divided by a
power of a semi-invariant exceptional coordinate. If `ℐ_k` is balanced and `T_k`-stable, its clean
part is `T_k`-stable and has maximal order with marking `b_k`; the block `τ_k` is then an order
reduction of `(ℐ_k^cln, b_k)`, the concatenation is a cobordant sequence, and `ℐ_{k+1}` is balanced
and `T_{k+1}`-stable.

## Main results

* `IsLogOrderReductionFunctor.isBalanced_transform_of_generalConstructionStage`: the running
  transform at a stage of the general construction is a balanced, torus-stable ideal.

## Implementation notes

* A stage is described as in `generalConstruction`: a chain `σ 0, …, σ k` of labelled cobordant
  sequences on `W`, where `σ 0` is `W` or the cobordant blow-up of `𝒲(ℐ, a)` and, for `i < k`, the
  maximum `b_i` of the logarithmic order of the clean part of `ℐ_i` is a natural number `≥ a`, the
  equivariant value `τ_i = 𝓜'^{T_i}(W_i, ℐ_i^cln, b_i)` is a sequence, and `σ (i + 1)` is `σ i`
  followed by `τ_i` with labels `(b_i, λ)`. The relations "`σ` is one blow-up after `(S, l)`" and
  "`σ` is `(S₁, l₁)` followed by `τ`", with the equality of labelled sequences they rest on, are
  those of `generalConstruction`, written out as `let`-bound definitions in the statement.
* The construction requires `ℐ_i` to be balanced at every stage `i < k` it passes; since this is
  part of the conclusion, it is not a hypothesis. Likewise the bounds `n ≥ 0` on the relative
  logarithmic dimension and the SNC condition on the base are not used, and are omitted.
* `T_k`-stability of an ideal sheaf `𝒥` on the stage is `𝒥.comap act = 𝒥.comap pr`, as in
  `IsLogAction`.
* Abramovich, Temkin and Włodarczyk work over `ℂ`; here the base field is algebraically closed of
  characteristic zero.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §7.3.4
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

section GeneralStageAux

open Limits

/-- The torus `T_n = 𝔾ₘⁿ` of a cobordant sequence of length `n`. -/
private noncomputable abbrev GSTor (k : Type u) [Field k] (n : ℕ) : Mon (Over (Spec (.of k))) :=
  Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
    (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n

/-- The transform of any ideal along an admissible cobordant sequence is stable under the torus of
its last stage. -/
private theorem gs_stable {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s)
    {I : W.IdealSheafData} {a : ℕ} (hA : StepsAdm S I a) :
    (S.transform I a).comap act.smul.left =
      (S.transform I a).comap (snd (GSTor k n).X (Over.mk (fX ≫ sB))).left := by
  induction S with
  | nil hW =>
    show I.comap (λ_ (Over.mk (f ≫ sB))).hom.left =
      I.comap (snd (𝟙_ (Over (Spec (.of k)))) (Over.mk (f ≫ sB))).left
    rw [leftUnitor_hom]
  | @snoc n X fX DX act s₀ S K d hK cK cW X' σ s act' icb sc ss hX' hact' ih =>
    obtain ⟨hA₀, hadm⟩ := hA
    obtain ⟨inst, -, hσ⟩ := icb
    have ih' := ih hA₀
    have hD := MarkedIdeal.isEffectiveCartierDivisor_exceptional hσ a
    have hle := hσ.comap_le_ofIdealTop_span_pow hadm
    letI : GrpObj (GSTor k (n + 1)).X := torusGrp k (n + 1)
    haveI : Smooth (GSTor k (n + 1)).X.hom := smooth_torusMon k (n + 1)
    letI := act'
    haveI hsnd : Smooth (snd (GSTor k (n + 1)).X (Over.mk ((σ ≫ fX) ≫ sB))).left :=
      Helpers_lem_tzn1_qt_normalized_blowup_action.smooth_snd_left_aux _ _
    haveI hshear := Helpers_lem_tzn1_qt_normalized_blowup_action.isIso_lift_fst_smul_aux
      (GSTor k (n + 1)).X (Over.mk ((σ ≫ fX) ≫ sB))
    haveI hshearL : IsIso (lift (fst (GSTor k (n + 1)).X (Over.mk ((σ ≫ fX) ≫ sB)))
        (ModObj.smul (M := (GSTor k (n + 1)).X) (X := Over.mk ((σ ≫ fX) ≫ sB)))).left :=
      (Over.forget (Spec (.of k))).map_isIso (lift (fst (GSTor k (n + 1)).X
        (Over.mk ((σ ≫ fX) ≫ sB))) (ModObj.smul (M := (GSTor k (n + 1)).X)
        (X := Over.mk ((σ ≫ fX) ≫ sB))))
    have hsmul_eq : (ModObj.smul (M := (GSTor k (n + 1)).X) (X := Over.mk ((σ ≫ fX) ≫ sB))).left =
        (lift (fst (GSTor k (n + 1)).X (Over.mk ((σ ≫ fX) ≫ sB)))
          (ModObj.smul (M := (GSTor k (n + 1)).X) (X := Over.mk ((σ ≫ fX) ≫ sB)))).left ≫
          (snd (GSTor k (n + 1)).X (Over.mk ((σ ≫ fX) ≫ sB))).left := by
      rw [← Over.comp_left, lift_snd]
    haveI hsmul : Smooth (ModObj.smul (M := (GSTor k (n + 1)).X)
        (X := Over.mk ((σ ≫ fX) ≫ sB))).left := by
      rw [hsmul_eq]
      infer_instance
    have hcF := Stacks.Divisors.isPullbackDefined_of_flat
      (ModObj.smul (M := (GSTor k (n + 1)).X) (X := Over.mk ((σ ≫ fX) ≫ sB))).left _ hD
    have hcF' := Stacks.Divisors.isPullbackDefined_of_flat
      (snd (GSTor k (n + 1)).X (Over.mk ((σ ≫ fX) ≫ sB))).left _ hD
    have e1 : ((S.transform I a).comap σ).comap
        (ModObj.smul (M := (GSTor k (n + 1)).X) (X := Over.mk ((σ ≫ fX) ≫ sB))).left =
        ((S.transform I a).comap σ).comap
          (snd (GSTor k (n + 1)).X (Over.mk ((σ ≫ fX) ≫ sB))).left := by
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, sc,
        Over.comp_left, Scheme.IdealSheafData.comap_comp, ih', ← Scheme.IdealSheafData.comap_comp]
      congr 1
      rw [← Over.comp_left]
      simp
    obtain ⟨u, hu, hss⟩ : ∃ u, IsUnit u ∧
        (ConcreteCategory.hom (Scheme.Hom.appTop (ModObj.smul (M := (GSTor k (n + 1)).X)
          (X := Over.mk ((σ ≫ fX) ≫ sB))).left)) s = u *
        (ConcreteCategory.hom (Scheme.Hom.appTop
          (snd (GSTor k (n + 1)).X (Over.mk ((σ ≫ fX) ≫ sB))).left)) s :=
      ⟨_, ((isUnit_T (R := k) (-1)).map _).map _, ss⟩
    have e2 : (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ a})).comap
        (ModObj.smul (M := (GSTor k (n + 1)).X) (X := Over.mk ((σ ≫ fX) ≫ sB))).left =
        (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ a})).comap
          (snd (GSTor k (n + 1)).X (Over.mk ((σ ≫ fX) ≫ sB))).left := by
      rw [MarkedIdeal.comap_ofIdealTop_span_pow, MarkedIdeal.comap_ofIdealTop_span_pow, hss,
        mul_pow, Ideal.span_singleton_mul_left_unit (hu.pow a)]
      rfl
    show (cobordantControlledTransform σ s (S.transform I a) a).comap
        (ModObj.smul (M := (GSTor k (n + 1)).X) (X := Over.mk ((σ ≫ fX) ≫ sB))).left =
      (cobordantControlledTransform σ s (S.transform I a) a).comap
        (snd (GSTor k (n + 1)).X (Over.mk ((σ ≫ fX) ≫ sB))).left
    rw [← MarkedIdeal.idealColon_comap _ hD hcF hle, ← MarkedIdeal.idealColon_comap _ hD hcF' hle,
      e1, e2]

variable {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
  {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}

/-- Equality of the labelled sequences `(S₁, l₁)` and `(S₂, l₂)` on `W`, through the identification
`φ` of their last stages. -/
private def GSLEq {n₁ : ℕ} {X₁ : Scheme.{u}} {fX₁ : X₁ ⟶ B} {DX₁ : X₁.IdealSheafData}
    {act₁ : ModObj (GSTor k n₁).X (Over.mk (fX₁ ≫ sB))} {t₁ : Fin n₁ → Γ(X₁, ⊤)}
    (S₁ : CobordantSequence sB DB f DW n₁ X₁ fX₁ DX₁ act₁ t₁) (l₁ : Fin n₁ → Label)
    {n₂ : ℕ} {X₂ : Scheme.{u}} {fX₂ : X₂ ⟶ B} {DX₂ : X₂.IdealSheafData}
    {act₂ : ModObj (GSTor k n₂).X (Over.mk (fX₂ ≫ sB))} {t₂ : Fin n₂ → Γ(X₂, ⊤)}
    (S₂ : CobordantSequence sB DB f DW n₂ X₂ fX₂ DX₂ act₂ t₂) (l₂ : Fin n₂ → Label)
    (φ : X₂ ⟶ X₁) : Prop :=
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
    S₁ l₁ n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ

/-- `S'` is `(S₁, l₁)` followed by the block `(τ, lτ)` on its last stage, each label `λ` of `τ`
being replaced by `(b, λ)`, through the identification `φ` of the last stages. -/
private def GSCat {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (GSTor k m).X (Over.mk (fX ≫ sB))} {t : Fin m → Γ(X, ⊤)}
    (S₁ : CobordantSequence sB DB f DW m X fX DX act t) (l₁ : Fin m → Label) (b : ℕ)
    {j : ℕ} {Xτ : Scheme.{u}} {fXτ : Xτ ⟶ B} {DXτ : Xτ.IdealSheafData}
    {actτ : ModObj (GSTor k j).X (Over.mk (fXτ ≫ sB))} {tτ : Fin j → Γ(Xτ, ⊤)}
    (τ : CobordantSequence sB DB fX DX j Xτ fXτ DXτ actτ tτ) (lτ : Fin j → Label)
    {n' : ℕ} {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
    {act' : ModObj (GSTor k n').X (Over.mk (fX' ≫ sB))} {t' : Fin n' → Γ(X', ⊤)}
    (S' : CobordantSequence sB DB f DW n' X' fX' DX' act' t') (l' : Fin n' → Label)
    (φ : X' ⟶ Xτ) : Prop :=
  CobordantSequence.rec
    (motive := fun j Xτ _ _ _ _ _ ↦ (Fin j → Label) →
      ∀ (n' : ℕ) (X' : Scheme.{u}) (fX' : X' ⟶ B) (DX' : X'.IdealSheafData)
        (act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n').X
          (Over.mk (fX' ≫ sB)))
        (t' : Fin n' → Γ(X', ⊤)),
        CobordantSequence sB DB f DW n' X' fX' DX' act' t' → (Fin n' → Label) →
          (X' ⟶ Xτ) → Prop)
    (fun _ _ _ _ _ _ _ _ S' l' φ ↦ GSLEq S₁ l₁ S' l' φ)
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
    τ lτ n' X' fX' DX' act' t' S' l' φ

/-- If `S₁` is admissible and `S₂` equals it through `φ`, then `S₂` is admissible and its running
transforms are the pullbacks along `φ` of those of `S₁`. -/
private theorem gs_leq_transform
    {n₁ : ℕ} {X₁ : Scheme.{u}} {fX₁ : X₁ ⟶ B} {DX₁ : X₁.IdealSheafData}
    {act₁ : ModObj (GSTor k n₁).X (Over.mk (fX₁ ≫ sB))} {t₁ : Fin n₁ → Γ(X₁, ⊤)}
    (S₁ : CobordantSequence sB DB f DW n₁ X₁ fX₁ DX₁ act₁ t₁) (l₁ : Fin n₁ → Label)
    {n₂ : ℕ} {X₂ : Scheme.{u}} {fX₂ : X₂ ⟶ B} {DX₂ : X₂.IdealSheafData}
    {act₂ : ModObj (GSTor k n₂).X (Over.mk (fX₂ ≫ sB))} {t₂ : Fin n₂ → Γ(X₂, ⊤)}
    (S₂ : CobordantSequence sB DB f DW n₂ X₂ fX₂ DX₂ act₂ t₂) (l₂ : Fin n₂ → Label)
    (φ : X₂ ⟶ X₁) (hφ : GSLEq S₁ l₁ S₂ l₂ φ) {I : W.IdealSheafData} {a : ℕ}
    (hA : StepsAdm S₁ I a) :
    StepsAdm S₂ I a ∧ S₂.transform I a = (S₁.transform I a).comap φ := by
  induction S₁ generalizing n₂ X₂ fX₂ DX₂ act₂ t₂ l₂ with
  | nil hW =>
    cases S₂ with
    | nil hW' =>
      have h : φ = 𝟙 W := hφ
      subst h
      exact ⟨trivial, (Scheme.IdealSheafData.comap_id _).symm⟩
    | snoc => exact hφ.elim
  | snoc S₀ K₁ d₁ hK comapK compW σ₁ s₁ act' hcb smulσ smuls hX hact ih =>
    cases S₂ with
    | nil hW' => exact hφ.elim
    | snoc S₂₀ K₂ d₂ hK₂ comapK₂ compW₂ σ₂ s₂ act'₂ hcb₂ smulσ₂ smuls₂ hX₂ hact₂ =>
      obtain ⟨hl, φ₀, h0, hws, hiso, hcomm, happ⟩ := hφ
      obtain ⟨hA₀, hadm₁⟩ := hA
      obtain ⟨hS₀, E₀⟩ := ih (Fin.init l₁) S₂₀ (Fin.init l₂) φ₀ h0 hA₀
      have hadm₂ : IsAdmissibleFor K₂ d₂ (S₂₀.transform I a) a := by
        change S₂₀.transform I a ≤ weightedSectionIdeal K₂ d₂ a
        rw [E₀, ← hws a]
        exact Scheme.IdealSheafData.comap_mono φ₀ hadm₁
      refine ⟨⟨hS₀, hadm₂⟩, ?_⟩
      obtain ⟨_, -, hσ₁⟩ := hcb
      obtain ⟨_, -, hσ₂⟩ := hcb₂
      have hD := MarkedIdeal.isEffectiveCartierDivisor_exceptional hσ₁ a
      have hle := hσ₁.comap_le_ofIdealTop_span_pow hadm₁
      have hY := MarkedIdeal.isEffectiveCartierDivisor_exceptional hσ₂ a
      show cobordantControlledTransform σ₂ s₂ (S₂₀.transform I a) a =
        (cobordantControlledTransform σ₁ s₁ (S₀.transform I a) a).comap φ
      rw [E₀]
      exact MarkedIdeal.comap_cobordantControlledTransform_of_appTop_eq σ₁ s₁ _ a hD hle σ₂ s₂
        hY φ₀ φ hcomm happ

/-- If `S'` is `S₁` followed by the admissible block `τ` through `φ`, then `φ` is an isomorphism
matching the structure morphisms and boundaries, `S'` is admissible, and its running transform is
the pullback along `φ` of the transform of `τ` on the transform of `S₁`. -/
private theorem gs_cat_core [CharZero k]
    {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (GSTor k m).X (Over.mk (fX ≫ sB))} {t : Fin m → Γ(X, ⊤)}
    (S₁ : CobordantSequence sB DB f DW m X fX DX act t) (l₁ : Fin m → Label) (b : ℕ)
    {j : ℕ} {Xτ : Scheme.{u}} {fXτ : Xτ ⟶ B} {DXτ : Xτ.IdealSheafData}
    {actτ : ModObj (GSTor k j).X (Over.mk (fXτ ≫ sB))} {tτ : Fin j → Γ(Xτ, ⊤)}
    (τ : CobordantSequence sB DB fX DX j Xτ fXτ DXτ actτ tτ) (lτ : Fin j → Label)
    {n' : ℕ} {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
    {act' : ModObj (GSTor k n').X (Over.mk (fX' ≫ sB))} {t' : Fin n' → Γ(X', ⊤)}
    (S' : CobordantSequence sB DB f DW n' X' fX' DX' act' t') (l' : Fin n' → Label)
    (φ : X' ⟶ Xτ) (hφ : GSCat S₁ l₁ b τ lτ S' l' φ) {I : W.IdealSheafData} {a : ℕ}
    (hA : StepsAdm S₁ I a) (hAτ : StepsAdm τ (S₁.transform I a) a) :
    IsIso φ ∧ φ ≫ fXτ = fX' ∧ (DXτ.comap φ).radical = DX' ∧ StepsAdm S' I a ∧
      S'.transform I a = (τ.transform (S₁.transform I a) a).comap φ := by
  induction τ generalizing n' X' fX' DX' act' t' l' with
  | nil hW =>
    have h : GSLEq S₁ l₁ S' l' φ := hφ
    obtain ⟨hiso, hf, hD, -⟩ := eqor_core S₁ l₁ S' l' φ h
    obtain ⟨h1, h2⟩ := gs_leq_transform S₁ l₁ S' l' φ h hA
    exact ⟨hiso, hf, hD, h1, h2⟩
  | snoc τ₀ K d hK cK cW στ sτ actτ' hcb smulσ smuls hX hact ih =>
    cases S' with
    | nil hW' => exact hφ.elim
    | snoc S'₀ K' d' hK' cK' cW' σ' s' act'' hcb' smulσ' smuls' hX' hact' =>
      obtain ⟨hl, φ₀, h0, hws, hiso, hcomm, happ⟩ := hφ
      obtain ⟨hA₀, hadm⟩ := hAτ
      obtain ⟨hiso₀, hf₀, hD₀, hS₀, E₀⟩ := ih (Fin.init lτ) S'₀ (Fin.init l') φ₀ h0 hA₀
      haveI := hiso₀
      haveI := hiso
      refine ⟨hiso, ?_, ?_, ?_⟩
      · rw [← Category.assoc, hcomm, Category.assoc, hf₀]
      · rw [Helpers_lem_tzn1_al_centre_descends_torus_reduction.comap_rad_of_isIso,
          Helpers_lem_tzn1_al_centre_descends_torus_reduction.rad_rad,
          Helpers_lem_tzn1_qt_model_torific_reduction.comap_inf_of_isIso,
          ← Scheme.IdealSheafData.comap_comp,
          Helpers_lem_tzn1_cb_restricted_adapted_chart.comap_ofIdealTop_span_image',
          Set.image_singleton, happ, hcomm, Scheme.IdealSheafData.comap_comp,
          Scheme.IdealSheafData.radical_inf, Scheme.IdealSheafData.radical_inf, ← hD₀,
          Helpers_lem_tzn1_al_centre_descends_torus_reduction.rad_comap_rad]
      · have hadm' : IsAdmissibleFor K' d' (S'₀.transform I a) a := by
          change S'₀.transform I a ≤ weightedSectionIdeal K' d' a
          rw [E₀, ← hws a]
          exact Scheme.IdealSheafData.comap_mono φ₀ hadm
        refine ⟨⟨hS₀, hadm'⟩, ?_⟩
        obtain ⟨_, -, hσ₁⟩ := hcb
        obtain ⟨_, -, hσ₂⟩ := hcb'
        have hD := MarkedIdeal.isEffectiveCartierDivisor_exceptional hσ₁ a
        have hle := hσ₁.comap_le_ofIdealTop_span_pow hadm
        have hY := MarkedIdeal.isEffectiveCartierDivisor_exceptional hσ₂ a
        show cobordantControlledTransform σ' s' (S'₀.transform I a) a =
          (cobordantControlledTransform στ sτ (τ₀.transform (S₁.transform I a) a) a).comap φ
        rw [E₀]
        exact MarkedIdeal.comap_cobordantControlledTransform_of_appTop_eq στ sτ _ a hD hle σ' s'
          hY φ₀ φ hcomm happ

/-- Balancedness is transported along an isomorphism of log smooth `B`-schemes. -/
private theorem gs_isBalanced_comap [IsAlgClosed k] [CharZero k]
    {X Y : Scheme.{u}} {fY : Y ⟶ B} {DY : Y.IdealSheafData}
    (hY : IsLogSmoothOver sB DB fY DY) (φ : X ⟶ Y) [IsIso φ] {J : Y.IdealSheafData}
    (hJ : IsBalanced sB DB fY DY J) {fX : X ⟶ B} {DX : X.IdealSheafData}
    (hf : φ ≫ fY = fX) (hD : (DY.comap φ).radical = DX) :
    IsBalanced sB DB fX DX (J.comap φ) := by
  subst hf hD
  have hg := IsTestMorphism.of_smooth (sB := sB) (DB := DB) (f := fY) (DW := DY) φ
  obtain ⟨h1, h2, h3⟩ := hJ
  refine ⟨hg.isLogClean_comap hY h1, ?_, ?_⟩
  · rw [hg.monomialSaturation_comap hY h1]
    exact h2.comap_of_smooth φ
  · rw [hg.monomialSaturation_comap hY h1]
    exact Stacks.Divisors.isPullbackDefined_of_flat φ _ h3

/-- A clean ideal on a log smooth `B`-scheme is balanced. -/
private theorem gs_isBalanced_of_isClean [IsAlgClosed k] [CharZero k]
    {Y : Scheme.{u}} {fY : Y ⟶ B} {DY : Y.IdealSheafData}
    (hY : IsLogSmoothOver sB DB fY DY) {J : Y.IdealSheafData} (hJ : IsClean fY DY J) :
    IsBalanced sB DB fY DY J := by
  have h1 : logDifferentialSaturation fY DY J = ⊤ := hJ
  have h2 : monomialSaturation sB fY DY J = ⊤ :=
    top_unique (h1 ▸ logDifferentialSaturation_le_monomialSaturation sB fY DY J)
  refine ⟨h1.trans h2.symm, hY.isMonomialIdeal_monomialSaturation J, ?_⟩
  rw [h2]
  exact Stacks.Divisors.isEffectiveCartierDivisor_top

/-- A cobordant blow-up depends only on the ideals of sections of its centre. -/
private theorem gs_isCobordantBlowup_congr {W W' : Scheme.{u}} (p : W ⟶ Spec (.of k))
    {K₁ K₂ : W.IdealSheafData} {d₁ d₂ : ℕ} {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]
    (hsec : ∀ e : ℤ, weightedSectionIdeal K₁ d₁ e = weightedSectionIdeal K₂ d₂ e)
    (h : IsCobordantBlowup p K₁ d₁ σ s) : IsCobordantBlowup p K₂ d₂ σ s := by
  have hR : ∀ U : W.affineOpens, weightedReesAlgebra K₁ d₁ U = weightedReesAlgebra K₂ d₂ U := by
    intro U
    refine Submodule.ext fun f => ?_
    simp only [weightedReesAlgebra, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_setOf_eq, hsec]
  have hV : ∀ U : W.affineOpens, weightedReesVertexIdeal K₁ d₁ U = weightedReesVertexIdeal K₂ d₂ U := by
    intro U
    unfold weightedReesVertexIdeal
    rw [hR U]
  refine ⟨h.smul_comp, fun U => ?_⟩
  have := h.exists_chart U
  rw [hR U, hV U] at this
  exact this

/-- `σ` is `(S, l)` followed by one cobordant blow-up along the centre `K^{1/d}`, with label
`μ`. -/
private def GSBlow {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (GSTor k m).X (Over.mk (fX ≫ sB))} {t : Fin m → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW m X fX DX act t) (l : Fin m → Label)
    (K : X.IdealSheafData) (d : ℕ) (μ : Label)
    {m' : ℕ} {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
    {act' : ModObj (GSTor k m').X (Over.mk (fX' ≫ sB))} {t' : Fin m' → Γ(X', ⊤)}
    (σ : CobordantSequence sB DB f DW m' X' fX' DX' act' t') (lσ : Fin m' → Label) : Prop :=
  CobordantSequence.rec (motive := fun n' _ _ _ _ _ _ ↦ (Fin n' → Label) → Prop)
    (fun _ _ ↦ False)
    (fun {m' X'₀ _ _ _ _} S'₀ K' d' _ _ _ {_} _ _ _ _ _ _ _ _ _ l' ↦
      l' (Fin.last m') = μ ∧
      ∃ φ₀ : X'₀ ⟶ X, GSLEq S l S'₀ (Fin.init l') φ₀ ∧
        ∀ e : ℤ, (weightedSectionIdeal K d e).comap φ₀ = weightedSectionIdeal K' d' e)
    σ lσ

/-- The first stage of the general construction: the cobordant blow-up of the weighted monomial
part. -/
private theorem gs_base_blow [IsAlgClosed k] [CharZero k]
    (hW : IsLogSmoothOver sB DB f DW) {𝔞 : MarkedIdeal W} (ha : 1 ≤ 𝔞.m)
    {m' : ℕ} {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
    {act' : ModObj (GSTor k m').X (Over.mk (fX' ≫ sB))} {t' : Fin m' → Γ(X', ⊤)}
    (σ : CobordantSequence sB DB f DW m' X' fX' DX' act' t') (lσ : Fin m' → Label) (μ : Label)
    (hB : GSBlow (CobordantSequence.nil hW) Fin.elim0 (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).I
      (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).m μ σ lσ)
    (hclean : IsLogClean sB f DW 𝔞.I) :
    StepsAdm σ 𝔞.I 𝔞.m ∧ IsBalanced sB DB fX' DX' (σ.transform 𝔞.I 𝔞.m) := by
  cases σ with
  | nil => exact hB.elim
  | snoc S'₀ K' d' hK' cK' cW' σ' s' act'' hcb smulσ smuls hX' hact' =>
    obtain ⟨-, φ₀, hleq, hws⟩ := hB
    cases S'₀ with
    | snoc => exact hleq.elim
    | nil hW' =>
      have h : φ₀ = 𝟙 W := hleq
      subst h
      simp only [Scheme.IdealSheafData.comap_id] at hws
      obtain ⟨inst, -, hσ⟩ := hcb
      have hσ' : IsCobordantBlowup (f ≫ sB)
          (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).I
          (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).m σ' s' :=
        gs_isCobordantBlowup_congr _ (fun e => (hws e).symm) hσ
      have hadm := MarkedIdeal.isAdmissibleFor_weightedMonomialPart sB f DW 𝔞
      refine ⟨⟨trivial, ?_⟩, ?_⟩
      · change 𝔞.I ≤ weightedSectionIdeal K' d' 𝔞.m
        rw [← hws 𝔞.m]
        exact hadm
      · exact gs_isBalanced_of_isClean hX'
          (IsCobordantBlowup.isClean_cobordantControlledTransform_of_isLogClean hσ' hW ha hclean)

/-- The action of the last stage of a cobordant sequence is an action on a log scheme. -/
private theorem gs_isLogAction {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (GSTor k m).X (Over.mk (fX ≫ sB))} {t : Fin m → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW m X fX DX act t) :
    IsLogAction (GSTor k m).X sB fX DX := by
  cases S with
  | nil hW =>
    refine @IsLogAction.mk k _ B W (GSTor k 0).X _ sB f (ModObj.instTensorUnit _) DW ?_ ?_
    · show (λ_ (Over.mk (f ≫ sB))).hom.left ≫ f = (snd (𝟙_ (Over (Spec (.of k))))
        (Over.mk (f ≫ sB))).left ≫ f
      rw [leftUnitor_hom]
    · show DW.comap (λ_ (Over.mk (f ≫ sB))).hom.left = DW.comap (snd (𝟙_ (Over (Spec (.of k))))
        (Over.mk (f ≫ sB))).left
      rw [leftUnitor_hom]
  | snoc S K d hK comap_K comap_weightedSectionIdeal σ s act' hσ hsm hs hX' hact' => exact hact'

/-- The last stage of a cobordant sequence is log smooth. -/
private theorem gs_isLogSmoothOver {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B}
    {DX : X.IdealSheafData} {act : ModObj (GSTor k m).X (Over.mk (fX ≫ sB))}
    {t : Fin m → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW m X fX DX act t) :
    IsLogSmoothOver sB DB fX DX := by
  cases S with
  | nil hW => exact hW
  | snoc _ _ _ _ _ _ _ _ _ _ _ _ hX' _ => exact hX'

/-- One step of the general construction: the transform along the sequence extended by the
equivariant value of the clean part is balanced. -/
private theorem gs_step [IsAlgClosed k] [CharZero k] {n : ℤ}
    {M' : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})}
    (hM' : IsLogOrderReductionFunctor k n true M') {𝔞 : MarkedIdeal W}
    (ha : 1 ≤ 𝔞.m)
    {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (GSTor k m).X (Over.mk (fX ≫ sB))} {t : Fin m → Γ(X, ⊤)}
    (S₁ : CobordantSequence sB DB f DW m X fX DX act t) (l₁ : Fin m → Label)
    (hA : StepsAdm S₁ 𝔞.I 𝔞.m) (hbal' : IsBalanced sB DB fX DX (𝔞.transform S₁).I)
    {b : ℕ}
    (hb' : (⨆ w : X, logOrder fX DX (cleanPart sB fX DX (𝔞.transform S₁).I) w) = b)
    (hab : 𝔞.m ≤ b)
    {j : ℕ} {Xτ : Scheme.{u}} {fXτ : Xτ ⟶ B} {DXτ : Xτ.IdealSheafData}
    {actτ : ModObj (GSTor k j).X (Over.mk (fXτ ≫ sB))} {tτ : Fin j → Γ(Xτ, ⊤)}
    {Sτ : CobordantSequence sB DB fX DX j Xτ fXτ DXτ actτ tτ} {lτ : Fin j → Label}
    {hlτ : Sτ.IsLabelling lτ}
    (hτ' : @equivariantValue k _ n true M' B X sB DB fX DX
      (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X _ act
      ⟨cleanPart sB fX DX (𝔞.transform S₁).I, b⟩ =
        some ⟨j, Xτ, fXτ, DXτ, actτ, tτ, ⟨(Sτ, lτ), hlτ⟩⟩)
    {n' : ℕ} {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
    {act' : ModObj (GSTor k n').X (Over.mk (fX' ≫ sB))} {t' : Fin n' → Γ(X', ⊤)}
    (S' : CobordantSequence sB DB f DW n' X' fX' DX' act' t') (l' : Fin n' → Label)
    (φ : X' ⟶ Xτ) (hφ : GSCat S₁ l₁ b Sτ lτ S' l' φ) :
    StepsAdm S' 𝔞.I 𝔞.m ∧ IsBalanced sB DB fX' DX' (𝔞.transform S').I := by
  have hbal : IsBalanced sB DB fX DX (S₁.transform 𝔞.I 𝔞.m) := hbal'
  have hb : (⨆ w : X, logOrder fX DX (cleanPart sB fX DX (S₁.transform 𝔞.I 𝔞.m)) w) = b := hb'
  have hτ : @equivariantValue k _ n true M' B X sB DB fX DX
      (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X _ act
      ⟨cleanPart sB fX DX (S₁.transform 𝔞.I 𝔞.m), b⟩ =
        some ⟨j, Xτ, fXτ, DXτ, actτ, tτ, ⟨(Sτ, lτ), hlτ⟩⟩ := hτ'
  have hX := gs_isLogSmoothOver S₁
  have hactS := gs_isLogAction S₁
  have hstab := gs_stable S₁ hA
  letI : GrpObj (GSTor k m).X := torusGrp k m
  haveI : Smooth (GSTor k m).X.hom := smooth_torusMon k m
  have hcln := comap_smul_cleanPart_eq_comap_snd hX (GSTor k m).X hactS hbal hstab
  have hb1 : 1 ≤ b := ha.trans hab
  have hor := CobordantSequence.isOrderReduction_of_equivariantValue_eq_some hM' S₁
    ⟨cleanPart sB fX DX (S₁.transform 𝔞.I 𝔞.m), b⟩ hb1 hcln hτ
  have hadm : MarkedIdeal.IsAdmissible ⟨cleanPart sB fX DX (S₁.transform 𝔞.I 𝔞.m), b⟩ Sτ :=
    hor.1
  have hadm' : MarkedIdeal.IsAdmissible ⟨S₁.transform 𝔞.I 𝔞.m, 𝔞.m⟩ Sτ :=
    MarkedIdeal.IsAdmissible.of_cleanPart hab hadm
  obtain ⟨ℐ'', hℐ''⟩ := hadm'
  have hAτ : StepsAdm Sτ (S₁.transform 𝔞.I 𝔞.m) 𝔞.m := (stepsAdm_of_isAdmissible hℐ'').2
  have hmax : MarkedIdeal.HasMaximalLogOrder fX DX
      ⟨cleanPart sB fX DX (S₁.transform 𝔞.I 𝔞.m), b⟩ := fun w =>
    (le_iSup (fun w => logOrder fX DX (cleanPart sB fX DX (S₁.transform 𝔞.I 𝔞.m)) w) w).trans
      hb.le
  have hbT := IsBalanced.transform hbal hab hmax hadm
  obtain ⟨hiso, hf, hD, hAS', hE⟩ := gs_cat_core S₁ l₁ b Sτ lτ S' l' φ hφ hA hAτ
  refine ⟨hAS', ?_⟩
  show IsBalanced sB DB fX' DX' (S'.transform 𝔞.I 𝔞.m)
  rw [hE]
  haveI := hiso
  exact gs_isBalanced_comap (gs_isLogSmoothOver Sτ) φ hbT.1 hf hD

/-- The labelled sequences of a run of the general construction. -/
private abbrev GSSigma (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
    (DW : W.IdealSheafData) : Type (u + 1) :=
  Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
    (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fX ≫ sB))) (s : Fin m → Γ(X, ⊤)),
    {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
      p.1.IsLabelling p.2}

/-- The first stage of the run: `σ 0` is `W` or the blow-up of the weighted monomial part. -/
private theorem gs_stage_base [IsAlgClosed k] [CharZero k]
    (hW : IsLogSmoothOver sB DB f DW) {𝔞 : MarkedIdeal W} (ha : 1 ≤ 𝔞.m)
    (hclean : IsLogClean sB f DW 𝔞.I) (σ0 : GSSigma sB DB f DW)
    (h0 : monomialSaturation sB f DW 𝔞.I = ⊤ →
      σ0 = ⟨0, W, f, DW, ModObj.instTensorUnit _, Fin.elim0,
        ⟨(.nil hW, Fin.elim0), .nil hW⟩⟩)
    (h0' : monomialSaturation sB f DW 𝔞.I ≠ ⊤ →
      GSBlow (.nil hW) Fin.elim0 (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).I
        (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).m ⟨[⊤], List.cons_ne_nil _ _⟩
        σ0.2.2.2.2.2.2.1.1 σ0.2.2.2.2.2.2.1.2) :
    StepsAdm σ0.2.2.2.2.2.2.1.1 𝔞.I 𝔞.m ∧
      IsBalanced sB DB σ0.2.2.1 σ0.2.2.2.1 (𝔞.transform σ0.2.2.2.2.2.2.1.1).I := by
  by_cases hsat : monomialSaturation sB f DW 𝔞.I = ⊤
  · have h := h0 hsat
    subst h
    show StepsAdm (CobordantSequence.nil hW) 𝔞.I 𝔞.m ∧ IsBalanced sB DB f DW 𝔞.I
    refine ⟨trivial, hclean, hW.isMonomialIdeal_monomialSaturation _, ?_⟩
    rw [hsat]
    exact Stacks.Divisors.isEffectiveCartierDivisor_top
  · have hB := h0' hsat
    rcases σ0 with ⟨m, X, fX, DX, act, t, ⟨⟨S, l⟩, hl⟩⟩
    exact gs_base_blow hW ha S l ⟨[⊤], List.cons_ne_nil _ _⟩ hB hclean

/-- One stage of the run after the first. -/
private theorem gs_stage_step [IsAlgClosed k] [CharZero k] {n : ℤ}
    {M' : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})}
    (hM' : IsLogOrderReductionFunctor k n true M') {𝔞 : MarkedIdeal W} (ha : 1 ≤ 𝔞.m)
    (σ0 σ1 : GSSigma sB DB f DW) {b : ℕ}
    (hb : (⨆ w : σ0.2.1, logOrder σ0.2.2.1 σ0.2.2.2.1
      (cleanPart sB σ0.2.2.1 σ0.2.2.2.1 (𝔞.transform σ0.2.2.2.2.2.2.1.1).I) w) = b)
    (hab : 𝔞.m ≤ b)
    (τ : Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
      (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
        (Over.mk (fX ≫ sB)))
      (s : Fin m → Γ(X, ⊤)),
      {p : CobordantSequence sB DB σ0.2.2.1 σ0.2.2.2.1 m X fX DX act s × (Fin m → Label) //
        p.1.IsLabelling p.2})
    (hτ : @equivariantValue k _ n true M' B σ0.2.1 sB DB σ0.2.2.1 σ0.2.2.2.1
      (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))))
        σ0.1).X _ σ0.2.2.2.2.1
      ⟨cleanPart sB σ0.2.2.1 σ0.2.2.2.1 (𝔞.transform σ0.2.2.2.2.2.2.1.1).I, b⟩ = some τ)
    (φ : σ1.2.1 ⟶ τ.2.1)
    (hφ : GSCat σ0.2.2.2.2.2.2.1.1 σ0.2.2.2.2.2.2.1.2 b τ.2.2.2.2.2.2.1.1
      τ.2.2.2.2.2.2.1.2 σ1.2.2.2.2.2.2.1.1 σ1.2.2.2.2.2.2.1.2 φ)
    (IH : StepsAdm σ0.2.2.2.2.2.2.1.1 𝔞.I 𝔞.m ∧
      IsBalanced sB DB σ0.2.2.1 σ0.2.2.2.1 (𝔞.transform σ0.2.2.2.2.2.2.1.1).I) :
    StepsAdm σ1.2.2.2.2.2.2.1.1 𝔞.I 𝔞.m ∧
      IsBalanced sB DB σ1.2.2.1 σ1.2.2.2.1 (𝔞.transform σ1.2.2.2.2.2.2.1.1).I := by
  rcases σ0 with ⟨m, X, fX, DX, act, t, ⟨⟨S₁, l₁⟩, hl₁⟩⟩
  rcases σ1 with ⟨n', X', fX', DX', act', t', ⟨⟨S', l'⟩, hl'⟩⟩
  rcases τ with ⟨j, Xτ, fXτ, DXτ, actτ, tτ, ⟨⟨Sτ, lτ⟩, hlτ⟩⟩
  exact gs_step hM' ha S₁ l₁ IH.1 IH.2 hb hab hτ S' l' φ hφ

/-- The conclusion at a stage, from the invariants. -/
private theorem gs_final (σ0 : GSSigma sB DB f DW) {𝔞 : MarkedIdeal W}
    (h : StepsAdm σ0.2.2.2.2.2.2.1.1 𝔞.I 𝔞.m ∧
      IsBalanced sB DB σ0.2.2.1 σ0.2.2.2.1 (𝔞.transform σ0.2.2.2.2.2.2.1.1).I) :
    IsBalanced sB DB σ0.2.2.1 σ0.2.2.2.1 (𝔞.transform σ0.2.2.2.2.2.2.1.1).I ∧
      (𝔞.transform σ0.2.2.2.2.2.2.1.1).I.comap σ0.2.2.2.2.1.smul.left =
        (𝔞.transform σ0.2.2.2.2.2.2.1.1).I.comap
          (snd _ (Over.mk (σ0.2.2.1 ≫ sB))).left := by
  rcases σ0 with ⟨m, X, fX, DX, act, t, ⟨⟨S, l⟩, hl⟩⟩
  exact ⟨h.2, gs_stable S h.1⟩

/-- The invariants of the running transform at every stage of the general construction. -/
private theorem gs_key [IsAlgClosed k] [CharZero k] {n : ℤ}
    {M' : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})}
    (hM' : IsLogOrderReductionFunctor k n true M')
    (hW : IsLogSmoothOver sB DB f DW) {𝔞 : MarkedIdeal W} (ha : 1 ≤ 𝔞.m)
    (hclean : IsLogClean sB f DW 𝔞.I) (σ : ℕ → GSSigma sB DB f DW)
    (Cat : ∀ {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
        {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB))}
        {t : Fin m → Γ(X, ⊤)},
        CobordantSequence sB DB f DW m X fX DX act t → (Fin m → Label) → ℕ →
        ∀ {j : ℕ} {Xτ : Scheme.{u}} {fXτ : Xτ ⟶ B} {DXτ : Xτ.IdealSheafData}
          {actτ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) j).X
            (Over.mk (fXτ ≫ sB))}
          {tτ : Fin j → Γ(Xτ, ⊤)},
        CobordantSequence sB DB fX DX j Xτ fXτ DXτ actτ tτ → (Fin j → Label) →
        (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
          (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
            (Over.mk (fX ≫ sB)))
          (s : Fin m → Γ(X, ⊤)),
          {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
            p.1.IsLabelling p.2}) → Prop)
    (Blow : ∀ {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
        {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB))}
        {t : Fin m → Γ(X, ⊤)},
        CobordantSequence sB DB f DW m X fX DX act t → (Fin m → Label) →
        X.IdealSheafData → ℕ → Label →
        (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
          (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
            (Over.mk (fX ≫ sB)))
          (s : Fin m → Γ(X, ⊤)),
          {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
            p.1.IsLabelling p.2}) → Prop)
    (hCD : ∀ {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
        {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB))}
        {t : Fin m → Γ(X, ⊤)}
        (S₁ : CobordantSequence sB DB f DW m X fX DX act t) (l₁ : Fin m → Label) (b : ℕ)
        {j : ℕ} {Xτ : Scheme.{u}} {fXτ : Xτ ⟶ B} {DXτ : Xτ.IdealSheafData}
        {actτ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) j).X
          (Over.mk (fXτ ≫ sB))}
        {tτ : Fin j → Γ(Xτ, ⊤)}
        (τ : CobordantSequence sB DB fX DX j Xτ fXτ DXτ actτ tτ) (lτ : Fin j → Label)
        (σ' : GSSigma sB DB f DW),
        Cat S₁ l₁ b τ lτ σ' → ∃ φ : σ'.2.1 ⟶ Xτ,
          GSCat S₁ l₁ b τ lτ σ'.2.2.2.2.2.2.1.1 σ'.2.2.2.2.2.2.1.2 φ)
    (hBD : ∀ {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
        {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB))}
        {t : Fin m → Γ(X, ⊤)}
        (S : CobordantSequence sB DB f DW m X fX DX act t) (l : Fin m → Label)
        (K : X.IdealSheafData) (d : ℕ) (μ : Label) (σ' : GSSigma sB DB f DW),
        Blow S l K d μ σ' → GSBlow S l K d μ σ'.2.2.2.2.2.2.1.1 σ'.2.2.2.2.2.2.1.2)
    (h0 : monomialSaturation sB f DW 𝔞.I = ⊤ →
      σ 0 = ⟨0, W, f, DW, ModObj.instTensorUnit _, Fin.elim0,
        ⟨(.nil hW, Fin.elim0), .nil hW⟩⟩)
    (h0' : monomialSaturation sB f DW 𝔞.I ≠ ⊤ →
      Blow (.nil hW) Fin.elim0 (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).I
        (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).m ⟨[⊤], List.cons_ne_nil _ _⟩ (σ 0))
    (N : ℕ)
    (hstep : ∀ i < N,
      ∃ b : ℕ, (⨆ w : (σ i).2.1, logOrder (σ i).2.2.1 (σ i).2.2.2.1
          (cleanPart sB (σ i).2.2.1 (σ i).2.2.2.1 (𝔞.transform (σ i).2.2.2.2.2.2.1.1).I)
          w) = b ∧ 𝔞.m ≤ b ∧
        ∃ τ, @equivariantValue k _ n true M' B (σ i).2.1 sB DB (σ i).2.2.1 (σ i).2.2.2.1
            (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
              (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))))
              (σ i).1).X _ (σ i).2.2.2.2.1
            ⟨cleanPart sB (σ i).2.2.1 (σ i).2.2.2.1
              (𝔞.transform (σ i).2.2.2.2.2.2.1.1).I, b⟩ = some τ ∧
          Cat (σ i).2.2.2.2.2.2.1.1 (σ i).2.2.2.2.2.2.1.2 b τ.2.2.2.2.2.2.1.1
            τ.2.2.2.2.2.2.1.2 (σ (i + 1))) :
    StepsAdm (σ N).2.2.2.2.2.2.1.1 𝔞.I 𝔞.m ∧
      IsBalanced sB DB (σ N).2.2.1 (σ N).2.2.2.1 (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I := by
  induction N with
  | zero =>
    exact gs_stage_base hW ha hclean (σ 0) h0 (fun h => hBD _ _ _ _ _ (σ 0) (h0' h))
  | succ N ih =>
    exact (hstep N (Nat.lt_succ_self N)).elim fun b hb' =>
      hb'.2.2.elim fun τ hτ' =>
        (hCD _ _ _ _ _ (σ (N + 1)) hτ'.2).elim fun φ hφ =>
          gs_stage_step hM' ha (σ N) (σ (N + 1)) hb'.1 hb'.2.1 τ hτ'.1 φ hφ
            (ih fun i hi => hstep i (Nat.lt_succ_of_lt hi))

end GeneralStageAux

/-- Let `M'` be a logarithmic order reduction functor (`IsLogOrderReductionFunctor`) over an
algebraically closed field of characteristic zero, `(W, D_W, f)` a log smooth `B`-scheme and
`𝔞 = (ℐ, a)` a marked ideal on `W` with `a ≥ 1` and `ℐ` log clean. Let `σ 0, …, σ N` be the
labelled sequences of a run of `generalConstruction` up to the stage `N`: `σ 0` is `W` if
`ℳ(ℐ) = 𝒪_W` and the blow-up of `𝒲(ℐ, a)` with label `(∞)` otherwise, and for `i < N` the maximum
`b_i` of `logord(ℐ_i^cln)` is a natural number `≥ a`, the equivariant value
`M'^{T_i}(W_i, ℐ_i^cln, b_i)` is a sequence `τ_i`, and `σ (i + 1)` is `σ i` followed by `τ_i` with
labels `(b_i, λ)`. Then the running transform `ℐ_N` is balanced and `T_N`-stable. -/
@[mmp "lem_tzn1_al_general_stage"]
public theorem IsLogOrderReductionFunctor.isBalanced_transform_of_generalConstructionStage
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {n : ℤ}
    {M' : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})}
    (hM' : IsLogOrderReductionFunctor k n true M')
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW) {𝔞 : MarkedIdeal W}
    (ha : 1 ≤ 𝔞.m) (hclean : IsLogClean sB f DW 𝔞.I) (N : ℕ)
    (σ : ℕ → Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
      (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
        (Over.mk (fX ≫ sB)))
      (s : Fin m → Γ(X, ⊤)),
      {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
        p.1.IsLabelling p.2}) :
    -- equality of the labelled sequences `(S₁, l₁)` and `(S₂, l₂)` on `W`, through the
    -- identification `φ` of their last stages
    let LEqAt : ∀ {n₁ : ℕ} {X₁ : Scheme.{u}} {fX₁ : X₁ ⟶ B} {DX₁ : X₁.IdealSheafData}
        {act₁ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₁).X
          (Over.mk (fX₁ ≫ sB))}
        {t₁ : Fin n₁ → Γ(X₁, ⊤)},
        CobordantSequence sB DB f DW n₁ X₁ fX₁ DX₁ act₁ t₁ → (Fin n₁ → Label) →
        ∀ {n₂ : ℕ} {X₂ : Scheme.{u}} {fX₂ : X₂ ⟶ B} {DX₂ : X₂.IdealSheafData}
          {act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
            (Over.mk (fX₂ ≫ sB))}
          {t₂ : Fin n₂ → Γ(X₂, ⊤)},
        CobordantSequence sB DB f DW n₂ X₂ fX₂ DX₂ act₂ t₂ → (Fin n₂ → Label) →
          (X₂ ⟶ X₁) → Prop :=
      fun {_ _ _ _ _ _} S₁ l₁ {n₂ X₂ fX₂ DX₂ act₂ t₂} S₂ l₂ φ ↦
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
          S₁ l₁ n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ
    -- `σ` is `(S₁, l₁)` followed by the block `(τ, lτ)` on its last stage, each label `λ` of `τ`
    -- being replaced by `(b, λ)`
    let Cat : ∀ {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
        {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB))}
        {t : Fin m → Γ(X, ⊤)},
        CobordantSequence sB DB f DW m X fX DX act t → (Fin m → Label) → ℕ →
        ∀ {j : ℕ} {Xτ : Scheme.{u}} {fXτ : Xτ ⟶ B} {DXτ : Xτ.IdealSheafData}
          {actτ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) j).X
            (Over.mk (fXτ ≫ sB))}
          {tτ : Fin j → Γ(Xτ, ⊤)},
        CobordantSequence sB DB fX DX j Xτ fXτ DXτ actτ tτ → (Fin j → Label) →
        (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
          (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
            (Over.mk (fX ≫ sB)))
          (s : Fin m → Γ(X, ⊤)),
          {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
            p.1.IsLabelling p.2}) → Prop :=
      fun {_ _ _ _ _ _} S₁ l₁ b {_ Xτ _ _ _ _} τ lτ σ ↦
        ∃ φ : σ.2.1 ⟶ Xτ,
          CobordantSequence.rec
            (motive := fun j Xτ _ _ _ _ _ ↦ (Fin j → Label) →
              ∀ (n' : ℕ) (X' : Scheme.{u}) (fX' : X' ⟶ B) (DX' : X'.IdealSheafData)
                (act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
                  (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n').X
                  (Over.mk (fX' ≫ sB)))
                (t' : Fin n' → Γ(X', ⊤)),
                CobordantSequence sB DB f DW n' X' fX' DX' act' t' → (Fin n' → Label) →
                  (X' ⟶ Xτ) → Prop)
            (fun _ _ _ _ _ _ _ _ S' l' φ ↦ LEqAt S₁ l₁ S' l' φ)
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
            τ lτ σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2.1 σ.2.2.2.2.2.1 σ.2.2.2.2.2.2.1.1
            σ.2.2.2.2.2.2.1.2 φ
    -- `σ` is `(S, l)` followed by one cobordant blow-up along the centre `K^{1/d}`, with label `μ`
    let Blow : ∀ {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
        {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB))}
        {t : Fin m → Γ(X, ⊤)},
        CobordantSequence sB DB f DW m X fX DX act t → (Fin m → Label) →
        X.IdealSheafData → ℕ → Label →
        (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
          (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
            (Over.mk (fX ≫ sB)))
          (s : Fin m → Γ(X, ⊤)),
          {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
            p.1.IsLabelling p.2}) → Prop :=
      fun {_ X _ _ _ _} S l K d μ σ ↦
        CobordantSequence.rec (motive := fun n' _ _ _ _ _ _ ↦ (Fin n' → Label) → Prop)
          (fun _ _ ↦ False)
          (fun {m' X'₀ _ _ _ _} S'₀ K' d' _ _ _ {_} _ _ _ _ _ _ _ _ _ l' ↦
            l' (Fin.last m') = μ ∧
            ∃ φ₀ : X'₀ ⟶ X, LEqAt S l S'₀ (Fin.init l') φ₀ ∧
              ∀ e : ℤ, (weightedSectionIdeal K d e).comap φ₀ = weightedSectionIdeal K' d' e)
          σ.2.2.2.2.2.2.1.1 σ.2.2.2.2.2.2.1.2
    -- Step 1
    (monomialSaturation sB f DW 𝔞.I = ⊤ →
      σ 0 = ⟨0, W, f, DW, ModObj.instTensorUnit _, Fin.elim0,
        ⟨(.nil hW, Fin.elim0), .nil hW⟩⟩) →
    (monomialSaturation sB f DW 𝔞.I ≠ ⊤ →
      Blow (.nil hW) Fin.elim0 (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).I
        (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).m ⟨[⊤], List.cons_ne_nil _ _⟩ (σ 0)) →
    -- Step 2 up to the stage `N`: `a ≤ b_i < ∞`, `τ_i` a sequence, appended
    (∀ i < N,
      ∃ b : ℕ, (⨆ w : (σ i).2.1, logOrder (σ i).2.2.1 (σ i).2.2.2.1
          (cleanPart sB (σ i).2.2.1 (σ i).2.2.2.1 (𝔞.transform (σ i).2.2.2.2.2.2.1.1).I)
          w) = b ∧ 𝔞.m ≤ b ∧
        ∃ τ, @equivariantValue k _ n true M' B (σ i).2.1 sB DB (σ i).2.2.1 (σ i).2.2.2.1
            (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
              (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))))
              (σ i).1).X _ (σ i).2.2.2.2.1
            ⟨cleanPart sB (σ i).2.2.1 (σ i).2.2.2.1
              (𝔞.transform (σ i).2.2.2.2.2.2.1.1).I, b⟩ = some τ ∧
          Cat (σ i).2.2.2.2.2.2.1.1 (σ i).2.2.2.2.2.2.1.2 b τ.2.2.2.2.2.2.1.1
            τ.2.2.2.2.2.2.1.2 (σ (i + 1))) →
    -- `ℐ_N` is balanced and `T_N`-stable
    IsBalanced sB DB (σ N).2.2.1 (σ N).2.2.2.1 (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I ∧
      (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I.comap (σ N).2.2.2.2.1.smul.left =
        (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I.comap
          (snd _ (Over.mk ((σ N).2.2.1 ≫ sB))).left := by
  intro LEqAt Cat Blow h0 h0' hstep
  exact gs_final (σ N) (gs_key hM' hW ha hclean σ Cat Blow
    (fun {_ _ _ _ _ _} _ _ _ {_ _ _ _ _ _} _ _ _ h => h)
    (fun {_ _ _ _ _ _} _ _ _ _ _ _ h => h) h0 h0' N hstep)

end MMP

end
