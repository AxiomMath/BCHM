module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.Identifications
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.ReducedPullbackUnique
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Transform
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Admissible
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.ExceptionalDivisibility
import all MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.TransformPullback

/-!
# Transforms along equal sequences and appended steps

Let `B` be a scheme over a field `k` with a divisor `D_B`, let `(W, D_W, f)` be a log smooth
`B`-scheme, and let `𝔞 = (ℐ, a)` be a marked ideal on `W`. For a centre `(K, d)` on a `B`-scheme,
`J_e(K, d)` denotes its weighted ideal of sections of weight `e`. Along a cobordant sequence on `W`
with stages `W_i`, centres `(K_i, d_i)` and exceptional coordinates `s_{i+1}`, the running
transform `ℐ_{i+1} = s_{i+1}^{-a} ℐ_i 𝒪_{W_{i+1}}` of `𝔞` depends only on the blow-down maps and
the exceptional coordinates, and the admissibility of the `i`-th step, `ℐ_i ⊆ J_a(K_i, d_i)`, only
on the ideal of sections `J_a(K_i, d_i)` of its centre. For labelled cobordant sequences `S`, `S'`,
`ρ` on `W`, write `ℐ_S` and `ℐ_{S'}` for the transforms of `ℐ` along `S` and `S'`. Then:

1. If `S'` is equal to `S` through an isomorphism `φ` of their last stages, then `S'` is
   `𝔞`-admissible if and only if `S` is, and then `ℐ_{S'} = φ^* ℐ_S`.
2. If `S'` is `S` followed through `φ` by a labelled block `(τ, lτ)` on the last stage of `S`, the
   label of `S'` at the `i`-th step of `τ` being `(b, lτ i)` for a natural number `b`, then `S'` is
   `𝔞`-admissible if and only if `S` is `𝔞`-admissible and `τ` is `(ℐ_S, a)`-admissible, and then
   `ℐ_{S'}` is `φ^*` of the transform of `(ℐ_S, a)` along `τ`.
3. For a centre `(K, d)` on the last stage `X` of `S`, if the truncation `ρ₀` of `ρ`, with last
   stage `X₀`, is equal to `S` through `φ₀ : X₀ ⟶ X`, and the centre `(K', d')` of the last step
   `σ' : X' ⟶ X₀` of `ρ`, with exceptional coordinate `s'`, satisfies
   `φ₀^* J_e(K, d) = J_e(K', d')` for all `e`, then `ρ` is `𝔞`-admissible if and only if `S` is and
   `ℐ_S ⊆ J_a(K, d)`, and then the transform of `ℐ` along `ρ` is `s'^{-a} (φ₀^* ℐ_S) 𝒪_{X'}`.

## Main results

* `MarkedIdeal.isAdmissible_and_transform_of_equalThrough`: admissibility and transforms of `𝔞`
  along sequences equal through an isomorphism, along a sequence followed by a block, and along a
  sequence followed by one blow-up whose centre has prescribed ideals of sections.

## Implementation notes

* The relations "equal through `φ`" and "followed by `τ` through `φ`" are written out by the
  recursor of `CobordantSequence`.
* In [ATW20, §7.3.4] the equalities of running transforms are asserted at every stage `i`. Since
  the truncations of two sequences related through `φ` are related through the identification `φ_i`
  of the `i`-th stages, it suffices to state them at the last stage, for all sequences.
* For the extension by one blow-up, the sequence `ρ` is written as the extension
  `CobordantSequence.snoc` of its truncation `ρ₀` by its last step, so that the last blow-down `σ'`
  and the exceptional coordinate `s'` can be named. In [ATW20], `ρ` is also required to have a
  prescribed last label and `d ≥ 1`; neither is needed, and both are omitted. The formula for the
  transform along `ρ` needs only the admissibility of `S`, not that of the last step. The label
  families are arbitrary, not required to be labellings.
* The transform of a marked ideal keeps its marking, so the equalities of transforms are stated
  for the ideals.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW20]
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

section TransformEqualAux

/-- The torus `T_n = 𝔾ₘⁿ` of a cobordant sequence of length `n`. -/
private noncomputable abbrev TETor (k : Type u) [Field k] (n : ℕ) : Mon (Over (Spec (.of k))) :=
  Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
    (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n

/-- Every step of `S` is admissible for the running ideals of `(ℐ, a)`. -/
private def AdmissibleSteps {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} :
    CobordantSequence sB DB f DW n X fX DX act s → W.IdealSheafData → ℕ → Prop
  | .nil _, _, _ => True
  | .snoc S K d _ _ _ _ _ _ _ _ _ _ _, ℐ, a =>
      AdmissibleSteps S ℐ a ∧ IsAdmissibleFor K d (S.transform ℐ a) a

variable {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
  {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}

private theorem admissibleSteps_of_isAdmissible
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (TETor k n).X (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {ℐ : W.IdealSheafData} {a : ℕ}
    {S : CobordantSequence sB DB f DW n X fX DX act s} {ℐ' : X.IdealSheafData}
    (h : S.IsAdmissible ℐ a ℐ') : ℐ' = S.transform ℐ a ∧ AdmissibleSteps S ℐ a := by
  induction h with
  | nil hW => exact ⟨rfl, trivial⟩
  | snoc h hadm ih =>
    obtain ⟨rfl, h2⟩ := ih
    exact ⟨rfl, h2, hadm⟩

private theorem isAdmissible_of_admissibleSteps
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (TETor k n).X (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {ℐ : W.IdealSheafData} {a : ℕ}
    (S : CobordantSequence sB DB f DW n X fX DX act s) (h : AdmissibleSteps S ℐ a) :
    S.IsAdmissible ℐ a (S.transform ℐ a) := by
  induction S with
  | nil hW => exact CobordantSequence.IsAdmissible.nil hW
  | snoc S K d hK cK cW σ s act' icb sc ss hX' hact' ih =>
    exact CobordantSequence.IsAdmissible.snoc (ih h.1) h.2

/-- A marked ideal is admissible for `S` if and only if every step of `S` is. -/
private theorem isAdmissible_iff_admissibleSteps
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (TETor k n).X (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (𝔟 : MarkedIdeal W)
    (S : CobordantSequence sB DB f DW n X fX DX act s) :
    𝔟.IsAdmissible S ↔ AdmissibleSteps S 𝔟.I 𝔟.m :=
  ⟨fun ⟨_, h⟩ => (admissibleSteps_of_isAdmissible h).2,
    fun h => ⟨_, isAdmissible_of_admissibleSteps S h⟩⟩

/-- Pulling back along an isomorphism reflects inclusions of ideal sheaves. -/
private theorem comap_le_comap_iff_of_isIso {X Y : Scheme.{u}} (φ : Y ⟶ X) [IsIso φ]
    {I J : X.IdealSheafData} : I.comap φ ≤ J.comap φ ↔ I ≤ J := by
  refine ⟨fun h => ?_, fun h => Scheme.IdealSheafData.comap_mono φ h⟩
  have h' : (I.comap φ).comap (inv φ) ≤ (J.comap φ).comap (inv φ) :=
    Scheme.IdealSheafData.comap_mono (inv φ) h
  rwa [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, IsIso.inv_hom_id,
    Scheme.IdealSheafData.comap_id, Scheme.IdealSheafData.comap_id] at h'

/-- Equality of the labelled sequences `(S₁, l₁)` and `(S₂, l₂)` on `W`, through the identification
`φ` of their last stages. -/
private def EqThrough {n₁ : ℕ} {X₁ : Scheme.{u}} {fX₁ : X₁ ⟶ B} {DX₁ : X₁.IdealSheafData}
    {act₁ : ModObj (TETor k n₁).X (Over.mk (fX₁ ≫ sB))} {t₁ : Fin n₁ → Γ(X₁, ⊤)}
    (S₁ : CobordantSequence sB DB f DW n₁ X₁ fX₁ DX₁ act₁ t₁) (l₁ : Fin n₁ → Label)
    {n₂ : ℕ} {X₂ : Scheme.{u}} {fX₂ : X₂ ⟶ B} {DX₂ : X₂.IdealSheafData}
    {act₂ : ModObj (TETor k n₂).X (Over.mk (fX₂ ≫ sB))} {t₂ : Fin n₂ → Γ(X₂, ⊤)}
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

/-- `S'` is `(S₁, l₁)` followed by the block `(τ, lτ)`, with labels `(b, lτ i)`, through `φ`. -/
private def FollowedThrough {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (TETor k m).X (Over.mk (fX ≫ sB))} {t : Fin m → Γ(X, ⊤)}
    (S₁ : CobordantSequence sB DB f DW m X fX DX act t) (l₁ : Fin m → Label) (b : ℕ)
    {j : ℕ} {Xτ : Scheme.{u}} {fXτ : Xτ ⟶ B} {DXτ : Xτ.IdealSheafData}
    {actτ : ModObj (TETor k j).X (Over.mk (fXτ ≫ sB))} {tτ : Fin j → Γ(Xτ, ⊤)}
    (τ : CobordantSequence sB DB fX DX j Xτ fXτ DXτ actτ tτ) (lτ : Fin j → Label)
    {n' : ℕ} {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
    {act' : ModObj (TETor k n').X (Over.mk (fX' ≫ sB))} {t' : Fin n' → Γ(X', ⊤)}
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
    (fun _ _ _ _ _ _ _ _ S' l' φ ↦ EqThrough S₁ l₁ S' l' φ)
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

/-- If `S₂` equals `S₁` through `φ`, then `φ` is an isomorphism, `S₂` is admissible if and only if
`S₁` is, and then the running transform along `S₂` is the pullback of that along `S₁`. -/
private theorem eqThrough_core
    {n₁ : ℕ} {X₁ : Scheme.{u}} {fX₁ : X₁ ⟶ B} {DX₁ : X₁.IdealSheafData}
    {act₁ : ModObj (TETor k n₁).X (Over.mk (fX₁ ≫ sB))} {t₁ : Fin n₁ → Γ(X₁, ⊤)}
    (S₁ : CobordantSequence sB DB f DW n₁ X₁ fX₁ DX₁ act₁ t₁) (l₁ : Fin n₁ → Label)
    {n₂ : ℕ} {X₂ : Scheme.{u}} {fX₂ : X₂ ⟶ B} {DX₂ : X₂.IdealSheafData}
    {act₂ : ModObj (TETor k n₂).X (Over.mk (fX₂ ≫ sB))} {t₂ : Fin n₂ → Γ(X₂, ⊤)}
    (S₂ : CobordantSequence sB DB f DW n₂ X₂ fX₂ DX₂ act₂ t₂) (l₂ : Fin n₂ → Label)
    (φ : X₂ ⟶ X₁) (hφ : EqThrough S₁ l₁ S₂ l₂ φ) (I : W.IdealSheafData) (a : ℕ) :
    IsIso φ ∧ (AdmissibleSteps S₂ I a ↔ AdmissibleSteps S₁ I a) ∧
      (AdmissibleSteps S₁ I a → S₂.transform I a = (S₁.transform I a).comap φ) := by
  induction S₁ generalizing n₂ X₂ fX₂ DX₂ act₂ t₂ l₂ with
  | nil hW =>
    cases S₂ with
    | nil hW' =>
      have h : φ = 𝟙 W := hφ
      subst h
      exact ⟨inferInstance, Iff.rfl, fun _ => (Scheme.IdealSheafData.comap_id _).symm⟩
    | snoc => exact hφ.elim
  | snoc S₀ K₁ d₁ hK comapK compW σ₁ s₁ act' hcb smulσ smuls hX hact ih =>
    cases S₂ with
    | nil hW' => exact hφ.elim
    | snoc S₂₀ K₂ d₂ hK₂ comapK₂ compW₂ σ₂ s₂ act'₂ hcb₂ smulσ₂ smuls₂ hX₂ hact₂ =>
      obtain ⟨-, φ₀, h0, hws, hiso, hcomm, happ⟩ := hφ
      obtain ⟨hiso₀, hA, E₀⟩ := ih (Fin.init l₁) S₂₀ (Fin.init l₂) φ₀ h0
      haveI := hiso₀
      refine ⟨hiso, ?_, ?_⟩
      · show (AdmissibleSteps S₂₀ I a ∧ S₂₀.transform I a ≤ weightedSectionIdeal K₂ d₂ a) ↔
          (AdmissibleSteps S₀ I a ∧ S₀.transform I a ≤ weightedSectionIdeal K₁ d₁ a)
        rw [hA]
        refine and_congr_right fun h => ?_
        rw [E₀ h, ← hws a]
        exact comap_le_comap_iff_of_isIso φ₀
      · rintro ⟨hA₀, hadm₁⟩
        obtain ⟨_, -, hσ₁⟩ := hcb
        obtain ⟨_, -, hσ₂⟩ := hcb₂
        have hD := MarkedIdeal.isEffectiveCartierDivisor_exceptional hσ₁ a
        have hle := hσ₁.comap_le_ofIdealTop_span_pow hadm₁
        have hY := MarkedIdeal.isEffectiveCartierDivisor_exceptional hσ₂ a
        show cobordantControlledTransform σ₂ s₂ (S₂₀.transform I a) a =
          (cobordantControlledTransform σ₁ s₁ (S₀.transform I a) a).comap φ
        rw [E₀ hA₀]
        exact MarkedIdeal.comap_cobordantControlledTransform_of_appTop_eq σ₁ s₁ _ a hD hle σ₂ s₂
          hY φ₀ φ hcomm happ

/-- If `S'` is `S₁` followed by `τ` through `φ`, then `φ` is an isomorphism, `S'` is admissible if
and only if `S₁` is and `τ` is admissible for its transform, and then the running transform along
`S'` is the pullback of that along `τ`. -/
private theorem followedThrough_core
    {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (TETor k m).X (Over.mk (fX ≫ sB))} {t : Fin m → Γ(X, ⊤)}
    (S₁ : CobordantSequence sB DB f DW m X fX DX act t) (l₁ : Fin m → Label) (b : ℕ)
    {j : ℕ} {Xτ : Scheme.{u}} {fXτ : Xτ ⟶ B} {DXτ : Xτ.IdealSheafData}
    {actτ : ModObj (TETor k j).X (Over.mk (fXτ ≫ sB))} {tτ : Fin j → Γ(Xτ, ⊤)}
    (τ : CobordantSequence sB DB fX DX j Xτ fXτ DXτ actτ tτ) (lτ : Fin j → Label)
    {n' : ℕ} {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
    {act' : ModObj (TETor k n').X (Over.mk (fX' ≫ sB))} {t' : Fin n' → Γ(X', ⊤)}
    (S' : CobordantSequence sB DB f DW n' X' fX' DX' act' t') (l' : Fin n' → Label)
    (φ : X' ⟶ Xτ) (hφ : FollowedThrough S₁ l₁ b τ lτ S' l' φ) (I : W.IdealSheafData) (a : ℕ) :
    IsIso φ ∧ (AdmissibleSteps S' I a ↔
        AdmissibleSteps S₁ I a ∧ AdmissibleSteps τ (S₁.transform I a) a) ∧
      (AdmissibleSteps S' I a → S'.transform I a = (τ.transform (S₁.transform I a) a).comap φ) := by
  induction τ generalizing n' X' fX' DX' act' t' l' with
  | nil hW =>
    have h : EqThrough S₁ l₁ S' l' φ := hφ
    obtain ⟨hiso, hA, E⟩ := eqThrough_core S₁ l₁ S' l' φ h I a
    refine ⟨hiso, ?_, fun h => E (hA.1 h)⟩
    show _ ↔ _ ∧ True
    rw [and_true]
    exact hA
  | snoc τ₀ K d hK cK cW στ sτ actτ' hcb smulσ smuls hX hact ih =>
    cases S' with
    | nil hW' => exact hφ.elim
    | snoc S'₀ K' d' hK' cK' cW' σ' s' act'' hcb' smulσ' smuls' hX' hact' =>
      obtain ⟨-, φ₀, h0, hws, hiso, hcomm, happ⟩ := hφ
      obtain ⟨hiso₀, hA, E₀⟩ := ih (Fin.init lτ) S'₀ (Fin.init l') φ₀ h0
      haveI := hiso₀
      have key : ∀ h1 : AdmissibleSteps S'₀ I a,
          (S'₀.transform I a ≤ weightedSectionIdeal K' d' a ↔
            τ₀.transform (S₁.transform I a) a ≤ weightedSectionIdeal K d a) := by
        intro h1
        rw [E₀ h1, ← hws a]
        exact comap_le_comap_iff_of_isIso φ₀
      refine ⟨hiso, ?_, ?_⟩
      · show (AdmissibleSteps S'₀ I a ∧ S'₀.transform I a ≤ weightedSectionIdeal K' d' a) ↔
          AdmissibleSteps S₁ I a ∧ (AdmissibleSteps τ₀ (S₁.transform I a) a ∧
            τ₀.transform (S₁.transform I a) a ≤ weightedSectionIdeal K d a)
        constructor
        · rintro ⟨h1, h2⟩
          obtain ⟨h3, h4⟩ := hA.1 h1
          exact ⟨h3, h4, (key h1).1 h2⟩
        · rintro ⟨h3, h4, h5⟩
          have h1 := hA.2 ⟨h3, h4⟩
          exact ⟨h1, (key h1).2 h5⟩
      · rintro ⟨h1, h2⟩
        have hadm : τ₀.transform (S₁.transform I a) a ≤ weightedSectionIdeal K d a :=
          (key h1).1 h2
        obtain ⟨_, -, hσ₁⟩ := hcb
        obtain ⟨_, -, hσ₂⟩ := hcb'
        have hD := MarkedIdeal.isEffectiveCartierDivisor_exceptional hσ₁ a
        have hle := hσ₁.comap_le_ofIdealTop_span_pow (ℐ := τ₀.transform (S₁.transform I a) a)
          (a := a) hadm
        have hY := MarkedIdeal.isEffectiveCartierDivisor_exceptional hσ₂ a
        show cobordantControlledTransform σ' s' (S'₀.transform I a) a =
          (cobordantControlledTransform στ sτ (τ₀.transform (S₁.transform I a) a) a).comap φ
        rw [E₀ h1]
        exact MarkedIdeal.comap_cobordantControlledTransform_of_appTop_eq στ sτ _ a hD hle σ' s'
          hY φ₀ φ hcomm happ

end TransformEqualAux

/-- **Transforms along equal sequences and appended steps.** Let `𝔞 = (ℐ, a)` be a marked ideal on
the log smooth `B`-scheme `(W, D_W, f)`, and let `(S, l)` be a labelled cobordant sequence on `W`
with last stage `X`.

1. If `(S', l')` is equal to `(S, l)` through `φ : X' ⟶ X`, then `S'` is `𝔞`-admissible if and
   only if `S` is, and then the transform of `𝔞` along `S'` is the pullback along `φ` of the
   transform along `S`.
2. If `(S', l')` is `(S, l)` followed through `φ : X' ⟶ Xτ` by the block `(τ, lτ)` on `X`, where
   `Xτ` is the last stage of `τ` and the label of `S'` at the `i`-th step of `τ` is `(b, lτ i)`,
   then `S'` is `𝔞`-admissible if and only if `S` is `𝔞`-admissible and `τ` is admissible for the
   transform `𝔞_S` of `𝔞` along `S`, and then the transform of `𝔞` along `S'` is the pullback along
   `φ` of the transform of `𝔞_S` along `τ`.
3. Let `K` be an ideal sheaf on `X` and `d` a natural number, let `(ρ₀, l₀)` be a labelled
   cobordant sequence on `W` with last stage `X₀`, and let `ρ` be the extension of `ρ₀` by the
   cobordant blow-up `σ' : X' ⟶ X₀` along a toroidal centre `K'^{1/d'}` on `X₀`, with exceptional
   coordinate `s'`. If `(ρ₀, l₀)` is equal to `(S, l)` through `φ₀ : X₀ ⟶ X` and the weighted
   ideals of sections of weight `e` satisfy `φ₀^* J_e(K, d) = J_e(K', d')` for all `e`, then `ρ`
   is `𝔞`-admissible if and only if `S` is `𝔞`-admissible and `ℐ_S ⊆ J_a(K, d)`, where `ℐ_S` is the
   ideal of the transform of `𝔞` along `S`; and if `S` is `𝔞`-admissible, the transform of `𝔞`
   along `ρ` is `s'^{-a} (φ₀^* ℐ_S) 𝒪_{X'}`. -/
@[mmp "prop_tzn1_al_general_case_transform_equal"]
public theorem MarkedIdeal.isAdmissible_and_transform_of_equalThrough {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (𝔞 : MarkedIdeal W) :
    -- sequences equal through `φ`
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
      -- `(S', l')` is equal to `(S, l)` through `φ`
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
      (𝔞.IsAdmissible S' ↔ 𝔞.IsAdmissible S) ∧
        (𝔞.IsAdmissible S → (𝔞.transform S').I = (𝔞.transform S).I.comap φ)) ∧
    -- a sequence followed by a block
    (∀ {r : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
      {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) r).X
        (Over.mk (fX ≫ sB))}
      {s : Fin r → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW r X fX DX act s)
      (l : Fin r → Label) (b : ℕ)
      {j : ℕ} {Xτ : Scheme.{u}} {fXτ : Xτ ⟶ B} {DXτ : Xτ.IdealSheafData}
      {actτ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) j).X
        (Over.mk (fXτ ≫ sB))}
      {tτ : Fin j → Γ(Xτ, ⊤)} (τ : CobordantSequence sB DB fX DX j Xτ fXτ DXτ actτ tτ)
      (lτ : Fin j → Label)
      {n' : ℕ} {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
      {act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n').X
        (Over.mk (fX' ≫ sB))}
      {t' : Fin n' → Γ(X', ⊤)} (S' : CobordantSequence sB DB f DW n' X' fX' DX' act' t')
      (l' : Fin n' → Label) (φ : X' ⟶ Xτ),
      -- `(S', l')` is `(S, l)` followed by `(τ, lτ)` with the labels `(b, lτ i)` through `φ`
      CobordantSequence.rec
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
        -- one more step of the block: label `(b, lτ i)`, centres, blow-downs and exceptional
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
        τ lτ n' X' fX' DX' act' t' S' l' φ →
      (𝔞.IsAdmissible S' ↔ 𝔞.IsAdmissible S ∧ (𝔞.transform S).IsAdmissible τ) ∧
        (𝔞.IsAdmissible S' →
          (𝔞.transform S').I = ((𝔞.transform S).transform τ).I.comap φ)) ∧
    -- a sequence followed by one blow-up, up to sections
    (∀ {r : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
      {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) r).X
        (Over.mk (fX ≫ sB))}
      {s : Fin r → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW r X fX DX act s)
      (l : Fin r → Label) (K : X.IdealSheafData) (d : ℕ)
      -- the truncation `(ρ₀, l₀)` of `ρ`, with last stage `X₀`
      {m : ℕ} {X₀ : Scheme.{u}} {fX₀ : X₀ ⟶ B} {DX₀ : X₀.IdealSheafData}
      {act₀ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
        (Over.mk (fX₀ ≫ sB))}
      {t₀ : Fin m → Γ(X₀, ⊤)} (ρ₀ : CobordantSequence sB DB f DW m X₀ fX₀ DX₀ act₀ t₀)
      (l₀ : Fin m → Label)
      -- the last step of `ρ`: the cobordant blow-up `σ'` of `X₀` along `K'^{1/d'}`
      (K' : X₀.IdealSheafData) (d' : ℕ) (hK' : IsToroidalCentre sB DB fX₀ DX₀ K' d')
      (comap_K' : K'.comap act₀.smul.left = K'.comap (snd _ (Over.mk (fX₀ ≫ sB))).left)
      (comap_weightedSectionIdeal' : ∀ e : ℤ,
        (weightedSectionIdeal K' d' e).comap act₀.smul.left =
          (weightedSectionIdeal K' d' e).comap (snd _ (Over.mk (fX₀ ≫ sB))).left)
      {X' : Scheme.{u}} (σ' : X' ⟶ X₀) (s' : Γ(X', ⊤))
      (act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (m + 1)).X
        (Over.mk ((σ' ≫ fX₀) ≫ sB)))
      (isCobordantBlowup' : ∃ _ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (Over.mk (σ' ≫ fX₀ ≫ sB)),
        ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
            (X := Over.mk (σ' ≫ fX₀ ≫ sB)) =
          (lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ _) ≫ act'.smul ∧
        IsCobordantBlowup (fX₀ ≫ sB) K' d' σ' s')
      (smul_comp_σ' : act'.smul.left ≫ σ' =
        ((fst _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ Over.homMk σ') ≫
          act₀.smul).left)
      (smul_s' : act'.smul.left.appTop s' =
        (fst _ _ ≫ snd _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
            ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
          (snd _ (Over.mk ((σ' ≫ fX₀) ≫ sB))).left.appTop s')
      (hX' : IsLogSmoothOver sB DB (σ' ≫ fX₀)
        (DX₀.comap σ' ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s'})).radical)
      (hact' : IsLogAction (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (m + 1)).X sB
          (σ' ≫ fX₀)
        (DX₀.comap σ' ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s'})).radical)
      (φ₀ : X₀ ⟶ X),
      -- `(ρ₀, l₀)` is equal to `(S, l)` through `φ₀`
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
        S l m X₀ fX₀ DX₀ act₀ t₀ ρ₀ l₀ φ₀ →
      -- the last centre of `ρ` has the sections of `K^{1/d}`, through `φ₀`
      (∀ e : ℤ, (weightedSectionIdeal K d e).comap φ₀ = weightedSectionIdeal K' d' e) →
      (𝔞.IsAdmissible (CobordantSequence.snoc ρ₀ K' d' hK' comap_K' comap_weightedSectionIdeal'
          σ' s' act' isCobordantBlowup' smul_comp_σ' smul_s' hX' hact') ↔
        𝔞.IsAdmissible S ∧ (𝔞.transform S).I ≤ weightedSectionIdeal K d 𝔞.m) ∧
      (𝔞.IsAdmissible S →
        (𝔞.transform (CobordantSequence.snoc ρ₀ K' d' hK' comap_K' comap_weightedSectionIdeal'
            σ' s' act' isCobordantBlowup' smul_comp_σ' smul_s' hX' hact')).I =
          cobordantControlledTransform σ' s' ((𝔞.transform S).I.comap φ₀) 𝔞.m)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n X fX DX act s S l n' X' fX' DX' act' s' S' l' φ hφ
    obtain ⟨-, hA, E⟩ := eqThrough_core S l S' l' φ hφ 𝔞.I 𝔞.m
    rw [isAdmissible_iff_admissibleSteps, isAdmissible_iff_admissibleSteps]
    exact ⟨hA, E⟩
  · intro r X fX DX act s S l b j Xτ fXτ DXτ actτ tτ τ lτ n' X' fX' DX' act' t' S' l' φ hφ
    obtain ⟨-, hA, E⟩ := followedThrough_core S l b τ lτ S' l' φ hφ 𝔞.I 𝔞.m
    refine ⟨?_, fun h => E ((isAdmissible_iff_admissibleSteps 𝔞 S').1 h)⟩
    rw [isAdmissible_iff_admissibleSteps, isAdmissible_iff_admissibleSteps,
      isAdmissible_iff_admissibleSteps]
    exact hA
  · intro r X fX DX act s S l K d m X₀ fX₀ DX₀ act₀ t₀ ρ₀ l₀ K' d' hK' cK' cW' X' σ' s' act'
      icb sc ss hX' hact' φ₀ hφ hws
    obtain ⟨hiso, hA, E⟩ := eqThrough_core S l ρ₀ l₀ φ₀ hφ 𝔞.I 𝔞.m
    haveI := hiso
    refine ⟨?_, fun h => ?_⟩
    · rw [isAdmissible_iff_admissibleSteps, isAdmissible_iff_admissibleSteps]
      show (AdmissibleSteps ρ₀ 𝔞.I 𝔞.m ∧
          ρ₀.transform 𝔞.I 𝔞.m ≤ weightedSectionIdeal K' d' 𝔞.m) ↔
        AdmissibleSteps S 𝔞.I 𝔞.m ∧ S.transform 𝔞.I 𝔞.m ≤ weightedSectionIdeal K d 𝔞.m
      rw [hA]
      refine and_congr_right fun h => ?_
      rw [E h, ← hws 𝔞.m]
      exact comap_le_comap_iff_of_isIso φ₀
    · rw [isAdmissible_iff_admissibleSteps] at h
      show cobordantControlledTransform σ' s' (ρ₀.transform 𝔞.I 𝔞.m) 𝔞.m = _
      rw [E h]
      rfl

end MMP

end
