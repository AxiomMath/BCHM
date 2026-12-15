module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.Identifications
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.TestMorphism
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.IsoOfEqualSections
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.DependsOnlyOnSections
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.HomExt
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.ExceptionalNonZeroDivisor
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.PullbackCentre
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.PullbackExtend
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.PullbackStable
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.SectionsPullbackEqual
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealSmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.SmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.DerivativeIdeal.ChartGeneratorsAux

/-!
# Extracting a kept step of an appended block

Let `g : Y ⟶ W` be a test morphism, `(S, l)` a cobordant sequence with labels on the log smooth
`B`-scheme `(W, D_W, f)` with last stage `X`, and `(S^Y, l^Y)` a reduced pullback of `(S, l)` along
`g` with last morphism `h_S : X^Y ⟶ X`. Let `τ` be a cobordant sequence `τ₀` on `X`, with last
stage `V₀`, followed by one step with centre `(K, d)`, blow-down map `σ^τ : V ⟶ V₀`, exceptional
coordinate `s^τ` and label `μ`. Let `σ₀` be a labelled cobordant sequence on `W` with last stage
`X₀` which is `S` followed by `τ₀` with the labels `(b, λ)` through `φ₀ : X₀ ⟶ V₀`, and let `σ` be
`σ₀` followed by one step with centre `(K', d')`, blow-down map `σ' : X' ⟶ X₀`, exceptional
coordinate `s'` and label `(b, μ)`, together with an isomorphism `φ : X' ⟶ V` with
`σ^τ ∘ φ = φ₀ ∘ σ'`, `φ^* s^τ = s'` and `φ₀^* J_e(K, d) = J_e(K', d')`; so `σ` is `S` followed by
`τ` through `φ`.

Let `(T₀, h₀)` be a reduced pullback of `σ₀` along `g`, ending at `X₀^Y`, `(τ₀^Y, h_{τ₀})` a
reduced pullback of `τ₀` along `h_S`, ending at `V₀^Y`, and `ψ₀ : X₀^Y ⟶ V₀^Y` such that `T₀` is
`S^Y` followed by `τ₀^Y` through `ψ₀` and `h_{τ₀} ∘ ψ₀ = φ₀ ∘ h₀`. Suppose the reduced pullback `T`
of `σ` along `g` keeps the last index: `K' 𝒪_{X₀^Y} ≠ 𝒪` and `T` is `T₀` followed by the cobordant
blow-up `σ'^Y : X'^Y ⟶ X₀^Y` along `(K' 𝒪_{X₀^Y})^{1/d'}`, with exceptional coordinate `s'^Y` and
last morphism `h_T` lying over `h₀` with `h_T^* s' = s'^Y`. Then `K 𝒪_{V₀^Y} ≠ 𝒪`, and the reduced
pullback of `τ` along `h_S` keeps the last index as well: there are the cobordant blow-up
`σ^{τY} : V^Y ⟶ V₀^Y` along `(K 𝒪_{V₀^Y})^{1/d}`, a last morphism `h_τ : V^Y ⟶ V` making `τ₀^Y`
followed by this step a reduced pullback of `τ` along `h_S`, and an isomorphism `ψ : X'^Y ⟶ V^Y`
such that `T` is `S^Y` followed by `τ^Y` through `ψ` and `h_τ ∘ ψ = φ ∘ h_T`.

## Main results

* `CobordantSequence.IsReducedPullback.exists_followedThrough_of_keep`: the kept last step of the
  reduced pullback of a sequence followed by a block is the kept last step of the reduced pullback
  of the block, through an isomorphism of the last stages.

## Implementation notes

* The relation "`σ` is `S` followed by `τ` with the labels `(b, λ)` through `φ`" is written out
  by the recursor of `CobordantSequence`, exactly as in the hypothesis of
  `CobordantSequence.isIso_of_followedThrough`; it appears for `σ₀`, for `T₀` and, in the
  conclusion, for `T`. The relation for `σ` is not a hypothesis: it is the relation for `σ₀`
  together with the conditions on `φ` and the label `(b, μ)` of the last step of `σ`.
* That `T` is a reduced pullback of `σ` keeping the last index is given by the data of the
  constructor `CobordantSequence.IsReducedPullback.keep`: the reduced pullback `(T₀, h₀)`,
  `K'.comap h₀ ≠ ⊤`, and the conditions `h_T ≫ σ' = σ'^Y ≫ h₀`, `h_T^* s' = s'^Y` on the last
  morphism.
* The constructed last step of `τ^Y` (its centre conditions, the blow-up, the lifted action and the
  log smoothness) is existentially quantified, as in
  `CobordantSequence.IsReducedPullback.exists_keep`.
* Of the last step of `σ` only what the argument uses is assumed: its centre `(K', d')` is a
  centre on `X₀` whose ideals of sections are stable under the torus of `X₀`, and `σ'`, `s'` are
  matched with `σ^τ`, `s^τ` by `φ`. The cobordant blow-up `σ'` and its lifted action are not
  needed, since `σ' = φ ≫ σ^τ ≫ φ₀⁻¹` is determined by the identifications.
* Only `σ₀` is assumed to be labelled: the labellings of `S` and `τ₀` are not needed. The base
  field is algebraically closed of characteristic zero.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §7.3.4
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- A test morphism is a morphism over `k`: `g` commutes with the structure morphisms to
`Spec k`. -/
private theorem IsTestMorphism.comp_structure_eq {k : Type u} [Field k] {B W B' Y : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {fY : Y ⟶ B'} {DY : Y.IdealSheafData}
    {g : Y ⟶ W} (hg : IsTestMorphism sB DB f DW sB' DB' fY DY g) :
    g ≫ f ≫ sB = fY ≫ sB' := by
  cases hg with
  | of_smooth g => exact (Category.assoc _ _ _).symm
  | of_isNormalizedBaseChange hβ hbc =>
    obtain ⟨_, e, h1, h2, _⟩ := hbc
    rw [← h1, ← h2, ← hβ.comp_eq]
    simp only [Category.assoc, Limits.pullback.condition_assoc]

/-- The last stage of a cobordant sequence is a log smooth `B`-scheme. -/
private theorem isLogSmoothOver_of_cobordantSequence {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) :
    IsLogSmoothOver sB DB fX DX := by
  cases S with
  | nil hW => exact hW
  | snoc _ _ _ _ _ _ _ _ _ _ _ _ hX' _ => exact hX'

/-- A cobordant blow-up along `K₁^{1/d₁}` is a cobordant blow-up along `K₂^{1/d₂}` whenever the
two fractional ideals have the same ideals of sections. -/
private theorem isCobordantBlowup_of_weightedSectionIdeal_eq {k : Type u} [Field k]
    {W W' : Scheme.{u}} {p : W ⟶ Spec (.of k)} {K₁ K₂ : W.IdealSheafData} {d₁ d₂ : ℕ}
    {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]
    (h : ∀ e : ℤ, weightedSectionIdeal K₁ d₁ e = weightedSectionIdeal K₂ d₂ e)
    (hσ : IsCobordantBlowup p K₁ d₁ σ s) : IsCobordantBlowup p K₂ d₂ σ s := by
  have hR : weightedReesAlgebra K₁ d₁ = weightedReesAlgebra K₂ d₂ := by
    funext U
    ext f
    change (∀ e : ℤ, f.coeff (-e) ∈ (weightedSectionIdeal K₁ d₁ e).ideal U) ↔
      (∀ e : ℤ, f.coeff (-e) ∈ (weightedSectionIdeal K₂ d₂ e).ideal U)
    simp only [h]
  have hV : weightedReesVertexIdeal K₁ d₁ = weightedReesVertexIdeal K₂ d₂ := by
    funext U
    simp only [weightedReesVertexIdeal, hR]
  refine ⟨hσ.smul_comp, fun U => ?_⟩
  have := hσ.exists_chart U
  rw [hR, hV] at this
  exact this

set_option maxHeartbeats 800000 in
/-- **Extracting a kept step of an appended block.** Let `g : Y ⟶ W` be a test morphism, `(S, l)`
a cobordant sequence on `(W, D_W, f)` ending at `X`, `IsReducedPullback g S l S^Y l^Y h_S`, and
`τ = τ₀ ⁀ (K, d, σ^τ, s^τ, μ)` a cobordant sequence on `X`. Let the labelled `(σ₀, l₀)` be `(S, l)`
followed by `τ₀` with the labels `(b, λ)` through `φ₀`, `σ = σ₀ ⁀ (K', d', σ', s', (b, μ))` and
`φ` an isomorphism with `φ ≫ σ^τ = σ' ≫ φ₀`, `φ^* s^τ = s'` and `φ₀^* J_e(K, d) = J_e(K', d')`.
Let `IsReducedPullback g σ₀ l₀ T₀ l_{T₀} h₀`,
`IsReducedPullback h_S τ₀ l_{τ₀} τ₀^Y l_{τ₀}^Y h_{τ₀}`, and `T₀` be `S^Y` followed by `τ₀^Y`
through `ψ₀` with `ψ₀ ≫ h_{τ₀} = h₀ ≫ φ₀`. If the reduced pullback
`T = T₀ ⁀ ((K'.comap h₀)^{1/d'}, σ'^Y, s'^Y, (b, μ))` of `σ` keeps the last index, with last
morphism `h_T`, then `K.comap h_{τ₀} ≠ ⊤`, and there are the kept step
`τ^Y = τ₀^Y ⁀ ((K.comap h_{τ₀})^{1/d}, σ^{τY}, s^{τY}, μ)` with last morphism `h_τ` lying over
`h_{τ₀}`, a reduced pullback of `τ` along `h_S`, and an isomorphism `ψ` such that `T` is `S^Y`
followed by `τ^Y` with the labels `(b, λ)` through `ψ` and `ψ ≫ h_τ = h_T ≫ φ`. -/
@[mmp "lem_tzn1_al_general_blocks_pullback_block_keep"]
public theorem CobordantSequence.IsReducedPullback.exists_followedThrough_of_keep
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {B W B' Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {fY : Y ⟶ B'}
    {DY : Y.IdealSheafData} {g : Y ⟶ W} (hg : IsTestMorphism sB DB f DW sB' DB' fY DY g)
    -- the sequence `(S, l)` on `W`, with last stage `X`
    {r : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {actX : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) r).X
      (Over.mk (fX ≫ sB))}
    {sX : Fin r → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW r X fX DX actX sX)
    (l : Fin r → Label)
    -- its reduced pullback `(S^Y, l^Y)` along `g`, with last stage `X^Y` and last morphism `h_S`
    {rY : ℕ} {XY : Scheme.{u}} {fXY : XY ⟶ B'} {DXY : XY.IdealSheafData}
    {actXY : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) rY).X
      (Over.mk (fXY ≫ sB'))}
    {sXY : Fin rY → Γ(XY, ⊤)} (SY : CobordantSequence sB' DB' fY DY rY XY fXY DXY actXY sXY)
    (lY : Fin rY → Label) {hS : XY ⟶ X} (HS : IsReducedPullback g S l SY lY hS) (b : ℕ)
    -- the block `τ₀` on `X`, with last stage `V₀`
    {j : ℕ} {V₀ : Scheme.{u}} {fV₀ : V₀ ⟶ B} {DV₀ : V₀.IdealSheafData}
    {actV₀ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) j).X
      (Over.mk (fV₀ ≫ sB))}
    {tV₀ : Fin j → Γ(V₀, ⊤)} (τ₀ : CobordantSequence sB DB fX DX j V₀ fV₀ DV₀ actV₀ tV₀)
    (lτ₀ : Fin j → Label)
    -- the last step of `τ`: centre `(K, d)` on `V₀`, blow-down `στ : V ⟶ V₀`, coordinate `sτ`
    {K : V₀.IdealSheafData} {d : ℕ} {hK : IsToroidalCentre sB DB fV₀ DV₀ K d}
    {comap_K : K.comap actV₀.smul.left = K.comap (snd _ (Over.mk (fV₀ ≫ sB))).left}
    {comap_weightedSectionIdeal : ∀ e : ℤ,
      (weightedSectionIdeal K d e).comap actV₀.smul.left =
        (weightedSectionIdeal K d e).comap (snd _ (Over.mk (fV₀ ≫ sB))).left}
    {V : Scheme.{u}} {στ : V ⟶ V₀} {sτ : Γ(V, ⊤)}
    {actV : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (j + 1)).X
      (Over.mk ((στ ≫ fV₀) ≫ sB))}
    {isCobordantBlowup : ∃ _ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Over.mk (στ ≫ fV₀ ≫ sB)),
      ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := Over.mk (στ ≫ fV₀ ≫ sB)) =
        (lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ _) ≫ actV.smul ∧
      IsCobordantBlowup (fV₀ ≫ sB) K d στ sτ}
    {smul_comp_σ : actV.smul.left ≫ στ =
      ((fst _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ Over.homMk στ) ≫
        actV₀.smul).left}
    {smul_s : actV.smul.left.appTop sτ =
      (fst _ _ ≫ snd _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd _ (Over.mk ((στ ≫ fV₀) ≫ sB))).left.appTop sτ}
    {hV : IsLogSmoothOver sB DB (στ ≫ fV₀)
      (DV₀.comap στ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {sτ})).radical}
    {hactV : IsLogAction (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (j + 1)).X sB
        (στ ≫ fV₀)
      (DV₀.comap στ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {sτ})).radical}
    (μ : Label)
    -- the labelled sequence `(σ₀, l₀)` on `W`, with last stage `X₀`
    {n : ℕ} {X₀ : Scheme.{u}} {fX₀ : X₀ ⟶ B} {DX₀ : X₀.IdealSheafData}
    {actX₀ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX₀ ≫ sB))}
    {tX₀ : Fin n → Γ(X₀, ⊤)} (σ₀ : CobordantSequence sB DB f DW n X₀ fX₀ DX₀ actX₀ tX₀)
    (l₀ : Fin n → Label) (hl₀ : σ₀.IsLabelling l₀) (φ₀ : X₀ ⟶ V₀)
    -- `(σ₀, l₀)` is `(S, l)` followed by `(τ₀, lτ₀)` with the labels `(b, λ)` through `φ₀`
    (hφ₀ : CobordantSequence.rec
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
      τ₀ lτ₀ n X₀ fX₀ DX₀ actX₀ tX₀ σ₀ l₀ φ₀)
    -- the last step of `σ`: centre `(K', d')` on `X₀`, blow-down `σ' : X' ⟶ X₀`, coordinate `s'`
    {K' : X₀.IdealSheafData} {d' : ℕ} (hK' : IsToroidalCentre sB DB fX₀ DX₀ K' d')
    (comap_weightedSectionIdeal' : ∀ e : ℤ,
      (weightedSectionIdeal K' d' e).comap actX₀.smul.left =
        (weightedSectionIdeal K' d' e).comap (snd _ (Over.mk (fX₀ ≫ sB))).left)
    {X' : Scheme.{u}} {σ' : X' ⟶ X₀} {s' : Γ(X', ⊤)}
    -- the identification `φ : X' ⟶ V` of the last steps, so that `σ` is `S` followed by `τ`
    (φ : X' ⟶ V) (hφ : IsIso φ) (comp_φ : φ ≫ στ = σ' ≫ φ₀) (appTop_φ : φ.appTop sτ = s')
    (comap_φ₀ : ∀ e : ℤ,
      (weightedSectionIdeal K d e).comap φ₀ = weightedSectionIdeal K' d' e)
    -- the reduced pullback `(T₀, l_{T₀})` of `(σ₀, l₀)` along `g`, with last morphism `h₀`
    {m : ℕ} {X₀Y : Scheme.{u}} {fX₀Y : X₀Y ⟶ B'} {DX₀Y : X₀Y.IdealSheafData}
    {actX₀Y : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fX₀Y ≫ sB'))}
    {tX₀Y : Fin m → Γ(X₀Y, ⊤)} {T₀ : CobordantSequence sB' DB' fY DY m X₀Y fX₀Y DX₀Y actX₀Y tX₀Y}
    {lT₀ : Fin m → Label} {h₀ : X₀Y ⟶ X₀} (H₀ : IsReducedPullback g σ₀ l₀ T₀ lT₀ h₀)
    -- the reduced pullback `(τ₀^Y, l_{τ₀}^Y)` of `(τ₀, lτ₀)` along `h_S`, with last morphism
    -- `h_{τ₀}`
    {jY : ℕ} {V₀Y : Scheme.{u}} {fV₀Y : V₀Y ⟶ B'} {DV₀Y : V₀Y.IdealSheafData}
    {actV₀Y : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) jY).X
      (Over.mk (fV₀Y ≫ sB'))}
    {tV₀Y : Fin jY → Γ(V₀Y, ⊤)}
    {τ₀Y : CobordantSequence sB' DB' fXY DXY jY V₀Y fV₀Y DV₀Y actV₀Y tV₀Y}
    {lτ₀Y : Fin jY → Label} {hτ₀ : V₀Y ⟶ V₀} (Hτ₀ : IsReducedPullback hS τ₀ lτ₀ τ₀Y lτ₀Y hτ₀)
    -- `(T₀, l_{T₀})` is `(S^Y, l^Y)` followed by `(τ₀^Y, l_{τ₀}^Y)` through `ψ₀`
    (ψ₀ : X₀Y ⟶ V₀Y)
    (hψ₀ : CobordantSequence.rec
      (motive := fun j Xτ _ _ _ _ _ ↦ (Fin j → Label) →
        ∀ (n' : ℕ) (X' : Scheme.{u}) (fX' : X' ⟶ B') (DX' : X'.IdealSheafData)
          (act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n').X
            (Over.mk (fX' ≫ sB')))
          (t' : Fin n' → Γ(X', ⊤)),
          CobordantSequence sB' DB' fY DY n' X' fX' DX' act' t' → (Fin n' → Label) →
            (X' ⟶ Xτ) → Prop)
      (fun _ _ n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ ↦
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
          SY lY n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ)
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
      τ₀Y lτ₀Y m X₀Y fX₀Y DX₀Y actX₀Y tX₀Y T₀ lT₀ ψ₀)
    (comp_ψ₀ : ψ₀ ≫ hτ₀ = h₀ ≫ φ₀)
    -- the kept last step of `T`: the blow-up `σ'^Y : X'^Y ⟶ X₀^Y` along `(K'.comap h₀)^{1/d'}`
    {hK'Y : IsToroidalCentre sB' DB' fX₀Y DX₀Y (K'.comap h₀) d'}
    {comap_K'Y : (K'.comap h₀).comap actX₀Y.smul.left =
      (K'.comap h₀).comap (snd _ (Over.mk (fX₀Y ≫ sB'))).left}
    {comap_weightedSectionIdeal'Y : ∀ e : ℤ,
      (weightedSectionIdeal (K'.comap h₀) d' e).comap actX₀Y.smul.left =
        (weightedSectionIdeal (K'.comap h₀) d' e).comap (snd _ (Over.mk (fX₀Y ≫ sB'))).left}
    {X'Y : Scheme.{u}} {σ'Y : X'Y ⟶ X₀Y} {s'Y : Γ(X'Y, ⊤)}
    {actX'Y : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (m + 1)).X
      (Over.mk ((σ'Y ≫ fX₀Y) ≫ sB'))}
    {isCobordantBlowup'Y : ∃ _ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Over.mk (σ'Y ≫ fX₀Y ≫ sB')),
      ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := Over.mk (σ'Y ≫ fX₀Y ≫ sB')) =
        (lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ _) ≫ actX'Y.smul ∧
      IsCobordantBlowup (fX₀Y ≫ sB') (K'.comap h₀) d' σ'Y s'Y}
    {smul_comp_σ'Y : actX'Y.smul.left ≫ σ'Y =
      ((fst _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ Over.homMk σ'Y) ≫
        actX₀Y.smul).left}
    {smul_s'Y : actX'Y.smul.left.appTop s'Y =
      (fst _ _ ≫ snd _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd _ (Over.mk ((σ'Y ≫ fX₀Y) ≫ sB'))).left.appTop s'Y}
    {hX'Y : IsLogSmoothOver sB' DB' (σ'Y ≫ fX₀Y)
      (DX₀Y.comap σ'Y ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s'Y})).radical}
    {hactX'Y : IsLogAction (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (m + 1)).X sB'
        (σ'Y ≫ fX₀Y)
      (DX₀Y.comap σ'Y ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s'Y})).radical}
    -- the last index of `σ` is kept along `h₀`, with last morphism `h_T : X'^Y ⟶ X'`
    (comap_ne_top : K'.comap h₀ ≠ ⊤) (hT : X'Y ⟶ X') (comp_σ : hT ≫ σ' = σ'Y ≫ h₀)
    (appTop_s : hT.appTop s' = s'Y) :
    K.comap hτ₀ ≠ ⊤ ∧
    ∃ (hKY : IsToroidalCentre sB' DB' fV₀Y DV₀Y (K.comap hτ₀) d)
      (comap_KY : (K.comap hτ₀).comap actV₀Y.smul.left =
        (K.comap hτ₀).comap (snd _ (Over.mk (fV₀Y ≫ sB'))).left)
      (comap_weightedSectionIdealY : ∀ e : ℤ,
        (weightedSectionIdeal (K.comap hτ₀) d e).comap actV₀Y.smul.left =
          (weightedSectionIdeal (K.comap hτ₀) d e).comap (snd _ (Over.mk (fV₀Y ≫ sB'))).left)
      (VY : Scheme.{u}) (στY : VY ⟶ V₀Y) (sτY : Γ(VY, ⊤))
      (actVY : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (jY + 1)).X
        (Over.mk ((στY ≫ fV₀Y) ≫ sB')))
      (isCobordantBlowupY : ∃ _ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (Over.mk (στY ≫ fV₀Y ≫ sB')),
        ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
            (X := Over.mk (στY ≫ fV₀Y ≫ sB')) =
          (lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ _) ≫ actVY.smul ∧
        IsCobordantBlowup (fV₀Y ≫ sB') (K.comap hτ₀) d στY sτY)
      (smul_comp_σY : actVY.smul.left ≫ στY =
        ((fst _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ Over.homMk στY) ≫
          actV₀Y.smul).left)
      (smul_sY : actVY.smul.left.appTop sτY =
        (fst _ _ ≫ snd _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
            ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
          (snd _ (Over.mk ((στY ≫ fV₀Y) ≫ sB'))).left.appTop sτY)
      (hVY : IsLogSmoothOver sB' DB' (στY ≫ fV₀Y)
        (DV₀Y.comap στY ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {sτY})).radical)
      (hactVY : IsLogAction (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (jY + 1)).X sB'
          (στY ≫ fV₀Y)
        (DV₀Y.comap στY ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {sτY})).radical)
      (hτ : VY ⟶ V) (ψ : X'Y ⟶ VY),
      -- `h_τ` lies over `h_{τ₀}` and pulls `s^τ` back to `s^{τY}`
      hτ ≫ στ = στY ≫ hτ₀ ∧ hτ.appTop sτ = sτY ∧
      -- `τ^Y = τ₀^Y ⁀ (K.comap h_{τ₀})^{1/d}` is a reduced pullback of `τ` along `h_S`
      IsReducedPullback hS
        (CobordantSequence.snoc τ₀ K d hK comap_K comap_weightedSectionIdeal στ sτ actV
          isCobordantBlowup smul_comp_σ smul_s hV hactV)
        (Fin.snoc (α := fun _ ↦ Label) lτ₀ μ)
        (CobordantSequence.snoc τ₀Y (K.comap hτ₀) d hKY comap_KY comap_weightedSectionIdealY
          στY sτY actVY isCobordantBlowupY smul_comp_σY smul_sY hVY hactVY)
        (Fin.snoc (α := fun _ ↦ Label) lτ₀Y μ) hτ ∧
      IsIso ψ ∧
      -- `T` is `(S^Y, l^Y)` followed by `τ^Y` with the labels `(b, λ)` through `ψ`
      CobordantSequence.rec
        (motive := fun j Xτ _ _ _ _ _ ↦ (Fin j → Label) →
          ∀ (n' : ℕ) (X' : Scheme.{u}) (fX' : X' ⟶ B') (DX' : X'.IdealSheafData)
            (act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
              (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n').X
              (Over.mk (fX' ≫ sB')))
            (t' : Fin n' → Γ(X', ⊤)),
            CobordantSequence sB' DB' fY DY n' X' fX' DX' act' t' → (Fin n' → Label) →
              (X' ⟶ Xτ) → Prop)
        (fun _ _ n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ ↦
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
            SY lY n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ)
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
        (CobordantSequence.snoc τ₀Y (K.comap hτ₀) d hKY comap_KY comap_weightedSectionIdealY
          στY sτY actVY isCobordantBlowupY smul_comp_σY smul_sY hVY hactVY)
        (Fin.snoc (α := fun _ ↦ Label) lτ₀Y μ) _ _ _ _ _ _
        (CobordantSequence.snoc T₀ (K'.comap h₀) d' hK'Y comap_K'Y comap_weightedSectionIdeal'Y
          σ'Y s'Y actX'Y isCobordantBlowup'Y smul_comp_σ'Y smul_s'Y hX'Y hactX'Y)
        (Fin.snoc (α := fun _ ↦ Label) lT₀
          ⟨((b : ℚ≥0) : WithTop ℚ≥0) :: μ.1, List.cons_ne_nil _ _⟩) ψ ∧
      -- `h_τ ∘ ψ = φ ∘ h_T`
      ψ ≫ hτ = hT ≫ φ := by
  have hd : 0 < d := hK.pos
  have hd' : 0 < d' := hK'.pos
  obtain ⟨hφ₀iso, hφ₀f, hφ₀D⟩ :=
    CobordantSequence.isIso_of_followedThrough S l b τ₀ lτ₀ σ₀ l₀ φ₀ hφ₀
  obtain ⟨hψ₀iso, hψ₀f, hψ₀D⟩ :=
    CobordantSequence.isIso_of_followedThrough SY lY b τ₀Y lτ₀Y T₀ lT₀ ψ₀ hψ₀
  haveI := hφ₀iso
  haveI := hψ₀iso
  have hJL : ∀ e : ℤ, weightedSectionIdeal (K.comap φ₀) d e = weightedSectionIdeal K' d' e :=
    fun e => by rw [weightedSectionIdeal_comap_of_smooth φ₀ K hd e, comap_φ₀ e]
  have hLc : IsToroidalCentre sB DB fX₀ DX₀ (K.comap φ₀) d := by
    have h := hK.comap_of_smooth φ₀
    rwa [Helpers_lem_tzn1_cb_monomial_center_derivations_chart_generators.radical_comap_eq
      (isLogSmoothOver_of_cobordantSequence τ₀).isReduced φ₀, hφ₀D, hφ₀f] at h
  obtain ⟨hLL, hLc', -, -, -⟩ :=
    weightedSectionIdeal_weightedSectionIdeal_and_isCobordantBlowup_iff sB DB fX₀ DX₀
      (K.comap φ₀) hd
  have hKbc := hLc'.2 hLc
  have hKbst : (weightedSectionIdeal (K.comap φ₀) d d).comap actX₀.smul.left =
      (weightedSectionIdeal (K.comap φ₀) d d).comap (snd _ (Over.mk (fX₀ ≫ sB))).left := by
    rw [hJL]
    exact comap_weightedSectionIdeal' d
  have hKbY := IsReducedPullback.isToroidalCentre_comap_of_isTestMorphism hg hl₀ H₀ hKbc hKbst
  obtain ⟨hJA, hAtop⟩ := weightedSectionIdeal_comap_eq_of_weightedSectionIdeal_eq h₀ hd hd' hJL
  obtain ⟨hJ2, -⟩ := weightedSectionIdeal_comap_eq_of_weightedSectionIdeal_eq h₀ hd hd hLL
  have hAc : IsToroidalCentre sB' DB' fX₀Y DX₀Y ((K.comap φ₀).comap h₀) d := by
    obtain ⟨-, h1, -, -, -⟩ := weightedSectionIdeal_weightedSectionIdeal_and_isCobordantBlowup_iff
      sB' DB' fX₀Y DX₀Y ((weightedSectionIdeal (K.comap φ₀) d d).comap h₀) hd
    obtain ⟨-, h2, -, -, -⟩ := weightedSectionIdeal_weightedSectionIdeal_and_isCobordantBlowup_iff
      sB' DB' fX₀Y DX₀Y ((K.comap φ₀).comap h₀) hd
    have h3 := h1.2 hKbY
    rw [hJ2] at h3
    exact h2.1 h3
  have hA : (K.comap φ₀).comap h₀ = (K.comap hτ₀).comap ψ₀ := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, comp_ψ₀]
  have hne : K.comap hτ₀ ≠ ⊤ := by
    intro htop
    apply comap_ne_top
    rw [← hAtop, hA, htop, Scheme.IdealSheafData.comap_top]
  have hKY : IsToroidalCentre sB' DB' fV₀Y DV₀Y (K.comap hτ₀) d := by
    have h := hAc.comap_of_smooth (inv ψ₀)
    rw [Helpers_lem_tzn1_cb_monomial_center_derivations_chart_generators.radical_comap_eq
      (isLogSmoothOver_of_cobordantSequence T₀).isReduced (inv ψ₀), ← hψ₀D, ← hψ₀f, hA] at h
    simpa only [← Scheme.IdealSheafData.comap_comp, IsIso.inv_hom_id, IsIso.inv_hom_id_assoc,
      Scheme.IdealSheafData.comap_id] using h
  obtain ⟨hhS, -⟩ := IsReducedPullback.exists_isMonHom_smul_comp_eq
    (IsTestMorphism.comp_structure_eq hg) HS
  obtain ⟨-, -, -, -, hst⟩ := IsReducedPullback.exists_isMonHom_smul_comp_eq hhS Hτ₀
  obtain ⟨comap_KY, hwsiY⟩ := hst K comap_K
  have comap_wsiY := hwsiY d hd
  obtain ⟨VY, στY, sτY, actVY, icbY, smσY, smsY, hVY, hactVY, hτ, hτ1, hτ2, Hτ⟩ :=
    IsReducedPullback.exists_keep (hK := hK) (comap_K := comap_K)
      (comap_weightedSectionIdeal := comap_weightedSectionIdeal) (act' := actV)
      (isCobordantBlowup := isCobordantBlowup) (smul_comp_σ := smul_comp_σ) (smul_s := smul_s)
      (hX' := hV) (hact' := hactV) Hτ₀ μ hne hKY comap_KY comap_wsiY
  obtain ⟨inst'Y, -, hσ'Y⟩ := id isCobordantBlowup'Y
  obtain ⟨instτY, -, hστY⟩ := id icbY
  obtain ⟨instτ, -, hστ⟩ := id isCobordantBlowup
  have hσA : IsCobordantBlowup (fX₀Y ≫ sB') ((K.comap φ₀).comap h₀) d σ'Y s'Y :=
    isCobordantBlowup_of_weightedSectionIdeal_eq (fun e => (hJA e).symm) hσ'Y
  have hJψ : ∀ e : ℤ, (weightedSectionIdeal (K.comap hτ₀) d e).comap ψ₀ =
      weightedSectionIdeal ((K.comap φ₀).comap h₀) d e := fun e => by
    rw [← weightedSectionIdeal_comap_of_smooth ψ₀ _ hd e, hA]
  obtain ⟨⟨ψ, ⟨hψ1, hψ2⟩, -⟩, hψiso⟩ :=
    IsCobordantBlowup.existsUnique_iso_of_weightedSectionIdeal_eq ψ₀ hd hJψ hσA hστY
  have hs : (ψ ≫ hτ).appTop sτ = Scheme.Hom.appTop (𝟙 X'Y) s'Y := by
    rw [Scheme.Hom.comp_appTop]
    simp [hτ2, hψ2]
  have hs' : (hT ≫ φ).appTop sτ = Scheme.Hom.appTop (𝟙 X'Y) s'Y := by
    rw [Scheme.Hom.comp_appTop]
    simp [appTop_φ, appTop_s]
  have hc : (ψ ≫ hτ) ≫ στ = (hT ≫ φ) ≫ στ := by
    simp only [Category.assoc]
    rw [hτ1, reassoc_of% hψ1, comp_ψ₀, comp_φ, reassoc_of% comp_σ]
  have hreg : ∀ O : X'Y.Opens, ((ψ ≫ hτ).appTop sτ |_ O) ∈ nonZeroDivisors Γ(X'Y, O) := by
    intro O
    rw [hs]
    exact hσ'Y.appLE_mem_nonZeroDivisors (𝟙 X'Y) O
  have hcomm : ψ ≫ hτ = hT ≫ φ :=
    @IsCobordantBlowup.hom_ext _ _ _ _ _ _ _ _ _ instτ hστ _ _ _ hc (hs.trans hs'.symm) hreg
  refine ⟨hne, hKY, comap_KY, comap_wsiY, VY, στY, sτY, actVY, icbY, smσY, smsY, hVY, hactVY,
    hτ, ψ, hτ1, hτ2, Hτ, hψiso ψ hψ1 hψ2, ?_, hcomm⟩
  refine ⟨?_, ψ₀, ?_, fun e => (hJψ e).trans (hJA e), hψiso ψ hψ1 hψ2, hψ1, hψ2⟩
  · simp only [Fin.snoc_last]
  · simpa only [Fin.init_snoc] using hψ₀

end MMP

end
