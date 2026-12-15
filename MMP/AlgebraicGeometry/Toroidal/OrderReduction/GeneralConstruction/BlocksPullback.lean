module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Functor.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Defs
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.TestMorphism
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.Stage
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.Admissible
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.AppendedBlockPullback
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.StepOnePullback
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.PullbackCleanPart
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.TransformPullback
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.EmptyBlock
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.Replace
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.LogOrder
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.ReducedPullback
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.MonomialSaturation
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Labelling
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.SmoothDefined
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.ReducedPullback
public import MMP.AlgebraicGeometry.Toroidal.Saturation.LogCleanPullback
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.TorusStable.CleanPart
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.Stage
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.Exists
public import MMP.AlgebraicGeometry.Morphisms.VarietyFibreDimension
public import MMP.AlgebraicGeometry.Resolution.BlowupChartClosedImmersion
public import MMP.AlgebraicGeometry.Singularities.CyclicCover.Basic
public import MMP.AlgebraicGeometry.StalkValuationRing
public import MMP.AlgebraicGeometry.Variety.SmoothEmbedding
public import MMP.AlgebraicGeometry.Normalization.BlowupActionLift
public import MMP.RingTheory.RegularLocalRing.QuotientRegularIff

/-!
# The general construction pulls back block by block

Let `n ≥ 0`, let `𝓜'` be an order reduction functor on `𝒞_n^max` (`IsLogOrderReductionFunctor`),
let `(W, ℐ, a) ∈ 𝒞_n` with `ℐ` logarithmically clean (`IsLogClean`), and let `g : Y → W` be a test
morphism (`IsTestMorphism`) with `(Y, g^*ℐ, a) ∈ 𝒞_n`. Suppose the general construction `𝓖(𝓜')`
(`generalConstruction`) on `(W, ℐ, a)` reaches a stage `(W_N, T_N)` of Step 2 after Step 1 and `N`
blocks, all of them sequences, and let `σ_N` be the labelled cobordant sequence constructed up to
that stage. Then the construction on `(Y, g^*ℐ, a)` reaches a stage of Step 2 whose sequence
constructed so far is the reduced pullback `g^*σ_N` (`CobordantSequence.IsReducedPullback`).

## Main results

* `IsTestMorphism.exists_isReducedPullback_generalConstruction_stage`: a stage of Step 2 of the
  general construction on `(W, ℐ, a)` pulls back along a test morphism to a stage of Step 2 of the
  general construction on `(Y, g^*ℐ, a)`.

## Implementation notes

* A stage of Step 2 after `N` blocks is described as in `generalConstruction`, by the initial part
  of a run: a chain `σ_0, …, σ_N` of labelled cobordant sequences on `W`, where `σ_0` is the
  outcome of Step 1 and, for `k < N`, the running transform `ℐ_k` is balanced, the maximum `b_k` of
  the logarithmic order of its clean part is finite and `≥ a`, the equivariant value
  `𝓜'^{T_k}(W_k, ℐ_k^cln, b_k)` is a sequence `τ_k`, and `σ_{k+1}` is `σ_k` followed by `τ_k` with
  the labels `(b_k, λ)`. The comparisons of labelled sequences are the ones of
  `generalConstruction`, written out verbatim; the stage predicate is stated once for an arbitrary
  base and applied to `W` and to `Y`.
* The number of blocks on `Y` is not required to be `N`: when the number `b^Y` on `Y` is smaller
  than `b_k`, the pulled-back block `h_k^*τ_k` is empty and the stage on `Y` stays the same.
* `(Y, g^*ℐ, a) ∈ 𝒞_n` is stated by its log smoothness and the bound on its charts; that its base
  is an SNC base follows from `IsTestMorphism`, and `1 ≤ a` is the hypothesis on `W`.
* The source works over `ℂ`; the base field is assumed algebraically closed of characteristic
  zero, as for the equivariant values and the clean parts along reduced pullbacks.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §7.3.4
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185], §2.9, Case B
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- The base of the source of a test morphism is an SNC base. -/
private theorem isSNCBase_of_isTestMorphism {k : Type u} [Field k]
    {B W B' Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {fY : Y ⟶ B'}
    {DY : Y.IdealSheafData} {g : Y ⟶ W} (hg : IsTestMorphism sB DB f DW sB' DB' fY DY g)
    (hB : IsSNCBase sB DB) : IsSNCBase sB' DB' := by
  cases hg with
  | of_smooth g => exact hB
  | of_isNormalizedBaseChange hβ hbc => exact hβ.isSNCBase_source

/-- Reduced pullbacks of labelled cobordant sequences along test morphisms are defined. -/
private theorem exists_isReducedPullback_of_isTestMorphism {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k]
    {B W B' Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {fY : Y ⟶ B'}
    {DY : Y.IdealSheafData} {g : Y ⟶ W} (hg : IsTestMorphism sB DB f DW sB' DB' fY DY g)
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {l : Fin n → Label} (hl : S.IsLabelling l) :
    ∃ (m : ℕ) (Z : Scheme.{u}) (fZ : Z ⟶ B') (DZ : Z.IdealSheafData)
      (actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
        (Over.mk (fZ ≫ sB')))
      (t : Fin m → Γ(Z, ⊤))
      (S' : CobordantSequence sB' DB' fY DY m Z fZ DZ actZ t)
      (l' : Fin m → Label) (h : Z ⟶ X),
      CobordantSequence.IsReducedPullback g S l S' l' h := by
  cases hg with
  | of_smooth g => exact S.exists_isReducedPullback_of_smooth l g
  | of_isNormalizedBaseChange hβ hbc =>
    obtain ⟨X'', gX, fX'', DX'', act'', S'', hrp, -⟩ :=
      hl.exists_isReducedPullback_of_isNormalizedBaseChange hβ hbc
    exact ⟨_, X'', fX'', DX'', act'', _, S'', l, gX, hrp⟩

/-- The clean part of a stable balanced ideal on the last stage of a cobordant sequence is
stable. -/
private theorem cleanPart_stable_of_cobordantSequence {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData}
    {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fX ≫ sB))}
    {t : Fin m → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW m X fX DX act t)
    {L : X.IdealSheafData} (hbal : IsBalanced sB DB fX DX L)
    (hL : L.comap act.smul.left = L.comap (snd _ (Over.mk (fX ≫ sB))).left) :
    (cleanPart sB fX DX L).comap act.smul.left =
      (cleanPart sB fX DX L).comap (snd _ (Over.mk (fX ≫ sB))).left := by
  have hX := gs_isLogSmoothOver S
  have hactS := gs_isLogAction S
  letI : GrpObj (GSTor k m).X := torusGrp k m
  haveI : Smooth (GSTor k m).X.hom := smooth_torusMon k m
  exact comap_smul_cleanPart_eq_comap_snd hX (GSTor k m).X hactS hbal hL

/-- An appended block may be replaced by an equal block: if `(S', l')` is `(S, l)` followed by
`(τ, lτ)` with the labels `(b, λ)` through `φ`, and `(τ, lτ)` is equal to `(τ', lτ')` through `χ`,
then `(S', l')` is `(S, l)` followed by `(τ', lτ')` through `φ ≫ χ`. -/
private theorem followedThrough_of_equalBlock {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData}
    {r : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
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
    {j' : ℕ} {Xτ' : Scheme.{u}} {fXτ' : Xτ' ⟶ B} {DXτ' : Xτ'.IdealSheafData}
    {actτ' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) j').X
      (Over.mk (fXτ' ≫ sB))}
    {tτ' : Fin j' → Γ(Xτ', ⊤)} (τ' : CobordantSequence sB DB fX DX j' Xτ' fXτ' DXτ' actτ' tτ')
    (lτ' : Fin j' → Label)
    {n' : ℕ} {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
    {act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n').X
      (Over.mk (fX' ≫ sB))}
    {t' : Fin n' → Γ(X', ⊤)} (S' : CobordantSequence sB DB f DW n' X' fX' DX' act' t')
    (l' : Fin n' → Label) (φ : X' ⟶ Xτ) (χ : Xτ ⟶ Xτ')
    (hφ : CobordantSequence.rec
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
      τ lτ n' X' fX' DX' act' t' S' l' φ)
    (hχ : CobordantSequence.rec
      (motive := fun n₁ X₁ _ _ _ _ _ ↦ (Fin n₁ → Label) →
        ∀ (n₂ : ℕ) (X₂ : Scheme.{u}) (fX₂ : X₂ ⟶ B) (DX₂ : X₂.IdealSheafData)
          (act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
            (Over.mk (fX₂ ≫ sB)))
          (t₂ : Fin n₂ → Γ(X₂, ⊤)),
          CobordantSequence sB DB fX DX n₂ X₂ fX₂ DX₂ act₂ t₂ → (Fin n₂ → Label) →
            (X₂ ⟶ X₁) → Prop)
      (fun _ _ _ _ _ _ _ _ S₂ _ φ ↦
        CobordantSequence.rec (motive := fun _ X₂ _ _ _ _ _ ↦ (X₂ ⟶ X) → Prop)
          (fun _ φ ↦ φ = 𝟙 X)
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
      τ' lτ' j Xτ fXτ DXτ actτ tτ τ lτ χ) :
    CobordantSequence.rec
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
      τ' lτ' n' X' fX' DX' act' t' S' l' (φ ≫ χ) := by
  induction τ generalizing n' X' fX' DX' act' t' S' l' j' Xτ' fXτ' DXτ' actτ' tτ' τ' lτ' with
  | nil hX =>
    cases τ' with
    | nil hX' =>
      have h : χ = 𝟙 X := hχ
      subst h
      simpa only [Category.comp_id] using hφ
    | snoc => exact hχ.elim
  | snoc τ₀ K d hK cK cW στ sτ actτ₁ hcb smulσ smuls hX hact ih =>
    cases τ' with
    | nil hX' => exact hχ.elim
    | snoc τ'₀ K' d' hK' cK' cW' σ'' s'' act'' hcb' smulσ' smuls' hX' hact' =>
      cases S' with
      | nil hW => exact hφ.elim
      | snoc S'₀ K'' d'' hK'' cK'' cW'' σ' s' act''' hcb'' smulσ'' smuls'' hX'' hact'' =>
        obtain ⟨hl, φ₀, h0, hJ, hiso, hcomm, hs⟩ := hφ
        obtain ⟨hl', χ₀, hχ₀, hJ', hisoχ, hcommχ, hsχ⟩ := hχ
        refine ⟨?_, φ₀ ≫ χ₀, ih _ τ'₀ _ S'₀ _ φ₀ χ₀ h0 hχ₀, ?_, ?_, ?_, ?_⟩
        · rw [hl, hl']
        · intro e
          rw [Scheme.IdealSheafData.comap_comp, hJ', hJ]
        · infer_instance
        · rw [Category.assoc, hcommχ, ← Category.assoc, hcomm, Category.assoc]
        · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hsχ, hs]

/-- Equality of the labelled sequences `(S₁, l₁)` and `(S₂, l₂)` on `W`, through the
identification `φ` of their last stages. -/
private noncomputable def GBLEqAt {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n₁ : ℕ} {X₁ : Scheme.{u}} {fX₁ : X₁ ⟶ B} {DX₁ : X₁.IdealSheafData}
    {act₁ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₁).X
      (Over.mk (fX₁ ≫ sB))}
    {t₁ : Fin n₁ → Γ(X₁, ⊤)}
    (S₁ : CobordantSequence sB DB f DW n₁ X₁ fX₁ DX₁ act₁ t₁) (l₁ : Fin n₁ → Label)
    {n₂ : ℕ} {X₂ : Scheme.{u}} {fX₂ : X₂ ⟶ B} {DX₂ : X₂.IdealSheafData}
    {act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
      (Over.mk (fX₂ ≫ sB))}
    {t₂ : Fin n₂ → Γ(X₂, ⊤)}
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
    S₁ l₁ n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ

/-- `σ` is `(S₁, l₁)` followed by the block `(τ, lτ)` on its last stage, each label `λ` of `τ`
being replaced by `(b, λ)`. -/
private noncomputable def GBCat {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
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
    (σ : Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
      (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
        (Over.mk (fX ≫ sB)))
      (s : Fin m → Γ(X, ⊤)),
      {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
        p.1.IsLabelling p.2}) : Prop :=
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
      (fun _ _ _ _ _ _ _ _ S' l' φ ↦ GBLEqAt S₁ l₁ S' l' φ)
      (fun {j Xτ₀ _ _ _ _} _ K d _ _ _ {Xτ} στ sτ _ _ _ _ _ _ ih lτ _ _ _ _ _ _ S' l'
          φ ↦
        CobordantSequence.rec
          (motive := fun n' X' _ _ _ _ _ ↦ (Fin n' → Label) → (X' ⟶ Xτ) → Prop)
          (fun _ _ _ ↦ False)
          (fun {m' X'₀ fX'₀ DX'₀ act'₀ t'₀} S'₀ K' d' _ _ _ {_} σ' s' _ _ _ _ _ _ _ l'
              φ ↦
            l' (Fin.last m') =
                ⟨((b : ℚ≥0) : WithTop ℚ≥0) :: (lτ (Fin.last j)).1,
                  List.cons_ne_nil _ _⟩ ∧
            ∃ φ₀ : X'₀ ⟶ Xτ₀,
              ih (Fin.init lτ) m' X'₀ fX'₀ DX'₀ act'₀ t'₀ S'₀ (Fin.init l') φ₀ ∧
              (∀ e : ℤ,
                (weightedSectionIdeal K d e).comap φ₀ = weightedSectionIdeal K' d' e) ∧
              IsIso φ ∧ φ ≫ στ = σ' ≫ φ₀ ∧ φ.appTop sτ = s')
          S' l' φ)
      τ lτ σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2.1 σ.2.2.2.2.2.1 σ.2.2.2.2.2.2.1.1
      σ.2.2.2.2.2.2.1.2 φ

/-- `σ` is `(S, l)` followed by one cobordant blow-up along the centre `K^{1/d}`, with
label `μ`. -/
private noncomputable def GBBlow {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fX ≫ sB))}
    {t : Fin m → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW m X fX DX act t) (l : Fin m → Label)
    (K : X.IdealSheafData) (d : ℕ) (μ : Label)
    (σ : Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
      (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
        (Over.mk (fX ≫ sB)))
      (s : Fin m → Γ(X, ⊤)),
      {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
        p.1.IsLabelling p.2}) : Prop :=
  CobordantSequence.rec (motive := fun n' _ _ _ _ _ _ ↦ (Fin n' → Label) → Prop)
    (fun _ _ ↦ False)
    (fun {m' X'₀ _ _ _ _} S'₀ K' d' _ _ _ {_} _ _ _ _ _ _ _ _ _ l' ↦
      l' (Fin.last m') = μ ∧
      ∃ φ₀ : X'₀ ⟶ X, GBLEqAt S l S'₀ (Fin.init l') φ₀ ∧
        ∀ e : ℤ, (weightedSectionIdeal K d e).comap φ₀ = weightedSectionIdeal K' d' e)
    σ.2.2.2.2.2.2.1.1 σ.2.2.2.2.2.2.1.2

/-- Step 1 of the general construction: if `ℳ(ℐ) = 𝒪_W` then `σ₀` is the empty sequence. -/
private noncomputable def GBStart1 {k : Type u} [Field k] {B W : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B) (DW : W.IdealSheafData)
    (hW : IsLogSmoothOver sB DB f DW) (𝔞 : MarkedIdeal W)
    (σ₀ : Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
      (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
        (Over.mk (fX ≫ sB)))
      (s : Fin m → Γ(X, ⊤)),
      {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
        p.1.IsLabelling p.2}) : Prop :=
  monomialSaturation sB f DW 𝔞.I = ⊤ →
    σ₀ = ⟨0, W, f, DW, ModObj.instTensorUnit _, Fin.elim0,
      ⟨(.nil hW, Fin.elim0), .nil hW⟩⟩

/-- Step 1 of the general construction: otherwise `σ₀` is one blow-up along the weighted monomial
part. -/
private noncomputable def GBStart2 {k : Type u} [Field k] {B W : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B) (DW : W.IdealSheafData)
    (hW : IsLogSmoothOver sB DB f DW) (𝔞 : MarkedIdeal W)
    (σ₀ : Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
      (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
        (Over.mk (fX ≫ sB)))
      (s : Fin m → Γ(X, ⊤)),
      {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
        p.1.IsLabelling p.2}) : Prop :=
  monomialSaturation sB f DW 𝔞.I ≠ ⊤ →
    GBBlow (.nil hW) Fin.elim0 (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).I
      (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).m ⟨[⊤], List.cons_ne_nil _ _⟩ σ₀

/-- The equivariant value `M'^{T_m}(X, 𝔞')` at the last stage of the labelled sequence `σ`. -/
private noncomputable def GBEV {k : Type u} [Field k] (n : ℤ)
    (M' : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2}))
    {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
    (DW : W.IdealSheafData)
    (σ : Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
      (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
        (Over.mk (fX ≫ sB)))
      (s : Fin m → Γ(X, ⊤)),
      {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
        p.1.IsLabelling p.2})
    (𝔞' : MarkedIdeal σ.2.1) :
    Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
      (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
        (Over.mk (fX ≫ sB)))
      (s : Fin m → Γ(X, ⊤)),
      {p : CobordantSequence sB DB σ.2.2.1 σ.2.2.2.1 m X fX DX act s × (Fin m → Label) //
        p.1.IsLabelling p.2}) :=
  @equivariantValue k _ n true M' B σ.2.1 sB DB σ.2.2.1 σ.2.2.2.1
    (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))))
      σ.1).X _ σ.2.2.2.2.1 𝔞'

/-- One block of Step 2 of the general construction: from the stage `σ` to the stage `σ'`. -/
private noncomputable abbrev GBStepAt {k : Type u} [Field k] (n : ℤ)
    (M' : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2}))
    {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
    (DW : W.IdealSheafData) (𝔞 : MarkedIdeal W)
    (σ σ' : Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
      (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
        (Over.mk (fX ≫ sB)))
      (s : Fin m → Γ(X, ⊤)),
      {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
        p.1.IsLabelling p.2}) : Prop :=
  IsBalanced sB DB σ.2.2.1 σ.2.2.2.1 (𝔞.transform σ.2.2.2.2.2.2.1.1).I ∧
  ∃ b : ℕ, (⨆ w : σ.2.1, logOrder σ.2.2.1 σ.2.2.2.1
      (cleanPart sB σ.2.2.1 σ.2.2.2.1 (𝔞.transform σ.2.2.2.2.2.2.1.1).I) w) = b ∧ 𝔞.m ≤ b ∧
    ∃ τ, GBEV n M' sB DB f DW σ
        ⟨cleanPart sB σ.2.2.1 σ.2.2.2.1 (𝔞.transform σ.2.2.2.2.2.2.1.1).I, b⟩ = some τ ∧
      GBCat σ.2.2.2.2.2.2.1.1 σ.2.2.2.2.2.2.1.2 b τ.2.2.2.2.2.2.1.1 τ.2.2.2.2.2.2.1.2 σ'

/-- The initial part of a run of the general construction `𝓖(M')` on `(W, ℐ, a)` up to a stage of
Step 2 after Step 1 and `N` blocks, all of them sequences, as in `generalConstruction`, for an
arbitrary base. -/
private noncomputable abbrev GBStage {k : Type u} [Field k] (n : ℤ)
    (M' : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})) :
    ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
        (DW : W.IdealSheafData), IsLogSmoothOver sB DB f DW → MarkedIdeal W → ℕ →
        (ℕ → Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
          (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
            (Over.mk (fX ≫ sB)))
          (s : Fin m → Γ(X, ⊤)),
          {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
            p.1.IsLabelling p.2}) → Prop :=
  fun {B W} sB DB f DW hW 𝔞 N σ ↦
    GBStart1 sB DB f DW hW 𝔞 (σ 0) ∧ GBStart2 sB DB f DW hW 𝔞 (σ 0) ∧
    (∀ i < N, GBStepAt n M' sB DB f DW 𝔞 (σ i) (σ (i + 1)))

set_option maxHeartbeats 1600000 in
/-- A stage of Step 2 of the general construction pulls back along a test morphism. -/
private theorem exists_generalConstruction_stage_pullback {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {n : ℤ} (hn : 0 ≤ n)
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
    {DW : W.IdealSheafData} (hB : IsSNCBase sB DB) (hW : IsLogSmoothOver sB DB f DW)
    (hWn : ∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n)
    {𝔞 : MarkedIdeal W} (h𝔞 : 1 ≤ 𝔞.m) (hclean : IsLogClean sB f DW 𝔞.I)
    {B' Y : Scheme.{u}} {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {fY : Y ⟶ B'}
    {DY : Y.IdealSheafData} {g : Y ⟶ W} (hg : IsTestMorphism sB DB f DW sB' DB' fY DY g)
    (hY : IsLogSmoothOver sB' DB' fY DY)
    (hYn : ∀ (y : Y) (c : ToroidalChartOverBase sB' DB' fY DY y),
      (c.relativeLogDimension : ℤ) ≤ n)
    (N : ℕ) (σ : ℕ → Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})
    (hσ : GBStage n M' sB DB f DW hW 𝔞 N σ) :
    ∃ (N' : ℕ) (σY : ℕ → Σ (m : ℕ) (Z : Scheme.{u}) (fZ : Z ⟶ B') (DZ : Z.IdealSheafData)
          (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
            (Over.mk (fZ ≫ sB')))
          (s : Fin m → Γ(Z, ⊤)),
          {p : CobordantSequence sB' DB' fY DY m Z fZ DZ act s × (Fin m → Label) //
            p.1.IsLabelling p.2})
        (h : (σY N').2.1 ⟶ (σ N).2.1),
        GBStage n M' sB' DB' fY DY hY ⟨𝔞.I.comap g, 𝔞.m⟩ N' σY ∧
          CobordantSequence.IsReducedPullback g (σ N).2.2.2.2.2.2.1.1 (σ N).2.2.2.2.2.2.1.2
            (σY N').2.2.2.2.2.2.1.1 (σY N').2.2.2.2.2.2.1.2 h := by
  induction N with
  | zero =>
    obtain ⟨h0, h0', -⟩ := hσ
    refine Exists.elim (exists_isReducedPullback_of_isTestMorphism hg (σ 0).2.2.2.2.2.2.2)
      fun m H1 => Exists.elim H1 fun Z H2 => Exists.elim H2 fun fZ H3 =>
      Exists.elim H3 fun DZ H4 => Exists.elim H4 fun actZ H5 => Exists.elim H5 fun t H6 =>
      Exists.elim H6 fun SY H7 => Exists.elim H7 fun lY H8 => Exists.elim H8 fun h hrp => ?_
    have hS1 := hg.generalConstruction_stepOne_of_isReducedPullback hW h𝔞 hclean hY
      (σ 0) SY lY h hrp ⟨h0, h0'⟩
    refine Exists.elim hS1 fun hlY hS1' => ?_
    exact ⟨0, fun _ ↦ ⟨m, Z, fZ, DZ, actZ, t, ⟨(SY, lY), hlY⟩⟩, h,
      ⟨hS1'.1, hS1'.2, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩, hrp⟩
  | succ N ih =>
    obtain ⟨h0, h0', hstep⟩ := hσ
    refine Exists.elim (ih ⟨h0, h0', fun i hi ↦ hstep i (Nat.lt_succ_of_lt hi)⟩)
      fun N' H1 => Exists.elim H1 fun σY H2 => Exists.elim H2 fun h H3 => ?_
    obtain ⟨hσY, hRP⟩ := H3
    obtain ⟨hY0, hY0', hstepY⟩ := hσY
    -- invariants of the stage `N` on `W` and of the stage `N'` on `Y`
    have hbs := hM'.isBalanced_transform_of_generalConstructionStage hW h𝔞 hclean
      N σ h0 h0' (fun i hi ↦ (hstep i (Nat.lt_succ_of_lt hi)).2)
    have hbalN := hbs.1
    have hstabN := hbs.2
    have hadm := hM'.isAdmissible_of_generalConstructionStage hW h𝔞 hclean N σ h0 h0'
      (fun i hi ↦ (hstep i (Nat.lt_succ_of_lt hi)).2)
    have hcleanY : IsLogClean sB' fY DY (𝔞.I.comap g) := hg.isLogClean_comap hW hclean
    have hbsY := hM'.isBalanced_transform_of_generalConstructionStage hY
      (𝔞 := ⟨𝔞.I.comap g, 𝔞.m⟩) h𝔞 hcleanY N' σY hY0 hY0' (fun i hi ↦ (hstepY i hi).2)
    have hbalYN := hbsY.1
    have hstabYN := hbsY.2
    have hlN := (σ N).2.2.2.2.2.2.2
    -- the running transform and its clean part pull back
    have hTr := hadm.transform_comap_of_isReducedPullback hRP
    have hTI : (MarkedIdeal.transform (⟨𝔞.I.comap g, 𝔞.m⟩ : MarkedIdeal Y)
        (σY N').2.2.2.2.2.2.1.1).I = (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I.comap h :=
      congrArg (fun a : MarkedIdeal (σY N').2.1 ↦ a.I) hTr
    have hbalY : IsBalanced sB' DB' (σY N').2.2.1 (σY N').2.2.2.1
        ((𝔞.transform (σ N).2.2.2.2.2.2.1.1).I.comap h) :=
      Eq.mp (congrArg (fun J ↦ IsBalanced sB' DB' (σY N').2.2.1 (σY N').2.2.2.1 J) hTI) hbalYN
    have hcp := CobordantSequence.IsReducedPullback.cleanPart_comap hW hg hlN hRP hstabN hbalN
      hbalY
    have hstabCP := cleanPart_stable_of_cobordantSequence (σ N).2.2.2.2.2.2.1.1 hbalN hstabN
    have hJY : cleanPart sB' (σY N').2.2.1 (σY N').2.2.2.1
        (MarkedIdeal.transform (⟨𝔞.I.comap g, 𝔞.m⟩ : MarkedIdeal Y)
          (σY N').2.2.2.2.2.2.1.1).I =
        (cleanPart sB (σ N).2.2.1 (σ N).2.2.2.1 (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I).comap h :=
      (congrArg (fun J ↦ cleanPart sB' (σY N').2.2.1 (σY N').2.2.2.1 J) hTI).trans hcp
    -- the block `τ_N` on `W`
    have hN := hstep N (Nat.lt_succ_self N)
    refine Exists.elim hN.2 fun b hb => ?_
    refine Exists.elim hb.2.2 fun τ hτ => ?_
    have hsup := hb.1
    have hab := hb.2.1
    have heq := hτ.1
    refine Exists.elim hτ.2 fun φ hφ => ?_
    -- a reduced pullback `T` of `σ (N + 1)`
    refine Exists.elim (exists_isReducedPullback_of_isTestMorphism hg (σ (N + 1)).2.2.2.2.2.2.2)
      fun mT H1 => Exists.elim H1 fun XT H2 => Exists.elim H2 fun fXT H3 =>
      Exists.elim H3 fun DXT H4 => Exists.elim H4 fun actT H5 => Exists.elim H5 fun tT H6 =>
      Exists.elim H6 fun T H7 => Exists.elim H7 fun lT H8 => Exists.elim H8 fun hT HT => ?_
    have hlT : T.IsLabelling lT := HT.isLabelling (σ (N + 1)).2.2.2.2.2.2.2
    let Tsig : type_of% (σY 0) := ⟨mT, XT, fXT, DXT, actT, tT, ⟨(T, lT), hlT⟩⟩
    have key : ∀ x : type_of% (σY 0), x = Tsig →
        ∃ h' : x.2.1 ⟶ (σ (N + 1)).2.1,
          CobordantSequence.IsReducedPullback g (σ (N + 1)).2.2.2.2.2.2.1.1
            (σ (N + 1)).2.2.2.2.2.2.1.2 x.2.2.2.2.2.2.1.1 x.2.2.2.2.2.2.1.2 h' := by
      intro x hx
      subst hx
      exact ⟨hT, HT⟩
    -- `T` is `g^*σ_N` followed by a reduced pullback `τY` of `τ_N`
    refine Exists.elim
      (CobordantSequence.IsReducedPullback.exists_isReducedPullback_followedThrough hg b
        τ.2.2.2.2.2.2.1.1 τ.2.2.2.2.2.2.1.2 (σ (N + 1)).2.2.2.2.2.2.2 hφ hRP HT)
      fun jY H1 => Exists.elim H1 fun VY H2 => Exists.elim H2 fun fVY H3 =>
      Exists.elim H3 fun DVY H4 => Exists.elim H4 fun actVY H5 => Exists.elim H5 fun tVY H6 =>
      Exists.elim H6 fun τY H7 => Exists.elim H7 fun lτY H8 => Exists.elim H8 fun hτ' H9 =>
      Exists.elim H9 fun ψ H10 => ?_
    have hτrp := H10.1
    have hcatY := H10.2.1
    -- the equivariant value on `Y`
    have hmax : MarkedIdeal.HasMaximalLogOrder (σ N).2.2.1 (σ N).2.2.2.1
        (⟨cleanPart sB (σ N).2.2.1 (σ N).2.2.2.1 (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I, b⟩ :
          MarkedIdeal (σ N).2.1) :=
      fun w ↦ (le_iSup (fun w ↦ logOrder (σ N).2.2.1 (σ N).2.2.2.1
        (cleanPart sB (σ N).2.2.1 (σ N).2.2.2.1 (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I) w) w).trans
        hsup.le
    refine Exists.elim
      (CobordantSequence.IsReducedPullback.exists_equivariantValue_comap_eq_some hn hM' hB hW hWn
        hlN hg hYn hRP
        (⟨cleanPart sB (σ N).2.2.1 (σ N).2.2.2.1 (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I, b⟩ :
          MarkedIdeal (σ N).2.1) (h𝔞.trans hab) hmax hstabCP heq hτrp)
      fun m₁ H1 => Exists.elim H1 fun X₁ H2 => Exists.elim H2 fun fX₁ H3 =>
      Exists.elim H3 fun DX₁ H4 => Exists.elim H4 fun act₁ H5 => Exists.elim H5 fun t₁ H6 =>
      Exists.elim H6 fun S₁ H7 => Exists.elim H7 fun l₁ H8 => Exists.elim H8 fun hl₁ H9 => ?_
    have heqY := H9.1
    refine Exists.elim H9.2 fun φ₁ hφ₁ => ?_
    -- the logarithmic order on `Y` is at most `b`
    have hle : (⨆ y : (σY N').2.1, logOrder (σY N').2.2.1 (σY N').2.2.2.1
        (cleanPart sB' (σY N').2.2.1 (σY N').2.2.2.1
          (MarkedIdeal.transform (⟨𝔞.I.comap g, 𝔞.m⟩ : MarkedIdeal Y)
            (σY N').2.2.2.2.2.2.1.1).I) y) ≤ (b : ℕ∞) :=
      iSup_le fun y ↦ ((congrArg (fun J ↦ logOrder (σY N').2.2.1 (σY N').2.2.2.1 J y) hJY).trans
        (CobordantSequence.IsReducedPullback.logOrder_comap hg hlN hRP _ hstabCP y)).trans_le
        ((le_iSup (fun w ↦ logOrder (σ N).2.2.1 (σ N).2.2.2.1
          (cleanPart sB (σ N).2.2.1 (σ N).2.2.2.1 (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I) w)
          (h y)).trans hsup.le)
    have hcases := hle.lt_or_eq
    rcases hcases with hlt | heqb
    · -- the block `h^*τ_N` is empty and `T` is equal to `g^*σ_N`
      have hstabYcp :=
        cleanPart_stable_of_cobordantSequence (σY N').2.2.2.2.2.2.1.1 hbalYN hstabYN
      refine Exists.elim
        (CobordantSequence.equivariantValue_length_eq_zero_of_logOrder_lt hM'
          (isSNCBase_of_isTestMorphism hg hB) hYn (σY N').2.2.2.2.2.2.1.1
          (𝔞 := (⟨cleanPart sB' (σY N').2.2.1 (σY N').2.2.2.1
            (MarkedIdeal.transform (⟨𝔞.I.comap g, 𝔞.m⟩ : MarkedIdeal Y)
              (σY N').2.2.2.2.2.2.1.1).I, b⟩ : MarkedIdeal (σY N').2.1))
          (h𝔞.trans hab) hstabYcp (fun y ↦ lt_of_le_of_lt (le_iSup _ y) hlt))
        fun τ0 hτ0 => ?_
      have hτ0' : GBEV n M' sB' DB' fY DY (σY N')
          ⟨(cleanPart sB (σ N).2.2.1 (σ N).2.2.2.1
            (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I).comap h, b⟩ = some τ0 :=
        (congrArg (fun J ↦ GBEV n M' sB' DB' fY DY (σY N') ⟨J, b⟩) hJY).symm.trans hτ0.1
      have hτe := Option.some.inj (hτ0'.symm.trans heqY)
      have hm₁ : m₁ = 0 := (congrArg Sigma.fst hτe).symm.trans hτ0.2
      subst hm₁
      cases S₁
      cases τY with
      | nil hX' =>
        have hst := generalConstruction_stage_update_of_equalThrough (n := n) (M' := M') hY
          ⟨𝔞.I.comap g, 𝔞.m⟩ N' σY Tsig ψ hcatY ⟨hY0, hY0', hstepY⟩
        refine Exists.elim (key _ (Function.update_self N' Tsig σY)) fun h' hrp' => ?_
        exact ⟨N', Function.update σY N' Tsig, h', hst, hrp'⟩
      | snoc => exact hφ₁.elim
    · -- the block is the equivariant value on `Y`
      refine Exists.elim (key _ (Function.update_self (N' + 1) Tsig σY)) fun h' hrp' => ?_
      refine ⟨N' + 1, Function.update σY (N' + 1) Tsig, h', ⟨?_, ?_, fun i hi ↦ ?_⟩, hrp'⟩
      · exact (congrArg (GBStart1 sB' DB' fY DY hY ⟨𝔞.I.comap g, 𝔞.m⟩)
          (Function.update_of_ne (Nat.succ_ne_zero N').symm Tsig σY)).mpr hY0
      · exact (congrArg (GBStart2 sB' DB' fY DY hY ⟨𝔞.I.comap g, 𝔞.m⟩)
          (Function.update_of_ne (Nat.succ_ne_zero N').symm Tsig σY)).mpr hY0'
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | hiN
        · have h1 : Function.update σY (N' + 1) Tsig i = σY i :=
            Function.update_of_ne (Nat.ne_of_lt hi) Tsig σY
          have h2 : Function.update σY (N' + 1) Tsig (i + 1) = σY (i + 1) :=
            Function.update_of_ne (Nat.ne_of_lt (Nat.succ_lt_succ hi')) Tsig σY
          exact (congrArg₂ (GBStepAt n M' sB' DB' fY DY ⟨𝔞.I.comap g, 𝔞.m⟩) h1 h2).mpr
            (hstepY i hi')
        · have h1 : Function.update σY (N' + 1) Tsig i = σY N' :=
            (Function.update_of_ne (Nat.ne_of_lt hi) Tsig σY).trans (congrArg σY hiN)
          have h2 : Function.update σY (N' + 1) Tsig (i + 1) = Tsig :=
            (congrArg (fun j ↦ Function.update σY (N' + 1) Tsig (j + 1)) hiN).trans
              (Function.update_self (N' + 1) Tsig σY)
          refine (congrArg₂ (GBStepAt n M' sB' DB' fY DY ⟨𝔞.I.comap g, 𝔞.m⟩) h1 h2).mpr ?_
          refine ⟨hbalYN, b, heqb, hab,
            ⟨m₁, X₁, fX₁, DX₁, act₁, t₁, ⟨(S₁, l₁), hl₁⟩⟩, ?_, ?_⟩
          · exact (congrArg (fun J ↦ GBEV n M' sB' DB' fY DY (σY N') ⟨J, b⟩) hJY).trans heqY
          · exact Exists.intro (ψ ≫ φ₁) (followedThrough_of_equalBlock
              (σY N').2.2.2.2.2.2.1.1 (σY N').2.2.2.2.2.2.1.2 b τY lτY S₁ l₁ T lT ψ φ₁ hcatY hφ₁)

/-- Let `𝓜'` be an order reduction functor on `𝒞_n^max`, `(W, ℐ, a) ∈ 𝒞_n` with `ℐ` log clean, and
`g : Y ⟶ W` a test morphism with `(Y, g^*ℐ, a) ∈ 𝒞_n`. If `σ_0, …, σ_N` is the initial part of a
run of the general construction on `(W, ℐ, a)` up to a stage of Step 2 after `N` blocks (`Stage`),
then there is the initial part `σ^Y_0, …, σ^Y_{N'}` of a run of the general construction on
`(Y, g^*ℐ, a)` up to a stage of Step 2 whose sequence `σ^Y_{N'}` is the reduced pullback `g^*σ_N`.
-/
@[mmp "lem_tzn1_al_general_blocks_pullback"]
public theorem IsTestMorphism.exists_isReducedPullback_generalConstruction_stage
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {n : ℤ} (hn : 0 ≤ n)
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
    {DW : W.IdealSheafData} (hB : IsSNCBase sB DB) (hW : IsLogSmoothOver sB DB f DW)
    (hWn : ∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n)
    {𝔞 : MarkedIdeal W} (h𝔞 : 1 ≤ 𝔞.m) (hclean : IsLogClean sB f DW 𝔞.I)
    {B' Y : Scheme.{u}} {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {fY : Y ⟶ B'}
    {DY : Y.IdealSheafData} {g : Y ⟶ W} (hg : IsTestMorphism sB DB f DW sB' DB' fY DY g)
    (hY : IsLogSmoothOver sB' DB' fY DY)
    (hYn : ∀ (y : Y) (c : ToroidalChartOverBase sB' DB' fY DY y),
      (c.relativeLogDimension : ℤ) ≤ n) :
    -- `σ_0, …, σ_N` is the initial part of a run of the general construction on `(W, ℐ, a)`, up to
    -- a stage of Step 2 after Step 1 and `N` blocks, all sequences
    let Stage : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
        (DW : W.IdealSheafData), IsLogSmoothOver sB DB f DW → MarkedIdeal W → ℕ →
        (ℕ → Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
          (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
            (Over.mk (fX ≫ sB)))
          (s : Fin m → Γ(X, ⊤)),
          {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
            p.1.IsLabelling p.2}) → Prop :=
      fun {B W} sB DB f DW hW 𝔞 N σ ↦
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
            S₁ l₁ n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ
      -- `σ` is `(S₁, l₁)` followed by the block `(τ, lτ)` on its last stage, each label `λ` of
      -- `τ` being replaced by `(b, λ)`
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
              (fun {j Xτ₀ _ _ _ _} _ K d _ _ _ {Xτ} στ sτ _ _ _ _ _ _ ih lτ _ _ _ _ _ _ S' l'
                  φ ↦
                CobordantSequence.rec
                  (motive := fun n' X' _ _ _ _ _ ↦ (Fin n' → Label) → (X' ⟶ Xτ) → Prop)
                  (fun _ _ _ ↦ False)
                  (fun {m' X'₀ fX'₀ DX'₀ act'₀ t'₀} S'₀ K' d' _ _ _ {_} σ' s' _ _ _ _ _ _ _ l'
                      φ ↦
                    l' (Fin.last m') =
                        ⟨((b : ℚ≥0) : WithTop ℚ≥0) :: (lτ (Fin.last j)).1,
                          List.cons_ne_nil _ _⟩ ∧
                    ∃ φ₀ : X'₀ ⟶ Xτ₀,
                      ih (Fin.init lτ) m' X'₀ fX'₀ DX'₀ act'₀ t'₀ S'₀ (Fin.init l') φ₀ ∧
                      (∀ e : ℤ,
                        (weightedSectionIdeal K d e).comap φ₀ = weightedSectionIdeal K' d' e) ∧
                      IsIso φ ∧ φ ≫ στ = σ' ≫ φ₀ ∧ φ.appTop sτ = s')
                  S' l' φ)
              τ lτ σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2.1 σ.2.2.2.2.2.1 σ.2.2.2.2.2.2.1.1
              σ.2.2.2.2.2.2.1.2 φ
      -- `σ` is `(S, l)` followed by one cobordant blow-up along the centre `K^{1/d}`, with
      -- label `μ`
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
          ⟨(.nil hW, Fin.elim0), .nil hW⟩⟩) ∧
      (monomialSaturation sB f DW 𝔞.I ≠ ⊤ →
        Blow (.nil hW) Fin.elim0 (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).I
          (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).m ⟨[⊤], List.cons_ne_nil _ _⟩ (σ 0)) ∧
      -- Step 2, `N` blocks: `ℐ_i` balanced, `a ≤ b_i < ∞`, `τ_i` a sequence, appended
      (∀ i < N,
        IsBalanced sB DB (σ i).2.2.1 (σ i).2.2.2.1
          (𝔞.transform (σ i).2.2.2.2.2.2.1.1).I ∧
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
              τ.2.2.2.2.2.2.1.2 (σ (i + 1)))
    ∀ (N : ℕ) (σ : ℕ → Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2}),
      Stage sB DB f DW hW 𝔞 N σ →
      ∃ (N' : ℕ) (σY : ℕ → Σ (m : ℕ) (Z : Scheme.{u}) (fZ : Z ⟶ B') (DZ : Z.IdealSheafData)
          (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
            (Over.mk (fZ ≫ sB')))
          (s : Fin m → Γ(Z, ⊤)),
          {p : CobordantSequence sB' DB' fY DY m Z fZ DZ act s × (Fin m → Label) //
            p.1.IsLabelling p.2})
        (h : (σY N').2.1 ⟶ (σ N).2.1),
        Stage sB' DB' fY DY hY ⟨𝔞.I.comap g, 𝔞.m⟩ N' σY ∧
          CobordantSequence.IsReducedPullback g (σ N).2.2.2.2.2.2.1.1 (σ N).2.2.2.2.2.2.1.2
            (σY N').2.2.2.2.2.2.1.1 (σY N').2.2.2.2.2.2.1.2 h := by
  intro Stage N σ hσ
  exact exists_generalConstruction_stage_pullback hn hM' hB hW hWn h𝔞 hclean hg hY hYn N σ hσ

end MMP

end
