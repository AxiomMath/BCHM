module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.Identifications
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.TestMorphism
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.BlockKeptStep

/-!
# The reduced pullback of an appended block

Let `g : Y ⟶ W` be a test morphism (`IsTestMorphism`) from the log smooth `B'`-scheme
`(Y, D_Y, f_Y)` to the log smooth `B`-scheme `(W, D_W, f)`. Let `(S, l)` be a cobordant sequence
on `W` with last stage `X`, let `(τ, l_τ)` be a cobordant sequence on `X` with last stage `V`, let
`b : ℕ`, and let `(σ, l_σ)` be a labelled cobordant sequence on `W` with last stage `X_σ` which is
`(S, l)` followed by `(τ, l_τ)` with the labels `(b, λ)` through `φ : X_σ ⟶ V`: the steps of `σ`
are those of `S` followed by those of `τ`, where a step of `τ` with label `λ` becomes a step of
`σ` with label `(b, λ)`, and the centres, blow-downs and exceptional coordinates of corresponding
steps are identified through isomorphisms ending with `φ`. Let `(S^Y, h_S)` and `(T, h_T)` be
reduced pullbacks of `(S, l)` and of `(σ, l_σ)` along `g` (`CobordantSequence.IsReducedPullback`),
with their last morphisms, and let `X_T` be the last stage of `T`. Then the block `(τ, l_τ)` has a
reduced pullback `(τ^Y, h_τ)` along `h_S`, with last stage `V^Y`, and there is `ψ : X_T ⟶ V^Y` such
that `T` is `S^Y` followed by `τ^Y` with the labels `(b, λ)` through `ψ` and `h_τ ∘ ψ = φ ∘ h_T`.

The proof is by induction on the length of `τ`. If `τ` is empty, then `σ` is equal to `S` through
`φ`, `τ^Y` is the empty sequence on the last stage of `S^Y` with `h_τ = h_S`, and `ψ` is given by
`CobordantSequence.IsReducedPullback.exists_equalThrough`. If `τ` has a last step, the induction
hypothesis applies to `τ` and `σ` without their last steps. If the last step of `σ` is kept along
`g`, then the last step of `τ` is kept along the last morphism of the reduced pullback of the
shorter block (`CobordantSequence.IsReducedPullback.exists_followedThrough_of_keep`); if it is
deleted, so is the last step of `τ`.

## Main results

* `CobordantSequence.IsReducedPullback.exists_isReducedPullback_followedThrough`: the reduced
  pullback along a test morphism of a sequence followed by a block is the reduced pullback of the
  sequence followed by a reduced pullback of the block, compatibly with the last morphisms.

## Implementation notes

* The relation "followed by" is stated by recursion on the block with `CobordantSequence.rec`, in
  the same form as the hypothesis of `CobordantSequence.isIso_of_followedThrough`. It occurs once
  on `W` (for `σ`, `S`, `τ`) and once on `Y` (for `T`, `S^Y`, `τ^Y`).
* Only `σ` is assumed to be labelled. That `S` and `τ` are labelled is not needed separately: the
  first steps of `σ` are equal to those of `S`, and the last steps of `σ` to those of `τ`.
* The equation `h_τ ∘ ψ = φ ∘ h_T` is written `ψ ≫ h_τ = h_T ≫ φ`.
* The base field `k` is algebraically closed of characteristic zero. These hypotheses are used to
  describe the centres of the kept steps, by
  `CobordantSequence.IsReducedPullback.isToroidalCentre_comap_of_isTestMorphism`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §7.3.4
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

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

/-- A label family of a cobordant sequence with a last step restricts to a label family of the
sequence without its last step: if `l` labels `S ⁀ σ`, then `Fin.init l` labels `S`. -/
private theorem isLabelling_init {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {l : Fin n → Label} (h : S.IsLabelling l) :
    CobordantSequence.rec (motive := fun n _ _ _ _ _ _ ↦ (Fin n → Label) → Prop)
      (fun _ _ ↦ True)
      (fun {_ _ _ _ _ _} S₀ _ _ _ _ _ {_} _ _ _ _ _ _ _ _ _ l ↦ S₀.IsLabelling (Fin.init l))
      S l := by
  cases h with
  | nil => trivial
  | @snoc _ _ _ _ _ _ S₀ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l₀ h _ μ _ =>
    show S₀.IsLabelling (Fin.init (Fin.snoc (α := fun _ ↦ Label) l₀ μ))
    rw [Fin.init_snoc]
    exact h

set_option maxHeartbeats 1600000 in
/-- **The reduced pullback of an appended block.** Let `g : Y ⟶ W` be a test morphism, `(S, l)` a
cobordant sequence on `(W, D_W, f)` with last stage `X`, `(τ, l_τ)` a cobordant sequence on
`(X, D_X, f_X)` with last stage `V`, `b : ℕ`, and `(S', l')` a labelled cobordant sequence on `W`
with last stage `X'` which is `(S, l)` followed by `(τ, l_τ)` with the labels `(b, λ)` through
`φ : X' ⟶ V`. Let `(SY, lY)` with last morphism `hS : XY ⟶ X` be a reduced pullback of `(S, l)`
along `g`, and `(T, lT)` with last morphism `hT : XT ⟶ X'` a reduced pullback of `(S', l')` along
`g`. Then there are a reduced pullback `(τY, lτY)` of `(τ, l_τ)` along `hS`, with last stage `VY`
and last morphism `hτ : VY ⟶ V`, and `ψ : XT ⟶ VY` such that `(T, lT)` is `(SY, lY)` followed by
`(τY, lτY)` with the labels `(b, λ)` through `ψ`, and `ψ ≫ hτ = hT ≫ φ`. -/
@[mmp "lem_tzn1_al_general_blocks_pullback_block"]
public theorem CobordantSequence.IsReducedPullback.exists_isReducedPullback_followedThrough
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {B W B' Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {fY : Y ⟶ B'}
    {DY : Y.IdealSheafData} {g : Y ⟶ W} (hg : IsTestMorphism sB DB f DW sB' DB' fY DY g)
    -- the sequence `(S, l)` on `W`, with last stage `X`
    {r : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) r).X
      (Over.mk (fX ≫ sB))}
    {s : Fin r → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW r X fX DX act s}
    {l : Fin r → Label} (b : ℕ)
    -- the block `(τ, lτ)` on `X`, with last stage `Xτ`
    {j : ℕ} {Xτ : Scheme.{u}} {fXτ : Xτ ⟶ B} {DXτ : Xτ.IdealSheafData}
    {actτ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) j).X
      (Over.mk (fXτ ≫ sB))}
    {tτ : Fin j → Γ(Xτ, ⊤)} (τ : CobordantSequence sB DB fX DX j Xτ fXτ DXτ actτ tτ)
    (lτ : Fin j → Label)
    -- the labelled sequence `(S', l')` on `W`, with last stage `X'`
    {n' : ℕ} {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
    {act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n').X
      (Over.mk (fX' ≫ sB))}
    {t' : Fin n' → Γ(X', ⊤)} {S' : CobordantSequence sB DB f DW n' X' fX' DX' act' t'}
    {l' : Fin n' → Label} (hl' : S'.IsLabelling l') {φ : X' ⟶ Xτ}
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
      τ lτ n' X' fX' DX' act' t' S' l' φ)
    -- the reduced pullback `(SY, lY)` of `(S, l)` along `g`, with last morphism `hS`
    {rY : ℕ} {XY : Scheme.{u}} {fXY : XY ⟶ B'} {DXY : XY.IdealSheafData}
    {actY : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) rY).X
      (Over.mk (fXY ≫ sB'))}
    {sY : Fin rY → Γ(XY, ⊤)} {SY : CobordantSequence sB' DB' fY DY rY XY fXY DXY actY sY}
    {lY : Fin rY → Label} {hS : XY ⟶ X} (HS : S.IsReducedPullback g l SY lY hS)
    -- the reduced pullback `(T, lT)` of `(S', l')` along `g`, with last morphism `hT`
    {m : ℕ} {XT : Scheme.{u}} {fXT : XT ⟶ B'} {DXT : XT.IdealSheafData}
    {actT : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fXT ≫ sB'))}
    {tT : Fin m → Γ(XT, ⊤)} {T : CobordantSequence sB' DB' fY DY m XT fXT DXT actT tT}
    {lT : Fin m → Label} {hT : XT ⟶ X'} (HT : S'.IsReducedPullback g l' T lT hT) :
    ∃ (jY : ℕ) (VY : Scheme.{u}) (fVY : VY ⟶ B') (DVY : VY.IdealSheafData)
      (actVY : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) jY).X
        (Over.mk (fVY ≫ sB')))
      (tVY : Fin jY → Γ(VY, ⊤)) (τY : CobordantSequence sB' DB' fXY DXY jY VY fVY DVY actVY tVY)
      (lτY : Fin jY → Label) (hτ : VY ⟶ Xτ) (ψ : XT ⟶ VY),
      -- `(τY, lτY)` is a reduced pullback of `(τ, lτ)` along `hS`, with last morphism `hτ`
      τ.IsReducedPullback hS lτ τY lτY hτ ∧
      -- `(T, lT)` is `(SY, lY)` followed by `(τY, lτY)` with the labels `(b, λ)` through `ψ`
      CobordantSequence.rec
        (motive := fun j Xτ _ _ _ _ _ ↦ (Fin j → Label) →
          ∀ (n' : ℕ) (X' : Scheme.{u}) (fX' : X' ⟶ B') (DX' : X'.IdealSheafData)
            (act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
              (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n').X
              (Over.mk (fX' ≫ sB')))
            (t' : Fin n' → Γ(X', ⊤)),
            CobordantSequence sB' DB' fY DY n' X' fX' DX' act' t' → (Fin n' → Label) →
              (X' ⟶ Xτ) → Prop)
        -- empty block: `(T, lT)` is equal to `(SY, lY)` through `ψ`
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
        -- one more step of the block: label `(b, λ)`, centres, blow-downs and exceptional
        -- coordinates identified through `ψ₀` and `ψ`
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
        τY lτY m XT fXT DXT actT tT T lT ψ ∧
      -- compatibility of the last morphisms: `h_τ ∘ ψ = φ ∘ h_T`
      ψ ≫ hτ = hT ≫ φ := by
  induction τ generalizing n' X' fX' DX' act' t' S' l' m XT fXT DXT actT tT T lT hT with
  | nil hX =>
    obtain rfl : lτ = Fin.elim0 := funext fun i => i.elim0
    obtain ⟨ψ, hψ, hc⟩ := IsReducedPullback.exists_equalThrough (S := S) (l := l) (S' := S')
      (l' := l') (φ := φ) hφ HS HT
    exact ⟨0, XY, fXY, DXY, _, _, .nil (isLogSmoothOver_of_cobordantSequence SY), Fin.elim0, hS,
      ψ, .nil hX (isLogSmoothOver_of_cobordantSequence SY), hψ, hc⟩
  | snoc τ₀ K d hK comap_K comap_wsi στ sτ actV icb smσ sms hV hactV ih =>
    cases HT with
    | nil hW hY => exact hφ.elim
    | @keep _ _ _ _ _ _ S'₀ l₀ _ _ _ _ _ _ T₀ lT₀ h₀ K' d' hK' _ cW' _ σ' s' _ _ _ _ _ _
        hKY' cKY' cWY' _ σY sY actY' icbY' smσY' smsY' hXY' hactY' H₀ hne μ' _ hcσ has =>
      obtain ⟨hlab, φ₀, h0, hJ, hiso, hcomm, hs⟩ := hφ
      have hl₀ : S'₀.IsLabelling (Fin.init (Fin.snoc (α := fun _ ↦ Label) l₀ μ')) :=
        isLabelling_init hl'
      rw [← Fin.init_snoc (α := fun _ ↦ Label) μ' l₀] at H₀
      obtain ⟨jY, V₀Y, fV₀Y, DV₀Y, actV₀Y, tV₀Y, τ₀Y, lτ₀Y, hτ₀, ψ₀, Hτ₀, hψ₀, comp_ψ₀⟩ :=
        ih (Fin.init lτ) hl₀ h0 H₀
      rw [Fin.snoc_last] at hlab
      subst hlab
      obtain ⟨-, hKY, comap_KY, comap_wsiY, VY, στY, sτY, actVY, icbY, smσY, smsY, hVY, hactVY,
          hτ, ψ, -, -, Hτ, -, hrel, hc⟩ :=
        IsReducedPullback.exists_followedThrough_of_keep (hK := hK) (comap_K := comap_K)
          (comap_weightedSectionIdeal := comap_wsi) (actV := actV) (isCobordantBlowup := icb)
          (smul_comp_σ := smσ) (smul_s := sms) (hV := hV) (hactV := hactV)
          (hK'Y := hKY') (comap_K'Y := cKY') (comap_weightedSectionIdeal'Y := cWY')
          (actX'Y := actY') (isCobordantBlowup'Y := icbY') (smul_comp_σ'Y := smσY')
          (smul_s'Y := smsY') (hX'Y := hXY') (hactX'Y := hactY')
          hg S l SY lY HS b τ₀ (Fin.init lτ) (lτ (Fin.last _)) S'₀ _ hl₀ φ₀ h0 hK' cW' φ hiso
          hcomm hs hJ H₀ Hτ₀ ψ₀ hψ₀ comp_ψ₀ hne hT hcσ has
      rw [Fin.snoc_init_self] at Hτ
      exact ⟨_, _, _, _, _, _, _, _, hτ, ψ, Hτ, hrel, hc⟩
    | @delete _ _ _ _ _ _ S'₀ l₀ _ _ _ _ _ _ _ _ h₀ K' d' hK' _ cW' _ σ' s' _ _ _ _ _ _
        H₀ heq μ' _ hcσ has =>
      obtain ⟨-, φ₀, h0, hJ, hiso, hcomm, hs⟩ := hφ
      have hl₀ : S'₀.IsLabelling (Fin.init (Fin.snoc (α := fun _ ↦ Label) l₀ μ')) :=
        isLabelling_init hl'
      rw [← Fin.init_snoc (α := fun _ ↦ Label) μ' l₀] at H₀
      obtain ⟨jY, V₀Y, fV₀Y, DV₀Y, actV₀Y, tV₀Y, τ₀Y, lτ₀Y, hτ₀, ψ₀, Hτ₀, hψ₀, comp_ψ₀⟩ :=
        ih (Fin.init lτ) hl₀ h0 H₀
      obtain ⟨hφ₀iso, -, -⟩ := CobordantSequence.isIso_of_followedThrough S l b τ₀ _ S'₀ _ φ₀ h0
      obtain ⟨hψ₀iso, -, -⟩ :=
        CobordantSequence.isIso_of_followedThrough SY lY b τ₀Y lτ₀Y T lT ψ₀ hψ₀
      haveI := hφ₀iso
      haveI := hψ₀iso
      have hd : 0 < d := hK.pos
      have hd' : 0 < d' := hK'.pos
      have hJL : ∀ e : ℤ, weightedSectionIdeal (K.comap φ₀) d e = weightedSectionIdeal K' d' e :=
        fun e => by rw [weightedSectionIdeal_comap_of_smooth φ₀ K hd e, hJ e]
      have htop : (K.comap φ₀).comap h₀ = ⊤ :=
        (weightedSectionIdeal_comap_eq_of_weightedSectionIdeal_eq h₀ hd hd' hJL).2.2 heq
      have hA : (K.comap φ₀).comap h₀ = (K.comap hτ₀).comap ψ₀ := by
        rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, comp_ψ₀]
      have hKtop : K.comap hτ₀ = ⊤ := by
        have h := congrArg (fun I => I.comap (inv ψ₀)) (hA.symm.trans htop)
        simpa only [← Scheme.IdealSheafData.comap_comp, IsIso.inv_hom_id, IsIso.inv_hom_id_assoc,
          Scheme.IdealSheafData.comap_id, Scheme.IdealSheafData.comap_top] using h
      refine ⟨jY, V₀Y, fV₀Y, DV₀Y, actV₀Y, tV₀Y, τ₀Y, lτ₀Y, inv ψ₀ ≫ hT ≫ φ, ψ₀, ?_, hψ₀,
        IsIso.hom_inv_id_assoc _ _⟩
      rw [← Fin.snoc_init_self lτ]
      refine IsReducedPullback.delete Hτ₀ hKtop _ _ ?_ ?_
      · simp only [Category.assoc]
        rw [hcomm, reassoc_of% hcσ, ← comp_ψ₀, IsIso.inv_hom_id_assoc]
      · rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
        simp [hs, has]

end MMP

end
