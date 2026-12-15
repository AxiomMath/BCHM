module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.Identifications
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.ReducedPullbackUnique
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.SequenceEqual
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.EqualityEquivalence

/-!
# Replacing the last sequence of an initial part of a run of `generalConstruction`

Let `(W, DW, f)` be a log smooth `B`-scheme and `𝔞 = (ℐ, a)` a marked ideal on `W`, and let `M'`
be an assignment of equivariant values. Let `σ 0, …, σ N` be labelled cobordant sequences on `W`
forming the initial part of a run of the general construction `generalConstruction` for `M'` on
`(W, ℐ, a)` with `N` blocks: `σ 0` is the blow-up of `W` along the weighted monomial part of `𝔞`
(or `W` itself if the monomial saturation of `ℐ` is the unit ideal), and for `i < N` the transform
`ℐ_i` of `ℐ` to `σ i` is balanced, the maximum `b_i` of the logarithmic order of its clean part is
finite with `b_i ≥ a`, the equivariant value of `M'` on `(W_i, ℐ_i^cln, b_i)` is a sequence `τ_i`,
and `σ (i + 1)` is `σ i` followed by `τ_i` with the labels `(b_i, λ)`. If `T` is a labelled
cobordant sequence on `W` equal to `σ N` through some `ψ`, then `σ 0, …, σ (N - 1), T` is again
the initial part of such a run, with the same blocks `τ_i`.

## Main results

* `generalConstruction_stage_update_of_equalThrough`: replacing the last sequence of the initial
  part of a run of the general construction by an equal labelled sequence gives again the initial
  part of a run.

## Implementation notes

* The initial part of a run (the local predicate `Stage` of the statement) is described as in
  `generalConstruction`: the comparisons `LEqAt`, `Cat` and `Blow` of labelled sequences are
  written out in full, together with the conditions above on `σ 0` and on each block.
* The chain with `T` in place of `σ N` is `Function.update σ N T`.
* The statement holds for every assignment `M'`, every `n` and every marked ideal: that `M'` is an
  order reduction functor on `𝒞_n^max`, that `(W, ℐ, a) ∈ 𝒞_n` and that `ℐ` is logarithmically
  clean are not used.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §7.3.4
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- Let `(W, DW, f)` be a log smooth `B`-scheme, `𝔞 = (ℐ, a)` a marked ideal on `W`, `M'` an
assignment of equivariant values, and `σ 0, …, σ N` the initial part of a run of the general
construction `generalConstruction` for `M'` on `(W, ℐ, a)` with `N` blocks. If the labelled
cobordant sequence `T` on `W` is equal to `σ N` through `ψ`, then `Function.update σ N T` is again
the initial part of such a run, with the same blocks. -/
@[mmp "lem_tzn1_al_general_blocks_pullback_replace"]
public theorem generalConstruction_stage_update_of_equalThrough
    {k : Type u} [Field k] {n : ℤ}
    {M' : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})}
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW) (𝔞 : MarkedIdeal W) (N : ℕ)
    (σ : ℕ → Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
      (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
        (Over.mk (fX ≫ sB)))
      (s : Fin m → Γ(X, ⊤)),
      {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
        p.1.IsLabelling p.2})
    (T : Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
      (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
        (Over.mk (fX ≫ sB)))
      (s : Fin m → Γ(X, ⊤)),
      {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
        p.1.IsLabelling p.2})
    (ψ : T.2.1 ⟶ (σ N).2.1) :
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
    -- `σ 0, …, σ N` is the initial part of a run of the general construction on `(W, ℐ, a)`, up
    -- to a stage of Step 2 after Step 1 and `N` blocks, all sequences
    let Stage : (ℕ → Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2}) → Prop := fun σ ↦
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
    -- `T` is equal to `σ N` through `ψ`
    LEqAt (σ N).2.2.2.2.2.2.1.1 (σ N).2.2.2.2.2.2.1.2 T.2.2.2.2.2.2.1.1 T.2.2.2.2.2.2.1.2 ψ →
      Stage σ → Stage (Function.update σ N T) := by
  intro LEqAt Cat Blow Stage hψ hσ
  obtain ⟨h0, h0', hstep⟩ := hσ
  rcases N with _ | N
  · refine ⟨?_, ?_, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
    · intro hM
      rw [Function.update_self]
      have hS := h0 hM
      clear h0 h0' hstep
      refine (fun (S : type_of% (σ 0)) (ψ : T.2.1 ⟶ S.2.1)
        (hψ : LEqAt S.2.2.2.2.2.2.1.1 S.2.2.2.2.2.2.1.2 T.2.2.2.2.2.2.1.1 T.2.2.2.2.2.2.1.2 ψ)
        (hS : S = ⟨0, W, f, DW, ModObj.instTensorUnit _, Fin.elim0,
          ⟨(.nil hW, Fin.elim0), .nil hW⟩⟩) ↦ ?_) (σ 0) ψ hψ hS
      subst hS
      obtain ⟨m, X, fX, DX, act, s, ⟨⟨Tq, lT⟩, hl⟩⟩ := T
      cases Tq with
      | nil hW' =>
        obtain rfl : lT = Fin.elim0 := Subsingleton.elim _ _
        rfl
      | snoc => exact hψ.elim
    · intro hM
      rw [Function.update_self]
      have hS := h0' hM
      clear h0 h0' hstep
      refine (fun (S : type_of% (σ 0)) (ψ : T.2.1 ⟶ S.2.1)
        (hψ : LEqAt S.2.2.2.2.2.2.1.1 S.2.2.2.2.2.2.1.2 T.2.2.2.2.2.2.1.1 T.2.2.2.2.2.2.1.2 ψ)
        (hS : Blow (.nil hW) Fin.elim0 (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).I
          (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).m ⟨[⊤], List.cons_ne_nil _ _⟩ S) ↦ ?_)
        (σ 0) ψ hψ hS
      clear_value Stage Cat
      obtain ⟨m, X, fX, DX, act, s, ⟨⟨Sq, l⟩, hlS⟩⟩ := S
      obtain ⟨m', X', fX', DX', act', s', ⟨⟨Tq, lT⟩, hlT⟩⟩ := T
      cases Sq with
      | nil => exact hS.elim
      | snoc S₀ =>
        cases Tq with
        | nil => exact hψ.elim
        | snoc T₀ =>
          obtain ⟨hl, ψ₀, hψ₀, hJ, -⟩ := hψ
          obtain ⟨hμ, φ₀, hφ₀, hJ'⟩ := hS
          refine ⟨hl.symm.trans hμ, ψ₀ ≫ φ₀,
            CobordantSequence.equalThrough_refl_symm_trans.2.2 (.nil hW) Fin.elim0 _ _ _ _ φ₀ ψ₀
              hφ₀ hψ₀,
            fun e ↦ ?_⟩
          rw [Scheme.IdealSheafData.comap_comp, hJ' e, hJ e]
  · have h0ne : (0 : ℕ) ≠ N + 1 := (Nat.succ_ne_zero N).symm
    refine ⟨?_, ?_, fun i hi ↦ ?_⟩
    · rw [Function.update_of_ne h0ne]
      exact h0
    · rw [Function.update_of_ne h0ne]
      exact h0'
    · let Q : type_of% (σ 0) → type_of% (σ 0) → Prop := fun S S' ↦
        IsBalanced sB DB S.2.2.1 S.2.2.2.1 (𝔞.transform S.2.2.2.2.2.2.1.1).I ∧
          ∃ b : ℕ, (⨆ w : S.2.1, logOrder S.2.2.1 S.2.2.2.1
              (cleanPart sB S.2.2.1 S.2.2.2.1 (𝔞.transform S.2.2.2.2.2.2.1.1).I) w) = b ∧
            𝔞.m ≤ b ∧
            ∃ τ, @equivariantValue k _ n true M' B S.2.1 sB DB S.2.2.1 S.2.2.2.1
                (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
                  (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))))
                  S.1).X _ S.2.2.2.2.1
                ⟨cleanPart sB S.2.2.1 S.2.2.2.1 (𝔞.transform S.2.2.2.2.2.2.1.1).I, b⟩ =
                  some τ ∧
              Cat S.2.2.2.2.2.2.1.1 S.2.2.2.2.2.2.1.2 b τ.2.2.2.2.2.2.1.1
                τ.2.2.2.2.2.2.1.2 S'
      have h1 : Function.update σ (N + 1) T i = σ i := Function.update_of_ne (Nat.ne_of_lt hi) T σ
      refine (Nat.lt_or_ge i N).elim (fun hi' ↦ ?_) (fun hi' ↦ ?_)
      · have h2 : Function.update σ (N + 1) T (i + 1) = σ (i + 1) :=
          Function.update_of_ne (Nat.ne_of_lt (Nat.succ_lt_succ hi')) T σ
        exact (congrArg₂ Q h1 h2).mpr (hstep i (Nat.lt_succ_of_lt hi'))
      · have hiN : i = N := Nat.le_antisymm (Nat.lt_succ_iff.1 hi) hi'
        have h1' : Function.update σ (N + 1) T i = σ N := h1.trans (congrArg σ hiN)
        have h2 : Function.update σ (N + 1) T (i + 1) = T :=
          (congrArg (fun j ↦ Function.update σ (N + 1) T (j + 1)) hiN).trans
            (Function.update_self (N + 1) T σ)
        refine (congrArg₂ Q h1' h2).mpr ?_
        have hN := hstep N (Nat.lt_succ_self N)
        exact Exists.elim hN.2 fun b hb ↦ Exists.elim hb.2.2 fun τ hτ ↦
          Exists.elim hτ.2 fun φ hφ ↦ ⟨hN.1, b, hb.1, hb.2.1, τ, hτ.1, ψ ≫ φ,
            CobordantSequence.followedThrough_comp_of_equalThrough _ _ b _ _ _ _ φ hφ _ _ ψ hψ⟩

end MMP

end
