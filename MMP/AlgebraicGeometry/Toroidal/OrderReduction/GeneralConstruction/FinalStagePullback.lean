module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.Replace
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.RunUnique
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.Admissible
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.Stage
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.TransformPullback
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.PullbackCleanPart
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.MonomialSaturation
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.LogOrder
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.TorusStable.CleanPart
public import MMP.AlgebraicGeometry.Toroidal.Saturation.LogCleanPullback
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.Stage
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.Exists

/-!
# The final stage of the general construction along test morphisms

Let `𝓜'` be an order reduction functor on `𝒞_n^max` (`IsLogOrderReductionFunctor k n true`),
`(W, D_W, f)` a log smooth `B`-scheme, `𝔞 = (ℐ, a)` a marked ideal on `W` with `a ≥ 1` and `ℐ`
logarithmically clean, and `g : Y ⟶ W` a test morphism (`IsTestMorphism`) to a log smooth
`B'`-scheme `(Y, D_Y, f_Y)`. Let `σ_0, …, σ_N` be the initial part of a run of the general
construction `𝓖(𝓜')` on `(W, ℐ, a)` up to a stage after `N` blocks, with last stage `W_N` of `σ_N`
and running transform `ℐ_N`, and let `σ^Y_0, …, σ^Y_{N'}` be the initial part of a run on
`(Y, g^*ℐ, a)` up to a stage after `N'` blocks whose last sequence is a reduced pullback of `σ_N`
along `g` (`CobordantSequence.IsReducedPullback`), with last stage `Y^{(N)}` and last morphism
`h_N : Y^{(N)} ⟶ W_N`. Then the running transform on `Y^{(N)}` is `h_N^* ℐ_N`; it is balanced;
`ℳ(h_N^* ℐ_N) = h_N^* ℳ(ℐ_N)`; `(h_N^* ℐ_N)^cln = h_N^* (ℐ_N^cln)`; hence
`𝒲(h_N^* ℐ_N, a) = (h_N^* ℳ(ℐ_N), a)`; and the number `sup logord` of the clean part of the running
transform at the stage `N'` on `Y` is at most the number of the stage `N` on `W`.

## Main results

* `IsTestMorphism.generalConstructionStage_invariants_comap`: the invariants of the last stage of
  an initial part of a run on `Y` which is a reduced pullback of the last stage of an initial part
  of a run on `W`.

## Implementation notes

* Being an initial part of a run is stated in the hypotheses by comparing labelled sequences with
  the stages of the general construction, written out once for an arbitrary base and applied to
  `W` and to `Y`.
* [ATW20] states the result for a run `σ_0, …, σ_N` on `W`, whose number `b_N` is then `< a`.
  The conclusions hold for every initial part up to a stage after `N` blocks: the number of the
  stage on `Y` is at most the number of the stage `N` on `W`, which for a run is `b_N < a`.
* Of `(W, ℐ, a), (Y, g^*ℐ, a) ∈ 𝒞_n` only the log smoothness of `W` and `Y` and `a ≥ 1` are
  assumed. [ATW20] works over `ℂ`; the base field is algebraically closed of characteristic
  zero.

## References

* [ATW20] D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and
  principalization of ideals*, arXiv:2003.03659, §7.3.4
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- **The final stage along test morphisms.** Let `M'` be an order reduction functor on
`𝒞_n^max` over an algebraically closed field of characteristic zero, `(W, D_W, f)` a log smooth
`B`-scheme, `𝔞 = (ℐ, a)` a marked ideal on `W` with `a ≥ 1` and `ℐ` log clean, and `g : Y ⟶ W` a
test morphism to a log smooth `B'`-scheme `(Y, D_Y, f_Y)`. Let `σ_0, …, σ_N` be an initial part of
a run of `𝓖(M')` on `(W, ℐ, a)` up to a stage after `N` blocks, with running transform `ℐ_N` on the
last stage `W_N`, and `σ^Y_0, …, σ^Y_{N'}` one on `(Y, g^*ℐ, a)` up to a stage after `N'` blocks
whose last sequence is a reduced pullback of `σ_N` along `g`, with last morphism
`h : Y^{(N)} ⟶ W_N`. Then the running transform on `Y^{(N)}` is `(h^*ℐ_N, a)`, `h^*ℐ_N` is
balanced, `ℳ(h^*ℐ_N) = h^*ℳ(ℐ_N)`, `(h^*ℐ_N)^cln = h^*(ℐ_N^cln)`,
`𝒲(h^*ℐ_N, a) = (h^*ℳ(ℐ_N), a)`, and the number of the stage `N'` on `Y` is at most the number of
the stage `N` on `W`. -/
@[mmp "prop_tzn1_al_general_case_final_stage_pullback"]
public theorem IsTestMorphism.generalConstructionStage_invariants_comap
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
    {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW)
    {𝔞 : MarkedIdeal W} (h𝔞 : 1 ≤ 𝔞.m) (hclean : IsLogClean sB f DW 𝔞.I)
    {B' Y : Scheme.{u}} {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {fY : Y ⟶ B'}
    {DY : Y.IdealSheafData} {g : Y ⟶ W} (hg : IsTestMorphism sB DB f DW sB' DB' fY DY g)
    (hY : IsLogSmoothOver sB' DB' fY DY) :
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
          p.1.IsLabelling p.2})
      (N' : ℕ) (σY : ℕ → Σ (m : ℕ) (Z : Scheme.{u}) (fZ : Z ⟶ B') (DZ : Z.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fZ ≫ sB')))
        (s : Fin m → Γ(Z, ⊤)),
        {p : CobordantSequence sB' DB' fY DY m Z fZ DZ act s × (Fin m → Label) //
          p.1.IsLabelling p.2})
      (h : (σY N').2.1 ⟶ (σ N).2.1),
      Stage sB DB f DW hW 𝔞 N σ →
      Stage sB' DB' fY DY hY ⟨𝔞.I.comap g, 𝔞.m⟩ N' σY →
      CobordantSequence.IsReducedPullback g (σ N).2.2.2.2.2.2.1.1 (σ N).2.2.2.2.2.2.1.2
        (σY N').2.2.2.2.2.2.1.1 (σY N').2.2.2.2.2.2.1.2 h →
      -- the running transform on `Y^{(N)}` is `(h^*ℐ_N, a)`
      MarkedIdeal.transform (⟨𝔞.I.comap g, 𝔞.m⟩ : MarkedIdeal Y) (σY N').2.2.2.2.2.2.1.1 =
          ⟨(𝔞.transform (σ N).2.2.2.2.2.2.1.1).I.comap h, 𝔞.m⟩ ∧
      -- `h^*ℐ_N` is balanced
      IsBalanced sB' DB' (σY N').2.2.1 (σY N').2.2.2.1
        ((𝔞.transform (σ N).2.2.2.2.2.2.1.1).I.comap h) ∧
      -- `ℳ(h^*ℐ_N) = h^*ℳ(ℐ_N)`
      monomialSaturation sB' (σY N').2.2.1 (σY N').2.2.2.1
          ((𝔞.transform (σ N).2.2.2.2.2.2.1.1).I.comap h) =
        (monomialSaturation sB (σ N).2.2.1 (σ N).2.2.2.1
          (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I).comap h ∧
      -- `(h^*ℐ_N)^cln = h^*(ℐ_N^cln)`
      cleanPart sB' (σY N').2.2.1 (σY N').2.2.2.1
          ((𝔞.transform (σ N).2.2.2.2.2.2.1.1).I.comap h) =
        (cleanPart sB (σ N).2.2.1 (σ N).2.2.2.1
          (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I).comap h ∧
      -- `𝒲(h^*ℐ_N, a) = (h^*ℳ(ℐ_N), a)`
      MarkedIdeal.weightedMonomialPart sB' (σY N').2.2.1 (σY N').2.2.2.1
          ⟨(𝔞.transform (σ N).2.2.2.2.2.2.1.1).I.comap h, 𝔞.m⟩ =
        ⟨(monomialSaturation sB (σ N).2.2.1 (σ N).2.2.2.1
          (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I).comap h, 𝔞.m⟩ ∧
      -- the number of the stage `N'` on `Y` is at most the number of the stage `N` on `W`
      (⨆ y : (σY N').2.1, logOrder (σY N').2.2.1 (σY N').2.2.2.1
          (cleanPart sB' (σY N').2.2.1 (σY N').2.2.2.1
            (MarkedIdeal.transform (⟨𝔞.I.comap g, 𝔞.m⟩ : MarkedIdeal Y)
              (σY N').2.2.2.2.2.2.1.1).I) y) ≤
        ⨆ w : (σ N).2.1, logOrder (σ N).2.2.1 (σ N).2.2.2.1
          (cleanPart sB (σ N).2.2.1 (σ N).2.2.2.1 (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I) w := by
  intro Stage N σ N' σY h hσ hσY hpb
  have hcleanY : IsLogClean sB' fY DY (𝔞.I.comap g) := hg.isLogClean_comap hW hclean
  have hadm := hM'.isAdmissible_of_generalConstructionStage hW h𝔞 hclean N σ hσ.1 hσ.2.1
    (fun i hi => (hσ.2.2 i hi).2)
  have hbalW := hM'.isBalanced_transform_of_generalConstructionStage hW h𝔞 hclean N σ hσ.1
    hσ.2.1 (fun i hi => (hσ.2.2 i hi).2)
  have hbalY := hM'.isBalanced_transform_of_generalConstructionStage hY
    (𝔞 := ⟨𝔞.I.comap g, 𝔞.m⟩) h𝔞 hcleanY N' σY hσY.1 hσY.2.1 (fun i hi => (hσY.2.2 i hi).2)
  have hT := hadm.transform_comap_of_isReducedPullback hpb
  have hbal' : IsBalanced sB' DB' (σY N').2.2.1 (σY N').2.2.2.1
      ((𝔞.transform (σ N).2.2.2.2.2.2.1.1).I.comap h) :=
    (congrArg (fun 𝔟 : MarkedIdeal (σY N').2.1 ↦
      IsBalanced sB' DB' (σY N').2.2.1 (σY N').2.2.2.1 𝔟.I) hT).mp hbalY.1
  have hl := (σ N).2.2.2.2.2.2.2
  have hM := hpb.monomialSaturation_comap hW hg hl hbalW.2 hbalW.1 hbal'.1
  have hC := hpb.cleanPart_comap hW hg hl hbalW.2 hbalW.1 hbal'
  have hcln : (cleanPart sB (σ N).2.2.1 (σ N).2.2.2.1
        (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I).comap
        (σ N).2.2.2.2.1.smul.left =
      (cleanPart sB (σ N).2.2.1 (σ N).2.2.2.1
        (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I).comap
        (snd _ (Over.mk ((σ N).2.2.1 ≫ sB))).left := by
    letI : ModObj (GSTor k (σ N).1).X (Over.mk ((σ N).2.2.1 ≫ sB)) := (σ N).2.2.2.2.1
    letI : GrpObj (GSTor k (σ N).1).X := torusGrp k (σ N).1
    haveI : Smooth (GSTor k (σ N).1).X.hom := smooth_torusMon k (σ N).1
    exact comap_smul_cleanPart_eq_comap_snd (gs_isLogSmoothOver (σ N).2.2.2.2.2.2.1.1)
      (GSTor k (σ N).1).X (gs_isLogAction (σ N).2.2.2.2.2.2.1.1) hbalW.1 hbalW.2
  have e2 : cleanPart sB' (σY N').2.2.1 (σY N').2.2.2.1
      (MarkedIdeal.transform (⟨𝔞.I.comap g, 𝔞.m⟩ : MarkedIdeal Y)
        (σY N').2.2.2.2.2.2.1.1).I =
      (cleanPart sB (σ N).2.2.1 (σ N).2.2.2.1
        (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I).comap h :=
    (congrArg (fun 𝔟 : MarkedIdeal (σY N').2.1 ↦
      cleanPart sB' (σY N').2.2.1 (σY N').2.2.2.1 𝔟.I) hT).trans hC
  refine ⟨hT, hbal', hM, hC,
    congrArg (fun J ↦ (⟨J, 𝔞.m⟩ : MarkedIdeal (σY N').2.1)) hM, ?_⟩
  refine (le_of_eq (congrArg (fun J ↦ ⨆ y : (σY N').2.1,
    logOrder (σY N').2.2.1 (σY N').2.2.2.1 J y) e2)).trans (iSup_le fun y ↦ ?_)
  exact (hpb.logOrder_comap hg hl _ hcln y).trans_le
    (le_iSup (fun w : (σ N).2.1 ↦ logOrder (σ N).2.2.1 (σ N).2.2.2.1
      (cleanPart sB (σ N).2.2.1 (σ N).2.2.2.1 (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I) w)
      (h.base y))

end MMP

end
