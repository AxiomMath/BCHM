module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.Label
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Functor.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Defs
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Admissible
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Transform
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.WeightedMonomialPart
public import MMP.AlgebraicGeometry.Toroidal.Saturation.Balanced
public import MMP.AlgebraicGeometry.Toroidal.Saturation.CleanPart
public import MMP.AlgebraicGeometry.Toroidal.Saturation.LogClean
public import MMP.AlgebraicGeometry.Toroidal.LogOrder.RelativeLogOrder
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.Saturation

/-!
# The general construction

Let `n ≥ 0` and let `𝓜'` be an order reduction functor on `𝒞_n^max` (`IsLogOrderReductionFunctor`).
The *general construction* `𝓖(𝓜')` assigns to every triple `(W, ℐ, a) ∈ 𝒞_n` either `fail` or a
labelled cobordant sequence on `W`, built in three steps. Each step appends labelled steps to the
sequence `σ_k` constructed so far, whose last stage is `(W_k, T_k)` and whose running transform is
`ℐ_k`, the ideal of the transform `σ_k^c(ℐ, a)` (`MarkedIdeal.transform`).

* Step 1 (initial cleaning). If `ℐ` is not logarithmically clean (`IsLogClean`), the value is
  `fail`. Otherwise, if `ℳ(ℐ) ≠ 𝒪_W` (`monomialSaturation`), blow up the weighted monomial part
  `𝒲(ℐ, a)` (`MarkedIdeal.weightedMonomialPart`) with label `(∞)`; if `ℳ(ℐ) = 𝒪_W`, do nothing.
* Step 2 (reducing the clean part). At the stage `(W_k, T_k)`, if `ℐ_k` is not balanced
  (`IsBalanced`) the value is `fail`. Otherwise let `b_k` be the maximum over `W_k` of the
  logarithmic order (`logOrder`) of the clean part `ℐ_k^cln` (`cleanPart`), `b_k = 0` if `W_k = ∅`;
  if it is `∞` the value is `fail`. If `b_k < a`, go to Step 3. If `b_k ≥ a`, let
  `τ_k = 𝓜'^{T_k}(W_k, ℐ_k^cln, b_k)` be the equivariant value (`equivariantValue`); if it is
  `fail` the value is `fail`, otherwise append `τ_k`, each label `(λ_1, …, λ_p)` of `τ_k` replaced
  by `(b_k, λ_1, …, λ_p)` (`Label`), and repeat Step 2. If this does not stop after finitely many
  repetitions, the value is `fail`.
* Step 3 (final cleaning). At the last stage `(W_r, T_r)`, if `ℳ(ℐ_r) ≠ 𝒪`, blow up `𝒲(ℐ_r, a)`
  with label `(0)`.

The value is the resulting labelled sequence.

## Main definitions

* `generalConstruction k n M'`: the assignment `𝓖(𝓜')` built from `M'`.

## Implementation notes

* An assignment is a total function of the same type as in `IsLogOrderReductionFunctor`: `fail` is
  `none`, and a labelled cobordant sequence on `W` is the dependent tuple
  `⟨m, X, f_X, D_X, act, s, (S, λ)⟩`. The value is `fail` at triples outside `𝒞_n`. The
  construction makes sense for every assignment `M'` and every integer `n`; that `n ≥ 0` and that
  `M'` is an order reduction functor on `𝒞_n^max` are hypotheses of the results about `𝓖(𝓜')`.
  The equivariant values are those of `M'` for the class `𝒞_n^max`, at the last stage of `σ_k`
  with the action of its torus `T_k`.
* Cobordant blow-ups are characterised up to isomorphism, so the construction is described by its
  runs: a run is a finite chain `σ_0, …, σ_N` of labelled cobordant sequences on `W`, where `σ_0`
  is the outcome of Step 1, `σ_{k+1}` is `σ_k` followed by the relabelled block `τ_k` for `k < N`
  (all with `b_k ≥ a`), `b_N < a`, and the value is the outcome of Step 3 at `σ_N`. At every
  stage exactly one branch of the construction applies, so a run is determined by `(W, ℐ, a)` up
  to equality of labelled sequences; the value is a choice of the outcome of a run, and `fail`
  if there is none. In particular a construction which fails at some stage, or does not stop, has
  no run.
* "`σ'` is `σ` followed by `τ`" is written out by the recursor of `CobordantSequence`, as the
  equality of labelled sequences used by `maximalOrderConstruction`: the steps of `σ'` are those of
  `σ` and then those of `τ`, with the labels of `σ` and the relabelled labels of `τ`, the same
  ideals of sections `J_e(K_i, d_i)` (`weightedSectionIdeal`) of the centres on identified stages,
  the identifications of the stages being isomorphisms over the previous ones which match the
  exceptional coordinates. The torus `T_k × T_j^τ` acting on the stages of the concatenation is
  part of the data of `σ'`. A single blow-up along a centre `(K, d)` with label `μ` is described in
  the same way.
* The maximum `b_k` is the supremum `⨆ w, logord(w)` in `ℕ∞`, which is `0` on the empty scheme,
  and "the maximum is `∞`" is the supremum being `⊤`. The label `(b_k, λ_1, …, λ_p)` is the list
  `b_k :: λ` of `WithTop ℚ≥0`.
* Admissibility of the sequences constructed for `(ℐ, a)` (`MarkedIdeal.IsAdmissible`) is not a
  condition of the construction: it is a result about the stages of a run.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §7.3.4
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185], §2.9, Case B
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- The *general construction* `𝓖(M')`: for `(W, ℐ, a) ∈ 𝒞_n` with `ℐ` logarithmically clean, the
value is the outcome of the run of Step 1 (blow up `𝒲(ℐ, a)` with label `(∞)` if `ℳ(ℐ) ≠ 𝒪_W`),
Step 2 (while the running transform `ℐ_k` is balanced and `b_k = max logord(ℐ_k^cln)` is finite
and `≥ a`, append the equivariant value `M'^{T_k}(W_k, ℐ_k^cln, b_k)` with labels `(b_k, λ)`) and
Step 3 (once `b_k < a`, blow up `𝒲(ℐ_k, a)` with label `(0)` if `ℳ(ℐ_k) ≠ 𝒪`). The value is
`none` (`fail`) if `ℐ` is not log clean, some `ℐ_k` is not balanced, some `b_k` is infinite,
some equivariant value fails, Step 2 does not stop, or `(W, ℐ, a) ∉ 𝒞_n`. -/
@[mmp "def_tzn1_al_general_construction"]
public noncomputable def generalConstruction (k : Type u) [Field k] (n : ℤ)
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
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2}) :=
  fun {B W} sB DB f DW 𝔞 ↦
  -- `(W, ℐ, a) ∈ 𝒞_n`
  let C : Prop :=
    IsSNCBase sB DB ∧ IsLogSmoothOver sB DB f DW ∧
      (∀ (w : _) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n) ∧
      1 ≤ 𝔞.m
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
      CobordantSequence sB DB f DW n₂ X₂ fX₂ DX₂ act₂ t₂ → (Fin n₂ → Label) → (X₂ ⟶ X₁) → Prop :=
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
  -- `ρ` is the outcome of a run of the construction
  let Run : (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2}) → Prop := fun ρ ↦
    ∃ hC : C, IsLogClean sB f DW 𝔞.I ∧
      ∃ (N : ℕ) (σ : ℕ → Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
          (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
            (Over.mk (fX ≫ sB)))
          (s : Fin m → Γ(X, ⊤)),
          {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
            p.1.IsLabelling p.2}),
        -- Step 1
        (monomialSaturation sB f DW 𝔞.I = ⊤ →
          σ 0 = ⟨0, W, f, DW, ModObj.instTensorUnit _, Fin.elim0,
            ⟨(.nil hC.2.1, Fin.elim0), .nil hC.2.1⟩⟩) ∧
        (monomialSaturation sB f DW 𝔞.I ≠ ⊤ →
          Blow (.nil hC.2.1) Fin.elim0 (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).I
            (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).m ⟨[⊤], List.cons_ne_nil _ _⟩ (σ 0)) ∧
        -- Step 2, continued: `ℐ_i` balanced, `a ≤ b_i < ∞`, `τ_i` a sequence, appended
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
                τ.2.2.2.2.2.2.1.2 (σ (i + 1))) ∧
        -- Step 2, stopped: `ℐ_N` balanced, `b_N < a`
        IsBalanced sB DB (σ N).2.2.1 (σ N).2.2.2.1 (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I ∧
        (∃ b : ℕ, (⨆ w : (σ N).2.1, logOrder (σ N).2.2.1 (σ N).2.2.2.1
            (cleanPart sB (σ N).2.2.1 (σ N).2.2.2.1 (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I)
            w) = b ∧ b < 𝔞.m) ∧
        -- Step 3
        (monomialSaturation sB (σ N).2.2.1 (σ N).2.2.2.1
            (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I = ⊤ → ρ = σ N) ∧
        (monomialSaturation sB (σ N).2.2.1 (σ N).2.2.2.1
            (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I ≠ ⊤ →
          Blow (σ N).2.2.2.2.2.2.1.1 (σ N).2.2.2.2.2.2.1.2
            (MarkedIdeal.weightedMonomialPart sB (σ N).2.2.1 (σ N).2.2.2.1
              (𝔞.transform (σ N).2.2.2.2.2.2.1.1)).I
            (MarkedIdeal.weightedMonomialPart sB (σ N).2.2.1 (σ N).2.2.2.1
              (𝔞.transform (σ N).2.2.2.2.2.2.1.1)).m
            ⟨[0], List.cons_ne_nil _ _⟩ ρ)
  let M : Prop := ∃ ρ, Run ρ
  @dite _ M (Classical.propDecidable M) (fun h ↦ some (Classical.choose h)) fun _ ↦ none

end MMP

end
