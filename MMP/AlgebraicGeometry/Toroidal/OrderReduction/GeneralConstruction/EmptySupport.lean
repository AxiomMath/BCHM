module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.RunUnique
public import MMP.AlgebraicGeometry.Toroidal.LogOrder.RelativeLogOrderUpperSemicontinuous
public import MMP.AlgebraicGeometry.Toroidal.Saturation.DifferentialLeMonomialSaturation

/-!
# The general construction on a marked ideal with empty support

Let `𝓜'` be an assignment of the type of an order reduction functor on `𝒞_n^max` and
`(W, ℐ, a) ∈ 𝒞_n` with `supp(ℐ, a) = ∅` (`MarkedIdeal.logSupport`). Then the logarithmic order of
`ℐ` is `< a` everywhere, so `𝒟^{a-1}(ℐ) = 𝒪_W`, hence the differential and the monomial saturations
of `ℐ` are `𝒪_W`: `ℐ` is logarithmically clean (`IsLogClean`) and balanced (`IsBalanced`),
`ℳ(ℐ) = 𝒪_W` (`monomialSaturation`) and `ℐ^cln = ℐ` (`cleanPart`). Consequently the general
construction `𝓖(𝓜')` (`generalConstruction`) appends no block: the number `b_0 = sup logord(ℐ)` is
`< a`, the empty sequence on `W` is the outcome of a run with `0` blocks, every run has `0` blocks
and the empty sequence as its outcome, and `𝓖(𝓜')(W, ℐ, a)` is the empty sequence.

## Main results

* `generalConstruction_eq_nil_of_logSupport_eq_empty`: for `(W, ℐ, a) ∈ 𝒞_n` with
  `supp(ℐ, a) = ∅`, the ideal `ℐ` is logarithmically clean and balanced, `ℳ(ℐ) = 𝒪_W`,
  `ℐ^cln = ℐ`, every run of the general construction has `0` blocks and the empty sequence as its
  outcome, and `𝓖(𝓜')(W, ℐ, a)` is the empty sequence.

## Implementation notes

* The empty sequence on `W` is the tuple `⟨0, W, f, D_W, 1, ∅, (nil, ∅)⟩`, the one in
  `IsLogOrderReductionFunctor`.
* The comparisons `LEqAt`, `Cat` and `Blow` of labelled sequences, the predicate `Stage N σ` of an
  initial part after `N` blocks and the predicate `Run N σ ρ` of a run with `N` blocks and outcome
  `ρ` are those of `IsLogOrderReductionFunctor.generalConstruction_runs_unique`.
* No block is ever appended, so the result holds for every assignment `𝓜'` and every integer `n`;
  neither `n ≥ 0`, nor that `𝓜'` is an order reduction functor, nor any hypothesis on the base
  field is assumed.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §7.3.4
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- If the support of `(ℐ, a)` is empty, `a ≥ 1`, then the derivative ideal `𝒟^{(≤ a-1)}(ℐ)` is
the unit ideal. -/
private theorem gz_logDerivativeIdeal_eq_top {B W : Scheme.{u}} (f : W ⟶ B)
    (DW : W.IdealSheafData) {𝔞 : MarkedIdeal W} (ha : 1 ≤ 𝔞.m)
    (hsupp : 𝔞.logSupport f DW = ∅) :
    logDerivativeIdeal f DW (𝔞.m - 1) 𝔞.I = ⊤ := by
  have h : ((logDerivativeIdeal f DW (𝔞.m - 1) 𝔞.I).support : Set W) = ∅ := by
    rw [← setOf_le_logOrder_eq_support f DW 𝔞.I ha]
    exact hsupp
  refine (Scheme.IdealSheafData.support_eq_bot_iff _).1 (TopologicalSpace.Closeds.ext ?_)
  rw [h, TopologicalSpace.Closeds.coe_bot]

/-- If the support of `(ℐ, a)` is empty, `a ≥ 1`, then the differential and the monomial
saturations of `ℐ` are the unit ideal. -/
private theorem gz_saturations_eq_top {k : Type u} [Field k] {B W : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (f : W ⟶ B) (DW : W.IdealSheafData)
    {𝔞 : MarkedIdeal W} (ha : 1 ≤ 𝔞.m) (hsupp : 𝔞.logSupport f DW = ∅) :
    logDifferentialSaturation f DW 𝔞.I = ⊤ ∧ monomialSaturation sB f DW 𝔞.I = ⊤ := by
  have h1 : logDifferentialSaturation f DW 𝔞.I = ⊤ := by
    unfold logDifferentialSaturation
    exact top_le_iff.1 ((gz_logDerivativeIdeal_eq_top f DW ha hsupp).symm.le.trans
      (le_iSup (fun a ↦ logDerivativeIdeal f DW a 𝔞.I) _))
  refine ⟨h1, top_le_iff.1 ?_⟩
  rw [← h1]
  exact logDifferentialSaturation_le_monomialSaturation sB f DW 𝔞.I

/-- If the support of `(ℐ, a)` is empty, the supremum of the logarithmic order of `ℐ` is a
natural number `< a`. -/
private theorem gz_iSup_logOrder_lt {B W : Scheme.{u}} (f : W ⟶ B) (DW : W.IdealSheafData)
    {𝔞 : MarkedIdeal W} (ha : 1 ≤ 𝔞.m) (hsupp : 𝔞.logSupport f DW = ∅) :
    ∃ b : ℕ, (⨆ w : W, logOrder f DW 𝔞.I w) = b ∧ b < 𝔞.m := by
  have hle : (⨆ w : W, logOrder f DW 𝔞.I w) ≤ ((𝔞.m - 1 : ℕ) : ℕ∞) := by
    refine iSup_le fun w ↦ ?_
    have hw : w ∉ 𝔞.logSupport f DW := by rw [hsupp]; exact Set.notMem_empty w
    have hlt : logOrder f DW 𝔞.I w < (𝔞.m : ℕ∞) := not_le.1 hw
    obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt hlt)
    rw [← hc] at hlt ⊢
    have : c < 𝔞.m := by exact_mod_cast hlt
    exact_mod_cast (by omega : c ≤ 𝔞.m - 1)
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.coe_ne_top _) hle)
  refine ⟨b, hb.symm, ?_⟩
  have : b ≤ 𝔞.m - 1 := by rw [← hb] at hle; exact_mod_cast hle
  omega

/-- The unit ideal is a monomial ideal on a log smooth `B`-scheme. -/
private theorem gz_isMonomialIdeal_top {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (hW : IsLogSmoothOver sB DB f DW) : IsMonomialIdeal sB DB f DW ⊤ := by
  intro w
  obtain ⟨c⟩ := hW.nonempty_toroidalChartOverBase w
  refine ⟨c, {0}, ?_⟩
  rw [Scheme.IdealSheafData.comap_top]
  simp only [Finset.coe_singleton, Set.image_singleton, AddMonoidAlgebra.of'_apply,
    ← AddMonoidAlgebra.one_def, map_one, Ideal.span_singleton_one]
  ext U : 2
  rw [Scheme.IdealSheafData.ideal_top]
  simp [Scheme.IdealSheafData.ofIdealTop, Ideal.map_top]

/-- The quotient of an ideal sheaf by the unit ideal is the ideal itself. -/
private theorem gz_idealColon_top {X : Scheme.{u}} (A : X.IdealSheafData) :
    Resolution.idealColon A ⊤ = A := by
  unfold Resolution.idealColon
  conv_rhs => rw [← Scheme.IdealSheafData.ofIdeals_ideal A]
  congr 1
  funext V
  rw [Scheme.IdealSheafData.ideal_top]
  simpa using Ideal.colon_univ (I := A.ideal V)

/-- A choice of a witness of `∃ y, R y` is `x` if `x` is the only witness. -/
private theorem gz_dite_choose_eq_some {α : Type*} {R : α → Prop} {x : α} (hx : R x)
    (hu : ∀ y, R y → y = x) :
    (@dite _ (∃ y, R y) (Classical.propDecidable _) (fun h ↦ some (Classical.choose h))
      fun _ ↦ none) = some x := by
  rw [dif_pos ⟨x, hx⟩]
  exact congrArg some (hu _ (Classical.choose_spec _))

/-- **The general construction on a marked ideal with empty support.** Let `(W, ℐ, a) ∈ 𝒞_n` with
`supp(ℐ, a) = ∅`. Then `ℐ` is log clean and balanced, `ℳ(ℐ) = 𝒪_W` and `ℐ^cln = ℐ`; the empty
sequence `ε` on `W` is the outcome of a run of `𝓖(M')` with `0` blocks; every run has `0` blocks
and outcome `ε`; and `𝓖(M')(W, ℐ, a) = ε`. -/
@[mmp "prop_tzn1_al_general_case_or_zero"]
public theorem generalConstruction_eq_nil_of_logSupport_eq_empty
    {k : Type u} [Field k] (n : ℤ)
    (M' : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2}))
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (hB : IsSNCBase sB DB) (hW : IsLogSmoothOver sB DB f DW)
    (hWn : ∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n)
    {𝔞 : MarkedIdeal W} (ha : 1 ≤ 𝔞.m) (hsupp : 𝔞.logSupport f DW = ∅) :
    -- the empty sequence on `W`
    let ε : Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2} :=
      ⟨0, W, f, DW, ModObj.instTensorUnit _, Fin.elim0, ⟨(.nil hW, Fin.elim0), .nil hW⟩⟩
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
    -- to a stage of Step 2 after Step 1 and `N` blocks
    let Stage : ℕ → (ℕ → Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2}) → Prop := fun N σ ↦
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
    -- `σ 0, …, σ N` is a run with `N` blocks and outcome `ρ`
    let Run : ℕ → (ℕ → Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2}) →
        (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
          (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
            (Over.mk (fX ≫ sB)))
          (s : Fin m → Γ(X, ⊤)),
          {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
            p.1.IsLabelling p.2}) → Prop := fun N σ ρ ↦
      Stage N σ ∧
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
    -- `ℐ` is log clean and balanced, `ℳ(ℐ) = 𝒪_W` and `ℐ^cln = ℐ`
    (IsLogClean sB f DW 𝔞.I ∧ IsBalanced sB DB f DW 𝔞.I ∧
      monomialSaturation sB f DW 𝔞.I = ⊤ ∧ cleanPart sB f DW 𝔞.I = 𝔞.I) ∧
    -- the empty sequence is the outcome of a run with `0` blocks
    Run 0 (fun _ ↦ ε) ε ∧
    -- every run has `0` blocks and the empty sequence as its outcome
    (∀ (N : ℕ) (σ : ℕ → Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})
      (ρ : Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2}),
      Run N σ ρ → N = 0 ∧ ρ = ε) ∧
    -- `𝓖(M')(W, ℐ, a)` is the empty sequence
    generalConstruction k n M' sB DB f DW 𝔞 = some ε := by
  intro ε LEqAt Cat Blow Stage Run
  obtain ⟨hD, hM⟩ := gz_saturations_eq_top sB f DW ha hsupp
  have hcl : cleanPart sB f DW 𝔞.I = 𝔞.I := by
    rw [cleanPart, hM]
    exact gz_idealColon_top 𝔞.I
  have hlc : IsLogClean sB f DW 𝔞.I := hD.trans hM.symm
  have hbal : IsBalanced sB DB f DW 𝔞.I :=
    ⟨hlc, hM ▸ gz_isMonomialIdeal_top hW, hM ▸ Stacks.Divisors.isEffectiveCartierDivisor_top⟩
  obtain ⟨b₀, hb₀, hb₀a⟩ := gz_iSup_logOrder_lt f DW ha hsupp
  have hεM : ∀ τ, τ = ε →
      monomialSaturation sB τ.2.2.1 τ.2.2.2.1 (𝔞.transform τ.2.2.2.2.2.2.1.1).I = ⊤ := by
    rintro _ rfl
    exact hM
  have hεbal : ∀ τ, τ = ε →
      IsBalanced sB DB τ.2.2.1 τ.2.2.2.1 (𝔞.transform τ.2.2.2.2.2.2.1.1).I := by
    rintro _ rfl
    exact hbal
  have hεnum : ∀ τ, τ = ε → (⨆ w : τ.2.1, logOrder τ.2.2.1 τ.2.2.2.1
      (cleanPart sB τ.2.2.1 τ.2.2.2.1 (𝔞.transform τ.2.2.2.2.2.2.1.1).I) w) = b₀ := by
    rintro _ rfl
    change (⨆ w : W, logOrder f DW (cleanPart sB f DW 𝔞.I) w) = b₀
    rw [hcl]
    exact hb₀
  have hrun : Run 0 (fun _ ↦ ε) ε :=
    ⟨⟨fun _ ↦ rfl, fun h ↦ absurd hM h, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩,
      hεbal ε rfl, ⟨b₀, hεnum ε rfl, hb₀a⟩, fun _ ↦ rfl, fun h ↦ absurd (hεM ε rfl) h⟩
  have huniq : ∀ N σ ρ, Run N σ ρ → N = 0 ∧ ρ = ε := by
    intro N σ ρ hR
    have h0 : σ 0 = ε := hR.1.1 hM
    have hN : N = 0 := by
      by_contra hN
      obtain ⟨-, b, hb, hab, -⟩ := hR.1.2.2 0 (Nat.pos_of_ne_zero hN)
      have e : ((b₀ : ℕ) : ℕ∞) = (b : ℕ∞) := (hεnum (σ 0) h0).symm.trans hb
      have e' : b₀ = b := Nat.cast_injective e
      omega
    subst hN
    exact ⟨rfl, (hR.2.2.2.1 (hεM (σ 0) h0)).trans h0⟩
  refine ⟨⟨hlc, hbal, hM, hcl⟩, hrun, huniq, ?_⟩
  refine gz_dite_choose_eq_some ?_ ?_
  · exact ⟨⟨hB, hW, hWn, ha⟩, hlc, 0, fun _ ↦ ε, hrun.1.1, hrun.1.2.1, hrun.1.2.2, hrun.2⟩
  · exact fun ρ hρ ↦ Exists.elim hρ fun _ h ↦ Exists.elim h.2 fun N h ↦ Exists.elim h
      fun σ hσ ↦ (huniq N σ ρ ⟨⟨hσ.1, hσ.2.1, hσ.2.2.1⟩, hσ.2.2.2⟩).2

end MMP

end
