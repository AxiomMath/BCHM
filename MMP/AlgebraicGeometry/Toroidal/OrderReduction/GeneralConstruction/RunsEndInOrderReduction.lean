module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.RunUnique
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Branches.MonomialBranchesAux
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.RunUnique
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.Stage
import all MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.TransformPullback

/-!
# Runs of an order reduction functor end in order reductions

Let $k$ be an algebraically closed field of characteristic zero, $n$ an integer, and $M'$ an order
reduction functor (`IsLogOrderReductionFunctor`) on the triples $(Y, \mathcal{J}, b)$ with $Y$ log
smooth of relative logarithmic dimension $\leq n$ over an SNC base, $b \geq 1$, and
$(\mathcal{J}, b)$ of maximal logarithmic order. Let $B$ be a $k$-scheme with a divisor $D_B$, let
$(W, D_W, f)$ be a log smooth $B$-scheme (`IsLogSmoothOver`) with structure morphism $f : W \to B$
and boundary $D_W$, and let $(\mathcal{I}, a)$ be a marked ideal on $W$ with $a \geq 1$ and
$\mathcal{I}$ logarithmically clean (`IsLogClean`).

A *run* of $M'$ on $(W, \mathcal{I}, a)$ is a sequence $\sigma_0, \dots, \sigma_N$ of labelled
cobordant sequences on $W$ as follows. For $i \leq N$, let $\mathcal{I}_i$ be the transform of
$\mathcal{I}$ along $\sigma_i$, $\mathcal{I}_i^{\mathrm{cln}}$ the clean part of $\mathcal{I}_i$
(`cleanPart`), and $b_i$ the maximal logarithmic order of $\mathcal{I}_i^{\mathrm{cln}}$. Then
$\sigma_0$ is $W$ if the monomial saturation $\mathcal{M}(\mathcal{I})$ (`monomialSaturation`) is
the unit ideal, and otherwise the cobordant blow-up of the weighted monomial part
$\mathcal{W}(\mathcal{I}, a)$ (`MarkedIdeal.weightedMonomialPart`) with label $(\infty)$. For
$i < N$, $\mathcal{I}_i$ is balanced (`IsBalanced`), $b_i \geq a$, and $\sigma_{i+1}$ is $\sigma_i$
followed by the value of $M'$ on $(\mathcal{I}_i^{\mathrm{cln}}, b_i)$. Finally, $\mathcal{I}_N$ is
balanced and $b_N < a$. The outcome $\rho$ of a run is $\sigma_N$ if $\mathcal{M}(\mathcal{I}_N)$
is the unit ideal, and otherwise $\sigma_N$ followed by a cobordant blow-up of
$\mathcal{W}(\mathcal{I}_N, a)$ with label $(0)$. For every run with outcome $\rho$, $\rho$ is an
order reduction of $(\mathcal{I}, a)$ (`MarkedIdeal.IsOrderReduction`): $\rho$ is
$(\mathcal{I}, a)$-admissible and the transform of $(\mathcal{I}, a)$ along $\rho$ has empty
support.

## Main results

* `IsLogOrderReductionFunctor.isOrderReduction_of_generalConstructionRun`: the outcome of a run of
  $M'$ on $(W, \mathcal{I}, a)$ is an order reduction of $(\mathcal{I}, a)$.

## Implementation notes

* The statement of `IsLogOrderReductionFunctor.isOrderReduction_of_generalConstructionRun` defines
  runs through local definitions: equality of two labelled sequences through an identification of
  their last stages, the extension of a labelled sequence by a block and by a single cobordant
  blow-up, the condition that $\sigma_0, \dots, \sigma_N$ are the first $N + 1$ stages of a run,
  and the condition that they form a run with $N$ blocks and outcome $\rho$.
* Of $(W, \mathcal{I}, a)$, only the log smoothness of $W$ and $a \geq 1$ are hypotheses of
  `IsLogOrderReductionFunctor.isOrderReduction_of_generalConstructionRun`: neither the SNC
  condition on the base $B$, nor the bound $n$ on the relative logarithmic dimension, nor
  $n \geq 0$ is assumed.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §7.3.4
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

section OrderReductionOneAux

variable {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
  {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}

/-- If the monomial saturation of `ℐ` is the unit ideal, the clean part of `ℐ` is `ℐ`. -/
private theorem or_cleanPart_eq_self {X : Scheme.{u}} {fX : X ⟶ B} {DX I : X.IdealSheafData}
    (h : monomialSaturation sB fX DX I = ⊤) : cleanPart sB fX DX I = I := by
  have e := MarkedIdeal.idealColon_mul_cancel_left (⊤ : X.IdealSheafData) I
    Stacks.Divisors.isEffectiveCartierDivisor_top
  rw [← Scheme.IdealSheafData.one_eq_top, one_mul] at e
  show Resolution.idealColon I (monomialSaturation sB fX DX I) = I
  rw [h, ← Scheme.IdealSheafData.one_eq_top]
  exact e

/-- Let `ℐ` be a balanced ideal on a log smooth `B`-scheme `Y` whose clean part has log order
`< a` everywhere, and `σ : Y' ⟶ Y` the cobordant blow-up of `(ℳ(ℐ), a)`. Then the controlled
transform `s^{-a} ℐ 𝒪_{Y'}` has log order `< a` everywhere. -/
private theorem or_logOrder_lt [CharZero k] {Y Y' : Scheme.{u}} {fY : Y ⟶ B}
    {DY : Y.IdealSheafData} (hY : IsLogSmoothOver sB DB fY DY) {J : Y.IdealSheafData}
    (hJ : IsBalanced sB DB fY DY J) {a : ℕ} (ha : 1 ≤ a)
    (hlt : ∀ y, logOrder fY DY (cleanPart sB fY DY J) y < a)
    {σ : Y' ⟶ Y} {s : Γ(Y', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ fY ≫ sB))]
    (hσ : IsCobordantBlowup (fY ≫ sB) (monomialSaturation sB fY DY J) a σ s) (y' : Y') :
    logOrder (σ ≫ fY) (DY.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical
      (cobordantControlledTransform σ s J a) y' < a := by
  classical
  obtain ⟨-, hmonM, hMc⟩ := hJ
  obtain ⟨hK, hmon⟩ := hmonM.isToroidalCentre ha
  have hN := hσ.comap_eq_ofIdealTop_span_pow ha
  have hNc := MarkedIdeal.isEffectiveCartierDivisor_exceptional hσ a
  have hJM : J ≤ monomialSaturation sB fY DY J :=
    le_sInf fun J' hJ' V g hg => hJ' V [] (fun _ h => by cases h) g hg
  have hMC : monomialSaturation sB fY DY J * cleanPart sB fY DY J = J := by
    show monomialSaturation sB fY DY J *
      Resolution.idealColon J (monomialSaturation sB fY DY J) = J
    rw [MarkedIdeal.idealColon_eq_colon _ _ hMc]
    exact mul_colon_eq_of_isEffectiveCartierDivisor _ _ hMc hJM
  have e : J.comap σ = Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ a}) *
      (cleanPart sB fY DY J).comap σ := by
    rw [← hN, ← Stacks.IdealSheaf.comap_mul, hMC]
  have hT : cobordantControlledTransform σ s J a = (cleanPart sB fY DY J).comap σ := by
    show Resolution.idealColon (J.comap σ) _ = _
    rw [e, MarkedIdeal.idealColon_mul_cancel_left _ _ hNc]
  rw [hT]
  refine lt_of_le_of_lt ?_ (hlt (σ y'))
  refine le_iInf₂ fun i hi => iInf₂_le i ?_
  rw [hσ.logDerivativeIdeal_comap_of_monomial hY hK hmon (cleanPart sB fY DY J) i,
    Helpers_lem_tzn1_cb_branches_monomial.stalk_comap_aux, hi, Ideal.map_top]

/-- If `S` is `𝔞`-admissible, the transform `ℐ_S` of `𝔞` along `S` is balanced and the clean part
of `ℐ_S` has log order `< a` everywhere, then `S` followed by a cobordant blow-up of the weighted
monomial part of `ℐ_S` is an order reduction of `𝔞`. -/
private theorem or_blow_case [IsAlgClosed k] [CharZero k] (𝔞 : MarkedIdeal W) (ha : 1 ≤ 𝔞.m)
    {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (GSTor k m).X (Over.mk (fX ≫ sB))} {t : Fin m → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW m X fX DX act t) (l : Fin m → Label)
    (hadm : 𝔞.IsAdmissible S) (hbal : IsBalanced sB DB fX DX (𝔞.transform S).I)
    (hlt : ∀ x, logOrder fX DX (cleanPart sB fX DX (𝔞.transform S).I) x < 𝔞.m) (μ : Label)
    {m' : ℕ} {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
    {act' : ModObj (GSTor k m').X (Over.mk (fX' ≫ sB))} {t' : Fin m' → Γ(X', ⊤)}
    (ρ : CobordantSequence sB DB f DW m' X' fX' DX' act' t') (lρ : Fin m' → Label)
    (hB : GSBlow S l (MarkedIdeal.weightedMonomialPart sB fX DX (𝔞.transform S)).I
      (MarkedIdeal.weightedMonomialPart sB fX DX (𝔞.transform S)).m μ ρ lρ) :
    𝔞.IsOrderReduction ρ := by
  cases ρ with
  | nil => exact hB.elim
  | @snoc m₀ X₀ fX₀ DX₀ act₀ t₀ ρ₀ K' d' hK' cK' cW' X'' σ' s' act'' hcb smulσ smuls hX' hact' =>
    obtain ⟨-, φ₀, hleq, hws⟩ := hB
    have hTE := (MarkedIdeal.isAdmissible_and_transform_of_equalThrough 𝔞).2.2 S l
      (MarkedIdeal.weightedMonomialPart sB fX DX (𝔞.transform S)).I
      (MarkedIdeal.weightedMonomialPart sB fX DX (𝔞.transform S)).m ρ₀ (Fin.init lρ) K' d' hK'
      cK' cW' σ' s' act'' hcb smulσ smuls hX' hact' φ₀ hleq hws
    refine ⟨hTE.1.2 ⟨hadm,
      MarkedIdeal.isAdmissibleFor_weightedMonomialPart sB fX DX (𝔞.transform S)⟩, ?_⟩
    refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
    have hx' : (𝔞.m : ℕ∞) ≤ logOrder (σ' ≫ fX₀)
        (DX₀.comap σ' ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s'})).radical
        (𝔞.transform (CobordantSequence.snoc ρ₀ K' d' hK' cK' cW' σ' s' act'' hcb smulσ smuls
          hX' hact')).I x := hx
    rw [hTE.2 hadm] at hx'
    have hn := ru_length S l ρ₀ (Fin.init lρ) φ₀ hleq
    subst hn
    obtain ⟨-, hf, hD, hiso, α, hα, -⟩ :=
      CobordantSequence.exists_isModHom_of_equalThrough S l ρ₀ (Fin.init lρ) φ₀ hleq
    subst hα
    haveI : IsIso ((Over.forget (Spec (.of k))).map α) := hiso
    haveI : IsIso α := isIso_of_reflects_iso α (Over.forget _)
    have hX := gs_isLogSmoothOver S
    obtain ⟨-, -, hM, -, hbal', hcl, -, hsec, -⟩ :=
      hX.invariants_comap_of_isIso α hf hD (𝔞.transform S).I
    obtain ⟨hlo, -⟩ := hX.invariants_comap_of_isIso α hf hD (cleanPart sB fX DX (𝔞.transform S).I)
    obtain ⟨inst, -, hσ'⟩ := hcb
    have hσM : IsCobordantBlowup (fX₀ ≫ sB)
        (monomialSaturation sB fX₀ DX₀ ((𝔞.transform S).I.comap α.left)) 𝔞.m σ' s' :=
      gs_isCobordantBlowup_congr _ (fun e => by rw [hM, hsec _ _ ha e]; exact (hws e).symm) hσ'
    refine absurd hx' (not_le.2 (or_logOrder_lt (gs_isLogSmoothOver ρ₀) (hbal'.2 hbal) ha
      (fun y => ?_) hσM x))
    rw [hcl, hlo]
    exact hlt _

end OrderReductionOneAux

/-- Let `M'` be an order reduction functor on triples of maximal log order over an algebraically
closed field of characteristic zero, `(W, D_W, f)` a log smooth `B`-scheme and `𝔞 = (ℐ, a)` a
marked ideal on `W` with `a ≥ 1` and `ℐ` log clean. Let `σ 0, …, σ N` be labelled cobordant
sequences on `W`, and for `i ≤ N` let `ℐ_i` be the transform of `ℐ` along `σ i` and `b_i` the
maximal log order of the clean part of `ℐ_i`. Suppose that `σ 0` is `W` or the cobordant blow-up of
the weighted monomial part of `𝔞`, that for `i < N` the ideal `ℐ_i` is balanced, `b_i ≥ a`, and
`σ (i + 1)` is `σ i` followed by the value of `M'` on the clean part of `ℐ_i` marked with `b_i`,
and that `ℐ_N` is balanced with `b_N < a`. If `ρ` is `σ N` when the monomial saturation of `ℐ_N`
is the unit ideal and otherwise `σ N` followed by a cobordant blow-up of the weighted monomial part
of the transform of `𝔞` along `σ N`, then `ρ` is an order reduction of `𝔞`. -/
@[mmp "prop_tzn1_al_general_case_or_one"]
public theorem IsLogOrderReductionFunctor.isOrderReduction_of_generalConstructionRun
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
    (ha : 1 ≤ 𝔞.m) (hclean : IsLogClean sB f DW 𝔞.I) :
    -- equality of the labelled sequences `(S₁, l₁)` and `(S₂, l₂)` on `W`, through the
    -- identification `φ` of the last stage of `S₂` with the last stage of `S₁`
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
    -- `σ` is `(S₁, l₁)` followed by the block `(τ, lτ)` on the last stage of `S₁`, each label `λ`
    -- of `τ` being replaced by `(b, λ)`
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
    -- `σ 0, …, σ N` consists of an initial stage `σ 0` on `W` and, for each `i < N`, a stage
    -- `σ (i + 1)` extending `σ i` by one block
    let Stage : ℕ → (ℕ → Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2}) → Prop := fun N σ ↦
      -- `σ 0` is `W` if `ℳ(ℐ)` is the unit ideal, and otherwise the cobordant blow-up of
      -- `𝒲(ℐ, a)` with label `(∞)`
      (monomialSaturation sB f DW 𝔞.I = ⊤ →
        σ 0 = ⟨0, W, f, DW, ModObj.instTensorUnit _, Fin.elim0,
          ⟨(.nil hW, Fin.elim0), .nil hW⟩⟩) ∧
      (monomialSaturation sB f DW 𝔞.I ≠ ⊤ →
        Blow (.nil hW) Fin.elim0 (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).I
          (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).m ⟨[⊤], List.cons_ne_nil _ _⟩ (σ 0)) ∧
      -- for each `i < N`: `ℐ_i` is balanced, `a ≤ b_i < ∞`, and `σ (i + 1)` is `σ i` followed by
      -- the value `τ_i` of `M'` on `(ℐ_i^cln, b_i)`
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
      -- `ℐ_N` is balanced and `b_N < a`
      IsBalanced sB DB (σ N).2.2.1 (σ N).2.2.2.1 (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I ∧
      (∃ b : ℕ, (⨆ w : (σ N).2.1, logOrder (σ N).2.2.1 (σ N).2.2.2.1
          (cleanPart sB (σ N).2.2.1 (σ N).2.2.2.1 (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I)
          w) = b ∧ b < 𝔞.m) ∧
      -- `ρ` is `σ N` if `ℳ(ℐ_N)` is the unit ideal, and otherwise `σ N` followed by the cobordant
      -- blow-up of `𝒲(ℐ_N, a)` with label `(0)`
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
    ∀ (N : ℕ) (σ : ℕ → Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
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
      Run N σ ρ → 𝔞.IsOrderReduction ρ.2.2.2.2.2.2.1.1 := by
  intro LEqAt Cat Blow Stage Run N σ ρ hR
  have hS := hR.1
  have hadm : 𝔞.IsAdmissible (σ N).2.2.2.2.2.2.1.1 :=
    IsLogOrderReductionFunctor.isAdmissible_of_generalConstructionStage hM' hW ha hclean N σ
      hS.1 hS.2.1 (fun i hi ↦ (hS.2.2 i hi).2)
  have hbal : IsBalanced sB DB (σ N).2.2.1 (σ N).2.2.2.1
      (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I := hR.2.1
  refine Exists.elim hR.2.2.1 fun b hbb ↦ ?_
  have hlt : ∀ x, logOrder (σ N).2.2.1 (σ N).2.2.2.1
      (cleanPart sB (σ N).2.2.1 (σ N).2.2.2.1 (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I) x <
        𝔞.m := fun x ↦
    lt_of_le_of_lt ((le_iSup (fun w ↦ logOrder (σ N).2.2.1 (σ N).2.2.2.1
      (cleanPart sB (σ N).2.2.1 (σ N).2.2.2.1 (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I) w)
        x).trans_eq hbb.1) (Nat.cast_lt.2 hbb.2)
  by_cases hMt : monomialSaturation sB (σ N).2.2.1 (σ N).2.2.2.1
      (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I = ⊤
  · have e : ρ = σ N := hR.2.2.2.1 hMt
    rw [e]
    refine ⟨hadm, Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_⟩
    have hx' : (𝔞.m : ℕ∞) ≤ logOrder (σ N).2.2.1 (σ N).2.2.2.1
        (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I x := hx
    have h2 : cleanPart sB (σ N).2.2.1 (σ N).2.2.2.1 (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I =
        (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I := or_cleanPart_eq_self hMt
    have h3 : logOrder (σ N).2.2.1 (σ N).2.2.2.1 (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I x <
        𝔞.m :=
      lt_of_eq_of_lt (congrArg (fun J ↦ logOrder (σ N).2.2.1 (σ N).2.2.2.1 J x) h2).symm (hlt x)
    exact absurd hx' (not_le.2 h3)
  · have hB : GSBlow (σ N).2.2.2.2.2.2.1.1 (σ N).2.2.2.2.2.2.1.2
        (MarkedIdeal.weightedMonomialPart sB (σ N).2.2.1 (σ N).2.2.2.1
          (𝔞.transform (σ N).2.2.2.2.2.2.1.1)).I
        (MarkedIdeal.weightedMonomialPart sB (σ N).2.2.1 (σ N).2.2.2.1
          (𝔞.transform (σ N).2.2.2.2.2.2.1.1)).m
        ⟨[0], List.cons_ne_nil _ _⟩ ρ.2.2.2.2.2.2.1.1 ρ.2.2.2.2.2.2.1.2 := hR.2.2.2.2 hMt
    exact or_blow_case 𝔞 ha (σ N).2.2.2.2.2.2.1.1 (σ N).2.2.2.2.2.2.1.2 hadm hbal hlt _
      ρ.2.2.2.2.2.2.1.1 ρ.2.2.2.2.2.2.1.2 hB

end MMP

end
