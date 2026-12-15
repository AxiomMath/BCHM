module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Defs
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.TestMorphism
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.WeightedMonomialPartTestPullback
public import MMP.AlgebraicGeometry.Toroidal.Saturation.LogCleanSaturationPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.SectionsPullbackEqual

/-!
# Pullback of the first step of `generalConstruction` along test morphisms

Let `(W, D_W, f)` be a log smooth `B`-scheme, `(ℐ, a)` a marked ideal on `W` with `a ≥ 1` and `ℐ`
logarithmically clean (`IsLogClean`), and `g : Y ⟶ W` a test morphism (`IsTestMorphism`). Let
`σ_0` be a labelled cobordant sequence on `W` which is the outcome of the first step of
`generalConstruction` for `(W, ℐ, a)`: the empty sequence if `ℳ(ℐ) = 𝒪_W` (`monomialSaturation`),
and otherwise one cobordant blow-up with label `(∞)` whose centre `(K, d)` has the ideals of
sections `J_e(K, d) = J_e(𝒲(ℐ, a))` (`weightedSectionIdeal`, `MarkedIdeal.weightedMonomialPart`)
for all `e ∈ ℤ`. Then every reduced pullback `T` of `σ_0` along `g`
(`CobordantSequence.IsReducedPullback`) is a labelled sequence, and it is the outcome of the first
step of `generalConstruction` for `(Y, g^*ℐ, a)`.

Since `ℐ` is log clean, `ℳ(g^*ℐ) = g^*ℳ(ℐ)` and `𝒲(g^*ℐ, a) = (g^*ℳ(ℐ), a)`; the pulled back
centre `K 𝒪_Y` has the ideals of sections of `g^*ℳ(ℐ)` with weight `a`, and it is the unit ideal
exactly when `ℳ(g^*ℐ) = 𝒪_Y`, in which case the reduced pullback is empty.

## Main results

* `IsTestMorphism.generalConstruction_stepOne_of_isReducedPullback`: a reduced pullback along a
  test morphism of the outcome of the first step of `generalConstruction` on `(W, ℐ, a)` is a
  labelled sequence, and it is the outcome of the first step of `generalConstruction` on
  `(Y, g^*ℐ, a)`.

## Implementation notes

* "The outcome of the first step" is the first step of a run of `generalConstruction`, written
  out verbatim with its comparisons `LEqAt` and `Blow` of labelled sequences; the predicate is
  stated once for an arbitrary base and applied to `W` and to `Y`. A labelled cobordant sequence
  is the dependent tuple `⟨m, X, f_X, D_X, act, s, (S, λ)⟩` used in `generalConstruction`, so the
  conclusion includes that the labels of the reduced pullback form a labelling
  (`CobordantSequence.IsLabelling`).
* The log smoothness of `Y` over its base is a hypothesis: it is part of the data of the empty
  sequence on `Y`.
* Abramovich, Temkin and Włodarczyk work over `ℂ`; here the base field is algebraically closed of
  characteristic zero, the setting in which the monomial saturation of a log clean ideal commutes
  with pullback along test morphisms (`IsTestMorphism.monomialSaturation_comap`).

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §7.3.4
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- **Step 1 of the general construction pulls back.** Let `(W, ℐ, a)` be a marked ideal on a log
smooth `B`-scheme with `a ≥ 1` and `ℐ` log clean, `g : Y ⟶ W` a test morphism to a log smooth
`B'`-scheme `Y`, and `σ₀` a labelled cobordant sequence on `W` which is the outcome of Step 1 of
the general construction for `(W, ℐ, a)` (`Step1`): empty if `ℳ(ℐ) = 𝒪_W`, and otherwise one step
with label `(∞)` whose centre has the ideals of sections of `𝒲(ℐ, a)`. If `(S_Y, l_Y)` is a
reduced pullback of `σ₀` along `g`, then `l_Y` labels `S_Y` and the labelled sequence
`(S_Y, l_Y)` is the outcome of Step 1 for `(Y, g^*ℐ, a)`. -/
@[mmp "lem_tzn1_al_general_blocks_pullback_step_one"]
public theorem IsTestMorphism.generalConstruction_stepOne_of_isReducedPullback
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW)
    {𝔞 : MarkedIdeal W} (h𝔞 : 1 ≤ 𝔞.m) (hclean : IsLogClean sB f DW 𝔞.I)
    {B' Y : Scheme.{u}} {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {fY : Y ⟶ B'}
    {DY : Y.IdealSheafData} {g : Y ⟶ W} (hg : IsTestMorphism sB DB f DW sB' DB' fY DY g)
    (hY : IsLogSmoothOver sB' DB' fY DY)
    (σ₀ : Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
      (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
        (Over.mk (fX ≫ sB)))
      (s : Fin m → Γ(X, ⊤)),
      {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
        p.1.IsLabelling p.2})
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B'} {DZ : Z.IdealSheafData}
    {actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fZ ≫ sB'))}
    {t : Fin m → Γ(Z, ⊤)} (SY : CobordantSequence sB' DB' fY DY m Z fZ DZ actZ t)
    (lY : Fin m → Label) (h : Z ⟶ σ₀.2.1)
    (hSY : CobordantSequence.IsReducedPullback g σ₀.2.2.2.2.2.2.1.1 σ₀.2.2.2.2.2.2.1.2 SY lY h) :
    -- `σ` is the outcome of Step 1 of the general construction on `(W, ℐ, a)`
    let Step1 : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
        (DW : W.IdealSheafData), IsLogSmoothOver sB DB f DW → MarkedIdeal W →
        (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
          (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
            (Over.mk (fX ≫ sB)))
          (s : Fin m → Γ(X, ⊤)),
          {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
            p.1.IsLabelling p.2}) → Prop :=
      fun {B W} sB DB f DW hW 𝔞 σ ↦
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
        σ = ⟨0, W, f, DW, ModObj.instTensorUnit _, Fin.elim0,
          ⟨(.nil hW, Fin.elim0), .nil hW⟩⟩) ∧
      (monomialSaturation sB f DW 𝔞.I ≠ ⊤ →
        Blow (.nil hW) Fin.elim0 (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).I
          (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).m ⟨[⊤], List.cons_ne_nil _ _⟩ σ)
    Step1 sB DB f DW hW 𝔞 σ₀ →
      ∃ hlY : SY.IsLabelling lY,
        Step1 sB' DB' fY DY hY ⟨𝔞.I.comap g, 𝔞.m⟩ ⟨m, Z, fZ, DZ, actZ, t, ⟨(SY, lY), hlY⟩⟩ := by
  intro Step1 hstep
  -- `ℳ(g^*ℐ) = g^*ℳ(ℐ)` and `𝒲(g^*ℐ, a) = (g^*ℳ(ℐ), a)`, as `ℐ` is log clean
  have hsat := hg.monomialSaturation_comap hW hclean
  have hwmp := hg.weightedMonomialPart_comap hW (𝔞 := 𝔞) hclean
  obtain ⟨h1, h2⟩ := hstep
  by_cases htop : monomialSaturation sB f DW 𝔞.I = ⊤
  · -- `σ₀` is empty, so is its reduced pullback, and `ℳ(g^*ℐ) = g^*𝒪_W = 𝒪_Y`
    have e := h1 htop
    subst e
    dsimp only at hSY
    cases hSY
    exact ⟨.nil _, fun _ => rfl, fun hne => absurd (hsat.trans
      ((congrArg (fun J => Scheme.IdealSheafData.comap J g) htop).trans
        (Scheme.IdealSheafData.comap_top g))) hne⟩
  · -- `σ₀` is one cobordant blow-up of `W` along a centre with the sections of `𝒲(ℐ, a)`
    have hB := h2 htop
    clear h1 h2
    obtain ⟨n, X, fX, DX, act, s, ⟨⟨S, l⟩, hl⟩⟩ := σ₀
    change Z ⟶ X at h
    replace hSY : CobordantSequence.IsReducedPullback g S l SY lY h := hSY
    cases hSY with
    | nil => exact False.elim hB
    | @keep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K d hK _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ H hne μ' h' hc hs =>
      -- the step is kept: `K 𝒪_Y ≠ 𝒪_Y`, so `ℳ(g^*ℐ) ≠ 𝒪_Y`
      obtain ⟨hμ, φ₀, hleq, hws⟩ := hB
      cases H with
      | keep => exact False.elim hleq
      | delete => exact False.elim hleq
      | nil =>
        have hφ : φ₀ = 𝟙 W := hleq
        subst hφ
        have hws' : ∀ e : ℤ, weightedSectionIdeal (monomialSaturation sB f DW 𝔞.I) 𝔞.m e =
            weightedSectionIdeal K d e := by
          intro e
          have h₁ := hws e
          rw [Scheme.IdealSheafData.comap_id] at h₁
          exact h₁
        have key := weightedSectionIdeal_comap_eq_of_weightedSectionIdeal_eq g
          (Nat.lt_of_lt_of_le Nat.zero_lt_one h𝔞) hK.pos hws'
        refine ⟨.snoc (.nil _) hne μ' (fun i => Fin.elim0 i),
          fun htop' => absurd (key.2.1 (hsat.symm.trans htop')) hne, fun _ => ?_⟩
        refine ⟨hμ, 𝟙 Y, rfl, fun e => ?_⟩
        rw [Scheme.IdealSheafData.comap_id, hwmp]
        exact key.1 e
    | @delete _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K d hK _ _ _ _ _ _ _ _ _ _ _
        H hKtop μ' h' hc hs =>
      -- the step is deleted: `K 𝒪_Y = 𝒪_Y`, so `ℳ(g^*ℐ) = 𝒪_Y`
      obtain ⟨hμ, φ₀, hleq, hws⟩ := hB
      cases H with
      | keep => exact False.elim hleq
      | delete => exact False.elim hleq
      | nil =>
        have hφ : φ₀ = 𝟙 W := hleq
        subst hφ
        have hws' : ∀ e : ℤ, weightedSectionIdeal (monomialSaturation sB f DW 𝔞.I) 𝔞.m e =
            weightedSectionIdeal K d e := by
          intro e
          have h₁ := hws e
          rw [Scheme.IdealSheafData.comap_id] at h₁
          exact h₁
        have key := weightedSectionIdeal_comap_eq_of_weightedSectionIdeal_eq g
          (Nat.lt_of_lt_of_le Nat.zero_lt_one h𝔞) hK.pos hws'
        exact ⟨.nil _, fun _ => rfl, fun hne => absurd (hsat.trans (key.2.2 hKtop)) hne⟩

end MMP

end
