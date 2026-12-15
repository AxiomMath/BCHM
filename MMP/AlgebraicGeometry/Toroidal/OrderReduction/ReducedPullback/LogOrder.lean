module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.Labelling
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Defs
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.TestMorphism
public import MMP.AlgebraicGeometry.Toroidal.LogOrder.RelativeLogOrder
public import MMP.AlgebraicGeometry.Toroidal.Action.TorusAction
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.SurjectiveProjection
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Full
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.StableIdeal
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.BaseChange.Basic
public import MMP.AlgebraicGeometry.Toroidal.LogOrder.RelativeLogOrderBaseChange
public import MMP.AlgebraicGeometry.Toroidal.LogOrder.RelativeLogOrderSmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CentreDescent.EulerDerivationAux
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.SimpleActionAux
public import MMP.AlgebraicGeometry.Normalization.BlowupActionLiftAux
import all MMP.AlgebraicGeometry.Toroidal.LogDerivation.AbsoluteLogDerivationsEtale

/-!
# Logarithmic orders along reduced pullbacks

Let `k` be an algebraically closed field of characteristic zero, let `B` be a base over `k`, and
let `σ` be a labelled cobordant sequence of length `n` on a log smooth `B`-scheme `(W, D_W, f)`
(`CobordantSequence`, `CobordantSequence.IsLabelling`), with last stage `W_n`, on which the torus
`T_n = 𝔾ₘⁿ` acts. Let `g : Y ⟶ W` be a test morphism (`IsTestMorphism`) to a log smooth scheme
`(Y, D_Y, f_Y)` over a base `B'`, and let `h_n : Y^{(n)} ⟶ W_n` be the last morphism of the reduced
pullback `g^*σ` (`CobordantSequence.IsReducedPullback`), which pulls back each centre of `σ` along
`g` and deletes the stages at which the pulled-back centre is the unit ideal. Then for every
`T_n`-stable ideal `𝒥` on `W_n` the relative logarithmic order (`logOrder`) is preserved:
`logord_{h_n^* 𝒥 / B'}(y) = logord_{𝒥 / B}(h_n(y))` for every `y ∈ Y^{(n)}`.

A test morphism is either smooth or a normalized base change along a base modification `B' ⟶ B`. If
`g` is smooth and `e` stages are deleted, then `Y^{(n)} × 𝔾ₘ^e` is identified, equivariantly, with
the fibre product `Y ×_W W_n`. By `T_n`-stability, the pullback of `𝒥` to `Y ×_W W_n` is the
pullback of `h_n^* 𝒥` along the projection `Y^{(n)} × 𝔾ₘ^e ⟶ Y^{(n)}`, and the logarithmic order is
invariant under smooth pullback along this projection and along `Y ×_W W_n ⟶ W_n`. If `g` is a
normalized base change, then `g` is surjective and every centre of a labelled sequence is a proper
ideal, so no stage is deleted; `h_n` is then the normalized base change of `W_n` along `B' ⟶ B`,
and the logarithmic order is invariant under normalized base change.

## Main results

* `CobordantSequence.IsReducedPullback.logOrder_comap`: the logarithmic order of a `T_n`-stable
  ideal `𝒥` on `W_n` is preserved under pullback along the last morphism `h_n` of the reduced
  pullback of a labelled cobordant sequence along a test morphism.

## Implementation notes

* The pullback `h_n^* 𝒥 = 𝒥 𝒪_{Y^{(n)}}` is `AlgebraicGeometry.Scheme.IdealSheafData.comap`, and
  `T_n`-stability of `𝒥` is the equation `𝒥.comap act = 𝒥.comap pr` on `T_n × W_n`, where `act` is
  the action and `pr` the projection to `W_n`; `CobordantSequence` imposes the same condition on
  the centre of each of its blow-ups.
* The logarithmic order on `W_n` is taken relative to `B` and the boundary `D_{W_n}` recorded by
  `σ`, and that on `Y^{(n)}` relative to `B'` and the boundary `D_{Y^{(n)}}` recorded by `g^*σ`.
* Coherence of `𝒥` is not assumed. [ATW20] works over `ℂ`; here `k` is any algebraically closed
  field of characteristic zero. Characteristic zero is used for the invariance of logarithmic
  orders under smooth pullback, and algebraic closedness when `g` is a normalized base change, to
  identify the normalized base change of a cobordant blow-up with a cobordant blow-up.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW20]
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

section ReducedPullbackLogOrderAux

open CategoryTheory.Limits

private theorem seq_isLogSmoothOver_lo {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) :
    IsLogSmoothOver sB DB fX DX := by
  cases S with
  | nil hW => exact hW
  | snoc _ _ _ _ _ _ _ _ _ _ _ _ hX' _ => exact hX'

private theorem seq_isLogAction_lo {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) :
    IsLogAction (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X sB fX DX := by
  cases S with
  | nil hW =>
    refine @IsLogAction.mk k _ B W (𝟙_ (Over (Spec (.of k)))) _ sB f (ModObj.instTensorUnit _) DW
      ?_ ?_
    · show (λ_ (Over.mk (f ≫ sB))).hom.left ≫ f = (snd (𝟙_ (Over (Spec (.of k))))
        (Over.mk (f ≫ sB))).left ≫ f
      rw [leftUnitor_hom]
    · show DW.comap (λ_ (Over.mk (f ≫ sB))).hom.left = DW.comap (snd (𝟙_ (Over (Spec (.of k))))
        (Over.mk (f ≫ sB))).left
      rw [leftUnitor_hom]
  | snoc S K d hK comap_K comap_weightedSectionIdeal σ s act' hσ hsm hs hX' hact' => exact hact'

/-- The torus `𝔾ₘᵉ` is smooth over `Spec k`. -/
private theorem smooth_tor_hom_lo {k : Type u} [Field k] (e : ℕ) :
    Smooth (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) e).X.hom := by
  induction e with
  | zero =>
    change Smooth (𝟙 (Spec (.of k)))
    infer_instance
  | succ e ih =>
    haveI := ih
    haveI : Smooth ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom :=
      Helpers_lem_tzn1_al_centre_descends_euler.smooth_spec_laurent k
    haveI : Smooth (snd (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) e).X
        ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left :=
      Helpers_lem_tzn1_qt_normalized_blowup_action.smooth_snd_left_aux _ _
    have h : ((Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) e).X ⊗
        (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom =
        (snd (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) e).X
          ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left ≫
          ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom := (Over.w (snd _ _)).symm
    change Smooth ((Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) e).X ⊗
        (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom
    rw [h]
    infer_instance

private theorem radical_comap_radical_lo {X Y : Scheme.{u}} (J : Y.IdealSheafData) (f : X ⟶ Y) :
    (J.radical.comap f).radical = (J.comap f).radical := by
  rw [← Scheme.IdealSheafData.vanishingIdeal_support, ← Scheme.IdealSheafData.vanishingIdeal_support
    (I := J.comap f), Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap,
    Scheme.IdealSheafData.support_radical]

/-- If `μ : Z × E ⟶ X` is a smooth morphism restricting to `h` along the unit section and pulling
back the boundary and the ideal `J` as the first projection does, then the logarithmic order
commutes with the pullback along `h`. -/
private theorem logOrder_comap_core {k : Type u} [Field k] [CharZero k]
    {B X Z : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {fX : X ⟶ B} {DX : X.IdealSheafData} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
    (hXs : IsLogSmoothOver sB DB fX DX) (hZs : IsLogSmoothOver sB DB fZ DZ)
    (E : Over (Spec (.of k))) [MonObj E] [Smooth E.hom]
    (h : Z ⟶ X) (μ : Over.mk (fZ ≫ sB) ⊗ E ⟶ Over.mk (fX ≫ sB)) [Smooth μ.left]
    (hι : (lift (𝟙 (Over.mk (fZ ≫ sB))) (toUnit (Over.mk (fZ ≫ sB)) ≫ MonObj.one) :
        Over.mk (fZ ≫ sB) ⟶ Over.mk (fZ ≫ sB) ⊗ E).left ≫ μ.left = h)
    (hμf : μ.left ≫ fX = (fst (Over.mk (fZ ≫ sB)) E).left ≫ fZ)
    (hμD : (DX.comap μ.left).radical =
      (DZ.comap (fst (Over.mk (fZ ≫ sB)) E).left).radical)
    (J : X.IdealSheafData)
    (hL : J.comap μ.left = (J.comap h).comap (fst (Over.mk (fZ ≫ sB)) E).left) (y : Z) :
    logOrder fZ DZ (J.comap h) y = logOrder fX DX J (h.base y) := by
  haveI : Smooth (fst (Over.mk (fZ ≫ sB)) E).left := by
    change Smooth (pullback.fst (fZ ≫ sB) E.hom)
    infer_instance
  set ι : Z ⟶ (Over.mk (fZ ≫ sB) ⊗ E).left :=
    (lift (𝟙 (Over.mk (fZ ≫ sB))) (toUnit (Over.mk (fZ ≫ sB)) ≫ MonObj.one) :
        Over.mk (fZ ≫ sB) ⟶ Over.mk (fZ ≫ sB) ⊗ E).left with hιdef
  have hsec : ι ≫ (fst (Over.mk (fZ ≫ sB)) E).left = 𝟙 Z := by
    rw [hιdef, ← Over.comp_left, lift_fst]
    rfl
  have e1 : (fst (Over.mk (fZ ≫ sB)) E).left.base (ι.base y) = y := by
    exact congrArg (fun φ => φ.base y) hsec
  have e2 : μ.left.base (ι.base y) = h.base y := by
    exact congrArg (fun φ => φ.base y) hι
  have key1 := hZs.logOrder_comap_of_smooth (fst (Over.mk (fZ ≫ sB)) E).left (J.comap h) (ι.base y)
  have key2 := hXs.logOrder_comap_of_smooth μ.left J (ι.base y)
  rw [hμf, hμD, hL] at key2
  rw [e1] at key1
  rw [e2] at key2
  exact key1.symm.trans key2

/-- The smooth case of the logarithmic order along a reduced pullback. -/
private theorem smooth_case_lo {k : Type u} [Field k] [CharZero k]
    {B W Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {g : Y ⟶ W} [Smooth g]
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {l : Fin n → Label}
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
    {actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fZ ≫ sB))}
    {t : Fin m → Γ(Z, ⊤)}
    {S' : CobordantSequence sB DB (g ≫ f) (DW.comap g).radical m Z fZ DZ actZ t}
    {l' : Fin m → Label} {h : Z ⟶ X} (hpb : CobordantSequence.IsReducedPullback g S l S' l' h)
    (J : X.IdealSheafData)
    (hJ : J.comap act.smul.left = J.comap (snd _ (Over.mk (fX ≫ sB))).left) (y : Z) :
    logOrder fZ DZ (J.comap h) y = logOrder fX DX J (h.base y) := by
  have hXs := seq_isLogSmoothOver_lo S
  have hZs := seq_isLogSmoothOver_lo S'
  obtain ⟨P, q, p, hP⟩ : ∃ (P : Scheme.{u}) (q : P ⟶ X) (p : P ⟶ Y), IsPullback q p
      (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
        (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S) g :=
    ⟨_, _, _, IsPullback.of_hasPullback _ _⟩
  obtain ⟨hfZ, e, hme, κ, δ, α, hκ, hδ, hiso, hsm, hp, hq, hι, hbd, hstable⟩ :=
    hpb.exists_iso_pullback_of_smooth q p hP
  haveI : Smooth q := MorphismProperty.of_isPullback hP.flip inferInstance
  haveI := smooth_tor_hom_lo (k := k) e
  haveI := smooth_tor_hom_lo (k := k) n
  obtain ⟨μ, hμ1, hμ2⟩ : ∃ μ : Over.mk (fZ ≫ sB) ⊗
      (Helpers_lem_tzn1_cb_simple_stabilizers.torusMon k e).X ⟶ Over.mk (fX ≫ sB),
      α.hom ≫ q = μ.left ∧ μ = lift (snd (Over.mk (fZ ≫ sB))
        (Helpers_lem_tzn1_cb_simple_stabilizers.torusMon k e).X ≫ δ)
        (fst (Over.mk (fZ ≫ sB)) (Helpers_lem_tzn1_cb_simple_stabilizers.torusMon k e).X ≫
          Over.homMk (U := Over.mk (fZ ≫ sB)) (V := Over.mk (fX ≫ sB)) h (by simp [← hfZ])) ≫
          act.smul := ⟨_, hq, rfl⟩
  haveI : Smooth μ.left := by
    rw [← hμ1]
    infer_instance
  have hXact := seq_isLogAction_lo S
  have hμf : μ.left ≫ fX = (fst (Over.mk (fZ ≫ sB))
      (Helpers_lem_tzn1_cb_simple_stabilizers.torusMon k e).X).left ≫ fZ := by
    rw [hμ2, Over.comp_left, Category.assoc, hXact.smul_comp, ← Category.assoc,
      ← Over.comp_left, lift_snd, Over.comp_left, Category.assoc]
    simp [hfZ]
  have hι' : (lift (𝟙 (Over.mk (fZ ≫ sB))) (toUnit (Over.mk (fZ ≫ sB)) ≫ MonObj.one) :
        Over.mk (fZ ≫ sB) ⟶ Over.mk (fZ ≫ sB) ⊗
          (Helpers_lem_tzn1_cb_simple_stabilizers.torusMon k e).X).left ≫ μ.left = h := by
    rw [← hμ1]
    exact hι
  have hμD : (DX.comap μ.left).radical = (DZ.comap (fst (Over.mk (fZ ≫ sB))
      (Helpers_lem_tzn1_cb_simple_stabilizers.torusMon k e).X).left).radical := by
    rw [← hμ1, Scheme.IdealSheafData.comap_comp, ← radical_comap_radical_lo (DX.comap q) α.hom,
      hbd]
  have hL' : J.comap μ.left = (J.comap h).comap (fst (Over.mk (fZ ≫ sB))
      (Helpers_lem_tzn1_cb_simple_stabilizers.torusMon k e).X).left := by
    rw [← hμ1, Scheme.IdealSheafData.comap_comp]
    exact hstable J hJ
  exact logOrder_comap_core hXs hZs
    (Helpers_lem_tzn1_cb_simple_stabilizers.torusMon k e).X h μ hι' hμf hμD J hL' y

/-- The extension of a proper centre along a surjective morphism is proper. -/
private theorem comap_ne_top_of_surjective_lo {X Y : Scheme.{u}} (h : Y ⟶ X) [Surjective h]
    {K : X.IdealSheafData} (hK : K ≠ ⊤) : K.comap h ≠ ⊤ := by
  intro htop
  have h1 : (K.comap h).support = ⊥ := Scheme.IdealSheafData.support_eq_bot_iff _ |>.mpr htop
  have h2 : K.support ≠ ⊥ := fun h0 => hK ((Scheme.IdealSheafData.support_eq_bot_iff _).mp h0)
  obtain ⟨x, hx⟩ : ∃ x, x ∈ K.support := by
    by_contra hne
    exact h2 (by ext x; simpa using fun hx => hne ⟨x, hx⟩)
  obtain ⟨y, rfl⟩ := Surjective.surj (f := h) x
  have : y ∈ (K.comap h).support := by
    rw [Scheme.IdealSheafData.support_comap]; exact hx
  rw [h1] at this
  exact this

/-- Every log smooth scheme admits a base change along a base modification. -/
private theorem exists_isNormalizedBaseChange_lo {k : Type u} [Field k]
    {B W B'' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {s'' : B'' ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {D'' : Mori.Divisor B''} {f : W ⟶ B} {DW : W.IdealSheafData}
    {β : B'' ⟶ B} (hW : IsLogSmoothOver sB DB f DW)
    (hβ : IsBaseModification sB s'' DB D'' β) :
    ∃ (W'' : Scheme.{u}) (g : W'' ⟶ W) (f'' : W'' ⟶ B'') (DW'' : W''.IdealSheafData),
      IsNormalizedBaseChange f DW β D'' g f'' DW'' := by
  haveI : IsLocallyNoetherian W := ⟨fun V => (hW.noetherian_and_finitePresentation V).1⟩
  have hvar : AlgebraicGeometry.IsVariety k s'' := hβ.isSNCBase_source.isVariety
  haveI : LocallyOfFiniteType s'' := hvar.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (β ≫ sB) := by rw [hβ.comp_eq]; infer_instance
  haveI : LocallyOfFiniteType β := locallyOfFiniteType_of_comp β sB
  haveI : IsLocallyNoetherian (pullback f β) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst f β)
  haveI hqc : QuasiCompact (pullback.snd f β ⁻¹ᵁ D''.supp.compl).ι := inferInstance
  refine ⟨@Scheme.Hom.normalization _ _ (pullback.snd f β ⁻¹ᵁ D''.supp.compl).ι hqc
    (instQuasiSeparatedOfMonoScheme _),
    @Scheme.Hom.fromNormalization _ _ (pullback.snd f β ⁻¹ᵁ D''.supp.compl).ι hqc
      (instQuasiSeparatedOfMonoScheme _) ≫ pullback.fst f β,
    @Scheme.Hom.fromNormalization _ _ (pullback.snd f β ⁻¹ᵁ D''.supp.compl).ι hqc
      (instQuasiSeparatedOfMonoScheme _) ≫ pullback.snd f β, _, hqc, Iso.refl _, ?_, ?_, rfl⟩
  · simp
  · simp

/-- The support of an intersection of ideal sheaves is the union of the supports. -/
private theorem mem_support_inf_iff_lo {X : Scheme.{u}} (I J : X.IdealSheafData) (x : X) :
    x ∈ (I ⊓ J).support ↔ x ∈ I.support ∨ x ∈ J.support := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  have h1 := fun K : X.IdealSheafData =>
    Scheme.IdealSheafData.mem_support_iff_of_mem (I := K) (U := ⟨U, hU⟩) hxU
  rw [h1, h1, h1, Scheme.IdealSheafData.ideal_inf]
  have := Scheme.zeroLocus_inf X (I.ideal ⟨U, hU⟩) (J.ideal ⟨U, hU⟩)
  rw [← Set.mem_union, ← this]
  rfl

private theorem radical_radical_lo {X : Scheme.{u}} (J : X.IdealSheafData) :
    J.radical.radical = J.radical := by
  rw [← Scheme.IdealSheafData.vanishingIdeal_support (I := J.radical),
    Scheme.IdealSheafData.support_radical, Scheme.IdealSheafData.vanishingIdeal_support]

/-- The boundary of a cobordant blow-up pulled back along a comparison morphism: the supports of
the two boundaries correspond. -/
private theorem support_boundary_eq_lo {Z Z' Y'' : Scheme.{u}} (DZ : Z.IdealSheafData)
    (σ' : Z' ⟶ Z) (σ'' : Y'' ⟶ Z) (a : Z' ⟶ Y'') (ha : a ≫ σ'' = σ') (t : Γ(Y'', ⊤))
    (s' : Γ(Z', ⊤)) (hs : a.appTop t = s') :
    (DZ.comap σ' ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s'})).radical.support =
      (DZ.comap σ'' ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {t})).radical.support.preimage
        a.continuous := by
  subst ha hs
  apply TopologicalSpace.Closeds.ext
  ext x
  have hzs : a ⁻¹' Y''.zeroLocus ((Ideal.span {t} : Ideal Γ(Y'', ⊤)) : Set Γ(Y'', ⊤)) =
      Z'.zeroLocus ((Ideal.span {a.appTop t} : Ideal Γ(Z', ⊤)) : Set Γ(Z', ⊤)) := by
    rw [Scheme.zeroLocus_span, Scheme.zeroLocus_span, Scheme.preimage_zeroLocus,
      Set.image_singleton]
    rfl
  have mem_comap : ∀ {X Y : Scheme.{u}} (I : Y.IdealSheafData) (f : X ⟶ Y) (x : X),
      x ∈ (I.comap f).support ↔ f x ∈ I.support := by
    intro X Y I f x
    rw [Scheme.IdealSheafData.support_comap]
    rfl
  have hx : (a ≫ σ'') x = σ'' (a x) := rfl
  rw [SetLike.mem_coe, TopologicalSpace.Closeds.coe_preimage, Set.mem_preimage, SetLike.mem_coe]
  simp only [mem_support_inf_iff_lo, mem_comap, Scheme.IdealSheafData.support_radical]
  rw [← SetLike.mem_coe (x := x)
      (p := (Scheme.IdealSheafData.ofIdealTop (Ideal.span {a.appTop t})).support),
    Scheme.IdealSheafData.coe_support_ofIdealTop, ← hzs, ← hx]
  rw [← SetLike.mem_coe (x := a x)
      (p := (Scheme.IdealSheafData.ofIdealTop (Ideal.span {t})).support),
    Scheme.IdealSheafData.coe_support_ofIdealTop]
  rfl

/-- Transport of a base change along an isomorphism of the total space. -/
private theorem isNormalizedBaseChange_of_iso_lo {B W B'' Y'' Z' : Scheme.{u}} {f : W ⟶ B}
    {DW : W.IdealSheafData} {β : B'' ⟶ B} {D'' : Mori.Divisor B''} {gY : Y'' ⟶ W}
    {fYY : Y'' ⟶ B''} {DYY : Y''.IdealSheafData}
    (hbc : IsNormalizedBaseChange f DW β D'' gY fYY DYY) (a : Z' ⟶ Y'') [IsIso a]
    (DZ' : Z'.IdealSheafData) (hD : DZ'.support = DYY.support.preimage a.continuous)
    (hrad : DZ'.radical = DZ') :
    IsNormalizedBaseChange f DW β D'' (a ≫ gY) (a ≫ fYY) DZ' := by
  obtain ⟨hqc, e, hg, hf, hDYY⟩ := hbc
  refine ⟨hqc, (asIso a) ≪≫ e, ?_, ?_, ?_⟩
  · simp only [Iso.trans_hom, asIso_hom, Category.assoc, hg]
  · simp only [Iso.trans_hom, asIso_hom, Category.assoc, hf]
  · have hsupp : DYY.support = DW.support.preimage gY.continuous ⊔
        D''.supp.preimage fYY.continuous := by
      apply TopologicalSpace.Closeds.ext
      rw [hDYY]
      exact Scheme.IdealSheafData.coe_support_vanishingIdeal _
    rw [← hrad, ← Scheme.IdealSheafData.vanishingIdeal_support, hD, hsupp]
    congr 1

private lemma topIso_ι_appTop_lo {Z : Scheme.{u}} (V : Z.Opens) (a : Γ(Z, ⊤)) :
    V.topIso.hom (V.ι.appTop a) = (a |_ V) := by
  rw [Scheme.Opens.topIso_hom, Scheme.Opens.ι_appTop]
  exact (TopCat.Presheaf.restrict_restrict ..)

/-- Two cobordant blow-ups of the same scheme along the same centre are related by a morphism
compatible with the projections and the exceptional coordinates. -/
private theorem exists_map_lo {k : Type u} [Field k] {W W₁ W₂ : Scheme.{u}}
    {p : W ⟶ Spec (.of k)} {K : W.IdealSheafData} {d : ℕ} {σ₁ : W₁ ⟶ W} {σ₂ : W₂ ⟶ W}
    {s₁ : Γ(W₁, ⊤)} {s₂ : Γ(W₂, ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ₁ ≫ p))]
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ₂ ≫ p))]
    (hσ₁ : IsCobordantBlowup p K d σ₁ s₁) (hσ₂ : IsCobordantBlowup p K d σ₂ s₂) :
    ∃ a : W₁ ⟶ W₂, a ≫ σ₂ = σ₁ ∧ a.appTop s₂ = s₁ := by
  have hloc : ∀ U : W.affineOpens, ∃ g : (σ₁ ⁻¹ᵁ U.1).toScheme ⟶ W₂,
      g ≫ σ₂ = (σ₁ ⁻¹ᵁ U.1).ι ≫ σ₁ ∧ g.appTop s₂ = (σ₁ ⁻¹ᵁ U.1).ι.appTop s₁ := by
    intro U
    obtain ⟨j₁, hj₁, hr₁, hc₁, ⟨x₁, hx₁T, hx₁s⟩, -⟩ := hσ₁.exists_chart U
    obtain ⟨j₂, hj₂, hr₂, hc₂, ⟨x₂, hx₂T, hx₂s⟩, -⟩ := hσ₂.exists_chart U
    haveI := hj₁
    haveI := hj₂
    have hrange : Set.range j₁ ⊆ Set.range j₂ := by
      rw [← Scheme.Hom.coe_opensRange, ← Scheme.Hom.coe_opensRange, hr₁, hr₂]
    have hl : IsOpenImmersion.lift j₂ j₁ hrange ≫ j₂ = j₁ := IsOpenImmersion.lift_fac _ _ _
    generalize IsOpenImmersion.lift j₂ j₁ hrange = l at hl
    refine ⟨l ≫ (σ₂ ⁻¹ᵁ U.1).ι, ?_, ?_⟩
    · have h1 : l ≫ σ₂ ∣_ U.1 = σ₁ ∣_ U.1 := by
        rw [← cancel_mono U.2.isoSpec.hom, Category.assoc, hc₂, ← Category.assoc, hl, hc₁]
      rw [Category.assoc, ← morphismRestrict_ι σ₂ U.1, ← Category.assoc, h1]
      exact morphismRestrict_ι σ₁ U.1
    · have hx : x₁ = x₂ := Subtype.ext (hx₁T.trans hx₂T.symm)
      subst hx
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ← hx₂s, ← CommRingCat.comp_apply,
        ← Scheme.Hom.comp_appTop, hl, hx₁s]
  have uniq : ∀ {Y : Scheme.{u}} (a : Y ⟶ W₁) [Flat a] (f₁ f₂ : Y ⟶ W₂),
      f₁ ≫ σ₂ = f₂ ≫ σ₂ → f₁.appTop s₂ = a.appTop s₁ → f₂.appTop s₂ = a.appTop s₁ → f₁ = f₂ := by
    intro Y a _ f₁ f₂ hσf h1 h2
    refine hσ₂.hom_ext_of_isSMulRegular hσf (h1.trans h2.symm) fun O => ?_
    rw [h1]
    exact (isRegular_iff_mem_nonZeroDivisors.2 (hσ₁.appLE_mem_nonZeroDivisors a O)).left
  choose g0 hg1 hg2 using hloc
  let V : W.affineOpens → W₁.Opens := fun U => σ₁ ⁻¹ᵁ U.1
  have hV : TopologicalSpace.IsOpenCover V := by
    refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨_, ⟨U, hU, rfl⟩, hzU, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (σ₁ z)) isOpen_univ
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨U, hU⟩, hzU⟩
  let 𝒰 : W₁.OpenCover := W₁.openCoverOfIsOpenCover V hV
  let g : ∀ i : 𝒰.I₀, 𝒰.X i ⟶ W₂ := g0
  have hg1' : ∀ i : 𝒰.I₀, g i ≫ σ₂ = 𝒰.f i ≫ σ₁ := fun i => hg1 i
  have hg2' : ∀ i : 𝒰.I₀, (g i).appTop s₂ = (𝒰.f i).appTop s₁ := fun i => hg2 i
  have hop : ∀ i : 𝒰.I₀, IsOpenImmersion (𝒰.f i) := fun i =>
    inferInstanceAs (IsOpenImmersion (V i).ι)
  have hglue : ∀ i j : 𝒰.I₀, pullback.fst (𝒰.f i) (𝒰.f j) ≫ g i =
      pullback.snd (𝒰.f i) (𝒰.f j) ≫ g j := by
    intro i j
    have hc := pullback.condition (f := 𝒰.f i) (g := 𝒰.f j)
    haveI := hop i
    haveI := hop j
    haveI : Flat (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i) := inferInstance
    refine uniq (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i) _ _ ?_ ?_ ?_
    · rw [Category.assoc, Category.assoc, hg1' i, hg1' j, reassoc_of% hc]
    · simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hg2' i]
    · rw [hc]
      simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hg2' j]
  refine ⟨𝒰.glueMorphisms g hglue, ?_, ?_⟩
  · refine 𝒰.hom_ext _ _ fun i => ?_
    rw [← Category.assoc, 𝒰.ι_glueMorphisms g hglue i, hg1' i]
  · refine TopCat.Presheaf.IsSheaf.section_ext W₁.sheaf.property ?_
    intro z _
    have hz : z ∈ ⨆ i, V i := by rw [show ⨆ i, V i = ⊤ from hV]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hz
    refine ⟨V i, le_top, hi, ?_⟩
    have hi2 : (V i).ι.appTop ((𝒰.glueMorphisms g hglue).appTop s₂) = (V i).ι.appTop s₁ := by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
      change (𝒰.f i ≫ 𝒰.glueMorphisms g hglue).appTop s₂ = (𝒰.f i).appTop s₁
      rw [𝒰.ι_glueMorphisms g hglue i]
      exact hg2' i
    have := congrArg (fun a => (V i).topIso.hom a) hi2
    simp only [topIso_ι_appTop_lo] at this
    exact this

/-- No centre of the cobordant sequence is the unit ideal. -/
private def NoTopLo {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) : Prop :=
  CobordantSequence.rec (motive := fun _ _ _ _ _ _ _ ↦ Prop) (fun _ ↦ True)
    (fun {_ _ _ _ _ _} _ K _ _ _ _ {_} _ _ _ _ _ _ _ _ ih ↦ ih ∧ K ≠ ⊤) S

private theorem noTopLo_of_isLabelling {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {l : Fin n → Label} (hl : S.IsLabelling l) : NoTopLo S := by
  induction hl with
  | nil hW0 => trivial
  | @snoc n X fX DX act s₀ S K d hK comap_K comap_wsI X' σ s act' hCB smul_comp_σ smul_s hX'
      hact' l hl hK_ne_top μ hμ ih => exact ⟨ih, hK_ne_top⟩

/-- Along the reduced pullback of a labelled sequence along a base change, the last morphism is
again a base change. -/
private theorem isNormalizedBaseChange_lo {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {B W B'' Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {sB'' : B'' ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {D'' : Mori.Divisor B''} {f : W ⟶ B} {DW : W.IdealSheafData}
    {β : B'' ⟶ B} {g : Y ⟶ W} {fY : Y ⟶ B''} {DY : Y.IdealSheafData}
    (hβ : IsBaseModification sB sB'' DB D'' β)
    (hbc : IsNormalizedBaseChange f DW β D'' g fY DY)
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {l : Fin n → Label}
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B''} {DZ : Z.IdealSheafData}
    {actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fZ ≫ sB''))}
    {t : Fin m → Γ(Z, ⊤)}
    {S' : CobordantSequence sB'' D'' fY DY m Z fZ DZ actZ t}
    {l' : Fin m → Label} {h : Z ⟶ X} (hpb : CobordantSequence.IsReducedPullback g S l S' l' h) :
    NoTopLo S → IsNormalizedBaseChange fX DX β D'' h fZ DZ := by
  induction hpb with
  | nil hW hY => exact fun _ => hbc
  | @keep n X fX DX act s₀ S l m Z fZ DZ actZ t₀ S' l' h K d hK comap_K comap_weightedSectionIdeal
      X' σ s act' isCobordantBlowup smul_comp_σ smul_s hX' hact' hK' comap_K'
      comap_weightedSectionIdeal' Z' σ' s' actZ' isCobordantBlowup' smul_comp_σ' smul_s' hZ'
      hactZ' H comap_ne_top μ h' comp_σ appTop_s ih =>
    intro hNT
    have hNT' : NoTopLo S ∧ K ≠ ⊤ := hNT
    · have hbcX := ih hNT'.1
      have hXs := seq_isLogSmoothOver_lo S
      obtain ⟨instG, hres, hσ⟩ := isCobordantBlowup
      obtain ⟨instG', hres', hσ'⟩ := isCobordantBlowup'
      obtain ⟨Y'', gY, fYY, DYY, hbcY⟩ := exists_isNormalizedBaseChange_lo hX' hβ
      obtain ⟨σ'', hσ''g, hσ''f, hk, inst'', hequiv, hσ'', hDY⟩ :=
        IsCobordantBlowup.of_isNormalizedBaseChange hXs hK hσ hβ hbcX hbcY
      subst hσ''f
      subst hDY
      obtain ⟨a, ha, has⟩ := exists_map_lo hσ' hσ''
      haveI : IsIso a := IsCobordantBlowup.isIso_of_comp hσ' hσ'' ha has
      have hh' : h' = a ≫ gY := by
        refine hσ.hom_ext_of_isSMulRegular (f₁ := h') (f₂ := a ≫ gY) ?_ ?_ ?_
        · rw [comp_σ, Category.assoc, ← hσ''g, ← Category.assoc, ha]
        · rw [appTop_s, Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply, has]
        · intro O
          rw [appTop_s]
          have h1 := hσ'.appLE_mem_nonZeroDivisors (𝟙 Z') O
          exact (isRegular_iff_mem_nonZeroDivisors.2 h1).left
      have hbcZ := isNormalizedBaseChange_of_iso_lo hbcY a
        (DZ.comap σ' ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s'})).radical
        (support_boundary_eq_lo DZ σ' σ'' a ha (gY.appTop s) s' has)
        (radical_radical_lo _)
      subst hh'
      rw [← Category.assoc, ha] at hbcZ
      exact hbcZ
  | @delete n X fX DX act s₀ S l m Z fZ DZ actZ t₀ S' l' h K d hK comap_K
      comap_weightedSectionIdeal X' σ s act' isCobordantBlowup smul_comp_σ smul_s hX' hact' H
      comap_eq_top μ h' comp_σ appTop_s ih =>
    intro hNT
    have hNT' : NoTopLo S ∧ K ≠ ⊤ := hNT
    · have hbcX := ih hNT'.1
      have hXs := seq_isLogSmoothOver_lo S
      haveI := IsNormalizedBaseChange.surjective hβ hXs hbcX
      exact absurd comap_eq_top (comap_ne_top_of_surjective_lo h hNT'.2)

end ReducedPullbackLogOrderAux

/-- **Logarithmic orders along reduced pullbacks.** Let `(S, l)` be a labelled cobordant sequence
on the log smooth `B`-scheme `(W, D_W, f)` with last stage `(X, D_X, f_X)` and torus action `act`,
let `g : Y ⟶ W` be a test morphism to `(Y, D_Y, f_Y)` over `B'`, and let `h : Z ⟶ X` be the last
morphism of the reduced pullback `(S', l')` of `(S, l)` along `g`, with last stage `(Z, D_Z, f_Z)`.
Then for every `act`-stable ideal sheaf `𝒥` on `X` and every `y ∈ Z`,
`logord_{h^* 𝒥 / B'}(y) = logord_{𝒥 / B}(h(y))`. -/
@[mmp "lem_tzn1_al_reduced_pullback_log_order"]
public theorem CobordantSequence.IsReducedPullback.logOrder_comap {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {B W B' Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'}
    {fY : Y ⟶ B'} {DY : Y.IdealSheafData} {g : Y ⟶ W}
    (hg : IsTestMorphism sB DB f DW sB' DB' fY DY g)
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {l : Fin n → Label} (hl : S.IsLabelling l)
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B'} {DZ : Z.IdealSheafData}
    {actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fZ ≫ sB'))}
    {t : Fin m → Γ(Z, ⊤)} {S' : CobordantSequence sB' DB' fY DY m Z fZ DZ actZ t}
    {l' : Fin m → Label} {h : Z ⟶ X} (H : IsReducedPullback g S l S' l' h)
    (J : X.IdealSheafData)
    (hJ : J.comap act.smul.left = J.comap (snd _ (Over.mk (fX ≫ sB))).left) (y : Z) :
    logOrder fZ DZ (J.comap h) y = logOrder fX DX J (h.base y) := by
  cases hg with
  | of_smooth g => exact smooth_case_lo H J hJ y
  | of_isNormalizedBaseChange hβ hbc =>
    exact (isNormalizedBaseChange_lo hβ hbc H (noTopLo_of_isLabelling hl)).logOrder_comap
      (seq_isLogSmoothOver_lo S) hβ J y

end MMP

end
