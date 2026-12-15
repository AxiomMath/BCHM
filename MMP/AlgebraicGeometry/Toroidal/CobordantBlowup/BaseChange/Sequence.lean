module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.Defs
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.LogSmooth
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.BaseChange.Basic
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.BaseChange.Centre
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.TorusActionLift
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealStable
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Equivariance
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.SimpleActionAux
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CentreDescent.EulerDerivationAux
public import MMP.AlgebraicGeometry.Normalization.BlowupActionLiftAux
import all MMP.AlgebraicGeometry.Toroidal.LogDerivation.AbsoluteLogDerivationsEtale

/-!
# Cobordant sequences under base change

Let `(W_i, T_i, J^{(i)})_{i ≤ n}` be a cobordant sequence on a log smooth `B`-scheme
`(W, D_W, f)` (`CobordantSequence`) and `β : (B'', D'') ⟶ (B, D_B)` a base modification
(`IsBaseModification`). The base changes `W_i''` of the `W_i` along `β` (`IsNormalizedBaseChange`),
with the `T_i`-actions induced by functoriality of normalization and the centres
`J^{(i)} 𝒪_{W_i''}` pulled back, form a cobordant sequence on the base change `W''` of `W`. A
pulled-back centre may be the unit ideal; the corresponding step is then `W_{i+1}'' = W_i'' × 𝔾ₘ`,
which is the cobordant blow-up along the unit ideal.

## Main results

* `CobordantSequence.exists_isNormalizedBaseChange`: for a cobordant sequence of length `n` on `W`
  ending at `W_n`, some base change `W_n''` of `W_n` along `β` carries an action of `T_n` for which
  the projection `W_n'' ⟶ W_n` is equivariant, and is the last scheme of a cobordant sequence of
  length `n` on `W''` whose exceptional coordinates are the pullbacks of those of the original
  sequence.

## Implementation notes

* Base changes are given by the characteristic predicate `IsNormalizedBaseChange`, which determines
  them only up to isomorphism, whereas the sequence of length `0` on `W''` ends at `W''` itself.
  The base change of the last scheme `W_n` is therefore asserted to exist, rather than taken
  arbitrary; for `n = 0` it is the given base change `W''` of `W`.
* The equivariance of `W_n'' ⟶ W_n` is expressed by a morphism `γ` of `Over (Spec k)` with
  underlying morphism the projection, commuting with the two actions of `T_n`.
* Unit centres need no separate treatment: `IsToroidalCentre` holds vacuously for the unit ideal,
  whose vanishing locus is empty.
* The base field is algebraically closed of characteristic `0`, as for the log smoothness of base
  changes (`IsNormalizedBaseChange.isLogSmoothOver`) and the base change of cobordant blow-ups
  (`IsCobordantBlowup.of_isNormalizedBaseChange`), whose toric charts use all roots of unity.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*], arXiv:2003.03659
* [J. Włodarczyk, *Cobordant blow-ups*], arXiv:2203.03090
-/

@[expose] public section

open CategoryTheory MonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

section CobordantSequenceBaseChangeAux

open CategoryTheory.Limits CartesianMonoidalCategory

/-- The last scheme of a cobordant sequence is log smooth. -/
private theorem seq_isLogSmoothOver' {k : Type u} [Field k] {B W : Scheme.{u}}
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

/-- The action of the last stage of a cobordant sequence is an action on a log scheme. -/
private theorem seq_isLogAction' {k : Type u} [Field k] {B W : Scheme.{u}}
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
  | snoc S K d hK comap_K comap_wsI σ s act' hCB smul_comp_σ smul_s hX' hact' => exact hact'

/-- The torus `𝔾ₘᵉ` is smooth over `Spec k`. -/
private theorem smooth_tor_hom' {k : Type u} [Field k] (e : ℕ) :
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

/-- The lifted action of `G × 𝔾ₘ` on a cobordant blow-up, for a smooth group `G` whose monoid
structure is the given one. -/
private theorem exists_lifted_aux {k : Type u} [Field k] {B W W' : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {f : W ⟶ B} {DW K : W.IdealSheafData} {d : ℕ}
    {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    (G : Over (Spec (.of k))) [m : MonObj G] (hG : ∃ g : GrpObj G, g.toMonObj = m)
    [Smooth G.hom] [ModObj G (Over.mk (f ≫ sB))]
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]
    (hσ : IsCobordantBlowup (f ≫ sB) K d σ s) (hact : IsLogAction G sB f DW)
    (hJ : ∀ e : ℤ,
      (weightedSectionIdeal K d e).comap (ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left =
        (weightedSectionIdeal K d e).comap (snd G (Over.mk (f ≫ sB))).left) :
    ∃ act' : ModObj (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Over.mk ((σ ≫ f) ≫ sB)),
      ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := Over.mk (σ ≫ f ≫ sB)) =
        (lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ _) ≫ act'.smul ∧
      act'.smul.left ≫ σ =
        ((fst G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ
          Over.homMk (U := Over.mk ((σ ≫ f) ≫ sB)) (V := Over.mk (f ≫ sB)) σ) ≫
          ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left ∧
      act'.smul.left.appTop s =
        (fst _ _ ≫ snd G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
            ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
          (snd _ (Over.mk ((σ ≫ f) ≫ sB))).left.appTop s ∧
      IsLogAction (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) sB (σ ≫ f)
        (DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical := by
  obtain ⟨g, rfl⟩ := hG
  exact hσ.exists_liftedAction G hact hJ

/-- The ideals of sections of a stable ideal are stable, for a smooth group `G` whose monoid
structure is the given one. -/
private theorem weightedSectionIdeal_stable_aux {k : Type u} [Field k]
    (G : Over (Spec (.of k))) [m : MonObj G] (hG : ∃ g : GrpObj G, g.toMonObj = m)
    [Smooth G.hom] (X : Over (Spec (.of k))) [ModObj G X] {K : X.left.IdealSheafData}
    (hK : K.comap (ModObj.smul (M := G) (X := X)).left = K.comap (snd G X).left)
    {d : ℕ} (hd : 0 < d) (e : ℤ) :
    (weightedSectionIdeal K d e).comap (ModObj.smul (M := G) (X := X)).left =
      (weightedSectionIdeal K d e).comap (snd G X).left := by
  obtain ⟨g, rfl⟩ := hG
  exact comap_smul_weightedSectionIdeal_eq_comap_snd G X hK hd e

/-- Every log smooth scheme admits a base change along a base modification. -/
private theorem exists_isNormalizedBaseChange_aux {k : Type u} [Field k]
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

/-- The statement of `CobordantSequence.exists_isNormalizedBaseChange`, proved by induction on the
cobordant sequence. -/
private theorem exists_aux {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {B W B'' W'' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {sB'' : B'' ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {D'' : Mori.Divisor B''} {f : W ⟶ B} {DW : W.IdealSheafData}
    {β : B'' ⟶ B} {g : W'' ⟶ W} {f'' : W'' ⟶ B''} {DW'' : W''.IdealSheafData}
    (hβ : IsBaseModification sB sB'' DB D'' β)
    (hbc : IsNormalizedBaseChange f DW β D'' g f'' DW'')
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) :
    ∃ (X'' : Scheme.{u}) (gX : X'' ⟶ X) (fX'' : X'' ⟶ B'') (DX'' : X''.IdealSheafData)
      (act'' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
        (Over.mk (fX'' ≫ sB''))),
      IsNormalizedBaseChange fX DX β D'' gX fX'' DX'' ∧
      (∃ γ : Over.mk (fX'' ≫ sB'') ⟶ Over.mk (fX ≫ sB),
        γ.left = gX ∧ act''.smul ≫ γ = (_ ◁ γ) ≫ act.smul) ∧
      Nonempty (CobordantSequence sB'' D'' f'' DW'' n X'' fX'' DX'' act''
        (fun j ↦ gX.appTop (s j))) := by
  induction S with
  | nil hW0 =>
    have hW'' : IsLogSmoothOver sB'' D'' f'' DW'' := hbc.isLogSmoothOver hW0 hβ
    have hgf : g ≫ f ≫ sB = f'' ≫ sB'' := by
      obtain ⟨_, e, hg, hf'', -⟩ := hbc
      have h1 : g ≫ f = f'' ≫ β := by
        rw [← hg, ← hf'']
        simp only [Category.assoc]
        rw [pullback.condition]
      rw [← Category.assoc, h1, Category.assoc, hβ.comp_eq]
    refine ⟨W'', g, f'', DW'', ModObj.instTensorUnit _, hbc,
      ⟨Over.homMk g hgf, rfl, (leftUnitor_naturality _).symm⟩, ?_⟩
    have hfun : (fun j : Fin 0 ↦ g.appTop (Fin.elim0 j : Γ(W, ⊤))) = Fin.elim0 :=
      funext fun j => Fin.elim0 j
    rw [hfun]
    exact ⟨.nil hW''⟩
  | @snoc n X fX DX act s₀ S K d hK comap_K comap_wsI X' σ s act' hCB smul_comp_σ smul_s hX'
      hact' ih =>
    obtain ⟨X'', gX, fX'', DX'', act'', hbcX, ⟨γ, hγl, hγ⟩, ⟨S''⟩⟩ := ih
    have hXs : IsLogSmoothOver sB DB fX DX := seq_isLogSmoothOver' S
    have hX''s : IsLogSmoothOver sB'' D'' fX'' DX'' := hbcX.isLogSmoothOver hXs hβ
    have hK'' : IsToroidalCentre sB'' D'' fX'' DX'' (K.comap gX) d :=
      hK.comap_of_isNormalizedBaseChange hXs hβ hbcX
    have hactX'' := seq_isLogAction' S''
    have h1 : act''.smul.left ≫ gX = (_ ◁ γ).left ≫ act.smul.left := by
      have := congrArg Over.Hom.left hγ
      rw [Over.comp_left, hγl, Over.comp_left] at this
      exact this
    have e2 : ((Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X ◁ γ).left ≫
        (snd (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
          (Over.mk (fX ≫ sB))).left =
        (snd (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
          (Over.mk (fX'' ≫ sB''))).left ≫ gX := by
      rw [← Over.comp_left, whiskerLeft_snd, Over.comp_left, hγl]
    have comap_K'' : (K.comap gX).comap act''.smul.left =
        (K.comap gX).comap (snd (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
          (Over.mk (fX'' ≫ sB''))).left := by
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, h1,
        Scheme.IdealSheafData.comap_comp, comap_K, ← Scheme.IdealSheafData.comap_comp, e2]
    haveI := smooth_tor_hom' (k := k) n
    have comap_wsI'' : ∀ e : ℤ, (weightedSectionIdeal (K.comap gX) d e).comap act''.smul.left =
        (weightedSectionIdeal (K.comap gX) d e).comap
          (snd (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
          (Over.mk (fX'' ≫ sB''))).left := fun e =>
      weightedSectionIdeal_stable_aux _
        (Helpers_lem_tzn1_cb_simple_stabilizers.exists_grpObj_torus k n) _ comap_K'' hK''.pos e
    obtain ⟨Y'', gY, fY, DY, hbcY⟩ := exists_isNormalizedBaseChange_aux hX' hβ
    obtain ⟨instG, hres, hσ⟩ := hCB
    obtain ⟨σ'', hσ''g, hσ''f, hk, inst'', hequiv, hσ'', hDY⟩ :=
      IsCobordantBlowup.of_isNormalizedBaseChange hXs hK hσ hβ hbcX hbcY
    subst hσ''f
    subst hDY
    have hY''s := hbcY.isLogSmoothOver hX' hβ
    obtain ⟨act''', hres''', hσ''act, hs''act, hlog'''⟩ :=
      exists_lifted_aux (Helpers_lem_tzn1_cb_simple_stabilizers.torusMon k n).X
        (Helpers_lem_tzn1_cb_simple_stabilizers.exists_grpObj_torus k n) hσ'' hactX'' comap_wsI''
    have hequivY := IsCobordantBlowup.smul_comp_eq_of_comp_eq
      (G := (Helpers_lem_tzn1_cb_simple_stabilizers.torusMon k n).X)
      (G' := (Helpers_lem_tzn1_cb_simple_stabilizers.torusMon k n).X) (𝟙 _) act act'' γ
      (by rw [id_tensorHom]; exact hγ) hσ act' smul_comp_σ smul_s hσ'' act''' hσ''act hs''act
      (Over.homMk gY hk) (by show gY ≫ σ = σ'' ≫ γ.left; rw [hγl]; exact hσ''g.symm) rfl
    rw [id_whiskerRight, id_tensorHom] at hequivY
    refine ⟨Y'', gY, σ'' ≫ fX'', _, act''', hbcY, ⟨Over.homMk gY hk, rfl, hequivY⟩, ?_⟩
    have hfun : (fun j : Fin (n + 1) ↦
        gY.appTop (Fin.snoc (α := fun _ ↦ Γ(X', ⊤)) (fun j ↦ σ.appTop (s₀ j)) s j)) =
        Fin.snoc (α := fun _ ↦ Γ(Y'', ⊤)) (fun j ↦ σ''.appTop (gX.appTop (s₀ j)))
          (gY.appTop s) := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [Fin.snoc_last]
      · simp only [Fin.snoc_castSucc]
        have := congrArg (fun F : Y'' ⟶ X => F.appTop (s₀ i)) hσ''g.symm
        simpa only [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply] using this
    rw [hfun]
    exact ⟨CobordantSequence.snoc S'' (K.comap gX) d hK'' comap_K'' comap_wsI'' σ'' (gY.appTop s)
      act''' ⟨inst'', hres''', hσ''⟩ hσ''act hs''act hY''s hlog'''⟩

end CobordantSequenceBaseChangeAux

/-- **Cobordant sequences under base change.** Let `S` be a cobordant sequence of length `n` on the
log smooth `B`-scheme `(W, D_W, f)`, ending at `(X, D_X, f_X)` with the action `act` of `T_n` and
exceptional coordinates `s`, let `β : (B'', D'') ⟶ (B, D_B)` be a base modification over an
algebraically closed field of characteristic `0`, and let `(W'', D_{W''}, f'')` be the base
change of `W` along `β`. Then some base change `(X'', D_{X''}, f_{X''})`, `g_X : X'' ⟶ X`, of `X`
along `β` carries an action `act''` of `T_n` for which `g_X` is equivariant, and is the end of a
cobordant sequence of length `n` on `(W'', D_{W''}, f'')` over `(B'', D'')` with action `act''` and
exceptional coordinates `g_X^* s_j`. -/
@[mmp "lem_tzn1_cb_sequence_base_change"]
public theorem CobordantSequence.exists_isNormalizedBaseChange {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {B W B'' W'' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {sB'' : B'' ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {D'' : Mori.Divisor B''} {f : W ⟶ B} {DW : W.IdealSheafData}
    {β : B'' ⟶ B} {g : W'' ⟶ W} {f'' : W'' ⟶ B''} {DW'' : W''.IdealSheafData}
    (hβ : IsBaseModification sB sB'' DB D'' β)
    (hbc : IsNormalizedBaseChange f DW β D'' g f'' DW'')
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) :
    ∃ (X'' : Scheme.{u}) (gX : X'' ⟶ X) (fX'' : X'' ⟶ B'') (DX'' : X''.IdealSheafData)
      (act'' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
        (Over.mk (fX'' ≫ sB''))),
      IsNormalizedBaseChange fX DX β D'' gX fX'' DX'' ∧
      (∃ γ : Over.mk (fX'' ≫ sB'') ⟶ Over.mk (fX ≫ sB),
        γ.left = gX ∧ act''.smul ≫ γ = (_ ◁ γ) ≫ act.smul) ∧
      Nonempty (CobordantSequence sB'' D'' f'' DW'' n X'' fX'' DX'' act''
        (fun j ↦ gX.appTop (s j))) :=
  exists_aux hβ hbc S

end MMP

end
