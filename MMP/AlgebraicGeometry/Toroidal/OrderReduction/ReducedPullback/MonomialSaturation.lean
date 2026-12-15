module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.Labelling
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Defs
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.TestMorphism
public import MMP.AlgebraicGeometry.Toroidal.Saturation.Balanced
public import MMP.AlgebraicGeometry.Toroidal.Saturation.LogClean
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.Saturation
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.SurjectiveProjection
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Full
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.ExceptionalNonZeroDivisor
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.TorusStable.MonomialSaturation
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.StableIdeal
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.BaseChange.Basic
public import MMP.AlgebraicGeometry.Toroidal.Saturation.LogCleanSaturationPullback
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CentreDescent.EulerDerivationAux
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.SimpleActionAux
public import MMP.AlgebraicGeometry.Normalization.BlowupActionLiftAux
import all MMP.AlgebraicGeometry.Toroidal.LogDerivation.AbsoluteLogDerivationsEtale

/-!
# Monomial saturations along reduced pullbacks

Let `σ` be a labelled cobordant sequence of length `n` on a log smooth `B`-scheme `(W, D_W, f)`
(`CobordantSequence`, `CobordantSequence.IsLabelling`) with last stage `(W_n, T_n)`, let
`g : Y ⟶ W` be a test morphism (`IsTestMorphism`), and let `Y^{(n)}`, `h_n : Y^{(n)} ⟶ W_n` be the
last stage of the construction of the reduced pullback `g^*σ`
(`CobordantSequence.IsReducedPullback`). If `L` is a `T_n`-stable balanced ideal on `W_n`
(`IsBalanced`) whose pullback `h_n^*L` is logarithmically clean (`IsLogClean`), then the monomial
saturation commutes with the pullback: `ℳ(h_n^*L) = h_n^*ℳ(L)` (`monomialSaturation`).

## Main results

* `CobordantSequence.IsReducedPullback.monomialSaturation_comap`: `ℳ(h_n^*L) = h_n^*ℳ(L)` for a
  `T_n`-stable balanced `L` with `h_n^*L` logarithmically clean.

## Implementation notes

* The pullback `h^*L = L 𝒪_{Y^{(n)}}` is `AlgebraicGeometry.Scheme.IdealSheafData.comap L h`.
* `T_n`-stability of `L` is the equation `L.comap act = L.comap pr` on `T_n × W_n`, with `act` the
  action `ModObj.smul` of the last stage and `pr` the projection `CartesianMonoidalCategory.snd`,
  as in `IsLogAction`.
* The stage `Y^{(n)}` carries the boundary and structure morphism of the last stage of the
  sequence on `Y`, and its monomial saturation is taken with respect to them.
* [ATW20] works over `ℂ`; here the base field is any algebraically closed field of characteristic
  zero, the setting in which the monomial saturation of a logarithmically clean ideal commutes with
  pullback along test morphisms.

## References

* [ATW20] D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and
  principalization of ideals*, arXiv:2003.03659
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

section ReducedPullbackMonomialAux

open CategoryTheory.Limits

private theorem seq_isLogSmoothOver_rpm {k : Type u} [Field k] {B W : Scheme.{u}}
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

private theorem seq_isLogAction_rpm {k : Type u} [Field k] {B W : Scheme.{u}}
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
private theorem smooth_tor_hom_rpm {k : Type u} [Field k] (e : ℕ) :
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

private theorem radical_comap_radical_rpm {X Y : Scheme.{u}} (J : Y.IdealSheafData) (f : X ⟶ Y) :
    (J.radical.comap f).radical = (J.comap f).radical := by
  rw [← Scheme.IdealSheafData.vanishingIdeal_support, ← Scheme.IdealSheafData.vanishingIdeal_support
    (I := J.comap f), Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap,
    Scheme.IdealSheafData.support_radical]

/-- Stability of the monomial saturation of a stable clean ideal, for a group object whose
monoid structure is the given one. -/
private theorem monomialSaturation_stable_rpm {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW)
    (G : Over (Spec (.of k))) [m : MonObj G] (hG : ∃ g : GrpObj G, g.toMonObj = m)
    [Smooth G.hom] [ModObj G (Over.mk (f ≫ sB))]
    (hact : IsLogAction G sB f DW) {L : W.IdealSheafData} (hL : IsLogClean sB f DW L)
    (hLs : L.comap (ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left =
      L.comap (snd G (Over.mk (f ≫ sB))).left) :
    (monomialSaturation sB f DW L).comap (ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left =
      (monomialSaturation sB f DW L).comap (snd G (Over.mk (f ≫ sB))).left := by
  obtain ⟨g, rfl⟩ := hG
  exact comap_smul_monomialSaturation_eq_comap_snd hW G hact hL hLs

/-- The core of the smooth case: if `μ : Z × E ⟶ X` is a smooth morphism restricting to `h` along
the unit section and pulling back the boundary and the stable ideals as the projection does, the
monomial saturation commutes with the pullback along `h`. -/
private theorem monomialSaturation_comap_core {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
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
    {L : X.IdealSheafData} (hLX : IsLogClean sB fX DX L) (hLZ : IsLogClean sB fZ DZ (L.comap h))
    (hL : L.comap μ.left = (L.comap h).comap (fst (Over.mk (fZ ≫ sB)) E).left)
    (hML : (monomialSaturation sB fX DX L).comap μ.left =
      ((monomialSaturation sB fX DX L).comap h).comap (fst (Over.mk (fZ ≫ sB)) E).left) :
    monomialSaturation sB fZ DZ (L.comap h) = (monomialSaturation sB fX DX L).comap h := by
  haveI : Smooth (fst (Over.mk (fZ ≫ sB)) E).left := by
    change Smooth (pullback.fst (fZ ≫ sB) E.hom)
    infer_instance
  have key1 := (IsTestMorphism.of_smooth (sB := sB) (DB := DB) (f := fZ) (DW := DZ)
    (fst (Over.mk (fZ ≫ sB)) E).left).monomialSaturation_comap hZs hLZ
  have key2 := (IsTestMorphism.of_smooth (sB := sB) (DB := DB) (f := fX) (DW := DX)
    μ.left).monomialSaturation_comap hXs hLX
  rw [hμf, hμD, hL] at key2
  have hfin := key1.symm.trans (key2.trans hML)
  have hsec : (lift (𝟙 (Over.mk (fZ ≫ sB))) (toUnit (Over.mk (fZ ≫ sB)) ≫ MonObj.one) :
        Over.mk (fZ ≫ sB) ⟶ Over.mk (fZ ≫ sB) ⊗ E).left ≫
        (fst (Over.mk (fZ ≫ sB)) E).left = 𝟙 Z := by
    rw [← Over.comp_left, lift_fst]
    rfl
  calc monomialSaturation sB fZ DZ (L.comap h)
      = ((monomialSaturation sB fZ DZ (L.comap h)).comap
          (fst (Over.mk (fZ ≫ sB)) E).left).comap (lift (𝟙 (Over.mk (fZ ≫ sB)))
            (toUnit (Over.mk (fZ ≫ sB)) ≫ MonObj.one) :
          Over.mk (fZ ≫ sB) ⟶ Over.mk (fZ ≫ sB) ⊗ E).left := by
        rw [← Scheme.IdealSheafData.comap_comp, hsec]
        exact (Scheme.IdealSheafData.comap_id _).symm
    _ = (((monomialSaturation sB fX DX L).comap h).comap
          (fst (Over.mk (fZ ≫ sB)) E).left).comap (lift (𝟙 (Over.mk (fZ ≫ sB)))
            (toUnit (Over.mk (fZ ≫ sB)) ≫ MonObj.one) :
          Over.mk (fZ ≫ sB) ⟶ Over.mk (fZ ≫ sB) ⊗ E).left := by rw [hfin]
    _ = (monomialSaturation sB fX DX L).comap h := by
        rw [← Scheme.IdealSheafData.comap_comp, hsec]
        exact Scheme.IdealSheafData.comap_id _

/-- The smooth case of the monomial saturation along a reduced pullback. -/
private theorem smooth_case_rpm {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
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
    {L : X.IdealSheafData}
    (hL : L.comap act.smul.left = L.comap (snd _ (Over.mk (fX ≫ sB))).left)
    (hbal : IsBalanced sB DB fX DX L) (hclean : IsLogClean sB fZ DZ (L.comap h)) :
    monomialSaturation sB fZ DZ (L.comap h) = (monomialSaturation sB fX DX L).comap h := by
  have hXs := seq_isLogSmoothOver_rpm S
  have hXact := seq_isLogAction_rpm S
  have hZs := seq_isLogSmoothOver_rpm S'
  obtain ⟨P, q, p, hP⟩ : ∃ (P : Scheme.{u}) (q : P ⟶ X) (p : P ⟶ Y), IsPullback q p
      (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
        (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S) g :=
    ⟨_, _, _, IsPullback.of_hasPullback _ _⟩
  obtain ⟨hfZ, e, hme, κ, δ, α, hκ, hδ, hiso, hsm, hp, hq, hι, hbd, hstable⟩ :=
    hpb.exists_iso_pullback_of_smooth q p hP
  haveI : Smooth q := MorphismProperty.of_isPullback hP.flip inferInstance
  haveI := smooth_tor_hom_rpm (k := k) e
  haveI := smooth_tor_hom_rpm (k := k) n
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
    rw [← hμ1, Scheme.IdealSheafData.comap_comp, ← radical_comap_radical_rpm (DX.comap q) α.hom,
      hbd]
  have hL' : L.comap μ.left = (L.comap h).comap (fst (Over.mk (fZ ≫ sB))
      (Helpers_lem_tzn1_cb_simple_stabilizers.torusMon k e).X).left := by
    rw [← hμ1, Scheme.IdealSheafData.comap_comp]
    exact hstable L hL
  have hMstab := monomialSaturation_stable_rpm hXs
    (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
    (Helpers_lem_tzn1_cb_simple_stabilizers.exists_grpObj_torus k n) hXact hbal.1 hL
  have hML' : (monomialSaturation sB fX DX L).comap μ.left =
      ((monomialSaturation sB fX DX L).comap h).comap (fst (Over.mk (fZ ≫ sB))
        (Helpers_lem_tzn1_cb_simple_stabilizers.torusMon k e).X).left := by
    rw [← hμ1, Scheme.IdealSheafData.comap_comp]
    exact hstable _ hMstab
  exact monomialSaturation_comap_core hXs hZs
    (Helpers_lem_tzn1_cb_simple_stabilizers.torusMon k e).X h μ hι' hμf hμD hbal.1 hclean hL' hML'

/-- The extension of a proper centre along a surjective morphism is proper. -/
private theorem comap_ne_top_of_surjective_rpm {X Y : Scheme.{u}} (h : Y ⟶ X) [Surjective h]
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
private theorem exists_isNormalizedBaseChange_rpm {k : Type u} [Field k]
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
private theorem mem_support_inf_iff_rpm {X : Scheme.{u}} (I J : X.IdealSheafData) (x : X) :
    x ∈ (I ⊓ J).support ↔ x ∈ I.support ∨ x ∈ J.support := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  have h1 := fun K : X.IdealSheafData =>
    Scheme.IdealSheafData.mem_support_iff_of_mem (I := K) (U := ⟨U, hU⟩) hxU
  rw [h1, h1, h1, Scheme.IdealSheafData.ideal_inf]
  have := Scheme.zeroLocus_inf X (I.ideal ⟨U, hU⟩) (J.ideal ⟨U, hU⟩)
  rw [← Set.mem_union, ← this]
  rfl

private theorem radical_radical_rpm {X : Scheme.{u}} (J : X.IdealSheafData) :
    J.radical.radical = J.radical := by
  rw [← Scheme.IdealSheafData.vanishingIdeal_support (I := J.radical),
    Scheme.IdealSheafData.support_radical, Scheme.IdealSheafData.vanishingIdeal_support]

/-- The boundary of a cobordant blow-up pulled back along a comparison morphism: the supports of
the two boundaries correspond. -/
private theorem support_boundary_eq_rpm {Z Z' Y'' : Scheme.{u}} (DZ : Z.IdealSheafData)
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
  simp only [mem_support_inf_iff_rpm, mem_comap, Scheme.IdealSheafData.support_radical]
  rw [← SetLike.mem_coe (x := x)
      (p := (Scheme.IdealSheafData.ofIdealTop (Ideal.span {a.appTop t})).support),
    Scheme.IdealSheafData.coe_support_ofIdealTop, ← hzs, ← hx]
  rw [← SetLike.mem_coe (x := a x)
      (p := (Scheme.IdealSheafData.ofIdealTop (Ideal.span {t})).support),
    Scheme.IdealSheafData.coe_support_ofIdealTop]
  rfl

/-- Transport of a base change along an isomorphism of the total space. -/
private theorem isNormalizedBaseChange_of_iso_rpm {B W B'' Y'' Z' : Scheme.{u}} {f : W ⟶ B}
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

private lemma topIso_ι_appTop_rpm {Z : Scheme.{u}} (V : Z.Opens) (a : Γ(Z, ⊤)) :
    V.topIso.hom (V.ι.appTop a) = (a |_ V) := by
  rw [Scheme.Opens.topIso_hom, Scheme.Opens.ι_appTop]
  exact (TopCat.Presheaf.restrict_restrict ..)

/-- Two cobordant blow-ups of the same scheme along the same centre are related by a morphism
compatible with the projections and the exceptional coordinates. -/
private theorem exists_map_rpm {k : Type u} [Field k] {W W₁ W₂ : Scheme.{u}}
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
    simp only [topIso_ι_appTop_rpm] at this
    exact this

/-- No centre of the cobordant sequence is the unit ideal. -/
private def NoTopRpm {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) : Prop :=
  CobordantSequence.rec (motive := fun _ _ _ _ _ _ _ ↦ Prop) (fun _ ↦ True)
    (fun {_ _ _ _ _ _} _ K _ _ _ _ {_} _ _ _ _ _ _ _ _ ih ↦ ih ∧ K ≠ ⊤) S

private theorem noTopRpm_of_isLabelling {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {l : Fin n → Label} (hl : S.IsLabelling l) : NoTopRpm S := by
  induction hl with
  | nil hW0 => trivial
  | @snoc n X fX DX act s₀ S K d hK comap_K comap_wsI X' σ s act' hCB smul_comp_σ smul_s hX'
      hact' l hl hK_ne_top μ hμ ih => exact ⟨ih, hK_ne_top⟩

/-- Along the reduced pullback of a labelled sequence along a base change, the last morphism is
again a base change. -/
private theorem isNormalizedBaseChange_rpm {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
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
    NoTopRpm S → IsNormalizedBaseChange fX DX β D'' h fZ DZ := by
  induction hpb with
  | nil hW hY => exact fun _ => hbc
  | @keep n X fX DX act s₀ S l m Z fZ DZ actZ t₀ S' l' h K d hK comap_K comap_weightedSectionIdeal
      X' σ s act' isCobordantBlowup smul_comp_σ smul_s hX' hact' hK' comap_K'
      comap_weightedSectionIdeal' Z' σ' s' actZ' isCobordantBlowup' smul_comp_σ' smul_s' hZ'
      hactZ' H comap_ne_top μ h' comp_σ appTop_s ih =>
    intro hNT
    have hNT' : NoTopRpm S ∧ K ≠ ⊤ := hNT
    · have hbcX := ih hNT'.1
      have hXs := seq_isLogSmoothOver_rpm S
      obtain ⟨instG, hres, hσ⟩ := isCobordantBlowup
      obtain ⟨instG', hres', hσ'⟩ := isCobordantBlowup'
      obtain ⟨Y'', gY, fYY, DYY, hbcY⟩ := exists_isNormalizedBaseChange_rpm hX' hβ
      obtain ⟨σ'', hσ''g, hσ''f, hk, inst'', hequiv, hσ'', hDY⟩ :=
        IsCobordantBlowup.of_isNormalizedBaseChange hXs hK hσ hβ hbcX hbcY
      subst hσ''f
      subst hDY
      obtain ⟨a, ha, has⟩ := exists_map_rpm hσ' hσ''
      haveI : IsIso a := IsCobordantBlowup.isIso_of_comp hσ' hσ'' ha has
      have hh' : h' = a ≫ gY := by
        refine hσ.hom_ext_of_isSMulRegular (f₁ := h') (f₂ := a ≫ gY) ?_ ?_ ?_
        · rw [comp_σ, Category.assoc, ← hσ''g, ← Category.assoc, ha]
        · rw [appTop_s, Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply, has]
        · intro O
          rw [appTop_s]
          have h1 := hσ'.appLE_mem_nonZeroDivisors (𝟙 Z') O
          exact (isRegular_iff_mem_nonZeroDivisors.2 h1).left
      have hbcZ := isNormalizedBaseChange_of_iso_rpm hbcY a
        (DZ.comap σ' ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s'})).radical
        (support_boundary_eq_rpm DZ σ' σ'' a ha (gY.appTop s) s' has)
        (radical_radical_rpm _)
      subst hh'
      rw [← Category.assoc, ha] at hbcZ
      exact hbcZ
  | @delete n X fX DX act s₀ S l m Z fZ DZ actZ t₀ S' l' h K d hK comap_K
      comap_weightedSectionIdeal X' σ s act' isCobordantBlowup smul_comp_σ smul_s hX' hact' H
      comap_eq_top μ h' comp_σ appTop_s ih =>
    intro hNT
    have hNT' : NoTopRpm S ∧ K ≠ ⊤ := hNT
    · have hbcX := ih hNT'.1
      have hXs := seq_isLogSmoothOver_rpm S
      haveI := IsNormalizedBaseChange.surjective hβ hXs hbcX
      exact absurd comap_eq_top (comap_ne_top_of_surjective_rpm h hNT'.2)

end ReducedPullbackMonomialAux

/-- **Monomial saturations along reduced pullbacks.** Let `(S, l)` be a labelled cobordant
sequence of length `n` on the log smooth `B`-scheme `(W, D_W, f)`, with last stage `X = W_n` and
torus action `act`, let `g : Y ⟶ W` be a test morphism, and let `(S', l')` be the reduced pullback
of `(S, l)` along `g`, with last stage `Z = Y^{(n)}` and last morphism `h = h_n : Z ⟶ X`. If `L` is
a `T_n`-stable balanced ideal on `X` such that `h^*L` is logarithmically clean, then
`ℳ(h^*L) = h^*ℳ(L)`. -/
@[mmp "lem_tzn1_al_reduced_pullback_monomial"]
public theorem CobordantSequence.IsReducedPullback.monomialSaturation_comap {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {B W B' Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {sB' : B' ⟶ Spec (.of k)}
    {DB' : Mori.Divisor B'} {fY : Y ⟶ B'} {DY : Y.IdealSheafData} {g : Y ⟶ W}
    (hW : IsLogSmoothOver sB DB f DW) (hg : IsTestMorphism sB DB f DW sB' DB' fY DY g)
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
    {l' : Fin m → Label} {h : Z ⟶ X} (hpb : IsReducedPullback g S l S' l' h)
    {L : X.IdealSheafData}
    (hL : L.comap act.smul.left = L.comap (snd _ (Over.mk (fX ≫ sB))).left)
    (hbal : IsBalanced sB DB fX DX L) (hclean : IsLogClean sB' fZ DZ (L.comap h)) :
    monomialSaturation sB' fZ DZ (L.comap h) = (monomialSaturation sB fX DX L).comap h := by
  cases hg with
  | of_smooth g => exact smooth_case_rpm hpb hL hbal hclean
  | of_isNormalizedBaseChange hβ hbc =>
    exact (IsTestMorphism.of_isNormalizedBaseChange hβ
      (isNormalizedBaseChange_rpm hβ hbc hpb (noTopRpm_of_isLabelling hl))).monomialSaturation_comap
      (seq_isLogSmoothOver_rpm S) hbal.1

end MMP

end
