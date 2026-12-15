module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.Sequence
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.Stages
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.PullbackIdentification
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Exists
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.StrictTransformSubmanifold
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.TorusActionLift
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.LogSmooth
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealSmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.CentrePushforwardStrictTransform
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.SimpleActionAux
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CentreDescent.EulerDerivationAux
public import MMP.AlgebraicGeometry.Normalization.BlowupActionLiftAux

/-!
# One step of a pushforward of a cobordant sequence

Let `(W, D_W, f)` be a log smooth `B`-scheme over a field of characteristic zero, `H ⊆ W` a
`B`-submanifold of codimension `1` (`IsSubmanifoldOverBase`), `τ` a cobordant sequence of length
`n` on `(H, (D_W ∩ H)_red, f|_H)` ending at `H_n`, and `S` a pushforward of `τ`
(`CobordantSequence.IsPushforward`) ending at `W_n`, with `H'_n ⊆ W_n` and `ε_n : H'_n ≅ H_n`. Let
`τ⁺` be `τ` extended by one more cobordant blow-up `σ_H : H_{n+1} → H_n` along a `T_n`-stable
centre `(K^H)^{1/d}` with `T_n`-stable ideals of sections. Then `S` extends by one step to a
pushforward of `τ⁺`: there are a pushforward `(K', d)` of `(ε_n^* K^H, d)` along `H'_n`
(`IsCentrePushforward`) whose `K = J_d(K', d)` (`weightedSectionIdeal`) is a `T_n`-stable centre
with `T_n`-stable ideals of sections and `J_e(K, d) 𝒪_{H'_n} = ε_n^* J_e(K^H, d)` for all `e`, a
cobordant blow-up `σ_W : W_{n+1} → W_n` along `K^{1/d}` with the lifted action of `T_{n+1}` and its
log smooth structure, and an isomorphism `ε_{n+1} : H'_{n+1} ≅ H_{n+1}` from the strict transform
`H'_{n+1}` of `H'_n` (`cobordantStrictTransform`) lying over `ε_n` and matching the exceptional
coordinates, such that `S` extended by `σ_W` is a pushforward of `τ⁺`.

## Main results

* `CobordantSequence.IsPushforward.exists_isPushforward_snoc`: a pushforward of a cobordant
  sequence extends by one step to a pushforward of the sequence extended by one step.

## Implementation notes

* The extension `τ⁺` is `CobordantSequence.snoc` applied to `τ`, so its data are hypotheses of
  `CobordantSequence.IsPushforward.exists_isPushforward_snoc`; the extension of `S` is
  `CobordantSequence.snoc` applied to `S` with the centre `J_d(K', d)`. The proof fields of the
  extension of `S` (that `J_d(K', d)` is a centre, its `T_n`-stability and that of its ideals of
  sections, the cobordant blow-up with the lifted action, the log smoothness of `W_{n+1}` and the
  log action of `T_{n+1}`) are existentially quantified with the types of the corresponding
  arguments of `CobordantSequence.snoc`.
* The restriction `σ_W|_{H'_{n+1}} : H'_{n+1} → H'_n` is a morphism `g` with
  `g ≫ ι_{H'_n} = ι_{H'_{n+1}} ≫ σ_W`, as in `CobordantSequence.IsPushforward.snoc`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

section PushforwardStepAux

/-- The last stage of a cobordant sequence is log smooth. -/
private theorem seq_isLogSmoothOver {k : Type u} [Field k] {B W : Scheme.{u}}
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
private theorem seq_isLogAction {k : Type u} [Field k] {B W : Scheme.{u}}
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
private theorem smooth_tor_hom {k : Type u} [Field k] (e : ℕ) :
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

end PushforwardStepAux

/-- **One step of a pushforward exists.** Let `S` (last stage `W_n = Y`) be a pushforward of the
cobordant sequence `τ` (last stage `H_n = X`) from the `B`-submanifold `H` of codimension `1`,
with `H'` the strict transform of `H` in `Y` and `e : H' ≅ X`, and let `τ⁺` be `τ` extended by the
cobordant blow-up `σ_H : X' ⟶ X` along a `T_n`-stable centre `(K^H)^{1/d}` with `T_n`-stable
ideals of sections. Then there are a pushforward `(K', d)` of `(e^* K^H, d)` along `H'` such that
`J_e(J_d(K', d), d)` restricts on `H'` to `e^* J_e(K^H, d)` for all `e`, a cobordant blow-up
`σ_W : Y' ⟶ Y` along `J_d(K', d)^{1/d}` with the lifted action of `T_{n+1}` and its log smooth
structure, the restriction `g` of `σ_W` to the strict transform of `H'`, and an isomorphism `e'`
from the strict transform of `H'` to `X'` lying over `e` and matching the exceptional
coordinates, such that `S` extended by `σ_W` is a pushforward of `τ⁺`. -/
@[mmp "lem_tzn1_al_maximal_order_value_pushforward_step"]
public theorem CobordantSequence.IsPushforward.exists_isPushforward_snoc {k : Type u} [Field k]
    [CharZero k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {H : W.IdealSheafData}
    (hH : IsSubmanifoldOverBase sB DB f DW H 1) {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {actX : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {sX : Fin n → Γ(X, ⊤)}
    {τ : CobordantSequence sB DB (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical n X fX DX
      actX sX}
    {Y : Scheme.{u}} {fY : Y ⟶ B} {DY : Y.IdealSheafData}
    {actY : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fY ≫ sB))}
    {sY : Fin n → Γ(Y, ⊤)} {S : CobordantSequence sB DB f DW n Y fY DY actY sY}
    {H' : Y.IdealSheafData} {e : H'.subscheme ≅ X} (h : IsPushforward H τ S H' e)
    (KH : X.IdealSheafData) (d : ℕ) (hKH : IsToroidalCentre sB DB fX DX KH d)
    (comapKH : KH.comap actX.smul.left = KH.comap (snd _ (Over.mk (fX ≫ sB))).left)
    (comapJH : ∀ i : ℤ, (weightedSectionIdeal KH d i).comap actX.smul.left =
      (weightedSectionIdeal KH d i).comap (snd _ (Over.mk (fX ≫ sB))).left)
    {X' : Scheme.{u}} (σH : X' ⟶ X) (sH : Γ(X', ⊤))
    (actX' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (n + 1)).X
      (Over.mk ((σH ≫ fX) ≫ sB)))
    (hcbH : ∃ _ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Over.mk (σH ≫ fX ≫ sB)),
      ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := Over.mk (σH ≫ fX ≫ sB)) =
        (lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ _) ≫ actX'.smul ∧
      IsCobordantBlowup (fX ≫ sB) KH d σH sH)
    (smulσH : actX'.smul.left ≫ σH =
      ((fst _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ Over.homMk σH) ≫
        actX.smul).left)
    (smulsH : actX'.smul.left.appTop sH =
      (fst _ _ ≫ snd _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd _ (Over.mk ((σH ≫ fX) ≫ sB))).left.appTop sH)
    (hX' : IsLogSmoothOver sB DB (σH ≫ fX)
      (DX.comap σH ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {sH})).radical)
    (hactX' : IsLogAction (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (n + 1)).X sB
        (σH ≫ fX)
      (DX.comap σH ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {sH})).radical) :
    ∃ (K' : Y.IdealSheafData) (_ : IsCentrePushforward sB DB fY DY H' (KH.comap e.hom) K' d)
      (_ : ∀ i : ℤ, (weightedSectionIdeal (weightedSectionIdeal K' d d) d i).comap
        H'.subschemeι = (weightedSectionIdeal KH d i).comap e.hom)
      (hK : IsToroidalCentre sB DB fY DY (weightedSectionIdeal K' d d) d)
      (comapK : (weightedSectionIdeal K' d d).comap actY.smul.left =
        (weightedSectionIdeal K' d d).comap (snd _ (Over.mk (fY ≫ sB))).left)
      (comapJ : ∀ i : ℤ, (weightedSectionIdeal (weightedSectionIdeal K' d d) d i).comap
          actY.smul.left =
        (weightedSectionIdeal (weightedSectionIdeal K' d d) d i).comap
          (snd _ (Over.mk (fY ≫ sB))).left)
      (Y' : Scheme.{u}) (σW : Y' ⟶ Y) (sW : Γ(Y', ⊤)) (actY' : _) (hcbW : _) (smulσW : _)
      (smulsW : _) (hY' : _) (hactY' : _)
      (e' : (cobordantStrictTransform σW sW H').subscheme ≅ X')
      (g : (cobordantStrictTransform σW sW H').subscheme ⟶ H'.subscheme),
      g ≫ H'.subschemeι = (cobordantStrictTransform σW sW H').subschemeι ≫ σW ∧
      e'.hom ≫ σH = g ≫ e.hom ∧
      e'.hom.appTop sH = (cobordantStrictTransform σW sW H').subschemeι.appTop sW ∧
      IsPushforward H
        (τ.snoc KH d hKH comapKH comapJH σH sH actX' hcbH smulσH smulsH hX' hactX')
        (S.snoc (weightedSectionIdeal K' d d) d hK comapK comapJ σW sW actY' hcbW
          smulσW smulsW hY' hactY')
        (cobordantStrictTransform σW sW H') e' := by
  obtain ⟨hH1, -, hH3, hB, -, hnext⟩ := h.stage_spec hH
  obtain ⟨K', hK', hKp, comapK, comapJ, restrict⟩ := hnext KH d hKH comapKH comapJH
  have hYls : IsLogSmoothOver sB DB fY DY := seq_isLogSmoothOver S
  have hYact := seq_isLogAction S
  have hK : IsToroidalCentre sB DB fY DY (weightedSectionIdeal K' d d) d := hKp.isToroidalCentre
  obtain ⟨Y', σW, sW, instW, hσW⟩ := hK.exists_isCobordantBlowup hYls
  letI := instW
  letI := actY
  haveI := smooth_tor_hom (k := k) n
  obtain ⟨actY', hres, smulσW, smulsW, hactY'⟩ :=
    exists_lifted_aux (Helpers_lem_tzn1_cb_simple_stabilizers.torusMon k n).X
      (Helpers_lem_tzn1_cb_simple_stabilizers.exists_grpObj_torus k n) hσW hYact comapJ
  have hY' := hσW.isLogSmoothOver hYls hK
  obtain ⟨g, hg, -, -, -⟩ := hKp.isCobordantBlowup_strictTransform hYls hH1 hσW
  have hcbH' := hcbH
  obtain ⟨instH, -, hσH⟩ := hcbH'
  letI := instH
  have hd : 0 < d := hKH.pos
  obtain ⟨⟨φ', ⟨h1, h2⟩, -⟩, hiso, -⟩ :=
    hKp.existsUnique_isIso_cobordantStrictTransform hYls hH1 hσW g hg e.hom hB.symm hH3
      (L := KH) (fun i => (weightedSectionIdeal_comap_of_smooth e.hom KH hd i).symm) hσH
  haveI := (hiso φ' h1 h2).1
  exact ⟨K', hK', restrict, hK, comapK, comapJ, Y', σW, sW, actY', ⟨instW, hres, hσW⟩, smulσW,
    smulsW, hY', hactY', asIso φ', g, hg, h1, h2,
    IsPushforward.snoc h K' hK' restrict (asIso φ') g hg h1 h2⟩

end MMP

end
