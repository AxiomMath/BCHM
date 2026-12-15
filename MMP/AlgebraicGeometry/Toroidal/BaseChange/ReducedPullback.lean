module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.BaseChange.Sequence
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Defs
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.SurjectiveProjection
import all MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.BaseChange.Sequence
public import MMP.AlgebraicGeometry.IdealSheafComap
public import MMP.AlgebraicGeometry.Morphisms.Smooth.IrreducibleComponents
public import MMP.AlgebraicGeometry.Singularities.CyclicCover.Basic
public import MMP.AlgebraicGeometry.StalkValuationRing
public import MMP.AlgebraicGeometry.Variety.SmoothEmbedding
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.Labelling
public import MMP.AlgebraicGeometry.Morphisms.Etale.DerivationExtension
public import MMP.RingTheory.RegularLocalRing.QuotientRegularIff

/-!
# Reduced pullbacks along base changes

Let `(S, l)` be a labelled cobordant sequence `(W_i, T_i, K_i^{1/d_i}, l_i)_{i<n}` on a log smooth
`B`-scheme `(W, D_W, f)` (`CobordantSequence`, `CobordantSequence.IsLabelling`), let
`β : (B'', D'') ⟶ (B, D_B)` be a base modification (`IsBaseModification`) and let `g : W'' ⟶ W` be
the base change of `W` along `β` (`IsNormalizedBaseChange`). Then the reduced pullback `g^*S`
(`CobordantSequence.IsReducedPullback`) is defined and no index is deleted: its stages `Y^{(i)}`
are the base changes `W_i''` of the stages of `S`, with the induced actions of the tori `T_i`, and
the morphisms `h_i : Y^{(i)} ⟶ W_i` of the reduced pullback are the projections.

Every index is kept because the projection `W_i'' ⟶ W_i` is surjective
(`IsNormalizedBaseChange.surjective`), so the pullback of the centre `K_i ≠ 𝒪_{W_i}` is not the
unit ideal. The cobordant blow-up of `W_i''` along the pulled back centre is `W_{i+1}''`
(`IsCobordantBlowup.of_isNormalizedBaseChange`), and the projection `W_{i+1}'' ⟶ W_{i+1}` is the
morphism `h_{i+1}` of the reduced pullback, as both lie over `h_i` and pull the exceptional
coordinate back to the exceptional coordinate.

## Main results

* `CobordantSequence.IsLabelling.exists_isReducedPullback_of_isNormalizedBaseChange`: the reduced
  pullback of a labelled cobordant sequence of length `n` along the base change projection
  `g : W'' ⟶ W` is a sequence of the same length `n` with the same labels, ending at a base change
  `X''` of the last stage `X` of the sequence, and whose last morphism `h_n` is the projection
  `X'' ⟶ X`, equivariant for the actions of `T_n`.

## Implementation notes

* Cobordant sequences are inductive families exposing only their last stage, so the identification
  of the stages is recorded for the last stage `X'' = W_n''`; that the intermediate stages are the
  base changes `W_i''` is the same statement for the truncated sequences.
* "No index is deleted" is the conclusion that the reduced pullback has the same length `n` and the
  same labels `l` as `S`; its exceptional coordinates are the pullbacks of those of `S`.
* As in `CobordantSequence.exists_isNormalizedBaseChange`, the base field is algebraically closed
  of characteristic `0`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*], arXiv:2003.03659
* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

@[expose] public section

open CategoryTheory MonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

open CategoryTheory.Limits CartesianMonoidalCategory

/-- The extension of a proper centre along a surjective morphism is proper. -/
private theorem comap_ne_top_of_surjective {X Y : Scheme.{u}} (h : Y ⟶ X) [Surjective h]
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

/-- The statement of the main theorem, by induction on the labelling. -/
private theorem exists_aux_rp {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {B W B'' W'' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {sB'' : B'' ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {D'' : Mori.Divisor B''} {f : W ⟶ B} {DW : W.IdealSheafData}
    {β : B'' ⟶ B} {g : W'' ⟶ W} {f'' : W'' ⟶ B''} {DW'' : W''.IdealSheafData}
    (hβ : IsBaseModification sB sB'' DB D'' β)
    (hbc : IsNormalizedBaseChange f DW β D'' g f'' DW'')
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {l : Fin n → Label} (hl : S.IsLabelling l) :
    ∃ (X'' : Scheme.{u}) (gX : X'' ⟶ X) (fX'' : X'' ⟶ B'') (DX'' : X''.IdealSheafData)
      (act'' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
        (Over.mk (fX'' ≫ sB'')))
      (S'' : CobordantSequence sB'' D'' f'' DW'' n X'' fX'' DX'' act''
        (fun j ↦ gX.appTop (s j))),
      CobordantSequence.IsReducedPullback g S l S'' l gX ∧
      IsNormalizedBaseChange fX DX β D'' gX fX'' DX'' ∧
      ∃ γ : Over.mk (fX'' ≫ sB'') ⟶ Over.mk (fX ≫ sB),
        γ.left = gX ∧ act''.smul ≫ γ = (_ ◁ γ) ≫ act.smul := by
  induction hl with
  | nil hW0 =>
    have hW'' : IsLogSmoothOver sB'' D'' f'' DW'' := hbc.isLogSmoothOver hW0 hβ
    have hgf : g ≫ f ≫ sB = f'' ≫ sB'' := by
      obtain ⟨_, e, hg, hf'', -⟩ := hbc
      have h1 : g ≫ f = f'' ≫ β := by
        rw [← hg, ← hf'']
        simp only [Category.assoc]
        rw [pullback.condition]
      rw [← Category.assoc, h1, Category.assoc, hβ.comp_eq]
    have hfun : (fun j : Fin 0 ↦ g.appTop (Fin.elim0 j : Γ(W, ⊤))) = Fin.elim0 :=
      funext fun j => Fin.elim0 j
    refine ⟨W'', g, f'', DW'', ModObj.instTensorUnit _, ?_⟩
    rw [hfun]
    exact ⟨.nil hW'', .nil hW0 hW'', hbc,
      ⟨Over.homMk g hgf, rfl, (leftUnitor_naturality _).symm⟩⟩
  | @snoc n X fX DX act s₀ S K d hK comap_K comap_wsI X' σ s act' hCB smul_comp_σ smul_s hX'
      hact' l hl hK_ne_top μ hμ ih =>
    obtain ⟨X'', gX, fX'', DX'', act'', S'', hrp, hbcX, ⟨γ, hγl, hγ⟩⟩ := ih
    have hXs : IsLogSmoothOver sB DB fX DX := seq_isLogSmoothOver' S
    have hX''s : IsLogSmoothOver sB'' D'' fX'' DX'' := hbcX.isLogSmoothOver hXs hβ
    have hK'' : IsToroidalCentre sB'' D'' fX'' DX'' (K.comap gX) d :=
      hK.comap_of_isNormalizedBaseChange hXs hβ hbcX
    have hsurj : Surjective gX := IsNormalizedBaseChange.surjective hβ hXs hbcX
    have hne : K.comap gX ≠ ⊤ := comap_ne_top_of_surjective gX hK_ne_top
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
    refine ⟨Y'', gY, σ'' ≫ fX'',
      (DX''.comap σ'' ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {gY.appTop s})).radical,
      act''', ?_⟩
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
    refine ⟨CobordantSequence.snoc S'' (K.comap gX) d hK'' comap_K'' comap_wsI'' σ''
      (gY.appTop s) act''' ⟨inst'', hres''', hσ''⟩ hσ''act hs''act hY''s hlog''', ?_,
      hbcY, ⟨Over.homMk gY hk, rfl, hequivY⟩⟩
    exact CobordantSequence.IsReducedPullback.keep hrp hne μ gY hσ''g.symm rfl

/-- **Reduced pullbacks along base changes.** Let `(S, l)` be a labelled cobordant sequence of
length `n` on the log smooth `B`-scheme `(W, D_W, f)`, ending at `(X, D_X, f_X)` with the action
`act` of `T_n` and exceptional coordinates `s`, let `β : (B'', D'') ⟶ (B, D_B)` be a base
modification over an algebraically closed field of characteristic `0`, and let
`(W'', D_{W''}, f'')`, `g : W'' ⟶ W`, be the base change of `W` along `β`. Then the reduced
pullback of `(S, l)` along `g` is defined and deletes no index: it is a cobordant sequence `S''` of
the same length `n` on `(W'', D_{W''}, f'')` with the same labels `l` and exceptional coordinates
`g_X^* s_j`, ending at a base change `(X'', D_{X''}, f_{X''})` of `X` along `β`, whose last
morphism is the projection `g_X : X'' ⟶ X`, equivariant for the action `act''` of `T_n` on
`X''`. -/
@[mmp "lem_tzn1_al_base_change_pullback"]
public theorem CobordantSequence.IsLabelling.exists_isReducedPullback_of_isNormalizedBaseChange
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {B W B'' W'' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {sB'' : B'' ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {D'' : Mori.Divisor B''} {f : W ⟶ B} {DW : W.IdealSheafData}
    {β : B'' ⟶ B} {g : W'' ⟶ W} {f'' : W'' ⟶ B''} {DW'' : W''.IdealSheafData}
    (hβ : IsBaseModification sB sB'' DB D'' β)
    (hbc : IsNormalizedBaseChange f DW β D'' g f'' DW'')
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {l : Fin n → Label} (hl : S.IsLabelling l) :
    ∃ (X'' : Scheme.{u}) (gX : X'' ⟶ X) (fX'' : X'' ⟶ B'') (DX'' : X''.IdealSheafData)
      (act'' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
        (Over.mk (fX'' ≫ sB'')))
      (S'' : CobordantSequence sB'' D'' f'' DW'' n X'' fX'' DX'' act''
        (fun j ↦ gX.appTop (s j))),
      IsReducedPullback g S l S'' l gX ∧
      IsNormalizedBaseChange fX DX β D'' gX fX'' DX'' ∧
      ∃ γ : Over.mk (fX'' ≫ sB'') ⟶ Over.mk (fX ≫ sB),
        γ.left = gX ∧ act''.smul ≫ γ = (_ ◁ γ) ≫ act.smul :=
  exists_aux_rp hβ hbc hl

end MMP

end
