module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.BaseChange.Sequence
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.AdmissibleSmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.Admissible
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.TestMorphism
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealBaseChange
import all MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.BaseChange.Sequence
import all MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.AdmissibleSmoothPullback

/-!
# Admissible cobordant sequences pull back along test morphisms

Let `(B, D_B)` be a log base, let `(W, D_W, f)` be a log smooth scheme over it, with structure
morphism `f : W ⟶ B` and boundary `D_W`, and let `σ : W_n → ⋯ → W_0 = W` be a cobordant sequence
on `W`, whose last stage `W_n`, with structure morphism `f_n : W_n ⟶ B`, carries an action of the
torus `T_n = 𝔾_m^n` and exceptional coordinates `s_1, …, s_n`. Let `a` be a natural number and
`ℐ ⊆ 𝒪_W` an ideal sheaf, suppose `σ` is `a`-admissible for `ℐ`, and let `ℐ_n` be the last running
ideal of `σ`, the ideal on `W_n` obtained by transforming `(ℐ, a)` along `σ`. Let `g : W̃ ⟶ W` be
a test morphism (`IsTestMorphism`), where `W̃` lies over a log base `(B̃, D_{B̃})`. If `g` is
smooth, the pulled-back sequence `g^*σ` on `W̃` consists of the fibre products `W_i ×_W W̃`
(`CobordantSequence.IsAdmissible.exists_pullback_of_smooth`); if `g` is the projection
`W ×_B B̃ ⟶ W` of the base change along a base modification `B̃ ⟶ B`, it consists of the
normalized base changes of the `W_i` (`CobordantSequence.exists_isNormalizedBaseChange`). In both
cases `g^*σ` is `a`-admissible for `g^*ℐ = ℐ 𝒪_{W̃}`, and its last running ideal is `g_n^*ℐ_n`,
where `g_n : W̃_n ⟶ W_n` is the projection from the last stage of `g^*σ` to the last stage of `σ`.

## Main results

* `CobordantSequence.IsAdmissible.exists_pullback_of_isTestMorphism`: for a test morphism `g`,
  the pulled-back sequence is `a`-admissible for `g^*ℐ`, with last running ideal `g_n^*ℐ_n`.

## Implementation notes

* The pulled-back sequence is described through its last stage: a scheme `W̃_n` with a morphism
  `g_n : W̃_n ⟶ W_n` which is a test morphism: smooth when `g` is, with structure morphism
  `g_n ≫ f_n` and boundary the reduced preimage of the boundary of `W_n`, and the projection of the
  normalized base change of `W_n` along `B̃ ⟶ B` when `g` is such a projection. It is equivariant
  for the actions of `T_n`, and there is a cobordant sequence on `W̃` ending at `W̃_n` with
  exceptional coordinates `g_n^* s_i`.
* The last running ideal of `g^*σ`, the transform of `(g^*ℐ, a)` along `g^*σ`, is stated as
  `g_n^*ℐ_n = ℐ_n.comap g_n`.
* The base field is algebraically closed of characteristic `0`, the hypothesis of
  `CobordantSequence.exists_isNormalizedBaseChange`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

open CategoryTheory.Limits in
/-- The base change of an admissible cobordant sequence along a base modification is admissible
for the inverse image ideal, with last running ideal the inverse image of the last running ideal:
the proof of `CobordantSequence.exists_isNormalizedBaseChange`, by induction on admissibility. -/
private theorem exists_pullback_of_isNormalizedBaseChange_aux {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k]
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
    {ℐ : W.IdealSheafData} {a : ℕ} {ℐ' : X.IdealSheafData} (h : S.IsAdmissible ℐ a ℐ') :
    ∃ (X'' : Scheme.{u}) (gX : X'' ⟶ X) (fX'' : X'' ⟶ B'') (DX'' : X''.IdealSheafData)
      (act'' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
        (Over.mk (fX'' ≫ sB''))),
      IsNormalizedBaseChange fX DX β D'' gX fX'' DX'' ∧
      (∃ γ : Over.mk (fX'' ≫ sB'') ⟶ Over.mk (fX ≫ sB),
        γ.left = gX ∧ act''.smul ≫ γ = (_ ◁ γ) ≫ act.smul) ∧
      ∃ S'' : CobordantSequence sB'' D'' f'' DW'' n X'' fX'' DX'' act''
        (fun j ↦ gX.appTop (s j)),
        S''.IsAdmissible (ℐ.comap g) a (ℐ'.comap gX) := by
  induction h with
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
    exact ⟨.nil hW'', .nil hW''⟩
  | @snoc n X fX DX act s₀ S K d hK comap_K comap_wsI X' σ s act' hCB smul_comp_σ smul_s hX'
      hact' ℐn hS hadm ih =>
    obtain ⟨X'', gX, fX'', DX'', act'', hbcX, ⟨γ, hγl, hγ⟩, S'', hS''⟩ := ih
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
    -- admissibility of the base-changed centre
    have hadm'' : IsAdmissibleFor (K.comap gX) d (ℐn.comap gX) a :=
      (Scheme.IdealSheafData.comap_mono gX hadm).trans
        (comap_weightedSectionIdeal_le gX K hK.pos a)
    -- the running ideal
    have hD₀ := isEffectiveCartierDivisor_exceptional hσ a
    have hle := hσ.comap_le_ofIdealTop_span_pow hadm
    have hY₀ := isEffectiveCartierDivisor_exceptional hσ'' a
    have hkey := comap_cobordantControlledTransform_of_appTop_eq σ s ℐn a hD₀ hle σ''
      (gY.appTop s) hY₀ gX gY hσ''g.symm rfl
    let seq := CobordantSequence.snoc S'' (K.comap gX) d hK'' comap_K'' comap_wsI'' σ''
      (gY.appTop s) act''' ⟨inst'', hres''', hσ''⟩ hσ''act hs''act hY''s hlog'''
    refine ⟨seq, ?_⟩
    rw [← hkey]
    exact CobordantSequence.IsAdmissible.snoc hS'' hadm''

/-- **Admissible sequences pull back along test morphisms.** Let `S` be a cobordant sequence of
length `n` on `(W, D_W, f)` over an algebraically closed field of characteristic `0`, ending at
`W_n = X` with the action `act` of `T_n` and exceptional coordinates `s`, which is `a`-admissible
for `ℐ` with last running ideal `ℐ'`. Let `g : W' ⟶ W` be a test morphism, `W'` lying over
`(B', D_{B'})` with structure morphism `f'` and boundary `D_{W'}`. Then there are a scheme `X'`
over `B'` and a test morphism `g_X : X' ⟶ X` of the same kind, equivariant for an action `act'` of
`T_n` on `X'`, and a cobordant sequence on `(W', D_{W'}, f')` ending at `X'` with action `act'` and
exceptional coordinates `g_X^* s`, which is `a`-admissible for `g^*ℐ` with last running ideal
`g_X^*ℐ'`. -/
@[mmp "lem_tzn1_mk_functorial"]
public theorem CobordantSequence.IsAdmissible.exists_pullback_of_isTestMorphism {k : Type u}
    [Field k] [IsAlgClosed k] [CharZero k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {ℐ : W.IdealSheafData} {a : ℕ} {ℐ' : X.IdealSheafData} (h : S.IsAdmissible ℐ a ℐ')
    {B' W' : Scheme.{u}} {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {f' : W' ⟶ B'}
    {DW' : W'.IdealSheafData} {g : W' ⟶ W}
    (hg : IsTestMorphism sB DB f DW sB' DB' f' DW' g) :
    ∃ (X' : Scheme.{u}) (gX : X' ⟶ X) (fX' : X' ⟶ B') (DX' : X'.IdealSheafData)
      (act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
        (Over.mk (fX' ≫ sB'))),
      IsTestMorphism sB DB fX DX sB' DB' fX' DX' gX ∧
      (∃ γ : Over.mk (fX' ≫ sB') ⟶ Over.mk (fX ≫ sB),
        γ.left = gX ∧ act'.smul ≫ γ = (_ ◁ γ) ≫ act.smul) ∧
      ∃ S' : CobordantSequence sB' DB' f' DW' n X' fX' DX' act' (fun j ↦ gX.appTop (s j)),
        S'.IsAdmissible (ℐ.comap g) a (ℐ'.comap gX) := by
  cases hg with
  | @of_smooth W₁ g _ =>
    obtain ⟨Y, gY, π₁, act₁, hpb, h1, -, S₁, hS₁⟩ := h.exists_pullback_of_smooth g
    haveI : Smooth gY := MorphismProperty.of_isPullback (P := @Smooth) hpb.flip inferInstance
    refine ⟨Y, gY, gY ≫ fX, (DX.comap gY).radical, act₁, IsTestMorphism.of_smooth gY,
      ⟨Over.homMk gY (by simp), rfl, ?_⟩, S₁, hS₁⟩
    ext
    exact h1
  | of_isNormalizedBaseChange hβ hbc =>
    obtain ⟨X'', gX, fX'', DX'', act'', hbcX, hγ, S'', hS''⟩ :=
      exists_pullback_of_isNormalizedBaseChange_aux hβ hbc h
    exact ⟨X'', gX, fX'', DX'', act'', IsTestMorphism.of_isNormalizedBaseChange hβ hbcX, hγ,
      S'', hS''⟩

end MMP

end
