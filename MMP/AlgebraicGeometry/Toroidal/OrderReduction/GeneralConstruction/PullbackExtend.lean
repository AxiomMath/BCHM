module
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Exists
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.InducedMap
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.TorusActionLift
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.LogSmooth
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.SimpleActionAux
public import MMP.AlgebraicGeometry.Normalization.BlowupActionLiftAux
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CentreDescent.EulerDerivationAux

/-!
# Extending a reduced pullback at a kept index

Let `(S₀, l₀)` be a cobordant sequence with labels on a log smooth `B`-scheme `(W, D_W, f)`, with
last stage `X` and torus `T`, and let `S₀⁺` be `S₀` followed by one step with centre `(K, d)` on
`X`, cobordant blow-up `σ : X' ⟶ X` with exceptional coordinate `s`, and label `μ`. Let
`g : Y ⟶ W` be any morphism from a log smooth `B'`-scheme `(Y, D_Y, f_Y)`, and let `(S', l')` be a
reduced pullback of `(S₀, l₀)` along `g`, with last stage `Z`, torus `T^Y` and last morphism
`h : Z ⟶ X`. Suppose that the pulled-back ideal `K.comap h` is not the unit ideal, so that the new
index is *kept* in the sense of `CobordantSequence.IsReducedPullback`, that `(K.comap h, d)` is a
centre on `Z`, and that `K.comap h` and all its weighted section ideals
`weightedSectionIdeal (K.comap h) d e` are `T^Y`-stable. Then there are a cobordant blow-up
`σ' : Z' ⟶ Z` along `(K.comap h)^{1/d}` with exceptional coordinate `s'` and an action of
`T^Y × 𝔾ₘ` on `Z'` lifting that of `T^Y` on `Z`, and a morphism `h' : Z' ⟶ X'` with
`h' ≫ σ = σ' ≫ h` and `h'^* s = s'`, such that `S'` followed by the step `(K.comap h)^{1/d}` with
label `μ` is the reduced pullback of `S₀⁺` with labels `Fin.snoc l₀ μ` along `g`, with last
morphism `h'`.

## Main results

* `CobordantSequence.IsReducedPullback.exists_keep`: a reduced pullback extends by a kept index
  whenever the pulled-back ideal `K.comap h` is not the unit ideal, `(K.comap h, d)` is a centre on
  `Z`, and `K.comap h` and its weighted section ideals are `T^Y`-stable.

## Implementation notes

* The step of `S₀⁺` is given by the data of `CobordantSequence.snoc`; the new step of the
  reduced pullback is constructed, so its data (the blow-up `σ'`, its exceptional coordinate `s'`,
  the action of `T^Y × 𝔾ₘ` on `Z'` and the log smoothness of `Z'` with this action) are
  existentially quantified.
* That `l₀` and `Fin.snoc l₀ μ` are labellings is not needed: the reduced pullback relation is
  defined for any family of labels.
* The morphism `g` is arbitrary, so that `K.comap h ≠ ⊤`, that `(K.comap h, d)` is a centre on
  `Z` and that `K.comap h` and its weighted section ideals are `T^Y`-stable are hypotheses rather
  than consequences.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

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
  | snoc S K d hK comap_K comap_weightedSectionIdeal σ s act' hσ hsm hs hX' hact' => exact hact'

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

/-- **Extending a reduced pullback at a kept index.** Let `(S₀, l₀)` be a cobordant sequence on
`(W, D_W, f)` ending at `X`, followed by one step with centre `K^{1/d}`, cobordant blow-up
`σ : X' ⟶ X`, exceptional coordinate `s` and label `μ`. Let `g : Y ⟶ W` be a morphism from a log
smooth `B'`-scheme and `IsReducedPullback g S₀ l₀ S' l' h` a reduced pullback ending at `Z`, with
last morphism `h : Z ⟶ X`. If `K.comap h ≠ ⊤`, `(K.comap h, d)` is a centre on `Z`, and
`K.comap h` and all `weightedSectionIdeal (K.comap h) d e` are stable under the torus of `Z`, then
there are a cobordant blow-up `σ' : Z' ⟶ Z` along `(K.comap h)^{1/d}` with exceptional coordinate
`s'` and an action of the torus of `Z` times `𝔾ₘ` on `Z'` lifting that on `Z`, and
`h' : Z' ⟶ X'` with `h' ≫ σ = σ' ≫ h` and `h'^* s = s'`, such that `S'` followed by this step
with label `μ` is the reduced pullback of `S₀` followed by its step, with last morphism `h'`. -/
@[mmp "lem_tzn1_al_general_blocks_pullback_extend"]
public theorem CobordantSequence.IsReducedPullback.exists_keep {k : Type u} [Field k]
    {B W B' Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {fY : Y ⟶ B'}
    {DY : Y.IdealSheafData} {g : Y ⟶ W}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s₀ : Fin n → Γ(X, ⊤)} {S₀ : CobordantSequence sB DB f DW n X fX DX act s₀}
    {l₀ : Fin n → Label}
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B'} {DZ : Z.IdealSheafData}
    {actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fZ ≫ sB'))}
    {t₀ : Fin m → Γ(Z, ⊤)} {S' : CobordantSequence sB' DB' fY DY m Z fZ DZ actZ t₀}
    {l' : Fin m → Label} {h : Z ⟶ X}
    (H : IsReducedPullback g S₀ l₀ S' l' h)
    -- the step of `S₀⁺`
    {K : X.IdealSheafData} {d : ℕ} {hK : IsToroidalCentre sB DB fX DX K d}
    {comap_K : K.comap act.smul.left = K.comap (snd _ (Over.mk (fX ≫ sB))).left}
    {comap_weightedSectionIdeal : ∀ e : ℤ,
      (weightedSectionIdeal K d e).comap act.smul.left =
        (weightedSectionIdeal K d e).comap (snd _ (Over.mk (fX ≫ sB))).left}
    {X' : Scheme.{u}} {σ : X' ⟶ X} {s : Γ(X', ⊤)}
    {act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (n + 1)).X
      (Over.mk ((σ ≫ fX) ≫ sB))}
    {isCobordantBlowup : ∃ _ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Over.mk (σ ≫ fX ≫ sB)),
      ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := Over.mk (σ ≫ fX ≫ sB)) =
        (lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ _) ≫ act'.smul ∧
      IsCobordantBlowup (fX ≫ sB) K d σ s}
    {smul_comp_σ : act'.smul.left ≫ σ =
      ((fst _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ Over.homMk σ) ≫
        act.smul).left}
    {smul_s : act'.smul.left.appTop s =
      (fst _ _ ≫ snd _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd _ (Over.mk ((σ ≫ fX) ≫ sB))).left.appTop s}
    {hX' : IsLogSmoothOver sB DB (σ ≫ fX)
      (DX.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical}
    {hact' : IsLogAction (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (n + 1)).X sB
        (σ ≫ fX)
      (DX.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical}
    (μ : Label)
    -- the conditions on the pulled-back centre `(K.comap h, d)` on `Z`
    (comap_ne_top : K.comap h ≠ ⊤) (hK' : IsToroidalCentre sB' DB' fZ DZ (K.comap h) d)
    (comap_K' : (K.comap h).comap actZ.smul.left =
      (K.comap h).comap (snd _ (Over.mk (fZ ≫ sB'))).left)
    (comap_weightedSectionIdeal' : ∀ e : ℤ,
      (weightedSectionIdeal (K.comap h) d e).comap actZ.smul.left =
        (weightedSectionIdeal (K.comap h) d e).comap (snd _ (Over.mk (fZ ≫ sB'))).left) :
    ∃ (Z' : Scheme.{u}) (σ' : Z' ⟶ Z) (s' : Γ(Z', ⊤))
      (actZ' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (m + 1)).X
        (Over.mk ((σ' ≫ fZ) ≫ sB')))
      (isCobordantBlowup' : ∃ _ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (Over.mk (σ' ≫ fZ ≫ sB')),
        ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
            (X := Over.mk (σ' ≫ fZ ≫ sB')) =
          (lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ _) ≫ actZ'.smul ∧
        IsCobordantBlowup (fZ ≫ sB') (K.comap h) d σ' s')
      (smul_comp_σ' : actZ'.smul.left ≫ σ' =
        ((fst _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ Over.homMk σ') ≫
          actZ.smul).left)
      (smul_s' : actZ'.smul.left.appTop s' =
        (fst _ _ ≫ snd _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
            ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
          (snd _ (Over.mk ((σ' ≫ fZ) ≫ sB'))).left.appTop s')
      (hZ' : IsLogSmoothOver sB' DB' (σ' ≫ fZ)
        (DZ.comap σ' ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s'})).radical)
      (hactZ' : IsLogAction (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (m + 1)).X sB'
          (σ' ≫ fZ)
        (DZ.comap σ' ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s'})).radical)
      (h' : Z' ⟶ X'),
      h' ≫ σ = σ' ≫ h ∧ h'.appTop s = s' ∧
      IsReducedPullback g
        (CobordantSequence.snoc S₀ K d hK comap_K comap_weightedSectionIdeal σ s act'
          isCobordantBlowup smul_comp_σ smul_s hX' hact')
        (Fin.snoc (α := fun _ ↦ Label) l₀ μ)
        (CobordantSequence.snoc S' (K.comap h) d hK' comap_K' comap_weightedSectionIdeal' σ'
          s' actZ' isCobordantBlowup' smul_comp_σ' smul_s' hZ' hactZ')
        (Fin.snoc (α := fun _ ↦ Label) l' μ) h' := by
  have hZ := seq_isLogSmoothOver S'
  have hactZ := seq_isLogAction S'
  obtain ⟨Z', σ', s', instG', hσ'⟩ := IsToroidalCentre.exists_isCobordantBlowup hZ hK'
  haveI := smooth_tor_hom (k := k) m
  obtain ⟨actZ', hres', smul_comp_σ', smul_s', hactZ'⟩ :=
    exists_lifted_aux (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Helpers_lem_tzn1_cb_simple_stabilizers.exists_grpObj_torus k m) hσ' hactZ
      comap_weightedSectionIdeal'
  have hZ' := hσ'.isLogSmoothOver hZ hK'
  obtain ⟨instX, -, hσ⟩ := id isCobordantBlowup
  obtain ⟨h', ⟨h1, h2⟩, -⟩ := (IsCobordantBlowup.existsUnique_map hK.pos hσ hσ').1
  exact ⟨Z', σ', s', actZ', ⟨instG', hres', hσ'⟩, smul_comp_σ', smul_s', hZ', hactZ', h', h1, h2,
    CobordantSequence.IsReducedPullback.keep H comap_ne_top μ h' h1 h2⟩

end MMP

end
