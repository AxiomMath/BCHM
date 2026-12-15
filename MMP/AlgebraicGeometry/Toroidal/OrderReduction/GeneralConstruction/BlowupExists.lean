module
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.Labelling
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.WeightedMonomialPart
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Exists
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.TorusActionLift
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.LogSmooth
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealStable
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.MonomialCentre
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.SaturationIsMonomial
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.SimpleActionAux
public import MMP.AlgebraicGeometry.Normalization.BlowupActionLiftAux
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CentreDescent.EulerDerivationAux

/-!
# Blowing up the weighted monomial part extends a labelled cobordant sequence

Let `(S, l)` be a labelled cobordant sequence on a log smooth `B`-scheme `(W, D_W, f)`, with last
stage `(X, D_X, f_X)` and torus `T` acting on it, and let `𝔞 = (L, a)` be a marked ideal on `X`
with `a ≥ 1` whose monomial saturation `ℳ(L)` is not the unit ideal and is `T`-stable. Let `μ` be
a label smaller than every label of `S`. Over an algebraically closed field of characteristic
zero, `(ℳ(L), a)` is a monomial, hence toroidal, centre on `X`, its ideals of sections are
`T`-stable, its cobordant blow-up `σ' : X' ⟶ X` exists, `X'` is log smooth and carries the lifted
action of `T × 𝔾ₘ`. So `S` followed by this blow-up, with the label `μ`, is a labelled cobordant
sequence `ρ` on `W` whose truncation is `S` and whose last centre is the weighted monomial part
`𝒲(L, a) = (ℳ(L), a)`.

## Main results

* `CobordantSequence.IsLabelling.exists_snoc_weightedMonomialPart`: `S` extended by a cobordant
  blow-up of `𝒲(L, a)` is a cobordant sequence on `W`, labelled by `Fin.snoc l μ`.

## Implementation notes

* The conclusion is stated as the extension `CobordantSequence.snoc` of `S` itself by a cobordant
  blow-up of `𝒲(L, a)`, labelled by `Fin.snoc l μ`, so the truncation of `ρ` is `S` on the nose
  and its last centre is equal to `𝒲(L, a)`, not merely equal up to sections. The data of the
  blow-up (the scheme `X'`, the blow-down `σ'`, the exceptional coordinate `s'`, the lifted action)
  and the facts recorded with it in `CobordantSequence.snoc` are existentially quantified.
* `T`-stability of an ideal `𝒥` on `X` is the equation `𝒥.comap act = 𝒥.comap pr`, as in
  `IsLogAction`.
* The ground field is algebraically closed of characteristic zero, which is what makes `ℳ(L)` a
  monomial ideal (`IsLogSmoothOver.isMonomialIdeal_monomialSaturation`).

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §7.3.4
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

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

/-- The torus of the last stage of a cobordant sequence acts on it as a log `B`-scheme. -/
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

/-- The tori `T_n = 𝔾ₘ^n` are smooth over `k`. -/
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

/-- `comap_smul_weightedSectionIdeal_eq_comap_snd` for a monoid object admitting a compatible
group structure. -/
private theorem comap_wsi_aux {S : Scheme.{u}} (G : Over S) [m : MonObj G]
    (hG : ∃ g : GrpObj G, g.toMonObj = m) [Smooth G.hom] (X : Over S) [ModObj G X]
    {K : X.left.IdealSheafData}
    (hK : K.comap (ModObj.smul (M := G) (X := X)).left = K.comap (snd G X).left)
    {d : ℕ} (hd : 0 < d) (e : ℤ) :
    (weightedSectionIdeal K d e).comap (ModObj.smul (M := G) (X := X)).left =
      (weightedSectionIdeal K d e).comap (snd G X).left := by
  obtain ⟨g, rfl⟩ := hG
  exact comap_smul_weightedSectionIdeal_eq_comap_snd G X hK hd e

/-- `IsCobordantBlowup.exists_liftedAction` for a monoid object admitting a compatible group
structure. -/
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

/-- **Blowing up the weighted monomial part extends a labelled cobordant sequence.** Let `(S, l)`
be a labelled cobordant sequence on the log smooth `B`-scheme `(W, D_W, f)`, with last stage
`(X, D_X, f_X)` and action `act` of its torus `T`, let `𝔞 = (L, a)` be a marked ideal on `X` with
`a ≥ 1` such that `ℳ(L) ≠ 𝒪_X` is `T`-stable, and let `μ` be a label smaller than every label of
`S`. Then `S` extended by a cobordant blow-up `σ' : X' ⟶ X` along the weighted monomial part
`𝒲(L, a) = (ℳ(L), a)`, with the lifted action of `T × 𝔾ₘ`, is a cobordant sequence on `W`, and
`Fin.snoc l μ` labels it. -/
@[mmp "prop_tzn1_al_general_case_blow_exists"]
public theorem CobordantSequence.IsLabelling.exists_snoc_weightedMonomialPart {k : Type u}
    [Field k] [IsAlgClosed k] [CharZero k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {l : Fin n → Label} (hS : S.IsLabelling l) (𝔞 : MarkedIdeal X)
    (hM : monomialSaturation sB fX DX 𝔞.I ≠ ⊤)
    (hT : (monomialSaturation sB fX DX 𝔞.I).comap act.smul.left =
      (monomialSaturation sB fX DX 𝔞.I).comap (snd _ (Over.mk (fX ≫ sB))).left)
    (ha : 1 ≤ 𝔞.m) (μ : Label) (hμ : ∀ i, μ < l i) :
    ∃ (hK : IsToroidalCentre sB DB fX DX (MarkedIdeal.weightedMonomialPart sB fX DX 𝔞).I
        (MarkedIdeal.weightedMonomialPart sB fX DX 𝔞).m)
      (comap_weightedSectionIdeal : ∀ e : ℤ,
        (weightedSectionIdeal (MarkedIdeal.weightedMonomialPart sB fX DX 𝔞).I
            (MarkedIdeal.weightedMonomialPart sB fX DX 𝔞).m e).comap act.smul.left =
          (weightedSectionIdeal (MarkedIdeal.weightedMonomialPart sB fX DX 𝔞).I
            (MarkedIdeal.weightedMonomialPart sB fX DX 𝔞).m e).comap
              (snd _ (Over.mk (fX ≫ sB))).left)
      (X' : Scheme.{u}) (σ' : X' ⟶ X) (s' : Γ(X', ⊤))
      (act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (n + 1)).X
        (Over.mk ((σ' ≫ fX) ≫ sB)))
      (isCobordantBlowup' : ∃ _ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (Over.mk (σ' ≫ fX ≫ sB)),
        ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
            (X := Over.mk (σ' ≫ fX ≫ sB)) =
          (lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ _) ≫ act'.smul ∧
        IsCobordantBlowup (fX ≫ sB) (MarkedIdeal.weightedMonomialPart sB fX DX 𝔞).I
          (MarkedIdeal.weightedMonomialPart sB fX DX 𝔞).m σ' s')
      (smul_comp_σ' : act'.smul.left ≫ σ' =
        ((fst _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ Over.homMk σ') ≫
          act.smul).left)
      (smul_s' : act'.smul.left.appTop s' =
        (fst _ _ ≫ snd _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
            ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
          (snd _ (Over.mk ((σ' ≫ fX) ≫ sB))).left.appTop s')
      (hX' : IsLogSmoothOver sB DB (σ' ≫ fX)
        (DX.comap σ' ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s'})).radical)
      (hact' : IsLogAction (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (n + 1)).X sB
          (σ' ≫ fX)
        (DX.comap σ' ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s'})).radical),
      (CobordantSequence.snoc S (MarkedIdeal.weightedMonomialPart sB fX DX 𝔞).I
          (MarkedIdeal.weightedMonomialPart sB fX DX 𝔞).m hK hT comap_weightedSectionIdeal
          σ' s' act' isCobordantBlowup' smul_comp_σ' smul_s' hX' hact').IsLabelling
        (Fin.snoc (α := fun _ ↦ Label) l μ) := by
  have hX := seq_isLogSmoothOver S
  have hactX := seq_isLogAction S
  have hd : 0 < 𝔞.m := ha
  have hK : IsToroidalCentre sB DB fX DX (MarkedIdeal.weightedMonomialPart sB fX DX 𝔞).I
      (MarkedIdeal.weightedMonomialPart sB fX DX 𝔞).m :=
    ((hX.isMonomialIdeal_monomialSaturation 𝔞.I).isToroidalCentre ha).1
  haveI := smooth_tor_hom (k := k) n
  have hG := Helpers_lem_tzn1_cb_simple_stabilizers.exists_grpObj_torus k n
  have hJ : ∀ e : ℤ,
      (weightedSectionIdeal (MarkedIdeal.weightedMonomialPart sB fX DX 𝔞).I
          (MarkedIdeal.weightedMonomialPart sB fX DX 𝔞).m e).comap act.smul.left =
        (weightedSectionIdeal (MarkedIdeal.weightedMonomialPart sB fX DX 𝔞).I
          (MarkedIdeal.weightedMonomialPart sB fX DX 𝔞).m e).comap
            (snd _ (Over.mk (fX ≫ sB))).left :=
    fun e => comap_wsi_aux _ hG (Over.mk (fX ≫ sB)) hT hd e
  obtain ⟨X', σ', s', instG', hσ'⟩ := IsToroidalCentre.exists_isCobordantBlowup hX hK
  obtain ⟨act', hres', smul_comp_σ', smul_s', hact'⟩ :=
    exists_lifted_aux _ hG hσ' hactX hJ
  have hX' := hσ'.isLogSmoothOver hX hK
  exact ⟨hK, hJ, X', σ', s', act', ⟨instG', hres', hσ'⟩, smul_comp_σ', smul_s', hX', hact',
    CobordantSequence.IsLabelling.snoc hS hM μ hμ⟩

end MMP

end
