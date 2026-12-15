module
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.SmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.SmoothPullback

/-!
# Cobordant sequences pull back along strict smooth morphisms

Let `(W, D_W, f)` be a log smooth `B`-scheme and `W_0 = W ← W_1 ← ⋯ ← W_n` a cobordant sequence
on it (`CobordantSequence`), with tori `T_i` acting on `W_i`, centres `J^{(i)}` and exceptional
coordinates `s_1, …, s_n`. Let `g : W♮ ⟶ W` be smooth, and give `W♮` the boundary `g⁻¹(D_W)_red`
and the structure morphism `g ≫ f`, which make it a log smooth `B`-scheme
(`IsLogSmoothOver.comp_of_smooth`). Then the fibre products `W_i ×_W W♮`, with `T_i` acting on the
first factor, the boundaries, centres and exceptional coordinates pulled back, form a cobordant
sequence on `W♮`.

## Main results

* `CobordantSequence.exists_pullback_of_smooth`: the pullback of a cobordant sequence along a
  smooth morphism `g : W♮ ⟶ W` is a cobordant sequence on `(W♮, g⁻¹(D_W)_red, g ≫ f)`, whose last
  scheme is the fibre product `W_n ×_W W♮`.

## Implementation notes

* The morphism `W_n ⟶ W` is the composite `σ_1 ∘ ⋯ ∘ σ_n` of the blow-ups of the sequence,
  obtained by recursion on the sequence.
* The fibre product is recorded by a pullback square `CategoryTheory.IsPullback` rather than
  as `Limits.pullback`, since for `n = 0` the sequence on `W♮` starts at `W♮` itself, which is
  `W ×_W W♮` only up to isomorphism.
* The action of `T_n` on `W_n ×_W W♮` "on the first factor" is the action for which the
  projection to `W_n` is equivariant and the projection to `W♮` is invariant; by the universal
  property of the fibre product these two conditions determine it.
* The boundary of `W_n ×_W W♮` is `g_n⁻¹(D_{W_n})_red`, where `g_n : W_n ×_W W♮ ⟶ W_n` is the
  projection, as in `IsLogSmoothOver.comp_of_smooth`; its structure morphism is `g_n ≫ f_n` and
  its exceptional coordinates are the `g_n^* s_i`.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal
  compactification*][wlodarczyk2020]
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- The fibre product of `G`-equivariant maps carries a `G`-action: if `Y'` is the pullback of
`a : X' ⟶ X` and `b : Y ⟶ X`, with `G` acting on `X'`, and `H` acting on `Y` and `X` through a
monoid morphism `ρ : G ⟶ H` for which `a` and `b` are equivariant, then `G` acts on `Y'`, with the
two projections equivariant. -/
private theorem exists_modObj_of_isPullback_equivariant {S : Scheme.{u}}
    {G H : Over S} [MonObj G] [MonObj H] (ρ : G ⟶ H) [IsMonHom ρ]
    {X' Y X Y' : Over S} [ModObj G X'] [ModObj H Y] [ModObj H X]
    (a : X' ⟶ X) (b : Y ⟶ X) (g' : Y' ⟶ X') (σ₁ : Y' ⟶ Y)
    (hpb : IsPullback g'.left σ₁.left a.left b.left)
    (ha : ModObj.smul (M := G) (X := X') ≫ a = (ρ ⊗ₘ a) ≫ ModObj.smul (M := H) (X := X))
    (hb : ModObj.smul (M := H) (X := Y) ≫ b = (H ◁ b) ≫ ModObj.smul (M := H) (X := X)) :
    ∃ _ : ModObj G Y',
      ModObj.smul (M := G) (X := Y') ≫ g' = (G ◁ g') ≫ ModObj.smul (M := G) (X := X') ∧
      ModObj.smul (M := G) (X := Y') ≫ σ₁ = (ρ ⊗ₘ σ₁) ≫ ModObj.smul (M := H) (X := Y) := by
  have hw' : g' ≫ a = σ₁ ≫ b := by
    ext
    exact hpb.w
  have e1 : ∀ {P Q : Over S} (u : P ⟶ Q) (c : Q ⟶ X),
      (G ◁ u) ≫ (ρ ⊗ₘ c) = (ρ ▷ P) ≫ (H ◁ (u ≫ c)) := by
    intro P Q u c
    rw [MonoidalCategory.tensorHom_def, ← Category.assoc, whisker_exchange, Category.assoc,
      ← whiskerLeft_comp]
  have e2 : ∀ {P Q : Over S} (u : P ⟶ Q) (c : Q ⟶ X),
      (ρ ⊗ₘ u) ≫ (H ◁ c) = (ρ ▷ P) ≫ (H ◁ (u ≫ c)) := by
    intro P Q u c
    rw [MonoidalCategory.tensorHom_def, Category.assoc, ← whiskerLeft_comp]
  have hw : ((G ◁ g') ≫ ModObj.smul (M := G) (X := X')).left ≫ a.left =
      ((ρ ⊗ₘ σ₁) ≫ ModObj.smul (M := H) (X := Y)).left ≫ b.left := by
    rw [← Over.comp_left, ← Over.comp_left, Category.assoc, Category.assoc, ha, hb,
      ← Category.assoc, ← Category.assoc, e1, e2, hw']
  let a' := hpb.lift ((G ◁ g') ≫ ModObj.smul (M := G) (X := X')).left
    ((ρ ⊗ₘ σ₁) ≫ ModObj.smul (M := H) (X := Y)).left hw
  have ha1 : a' ≫ g'.left = ((G ◁ g') ≫ ModObj.smul (M := G) (X := X')).left := hpb.lift_fst _ _ _
  have ha2 : a' ≫ σ₁.left = ((ρ ⊗ₘ σ₁) ≫ ModObj.smul (M := H) (X := Y)).left :=
    hpb.lift_snd _ _ _
  let sm : G ⊗ Y' ⟶ Y' := Over.homMk a' (by
    rw [← Over.w g', ← Category.assoc, ha1]
    exact Over.w ((G ◁ g') ≫ ModObj.smul (M := G) (X := X')))
  have e3 : sm ≫ g' = (G ◁ g') ≫ ModObj.smul (M := G) (X := X') := by
    ext
    simpa [sm] using ha1
  have e4 : sm ≫ σ₁ = (ρ ⊗ₘ σ₁) ≫ ModObj.smul (M := H) (X := Y) := by
    ext
    simpa [sm] using ha2
  have hext : ∀ {Z : Over S} (F F' : Z ⟶ Y'), F ≫ g' = F' ≫ g' → F ≫ σ₁ = F' ≫ σ₁ → F = F' := by
    intro Z F F' h1 h2
    ext
    apply hpb.hom_ext
    · simpa using congrArg Over.Hom.left h1
    · simpa using congrArg Over.Hom.left h2
  refine ⟨ModObj.mk sm ?_ ?_, e3, e4⟩
  · change (MonObj.one (X := G) ▷ Y') ≫ sm = (λ_ Y').hom
    apply hext
    · have h1 : (MonObj.one (X := G) ▷ X') ≫ ModObj.smul (M := G) (X := X') = (λ_ X').hom :=
        ModObj.one_smul X'
      rw [Category.assoc, e3, ← whisker_exchange_assoc, h1]
      exact leftUnitor_naturality g'
    · have h1 : (MonObj.one (X := H) ▷ Y) ≫ ModObj.smul (M := H) (X := Y) = (λ_ Y).hom :=
        ModObj.one_smul Y
      have h2 : (MonObj.one (X := G) ▷ Y') ≫ (ρ ▷ Y') = MonObj.one (X := H) ▷ Y' := by
        rw [← comp_whiskerRight, IsMonHom.one_hom]
      rw [Category.assoc, e4, MonoidalCategory.tensorHom_def]
      simp only [Category.assoc]
      rw [reassoc_of% h2, ← whisker_exchange_assoc, h1]
      exact leftUnitor_naturality σ₁
  · change (MonObj.mul (X := G) ▷ Y') ≫ sm = (α_ G G Y').hom ≫ (G ◁ sm) ≫ sm
    have h1 : (MonObj.mul (X := G) ▷ X') ≫ ModObj.smul (M := G) (X := X') =
        (α_ G G X').hom ≫ (G ◁ ModObj.smul (M := G) (X := X')) ≫ ModObj.smul (M := G) (X := X') :=
      ModObj.mul_smul X'
    have h1' : (MonObj.mul (X := H) ▷ Y) ≫ ModObj.smul (M := H) (X := Y) =
        (α_ H H Y).hom ≫ (H ◁ ModObj.smul (M := H) (X := Y)) ≫ ModObj.smul (M := H) (X := Y) :=
      ModObj.mul_smul Y
    apply hext
    · rw [Category.assoc, e3, ← whisker_exchange_assoc, h1]
      simp only [Category.assoc]
      rw [e3, ← Category.assoc (G ◁ sm), ← whiskerLeft_comp, e3, whiskerLeft_comp,
        associator_naturality_right_assoc]
      simp
    · rw [Category.assoc, e4, Category.assoc, Category.assoc, e4]
      have L : (MonObj.mul (X := G) ▷ Y') ≫ (ρ ⊗ₘ σ₁) =
          ((ρ ⊗ₘ ρ) ⊗ₘ σ₁) ≫ (MonObj.mul (X := H) ▷ Y) := by
        rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.tensorHom_id,
          MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
          IsMonHom.mul_hom, Category.id_comp, Category.comp_id]
      have R : (G ◁ sm) ≫ (ρ ⊗ₘ σ₁) = (ρ ⊗ₘ (ρ ⊗ₘ σ₁)) ≫ (H ◁ ModObj.smul (M := H) (X := Y)) := by
        rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom,
          MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
          e4, Category.comp_id, Category.id_comp]
      rw [reassoc_of% L, reassoc_of% R, ← associator_naturality_assoc, h1']

/-- Pulling back an ideal sheaf along a morphism `gY` commutes with stability under an action:
if `a₁` and `p₁` are the action and the projection upstairs, lying over the action `a` and the
projection `p` downstairs through `u`, and `I` is stable, then so is `I.comap gY`. -/
private theorem comap_comap_eq_of_comm {X Y Z Z' : Scheme.{u}} (I : X.IdealSheafData)
    (gY : Y ⟶ X) (a₁ p₁ : Z' ⟶ Y) (a p : Z ⟶ X) (u : Z' ⟶ Z)
    (ha : a₁ ≫ gY = u ≫ a) (hp : p₁ ≫ gY = u ≫ p) (h : I.comap a = I.comap p) :
    (I.comap gY).comap a₁ = (I.comap gY).comap p₁ := by
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, ha, hp,
    Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, h]

open CategoryTheory.Limits in
/-- If `D` is a reduced closed subscheme and `g` is smooth, then the scheme-theoretic preimage
`g⁻¹(D)` is already reduced, i.e. equal to its radical. -/
private theorem radical_comap_eq_comap_of_smooth' {X Y : Scheme.{u}} (I : Y.IdealSheafData)
    (g : X ⟶ Y) [Smooth g] [IsReduced I.subscheme] : (I.comap g).radical = I.comap g := by
  haveI : IsReduced (pullback g I.subschemeι) := isReduced_of_smooth (pullback.snd g I.subschemeι)
  haveI : IsReduced (I.comap g).subscheme := isReduced_of_isOpenImmersion (I.comapIso g).hom
  rw [← Scheme.IdealSheafData.vanishingIdeal_support]
  exact (Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme _ _ rfl).symm

/-- Global sections of equal composites. -/
private theorem appTop_comp_eq {A B C D : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ D) (f' : A ⟶ C)
    (g' : C ⟶ D) (h : f ≫ g = f' ≫ g') (x : Γ(D, ⊤)) :
    f.appTop (g.appTop x) = f'.appTop (g'.appTop x) := by
  have := congrArg (fun F => F.appTop x) h
  simpa only [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply] using this

private theorem lift_one_whisker_smul {S : Scheme.{u}} {Tn Gm Y Y'' : Over S} [MonObj Tn]
    [ModObj Tn Y] (σo : Y'' ⟶ Y) :
    ((lift (toUnit Gm ≫ MonObj.one (X := Tn)) (𝟙 Gm) ▷ Y'') ≫ (fst Tn Gm ⊗ₘ σo) ≫
      ModObj.smul (M := Tn) (X := Y)) = snd Gm Y'' ≫ σo := by
  have h1 : (MonObj.one (X := Tn) ▷ Y) ≫ ModObj.smul (M := Tn) (X := Y) = (λ_ Y).hom :=
    ModObj.one_smul Y
  rw [MonoidalCategory.tensorHom_def]
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, lift_fst, comp_whiskerRight_assoc, ← whisker_exchange_assoc, h1,
    leftUnitor_naturality, leftUnitor_hom, ← Category.assoc, whiskerRight_snd]

private theorem appTop_smul_pullback {S : Scheme.{u}} {G' Y'' X'' : Over S} [MonObj G']
    [ModObj G' Y''] [ModObj G' X''] (g'o : Y'' ⟶ X'')
    (e3 : ModObj.smul (M := G') (X := Y'') ≫ g'o = (G' ◁ g'o) ≫ ModObj.smul (M := G') (X := X''))
    (c : Γ(G'.left, ⊤)) (s' : Γ(X''.left, ⊤))
    (h : (ModObj.smul (M := G') (X := X'')).left.appTop s' =
      (fst G' X'').left.appTop c * (snd G' X'').left.appTop s') :
    (ModObj.smul (M := G') (X := Y'')).left.appTop (g'o.left.appTop s') =
      (fst G' Y'').left.appTop c * (snd G' Y'').left.appTop (g'o.left.appTop s') := by
  have hf := congrArg (fun F : G' ⊗ Y'' ⟶ G' => F.left.appTop c) (whiskerLeft_fst G' g'o)
  have hs := congrArg (fun F : G' ⊗ Y'' ⟶ X'' => F.left.appTop s') (whiskerLeft_snd G' g'o)
  have h3 := congrArg (fun F : G' ⊗ Y'' ⟶ X'' => F.left.appTop s') e3
  simp only [Over.comp_left, Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply] at hf hs h3
  rw [h3, h, map_mul, hf, hs]

private theorem smul_eq_restrict_aux {S : Scheme.{u}} {Tn Gm X'' Y Y'' : Over S} [MonObj Tn]
    [MonObj Gm] (iX : ModObj (Tn ⊗ Gm) X'') [iY : ModObj Tn Y] (iY'' : ModObj (Tn ⊗ Gm) Y'')
    (iGX : ModObj Gm X'') (iGY : ModObj Gm Y'') (g'o : Y'' ⟶ X'') (σo : Y'' ⟶ Y)
    (hext : ∀ {Z : Over S} (F F' : Z ⟶ Y''), F ≫ g'o = F' ≫ g'o → F ≫ σo = F' ≫ σo → F = F')
    (e3 : iY''.smul ≫ g'o = ((Tn ⊗ Gm) ◁ g'o) ≫ iX.smul)
    (e4 : iY''.smul ≫ σo = (fst Tn Gm ⊗ₘ σo) ≫ iY.smul)
    (hh : iGY.smul ≫ g'o = (Gm ◁ g'o) ≫ iGX.smul)
    (hG : iGX.smul = (lift (toUnit Gm ≫ MonObj.one (X := Tn)) (𝟙 Gm) ▷ X'') ≫ iX.smul)
    (hinv : iGY.smul ≫ σo = snd Gm Y'' ≫ σo) :
    iGY.smul = (lift (toUnit Gm ≫ MonObj.one (X := Tn)) (𝟙 Gm) ▷ Y'') ≫ iY''.smul := by
  apply hext
  · rw [hh, hG, Category.assoc, e3, whisker_exchange_assoc]
  · rw [hinv, Category.assoc, e4]
    exact (lift_one_whisker_smul σo).symm

/-- The torus `T_n = 𝔾ₘⁿ` of the `n`-th stage of a cobordant sequence. -/
private noncomputable abbrev torus (k : Type u) [Field k] (n : ℕ) : Mon (Over (Spec (.of k))) :=
  Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
    (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n

/-- The composite `σ_1 ∘ ⋯ ∘ σ_n : W_n ⟶ W` of the blow-ups of a cobordant sequence. -/
private noncomputable def seqHom {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (torus k n).X (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) : X ⟶ W :=
  CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
      (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S

/-- The pullback of a cobordant sequence, with the structure morphism, the boundary and the
exceptional coordinates of its last scheme left as variables identified by equations (so that the
induction step can use the form given by the constructor `snoc`). -/
private theorem exists_pullback_aux {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (torus k n).X (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s)
    {W₁ : Scheme.{u}} (g : W₁ ⟶ W) [Smooth g] :
    ∃ (Y : Scheme.{u}) (gY : Y ⟶ X) (π₁ : Y ⟶ W₁) (c : Y ⟶ B) (hc : gY ≫ fX = c)
      (DY : Y.IdealSheafData) (sY : Fin n → Γ(Y, ⊤))
      (act₁ : ModObj (torus k n).X (Over.mk (c ≫ sB))),
      IsPullback gY π₁ (seqHom S) g ∧
      act₁.smul.left ≫ gY = (_ ◁ Over.homMk (V := Over.mk (fX ≫ sB)) gY (by simp [← hc]) ≫
        act.smul).left ∧
      act₁.smul.left ≫ π₁ = (snd _ (Over.mk (c ≫ sB))).left ≫ π₁ ∧
      DY = (DX.comap gY).radical ∧ sY = (fun j ↦ gY.appTop (s j)) ∧
      Nonempty (CobordantSequence sB DB (g ≫ f) (DW.comap g).radical n Y c DY act₁ sY) := by
  induction S with
  | nil hW =>
    refine ⟨W₁, g, 𝟙 W₁, g ≫ f, rfl, (DW.comap g).radical, Fin.elim0,
      ModObj.instTensorUnit _, ?_, ?_, ?_, rfl, ?_, ⟨CobordantSequence.nil
        (IsLogSmoothOver.comp_of_smooth hW g)⟩⟩
    · have e : seqHom (CobordantSequence.nil hW) = 𝟙 W := rfl
      rw [e]
      exact IsPullback.of_vert_isIso (CommSq.mk (by simp))
    · simp [ModObj.instTensorUnit]
    · simp [ModObj.instTensorUnit]
    · funext j; exact j.elim0
  | @snoc n X fX DX act s₀ S K d hK comap_K comap_wsi X' σ s' act' isCB smul_comp_σ smul_s
      hX' hact' ih =>
    obtain ⟨Y, gY, π₁, c, hc, DY, sY, act₁, hpb, h1, h2, hDY, hsY, ⟨S₁⟩⟩ := ih
    subst hc hDY hsY
    obtain ⟨instG, hsmulG, hσ⟩ := isCB
    haveI : Smooth gY := MorphismProperty.of_isPullback (P := @Smooth) hpb.flip inferInstance
    obtain ⟨Y', g', σ₁, hpb'⟩ : ∃ (Y' : Scheme.{u}) (g' : Y' ⟶ X') (σ₁ : Y' ⟶ Y),
        IsPullback g' σ₁ σ gY := ⟨_, _, _, IsPullback.of_hasPullback σ gY⟩
    haveI : Smooth g' := MorphismProperty.of_isPullback (P := @Smooth) hpb'.flip inferInstance
    have hw : g' ≫ σ = σ₁ ≫ gY := hpb'.w
    obtain ⟨inst₁, hh₁, hCB₁, hbd⟩ :=
      IsCobordantBlowup.of_isPullback_of_smooth (DW := DX) hK.pos hσ gY hpb'
    let a : Over.mk ((σ ≫ fX) ≫ sB) ⟶ Over.mk (fX ≫ sB) := Over.homMk σ (by simp)
    let b : Over.mk ((gY ≫ fX) ≫ sB) ⟶ Over.mk (fX ≫ sB) := Over.homMk gY (by simp)
    let g'o : Over.mk ((σ₁ ≫ gY ≫ fX) ≫ sB) ⟶ Over.mk ((σ ≫ fX) ≫ sB) :=
      Over.homMk g' (by simp [reassoc_of% hw])
    let σo : Over.mk ((σ₁ ≫ gY ≫ fX) ≫ sB) ⟶ Over.mk ((gY ≫ fX) ≫ sB) :=
      Over.homMk σ₁ (by simp)
    have ha : ModObj.smul (M := (torus k (n + 1)).X) (X := Over.mk ((σ ≫ fX) ≫ sB)) ≫ a =
        (fst (torus k n).X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ a) ≫
          ModObj.smul (M := (torus k n).X) (X := Over.mk (fX ≫ sB)) := by
      ext
      exact smul_comp_σ
    have hb : ModObj.smul (M := (torus k n).X) (X := Over.mk ((gY ≫ fX) ≫ sB)) ≫ b =
        ((torus k n).X ◁ b) ≫ ModObj.smul (M := (torus k n).X) (X := Over.mk (fX ≫ sB)) := by
      ext
      exact h1
    obtain ⟨act'', e3, e4⟩ := exists_modObj_of_isPullback_equivariant
      (fst (torus k n).X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) a b g'o σo
      (by simpa [g'o, σo, a, b] using hpb') ha hb
    have hc' : g' ≫ σ ≫ fX = σ₁ ≫ gY ≫ fX := by rw [← Category.assoc, hw, Category.assoc]
    have e3l := congrArg Over.Hom.left e3
    have e4l := congrArg Over.Hom.left e4
    have hK₁ := hK.comap_of_smooth gY
    have comapK₁ : (K.comap gY).comap
        (ModObj.smul (M := (torus k n).X) (X := Over.mk ((gY ≫ fX) ≫ sB))).left =
        (K.comap gY).comap (snd (torus k n).X (Over.mk ((gY ≫ fX) ≫ sB))).left := by
      refine comap_comap_eq_of_comm K gY _ _ _ _ ((torus k n).X ◁ b).left h1 ?_ comap_K
      exact (congrArg Over.Hom.left (whiskerLeft_snd (torus k n).X b)).symm
    have comapW₁ : ∀ e : ℤ, (weightedSectionIdeal (K.comap gY) d e).comap
        (ModObj.smul (M := (torus k n).X) (X := Over.mk ((gY ≫ fX) ≫ sB))).left =
        (weightedSectionIdeal (K.comap gY) d e).comap
          (snd (torus k n).X (Over.mk ((gY ≫ fX) ≫ sB))).left := by
      intro e
      rw [weightedSectionIdeal_comap_of_smooth gY K hK.pos e]
      refine comap_comap_eq_of_comm _ gY _ _ _ _ ((torus k n).X ◁ b).left h1 ?_ (comap_wsi e)
      exact (congrArg Over.Hom.left (whiskerLeft_snd (torus k n).X b)).symm
    have hsm : ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := Over.mk (σ₁ ≫ (gY ≫ fX) ≫ sB)) =
        (lift (toUnit ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ≫ MonObj.one)
          (𝟙 ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) ▷ _) ≫
          ModObj.smul (M := (torus k (n + 1)).X) (X := Over.mk ((σ₁ ≫ gY ≫ fX) ≫ sB)) := by
      have hext : ∀ {Z : Over (Spec (.of k))} (F F' : Z ⟶ Over.mk ((σ₁ ≫ gY ≫ fX) ≫ sB)),
          F ≫ g'o = F' ≫ g'o → F ≫ σo = F' ≫ σo → F = F' := by
        intro Z F F' hF hF'
        ext
        exact hpb'.hom_ext (congrArg Over.Hom.left hF) (congrArg Over.Hom.left hF')
      exact smul_eq_restrict_aux (Tn := (torus k n).X)
        (Gm := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) act' act'' instG inst₁ g'o σo hext
        e3 e4 (by ext; exact hh₁) hsmulG (by ext; exact hCB₁.smul_comp)
    have hs'' : (ModObj.smul (M := (torus k (n + 1)).X)
          (X := Over.mk ((σ₁ ≫ gY ≫ fX) ≫ sB))).left.appTop (g'.appTop s') =
        (fst (torus k (n + 1)).X (Over.mk ((σ₁ ≫ gY ≫ fX) ≫ sB)) ≫
          snd (torus k n).X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
            ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
          (snd (torus k (n + 1)).X (Over.mk ((σ₁ ≫ gY ≫ fX) ≫ sB))).left.appTop (g'.appTop s') := by
      exact appTop_smul_pullback (G' := (torus k (n + 1)).X)
        (Y'' := Over.mk ((σ₁ ≫ gY ≫ fX) ≫ sB)) (X'' := Over.mk ((σ ≫ fX) ≫ sB)) g'o e3
        ((snd (torus k n).X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1)))) s'
        smul_s
    have hX'' : IsLogSmoothOver sB DB (σ₁ ≫ gY ≫ fX)
        (((DX.comap gY).radical.comap σ₁ ⊓
          Scheme.IdealSheafData.ofIdealTop (Ideal.span {g'.appTop s'})).radical) := by
      rw [hbd, ← hc']
      exact hX'.comp_of_smooth g'
    have hact'' : IsLogAction (torus k (n + 1)).X sB (σ₁ ≫ gY ≫ fX)
        (((DX.comap gY).radical.comap σ₁ ⊓
          Scheme.IdealSheafData.ofIdealTop (Ideal.span {g'.appTop s'})).radical) := by
      haveI : IsReduced (DX.comap σ ⊓
          Scheme.IdealSheafData.ofIdealTop (Ideal.span {s'})).radical.subscheme := hX'.isReduced
      have hD : ((DX.comap gY).radical.comap σ₁ ⊓
          Scheme.IdealSheafData.ofIdealTop (Ideal.span {g'.appTop s'})).radical =
          (DX.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s'})).radical.comap g' := by
        rw [hbd]
        exact radical_comap_eq_comap_of_smooth' _ g'
      have hsn : ((torus k (n + 1)).X ◁ g'o).left ≫
          (snd (torus k (n + 1)).X (Over.mk ((σ ≫ fX) ≫ sB))).left =
          (snd (torus k (n + 1)).X (Over.mk ((σ₁ ≫ gY ≫ fX) ≫ sB))).left ≫ g' :=
        congrArg Over.Hom.left (whiskerLeft_snd _ g'o)
      have e3l' : (ModObj.smul (M := (torus k (n + 1)).X)
          (X := Over.mk ((σ₁ ≫ gY ≫ fX) ≫ sB))).left ≫ g' =
          ((torus k (n + 1)).X ◁ g'o).left ≫
            (ModObj.smul (M := (torus k (n + 1)).X) (X := Over.mk ((σ ≫ fX) ≫ sB))).left := e3l
      refine ⟨?_, ?_⟩
      · have h : (ModObj.smul (M := (torus k (n + 1)).X)
            (X := Over.mk ((σ₁ ≫ gY ≫ fX) ≫ sB))).left ≫ (g' ≫ σ ≫ fX) =
            (snd (torus k (n + 1)).X (Over.mk ((σ₁ ≫ gY ≫ fX) ≫ sB))).left ≫ (g' ≫ σ ≫ fX) := by
          rw [reassoc_of% e3l', hact'.smul_comp, reassoc_of% hsn]
        rwa [hc'] at h
      · rw [hD]
        exact comap_comap_eq_of_comm _ g' _ _ _ _ ((torus k (n + 1)).X ◁ g'o).left e3l' hsn.symm
          hact'.comap_eq
    have seq := CobordantSequence.snoc S₁ (K.comap gY) d hK₁ comapK₁ comapW₁ σ₁ (g'.appTop s')
      act'' ⟨inst₁, hsm, hCB₁⟩ e4l hs'' hX'' hact''
    refine ⟨Y', g', σ₁ ≫ π₁, σ₁ ≫ gY ≫ fX, hc', _, _, act'', ?_, ?_, ?_, hbd, ?_, ⟨seq⟩⟩
    · exact (IsPullback.paste_horiz hpb'.flip hpb.flip).flip
    · exact e3l
    · have hts : (fst (torus k n).X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ σo).left ≫
          (snd (torus k n).X (Over.mk ((gY ≫ fX) ≫ sB))).left =
          (snd (torus k (n + 1)).X (Over.mk ((σ₁ ≫ gY ≫ fX) ≫ sB))).left ≫ σ₁ :=
        congrArg Over.Hom.left
          (tensorHom_snd (fst (torus k n).X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) σo)
      have e4l' : (ModObj.smul (M := (torus k (n + 1)).X)
          (X := Over.mk ((σ₁ ≫ gY ≫ fX) ≫ sB))).left ≫ σ₁ =
          (fst (torus k n).X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ σo).left ≫
            (ModObj.smul (M := (torus k n).X) (X := Over.mk ((gY ≫ fX) ≫ sB))).left := e4l
      rw [reassoc_of% e4l', h2, reassoc_of% hts]
    · funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp
      · simp only [Fin.snoc_castSucc]
        exact appTop_comp_eq σ₁ gY g' σ hw.symm (s₀ i)

/-- **Cobordant sequences pull back along strict smooth morphisms.** Let `S` be a cobordant
sequence of length `n` on `(W, D_W, f)` ending at `W_n = X`, with the action `act` of `T_n` and
exceptional coordinates `s`, and let `π : X ⟶ W` be the composite of its blow-ups. If
`g : W♮ ⟶ W` is smooth, there is a cobordant sequence of length `n` on
`(W♮, g⁻¹(D_W)_red, g ≫ f)` ending at a fibre product `Y = X ×_W W♮` (with projections
`g_n : Y ⟶ X` and `π♮ : Y ⟶ W♮`), with `T_n` acting on the first factor, boundary
`g_n⁻¹(D_X)_red`, structure morphism `g_n ≫ f_X` and exceptional coordinates `g_n^* s`. -/
@[mmp "lem_tzn1_cb_sequence_pullback"]
public theorem CobordantSequence.exists_pullback_of_smooth {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s)
    {W₁ : Scheme.{u}} (g : W₁ ⟶ W) [Smooth g] :
    let π : X ⟶ W := CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
      (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S
    ∃ (Y : Scheme.{u}) (gY : Y ⟶ X) (π₁ : Y ⟶ W₁)
      (act₁ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
        (Over.mk ((gY ≫ fX) ≫ sB))),
      IsPullback gY π₁ π g ∧
      act₁.smul.left ≫ gY = (_ ◁ Over.homMk gY ≫ act.smul).left ∧
      act₁.smul.left ≫ π₁ = (snd _ (Over.mk ((gY ≫ fX) ≫ sB))).left ≫ π₁ ∧
      Nonempty (CobordantSequence sB DB (g ≫ f) (DW.comap g).radical n Y (gY ≫ fX)
        (DX.comap gY).radical act₁ (fun j ↦ gY.appTop (s j))) := by
  intro π
  obtain ⟨Y, gY, π₁, c, hc, DY, sY, act₁, hpb, h1, h2, hDY, hsY, ⟨S₁⟩⟩ :=
    exists_pullback_aux S g
  subst hc hDY hsY
  exact ⟨Y, gY, π₁, act₁, hpb, h1, h2, ⟨S₁⟩⟩

end MMP

end
