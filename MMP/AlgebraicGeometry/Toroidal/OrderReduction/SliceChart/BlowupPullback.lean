module
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.SmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.SmoothPullback
public import MMP.AlgebraicGeometry.Normalization.BlowupActionLiftAux

/-!
# Pulling a cobordant blow-up back along a slice chart

Let a smooth group `k`-scheme `T'` act on the `k`-scheme `W`, a `B`-scheme through `f` with
boundary `D_W`. Let `J = K^{1/d}` be a centre on `W` (`IsToroidalCentre`) with `K` and all the
ideals of sections `J_e` (`weightedSectionIdeal`) `T'`-stable, let `σ : W⁺ → W` be the cobordant
blow-up of `W` along `J` (`IsCobordantBlowup`) with exceptional coordinate `s` and the lifted
action of `T' × 𝔾ₘ`, and let `ρ : T' × S → W` be a slice chart (`SliceChart`). Give `T' × S` the
boundary `T' × D_S`, the morphism `f_S ∘ pr_S` and the action of `T'` by translation on the first
factor, and let `P = W⁺ ×_W (T' × S)`, with projections `σ_P : P → T' × S` and `ρ⁺ : P → W⁺`.

Then `T' × S` is a log smooth `B`-scheme on which translation is an action, `(ρ^* K, d)` is a
centre on it with `ρ^* K` and all `J_e(ρ^* K, d)` stable under translation, `σ_P` is the cobordant
blow-up of `T' × S` along `(ρ^* K)^{1/d}` with exceptional coordinate `ρ⁺^* s`, and `P` carries the
lifted action of `T' × 𝔾ₘ`, an action on the log `B`-scheme `P`, for which `ρ⁺` is equivariant.
Moreover `D_P = ρ⁺⁻¹(D_{W⁺})`, `ρ⁺` is étale, `f ∘ σ ∘ ρ⁺ = f_S ∘ pr_S ∘ σ_P`, and `ρ⁺` is
surjective if `ρ` is.

## Main results

* `SliceChart.exists_cobordantBlowup_pullback`: the pull-back of a cobordant blow-up with its
  lifted action along a slice chart is the cobordant blow-up of `T' × S`, with its lifted action.

## Implementation notes

* As in `SliceChart`, the product `T' × S` is the tensor product `G ⊗ S` in `Over (Spec k)`, `pr_S`
  is `CartesianMonoidalCategory.snd`, and translation is the morphism
  `(α_ G G S).inv ≫ μ ▷ S : G ⊗ (G ⊗ S) ⟶ G ⊗ S`. Mathlib has no `ModObj` structure for
  translation, so the statements that translation is an action on the log `B`-scheme `T' × S` and
  that `ρ^* K` and the `J_e(ρ^* K, d)` are stable are written as the equations of `IsLogAction` for
  this morphism and the projection `snd G (G ⊗ S)`.
* As in `CobordantSequence`, the lifted action of `T' × 𝔾ₘ` on a cobordant blow-up is recorded by
  the properties that determine it: its restriction to `𝔾ₘ = {1} × 𝔾ₘ` is the action of the
  blow-up, the projection is equivariant for `T' × 𝔾ₘ → T'`, and `a^*(s) = λ⁻¹ · pr^*(s)`. These
  are hypotheses for `W⁺` and conclusions for `P`; the `𝔾ₘ`-equivariance of `ρ⁺` for the actions of
  the blow-ups follows from its `T' × 𝔾ₘ`-equivariance and the restriction identities.
* The fibre product is any pullback square (`CategoryTheory.IsPullback`); the boundaries of
  cobordant blow-ups are given by the formula `(σ⁻¹(D) ∪ V(s))_red` of `IsCobordantBlowup`, and
  `D_P = ρ⁺⁻¹(D_{W⁺})` is an equality of scheme-theoretic preimages.
* The acting object is a smooth group object `G` of `Over (Spec k)`, more generally than a torus.
  Neither the log smoothness of `W` nor that the action of `G` on `W` is an action on the log
  `B`-scheme `W` is needed: the slice `S` is log smooth by definition of a slice chart.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*],
  arXiv:2007.13846
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

section Helpers

/-- Translation on the first factor, as an action of the monoid object `G` on `G ⊗ X`. -/
@[instance_reducible]
private noncomputable def translationModObj {S : Scheme.{u}} (G X : Over S) [MonObj G] :
    ModObj G (G ⊗ X) where
  smul := (α_ G G X).inv ≫ MonObj.mul ▷ X
  one_smul := by
    change (MonObj.one (X := G) ▷ (G ⊗ X)) ≫ (α_ G G X).inv ≫ MonObj.mul ▷ X = (λ_ (G ⊗ X)).hom
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.one_mul]
    simp
  mul_smul := by
    change (MonObj.mul (X := G) ▷ (G ⊗ X)) ≫ (α_ G G X).inv ≫ MonObj.mul ▷ X =
      (α_ G G (G ⊗ X)).hom ≫ (G ◁ ((α_ G G X).inv ≫ MonObj.mul ▷ X)) ≫
        (α_ G G X).inv ≫ MonObj.mul ▷ X
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.mul_assoc]
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    simp [pentagon_inv, pentagon_inv_assoc]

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

/-- The subscheme of a radical ideal sheaf is reduced. -/
private theorem isReduced_subscheme_radical {X : Scheme.{u}} (I : X.IdealSheafData) :
    IsReduced I.radical.subscheme := by
  have e : I.radical = Scheme.IdealSheafData.vanishingIdeal I.support :=
    (Scheme.IdealSheafData.vanishingIdeal_support (I := I)).symm
  rw [e]
  exact Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _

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

private theorem smooth_laurent (k : Type u) [Field k] : Algebra.Smooth k k[T;T⁻¹] := by
  haveI : Algebra.Smooth k (MvPolynomial PUnit.{u+1} k) := inferInstance
  haveI : Algebra.Smooth k (Polynomial k) :=
    Algebra.Smooth.of_equiv (MvPolynomial.pUnitAlgEquiv k)
  haveI : IsLocalization.Away (Polynomial.X : Polynomial k) k[T;T⁻¹] := inferInstance
  haveI : Algebra.Smooth (Polynomial k) k[T;T⁻¹] :=
    Algebra.Smooth.of_isLocalization_Away (Polynomial.X : Polynomial k)
  haveI : IsScalarTower k (Polynomial k) k[T;T⁻¹] := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    simp
  exact Algebra.Smooth.comp k (Polynomial k) k[T;T⁻¹]

private lemma smooth_Gm {k : Type u} [Field k] :
    Smooth ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom := by
  haveI := smooth_laurent k
  show Smooth (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])))
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact (RingHom.smooth_algebraMap (R := k) (S := k[T;T⁻¹])).2 this

private lemma smooth_tensor_hom {S : Scheme.{u}} (A B : Over S) [Smooth A.hom] [Smooth B.hom] :
    Smooth (A ⊗ B).hom := by
  have : (A ⊗ B).hom = (fst A B).left ≫ A.hom := (Over.w (fst A B)).symm
  rw [this, Over.fst_left]
  infer_instance

private lemma smooth_snd_asOver {S : Scheme.{u}} (X : Over S) (G : Over S) [Smooth G.hom] :
    Smooth (snd G X).left := by
  rw [Over.snd_left]
  infer_instance

private lemma smooth_smul {S : Scheme.{u}} (H X : Over S) [GrpObj H] [Smooth H.hom]
    [ModObj H X] : Smooth (ModObj.smul (M := H) (X := X)).left := by
  haveI := smooth_snd_asOver X H
  haveI := Helpers_lem_tzn1_qt_normalized_blowup_action.isIso_lift_fst_smul_aux H X
  have h : (ModObj.smul (M := H) (X := X)) =
      CartesianMonoidalCategory.lift (fst H X) (ModObj.smul (M := H) (X := X)) ≫ snd H X := by
    simp
  rw [h, Over.comp_left]
  haveI : IsIso (CartesianMonoidalCategory.lift (fst H X)
    (ModObj.smul (M := H) (X := X))).left := inferInstance
  infer_instance

private theorem mem_support_comap_iff {X Y : Scheme.{u}} (I : Y.IdealSheafData) (h : X ⟶ Y)
    (x : X) : x ∈ (I.comap h).support ↔ h x ∈ I.support := by
  rw [Scheme.IdealSheafData.support_comap]
  rfl

private theorem mem_support_inf_iff' {X : Scheme.{u}} (I J : X.IdealSheafData) (x : X) :
    x ∈ (I ⊓ J).support ↔ x ∈ I.support ∨ x ∈ J.support := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  have h1 := fun K : X.IdealSheafData =>
    Scheme.IdealSheafData.mem_support_iff_of_mem (I := K) (U := ⟨U, hU⟩) hxU
  rw [h1, h1, h1, Scheme.IdealSheafData.ideal_inf]
  have := Scheme.zeroLocus_inf X (I.ideal ⟨U, hU⟩) (J.ideal ⟨U, hU⟩)
  rw [← Set.mem_union, ← this]
  rfl

private theorem comap_boundary_eq {Y W' W : Scheme.{u}} (σ : W' ⟶ W) (s : Γ(W', ⊤))
    (DW : W.IdealSheafData) (h₁ h₂ : Y ⟶ W') [Smooth h₁] [Smooth h₂]
    (hD : ∀ x : Y, σ (h₁ x) ∈ DW.support ↔ σ (h₂ x) ∈ DW.support)
    (u : Γ(Y, ⊤)) (hu : IsUnit u) (hs : h₁.appTop s = u * h₂.appTop s) :
    (DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical.comap h₁ =
      (DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical.comap h₂ := by
  set A := DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s}) with hA
  have key : ∀ (h : Y ⟶ W') [Smooth h], A.radical.comap h =
      Scheme.IdealSheafData.vanishingIdeal (⟨h.base ⁻¹' (A.support : Set W'),
        A.support.isClosed.preimage h.continuous⟩ : TopologicalSpace.Closeds Y) := by
    intro h _
    rw [← Scheme.IdealSheafData.vanishingIdeal_support (I := A)]
    exact Helpers_lem_tsr_res2_chart_boundary_ideal.comap_vanishingIdeal_of_smooth h _ _ rfl
  rw [key h₁, key h₂]
  congr 1
  apply TopologicalSpace.Closeds.ext
  ext x
  have mc : ∀ (x : W'), x ∈ (DW.comap σ).support ↔ σ x ∈ DW.support := by
    intro x
    rw [Scheme.IdealSheafData.support_comap]
    rfl
  have zl : ∀ (h : Y ⟶ W') (x : Y), h x ∈ (Scheme.IdealSheafData.ofIdealTop
      (Ideal.span {s})).support ↔ x ∈ Y.zeroLocus (U := ⊤) ({h.appTop s} : Set Γ(Y, ⊤)) := by
    intro h x
    rw [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_ofIdealTop, Scheme.zeroLocus_span,
      ← Set.mem_preimage, Scheme.preimage_zeroLocus, Set.image_singleton]
    exact Iff.rfl
  have hz : Y.zeroLocus (U := ⊤) ({h₁.appTop s} : Set Γ(Y, ⊤)) =
      Y.zeroLocus (U := ⊤) ({h₂.appTop s} : Set Γ(Y, ⊤)) := by
    rw [hs, ← Scheme.zeroLocus_span Y ({u * h₂.appTop s} : Set Γ(Y, ⊤)),
      ← Scheme.zeroLocus_span Y ({h₂.appTop s} : Set Γ(Y, ⊤)),
      Ideal.span_singleton_mul_left_unit hu]
  show h₁ x ∈ (A.support : Set W') ↔ h₂ x ∈ (A.support : Set W')
  rw [SetLike.mem_coe, SetLike.mem_coe, hA, mem_support_inf_iff', mem_support_inf_iff', mc, mc,
    zl, zl, hD x, hz]

/-- The multiplicative group `𝔾ₘ` over `k`. -/
private noncomputable abbrev Gm (k : Type u) [Field k] : Over (Spec (.of k)) :=
  (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))

/-- The base change of a cobordant blow-up along a smooth morphism, with the structure morphism of
the base change given by an equation. -/
private theorem blowup_transport {k : Type u} [Field k] {B W W' W₁ P : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {f : W ⟶ B} {DW : W.IdealSheafData}
    {K : W.IdealSheafData} {d : ℕ} (hd : 0 < d) {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj (Gm k) (Over.mk (σ ≫ f ≫ sB))]
    (hσ : IsCobordantBlowup (f ≫ sB) K d σ s) (g : W₁ ⟶ W) [Smooth g]
    {g' : P ⟶ W'} {σ₁ : P ⟶ W₁} (hpb : IsPullback g' σ₁ σ g) {c : W₁ ⟶ B} (hc : g ≫ f = c) :
    ∃ _ : ModObj (Gm k) (Over.mk (σ₁ ≫ c ≫ sB)),
      (ModObj.smul (M := Gm k) (X := Over.mk (σ₁ ≫ c ≫ sB))).left ≫ g' =
        ((_ ◁ Over.homMk (V := Over.mk (σ ≫ f ≫ sB)) g'
            (by rw [← hc]; simp [reassoc_of% hpb.w])) ≫
          ModObj.smul (M := Gm k) (X := Over.mk (σ ≫ f ≫ sB))).left ∧
      IsCobordantBlowup (c ≫ sB) (K.comap g) d σ₁ (g'.appTop s) ∧
      ((DW.comap g).radical.comap σ₁ ⊓
          Scheme.IdealSheafData.ofIdealTop (Ideal.span {g'.appTop s})).radical =
        ((DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical.comap
          g').radical := by
  subst hc
  exact IsCobordantBlowup.of_isPullback_of_smooth hd hσ g hpb

end Helpers

/-- **Pulling a cobordant blow-up back along a slice chart.** Let a smooth group `k`-scheme `G` act
on `W`, let `σ : W⁺ ⟶ W` be the cobordant blow-up of `W` along the centre `K^{1/d}`, with `K` and
all `J_e` `G`-stable, exceptional coordinate `s` and lifted action `act'` of `G × 𝔾ₘ`, and let
`ρ : G × S ⟶ W` be a slice chart. For a pullback square `ρ⁺ : P ⟶ W⁺`, `σP : P ⟶ G × S` of `σ`
along `ρ`: `G × S` with boundary `G × D_S` and morphism `f_S ∘ pr_S` is log smooth, translation is
an action on it, `(ρ^* K, d)` is a centre on it with `ρ^* K` and all `J_e(ρ^* K, d)`
translation-stable, `σP` is its cobordant blow-up along `(ρ^* K)^{1/d}` with exceptional
coordinate `ρ⁺^* s`, and `P` has the lifted action of `G × 𝔾ₘ`, an action on the log `B`-scheme
`P`, for which `ρ⁺` is equivariant; moreover `D_P = ρ⁺⁻¹(D_{W⁺})`, `ρ⁺` is étale,
`f ∘ σ ∘ ρ⁺ = f_S ∘ pr_S ∘ σP`, and `ρ⁺` is surjective if `ρ` is. -/
@[mmp "lem_tzn1_al_slices_exist_pullback"]
public theorem SliceChart.exists_cobordantBlowup_pullback {k : Type u} [Field k]
    {B W W' P : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (G : Over (Spec (.of k))) [GrpObj G] [Smooth G.hom]
    [ModObj G (Over.mk (f ≫ sB))] {K : W.IdealSheafData} {d : ℕ}
    (hK : IsToroidalCentre sB DB f DW K d)
    (comap_K : K.comap (ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left =
      K.comap (snd G (Over.mk (f ≫ sB))).left)
    (comap_weightedSectionIdeal : ∀ e : ℤ,
      (weightedSectionIdeal K d e).comap (ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left =
        (weightedSectionIdeal K d e).comap (snd G (Over.mk (f ≫ sB))).left)
    {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]
    (hσ : IsCobordantBlowup (f ≫ sB) K d σ s)
    (act' : ModObj (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk ((σ ≫ f) ≫ sB)))
    (restrict_smul : ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (X := Over.mk (σ ≫ f ≫ sB)) = (lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ _) ≫ act'.smul)
    (smul_comp_σ : act'.smul.left ≫ σ =
      ((fst G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ
        Over.homMk (U := Over.mk ((σ ≫ f) ≫ sB)) (V := Over.mk (f ≫ sB)) σ) ≫
        ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left)
    (smul_s : act'.smul.left.appTop s =
      (fst _ _ ≫ snd G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd _ (Over.mk ((σ ≫ f) ≫ sB))).left.appTop s)
    (ρ : SliceChart G sB DB f DW) {ρ' : P ⟶ W'} {σP : P ⟶ (G ⊗ Over.mk (ρ.fS ≫ sB)).left}
    (hpb : IsPullback ρ' σP σ ρ.ρ.left) :
    ∃ (_ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Over.mk (σP ≫ ((snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS) ≫ sB)))
      (actP : ModObj (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Over.mk ((σP ≫ (snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS) ≫ sB))),
      -- `G × S`, with boundary `G × D_S` and morphism `f_S ∘ pr_S`, is a log smooth `B`-scheme
      IsLogSmoothOver sB DB ((snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS)
        (ρ.DS.comap (snd G (Over.mk (ρ.fS ≫ sB))).left) ∧
      -- translation is an action on the log `B`-scheme `G × S`
      ((α_ G G (Over.mk (ρ.fS ≫ sB))).inv ≫ MonObj.mul ▷ Over.mk (ρ.fS ≫ sB)).left ≫
          (snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS =
        (snd G (G ⊗ Over.mk (ρ.fS ≫ sB))).left ≫ (snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS ∧
      (ρ.DS.comap (snd G (Over.mk (ρ.fS ≫ sB))).left).comap
          ((α_ G G (Over.mk (ρ.fS ≫ sB))).inv ≫ MonObj.mul ▷ Over.mk (ρ.fS ≫ sB)).left =
        (ρ.DS.comap (snd G (Over.mk (ρ.fS ≫ sB))).left).comap
          (snd G (G ⊗ Over.mk (ρ.fS ≫ sB))).left ∧
      -- `(ρ^* K, d)` is a centre on `G × S`, with `ρ^* K` and all `J_e(ρ^* K, d)` stable
      IsToroidalCentre sB DB ((snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS)
        (ρ.DS.comap (snd G (Over.mk (ρ.fS ≫ sB))).left) (K.comap ρ.ρ.left) d ∧
      (K.comap ρ.ρ.left).comap
          ((α_ G G (Over.mk (ρ.fS ≫ sB))).inv ≫ MonObj.mul ▷ Over.mk (ρ.fS ≫ sB)).left =
        (K.comap ρ.ρ.left).comap (snd G (G ⊗ Over.mk (ρ.fS ≫ sB))).left ∧
      (∀ e : ℤ, (weightedSectionIdeal (K.comap ρ.ρ.left) d e).comap
          ((α_ G G (Over.mk (ρ.fS ≫ sB))).inv ≫ MonObj.mul ▷ Over.mk (ρ.fS ≫ sB)).left =
        (weightedSectionIdeal (K.comap ρ.ρ.left) d e).comap
          (snd G (G ⊗ Over.mk (ρ.fS ≫ sB))).left) ∧
      -- `σP` is the cobordant blow-up of `G × S` along `(ρ^* K)^{1/d}`
      IsCobordantBlowup (((snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS) ≫ sB) (K.comap ρ.ρ.left) d
        σP (ρ'.appTop s) ∧
      -- `actP` is the lifted action of `G × 𝔾ₘ` on `P`
      ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := Over.mk (σP ≫ ((snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS) ≫ sB)) =
        (lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ _) ≫ actP.smul ∧
      actP.smul.left ≫ σP =
        ((fst G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ
          Over.homMk (U := Over.mk ((σP ≫ (snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS) ≫ sB))
            (V := G ⊗ Over.mk (ρ.fS ≫ sB)) σP (by simp [Limits.pullback.condition])) ≫
          (α_ G G (Over.mk (ρ.fS ≫ sB))).inv ≫ MonObj.mul ▷ Over.mk (ρ.fS ≫ sB)).left ∧
      actP.smul.left.appTop (ρ'.appTop s) =
        (fst _ _ ≫ snd G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
            ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
          (snd _ (Over.mk ((σP ≫ (snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS) ≫ sB))).left.appTop
            (ρ'.appTop s) ∧
      IsLogAction (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) sB
        (σP ≫ (snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS)
        ((ρ.DS.comap (snd G (Over.mk (ρ.fS ≫ sB))).left).comap σP ⊓
          Scheme.IdealSheafData.ofIdealTop (Ideal.span {ρ'.appTop s})).radical ∧
      -- the boundary of `P` is the preimage of the boundary of `W⁺`
      ((ρ.DS.comap (snd G (Over.mk (ρ.fS ≫ sB))).left).comap σP ⊓
          Scheme.IdealSheafData.ofIdealTop (Ideal.span {ρ'.appTop s})).radical =
        (DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical.comap ρ' ∧
      -- `ρ⁺` is `G × 𝔾ₘ`-equivariant
      actP.smul.left ≫ ρ' =
        ((_ ◁ Over.homMk (U := Over.mk ((σP ≫ (snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS) ≫ sB))
            (V := Over.mk ((σ ≫ f) ≫ sB)) ρ'
            (by simp [reassoc_of% hpb.w, reassoc_of% ρ.comp_eq])) ≫ act'.smul).left ∧
      -- `ρ⁺` is étale, compatible with the morphisms to `B`, and surjective if `ρ` is
      Etale ρ' ∧
      ρ' ≫ σ ≫ f = σP ≫ (snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS ∧
      (Surjective ρ.ρ.left → Surjective ρ') := by
  classical
  have hd : 0 < d := hK.pos
  obtain ⟨inst₁, h₁, hCB, hbd⟩ := blowup_transport (DW := DW) hd hσ ρ.ρ.left hpb ρ.comp_eq
  letI iY : ModObj G (G ⊗ Over.mk (ρ.fS ≫ sB)) :=
    translationModObj G (Over.mk (ρ.fS ≫ sB))
  let a : Over.mk ((σ ≫ f) ≫ sB) ⟶ Over.mk (f ≫ sB) := Over.homMk σ (by simp)
  let g'o : Over.mk ((σP ≫ (snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS) ≫ sB) ⟶
      Over.mk ((σ ≫ f) ≫ sB) :=
    Over.homMk ρ' (by simp [reassoc_of% hpb.w, reassoc_of% ρ.comp_eq])
  let σo : Over.mk ((σP ≫ (snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS) ≫ sB) ⟶
      G ⊗ Over.mk (ρ.fS ≫ sB) :=
    Over.homMk σP (by simp [Limits.pullback.condition])
  have ha : ModObj.smul (M := G ⊗ Gm k) (X := Over.mk ((σ ≫ f) ≫ sB)) ≫ a =
      (fst G (Gm k) ⊗ₘ a) ≫ ModObj.smul (M := G) (X := Over.mk (f ≫ sB)) := by
    ext
    exact smul_comp_σ
  have hb : ModObj.smul (M := G) (X := G ⊗ Over.mk (ρ.fS ≫ sB)) ≫ ρ.ρ =
      (G ◁ ρ.ρ) ≫ ModObj.smul (M := G) (X := Over.mk (f ≫ sB)) := by
    show ((α_ G G (Over.mk (ρ.fS ≫ sB))).inv ≫ MonObj.mul ▷ Over.mk (ρ.fS ≫ sB)) ≫ ρ.ρ = _
    rw [Category.assoc]
    exact ρ.smul_comp
  obtain ⟨actP, e3, e4⟩ := exists_modObj_of_isPullback_equivariant (fst G (Gm k)) a ρ.ρ g'o σo
    hpb ha hb
  have e4l : actP.smul.left ≫ σP = (fst G (Gm k) ⊗ₘ σo).left ≫
      ((α_ G G (Over.mk (ρ.fS ≫ sB))).inv ≫ MonObj.mul ▷ Over.mk (ρ.fS ≫ sB)).left :=
    congrArg Over.Hom.left e4
  haveI : Smooth ρ.ρ.left := inferInstance
  haveI : Smooth ρ' := MorphismProperty.of_isPullback (P := @Smooth) hpb.flip inferInstance
  haveI : Smooth (snd G (Over.mk (ρ.fS ≫ sB))).left := smooth_snd_asOver _ _
  have Tsnd : ((α_ G G (Over.mk (ρ.fS ≫ sB))).inv ≫ MonObj.mul ▷ Over.mk (ρ.fS ≫ sB)).left ≫
      (snd G (Over.mk (ρ.fS ≫ sB))).left =
      (snd G (G ⊗ Over.mk (ρ.fS ≫ sB))).left ≫ (snd G (Over.mk (ρ.fS ≫ sB))).left := by
    have := congrArg Over.Hom.left (show ((α_ G G (Over.mk (ρ.fS ≫ sB))).inv ≫
      MonObj.mul ▷ Over.mk (ρ.fS ≫ sB)) ≫ snd G (Over.mk (ρ.fS ≫ sB)) =
      snd G (G ⊗ Over.mk (ρ.fS ≫ sB)) ≫ snd G (Over.mk (ρ.fS ≫ sB)) by simp)
    simpa only [Over.comp_left] using this
  have T1 : ((α_ G G (Over.mk (ρ.fS ≫ sB))).inv ≫ MonObj.mul ▷ Over.mk (ρ.fS ≫ sB)).left ≫
      (snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS =
      (snd G (G ⊗ Over.mk (ρ.fS ≫ sB))).left ≫ (snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS := by
    rw [← Category.assoc, Tsnd, Category.assoc]
  have T2 : (ρ.DS.comap (snd G (Over.mk (ρ.fS ≫ sB))).left).comap
          ((α_ G G (Over.mk (ρ.fS ≫ sB))).inv ≫ MonObj.mul ▷ Over.mk (ρ.fS ≫ sB)).left =
        (ρ.DS.comap (snd G (Over.mk (ρ.fS ≫ sB))).left).comap
          (snd G (G ⊗ Over.mk (ρ.fS ≫ sB))).left := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, Tsnd]
  have hDS : (ρ.DS.comap (snd G (Over.mk (ρ.fS ≫ sB))).left).radical =
      ρ.DS.comap (snd G (Over.mk (ρ.fS ≫ sB))).left := by
    haveI := ρ.isLogSmoothOver.isReduced
    exact radical_comap_eq_comap_of_smooth' _ _
  have hlog1 := ρ.isLogSmoothOver.comp_of_smooth (snd G (Over.mk (ρ.fS ≫ sB))).left
  rw [hDS] at hlog1
  have hc := hK.comap_of_smooth ρ.ρ.left
  rw [ρ.comp_eq, ρ.comap_eq, hDS] at hc
  have hu : ((α_ G G (Over.mk (ρ.fS ≫ sB))).inv ≫ MonObj.mul ▷ Over.mk (ρ.fS ≫ sB)).left ≫
      ρ.ρ.left = (G ◁ ρ.ρ).left ≫
        (ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left := by
    simpa only [Over.comp_left, Category.assoc] using congrArg Over.Hom.left ρ.smul_comp
  have hp : (snd G (G ⊗ Over.mk (ρ.fS ≫ sB))).left ≫ ρ.ρ.left =
      (G ◁ ρ.ρ).left ≫ (snd G (Over.mk (f ≫ sB))).left :=
    (congrArg Over.Hom.left (whiskerLeft_snd G ρ.ρ)).symm
  have K1 := comap_comap_eq_of_comm K ρ.ρ.left
    ((α_ G G (Over.mk (ρ.fS ≫ sB))).inv ≫ MonObj.mul ▷ Over.mk (ρ.fS ≫ sB)).left
    (snd G (G ⊗ Over.mk (ρ.fS ≫ sB))).left
    (ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left (snd G (Over.mk (f ≫ sB))).left
    (G ◁ ρ.ρ).left hu hp comap_K
  have K2 : ∀ e : ℤ, (weightedSectionIdeal (K.comap ρ.ρ.left) d e).comap
          ((α_ G G (Over.mk (ρ.fS ≫ sB))).inv ≫ MonObj.mul ▷ Over.mk (ρ.fS ≫ sB)).left =
        (weightedSectionIdeal (K.comap ρ.ρ.left) d e).comap
          (snd G (G ⊗ Over.mk (ρ.fS ≫ sB))).left := by
    intro e
    rw [weightedSectionIdeal_comap_of_smooth ρ.ρ.left K hd e]
    exact comap_comap_eq_of_comm _ ρ.ρ.left _ _ _ _ (G ◁ ρ.ρ).left hu hp
      (comap_weightedSectionIdeal e)
  have hrestr : ModObj.smul (M := Gm k)
      (X := Over.mk (σP ≫ ((snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS) ≫ sB)) =
      (lift (toUnit (Gm k) ≫ MonObj.one) (𝟙 (Gm k)) ▷ _) ≫ actP.smul := by
    have hext : ∀ {Z : Over (Spec (.of k))}
        (F F' : Z ⟶ Over.mk ((σP ≫ (snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS) ≫ sB)),
        F ≫ g'o = F' ≫ g'o → F ≫ σo = F' ≫ σo → F = F' := by
      intro Z F F' hF hF'
      ext
      exact hpb.hom_ext (congrArg Over.Hom.left hF) (congrArg Over.Hom.left hF')
    exact smul_eq_restrict_aux (Tn := G) (Gm := Gm k) act' actP
      ‹ModObj (Gm k) (Over.mk (σ ≫ f ≫ sB))› inst₁ g'o σo hext e3 e4 (by ext; exact h₁)
      restrict_smul
      (Over.OverMorphism.ext hCB.smul_comp)
  have hs3 := appTop_smul_pullback (G' := G ⊗ Gm k) g'o e3
    ((snd G (Gm k)).left.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1)))) s smul_s
  have hbd' : ((ρ.DS.comap (snd G (Over.mk (ρ.fS ≫ sB))).left).comap σP ⊓
          Scheme.IdealSheafData.ofIdealTop (Ideal.span {ρ'.appTop s})).radical =
        (DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical.comap ρ' := by
    rw [ρ.comap_eq, hDS] at hbd
    rw [hbd]
    haveI := isReduced_subscheme_radical (DW.comap σ ⊓
      Scheme.IdealSheafData.ofIdealTop (Ideal.span {s}))
    exact radical_comap_eq_comap_of_smooth' _ ρ'
  have hlogact : IsLogAction (G ⊗ Gm k) sB (σP ≫ (snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS)
      ((ρ.DS.comap (snd G (Over.mk (ρ.fS ≫ sB))).left).comap σP ⊓
        Scheme.IdealSheafData.ofIdealTop (Ideal.span {ρ'.appTop s})).radical := by
    haveI : Smooth (Gm k).hom := smooth_Gm
    haveI : Smooth (G ⊗ Gm k).hom := smooth_tensor_hom _ _
    haveI : Smooth (ModObj.smul (M := G ⊗ Gm k)
        (X := Over.mk ((σP ≫ (snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS) ≫ sB))).left :=
      smooth_smul _ _
    haveI : Smooth (snd (G ⊗ Gm k)
        (Over.mk ((σP ≫ (snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS) ≫ sB))).left :=
      smooth_snd_asOver _ _
    have hts : (fst G (Gm k) ⊗ₘ σo).left ≫ (snd G (G ⊗ Over.mk (ρ.fS ≫ sB))).left =
        (snd (G ⊗ Gm k)
          (Over.mk ((σP ≫ (snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS) ≫ sB))).left ≫ σP :=
      congrArg Over.Hom.left (tensorHom_snd (fst G (Gm k)) σo)
    refine ⟨?_, ?_⟩
    · show actP.smul.left ≫ σP ≫ (snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS =
        (snd (G ⊗ Gm k)
          (Over.mk ((σP ≫ (snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS) ≫ sB))).left ≫
            σP ≫ (snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS
      calc actP.smul.left ≫ σP ≫ (snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS
          = (actP.smul.left ≫ σP) ≫ (snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS :=
            (Category.assoc _ _ _).symm
        _ = ((fst G (Gm k) ⊗ₘ σo).left ≫
            ((α_ G G (Over.mk (ρ.fS ≫ sB))).inv ≫ MonObj.mul ▷ Over.mk (ρ.fS ≫ sB)).left) ≫
              (snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS := by rw [e4l]
        _ = (fst G (Gm k) ⊗ₘ σo).left ≫
            ((α_ G G (Over.mk (ρ.fS ≫ sB))).inv ≫ MonObj.mul ▷ Over.mk (ρ.fS ≫ sB)).left ≫
              (snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS := Category.assoc _ _ _
        _ = (fst G (Gm k) ⊗ₘ σo).left ≫ (snd G (G ⊗ Over.mk (ρ.fS ≫ sB))).left ≫
              (snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS := by rw [T1]
        _ = ((fst G (Gm k) ⊗ₘ σo).left ≫ (snd G (G ⊗ Over.mk (ρ.fS ≫ sB))).left) ≫
              (snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS := (Category.assoc _ _ _).symm
        _ = ((snd (G ⊗ Gm k)
          (Over.mk ((σP ≫ (snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS) ≫ sB))).left ≫ σP) ≫
              (snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS := by rw [hts]
        _ = _ := Category.assoc _ _ _
    · have hD : ∀ x, σP (actP.smul.left x) ∈
          (ρ.DS.comap (snd G (Over.mk (ρ.fS ≫ sB))).left).support ↔
          σP ((snd (G ⊗ Gm k)
            (Over.mk ((σP ≫ (snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS) ≫ sB))).left x) ∈
          (ρ.DS.comap (snd G (Over.mk (ρ.fS ≫ sB))).left).support := by
        intro x
        have hx : σP (actP.smul.left x) =
            ((α_ G G (Over.mk (ρ.fS ≫ sB))).inv ≫ MonObj.mul ▷ Over.mk (ρ.fS ≫ sB)).left
              ((fst G (Gm k) ⊗ₘ σo).left x) := congrArg (fun F => F.base x) e4l
        have hy : (snd G (G ⊗ Over.mk (ρ.fS ≫ sB))).left ((fst G (Gm k) ⊗ₘ σo).left x) =
            σP ((snd (G ⊗ Gm k)
              (Over.mk ((σP ≫ (snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS) ≫ sB))).left x) :=
          congrArg (fun F => F.base x) hts
        rw [hx, ← hy, ← mem_support_comap_iff _
            ((α_ G G (Over.mk (ρ.fS ≫ sB))).inv ≫ MonObj.mul ▷ Over.mk (ρ.fS ≫ sB)).left,
          ← mem_support_comap_iff _ (snd G (G ⊗ Over.mk (ρ.fS ≫ sB))).left, T2]
      have hu' : IsUnit ((fst (G ⊗ Gm k)
          (Over.mk ((σP ≫ (snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS) ≫ sB))).left.appTop
          ((snd G (Gm k)).left.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))))) :=
        (((isUnit_T (-1)).map (Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv.hom).map _).map _
      exact comap_boundary_eq σP (ρ'.appTop s) _ _ _ hD _ hu' hs3
  refine ⟨inst₁, actP, hlog1, T1, T2, hc, K1, K2, hCB, hrestr, e4l, hs3, hlogact, hbd',
    congrArg Over.Hom.left e3,
    MorphismProperty.of_isPullback (P := @Etale) hpb.flip ρ.etale, ?_, fun hsurj =>
      MorphismProperty.of_isPullback (P := @Surjective) hpb.flip hsurj⟩
  rw [← Category.assoc, hpb.w, Category.assoc, ρ.comp_eq]

end MMP

end
