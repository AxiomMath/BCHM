module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.ProjectiveBundle.VectorBundles
public import MMP.AlgebraicGeometry.Cohomology.ProjectionFormulaVectorBundle
public import MMP.AlgebraicGeometry.Cohomology.FlatBaseChangeHigherDirectImage
public import MMP.AlgebraicGeometry.Vanishing.KltLogResolutionDirectImage

/-!
# The relative Künneth formula in degree zero

Let `T` be a scheme and, for `i` in `Fin s`, let `gᵢ : Zᵢ ⟶ T` be a flat, quasi-compact and
quasi-separated morphism and `𝒢ᵢ` a locally free `𝒪_{Zᵢ}`-module of finite constant rank whose
direct image `gᵢ_* 𝒢ᵢ` is locally free of finite constant rank. On the fibre product
`Z = Z₁ ×_T ⋯ ×_T Zₛ`, with projections `pᵢ : Z ⟶ Zᵢ` and structure morphism `g : Z ⟶ T`,
there is an isomorphism of `𝒪_T`-modules
`g_* (p₁^* 𝒢₁ ⊗ ⋯ ⊗ pₛ^* 𝒢ₛ) ≅ g₁_* 𝒢₁ ⊗ ⋯ ⊗ gₛ_* 𝒢ₛ`.

## Main results

* `nonempty_pushforward_tensor_pullback_widePullback_iso`: the `𝒪_T`-modules `g_* (⨂ᵢ pᵢ^* 𝒢ᵢ)` and
  `⨂ᵢ gᵢ_* 𝒢ᵢ` are isomorphic.

## Implementation notes

The fibre product `Z₁ ×_T ⋯ ×_T Zₛ` is the wide pullback `Limits.widePullback T Z g` of the family
`g : ∀ i : Fin s, Z i ⟶ T`, with projections `Limits.WidePullback.π g i` and structure morphism
`Limits.WidePullback.base g`. The `s`-fold tensor product `M₁ ⊗ ⋯ ⊗ Mₛ` is represented by the right
fold `M₁ ⊗ (M₂ ⊗ ⋯ ⊗ (Mₛ ⊗ 𝒪))`. With the right fold the case `s = 0` holds as well (both sides
are `𝒪_T`). Locally free of constant rank is `Intersection.Scheme.Modules.IsLocallyFreeOfRank`.
`nonempty_pushforward_tensor_pullback_widePullback_iso` asserts only that an isomorphism exists
(`Nonempty`); no canonical Künneth map is constructed.

[Fujino2014] states the relative Künneth formula for `s ≥ 1`, with `T` Noetherian and each `gᵢ`
separated of finite type. `nonempty_pushforward_tensor_pullback_widePullback_iso` assumes each `gᵢ`
flat, quasi-compact and quasi-separated, the hypotheses under which flat base change [Stacks, Tag
02KH] applies, and allows any `s`.

## References

* [Stacks] The Stacks Project, [Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
* [Fujino2014] O. Fujino, *Notes on the weak positivity theorems*, 2014,
  [arXiv:1406.1834](https://arxiv.org/abs/1406.1834)
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry

namespace MMP

noncomputable section

namespace Kunneth

/-- The right-nested tensor product `a 0 ⊗ (a 1 ⊗ ⋯ ⊗ (a (s-1) ⊗ 𝟙))` of a finite family. -/
private abbrev tensorFn {C : Type*} [Category C] [MonoidalCategory C] {s : ℕ} (a : Fin s → C) :
    C :=
  (List.ofFn a).foldr (· ⊗ ·) (𝟙_ C)

private lemma tensorFn_zero {C : Type*} [Category C] [MonoidalCategory C] (a : Fin 0 → C) :
    tensorFn a = 𝟙_ C := by
  simp [tensorFn]

private lemma tensorFn_succ {C : Type*} [Category C] [MonoidalCategory C] {s : ℕ}
    (a : Fin (s + 1) → C) :
    tensorFn a = a 0 ⊗ tensorFn (fun i : Fin s => a i.succ) := by
  simp [tensorFn, List.ofFn_succ]

/-- Termwise isomorphic families have isomorphic tensor products. -/
private def tensorFnCongr {C : Type*} [Category C] [MonoidalCategory C] :
    ∀ {s : ℕ} {a b : Fin s → C}, (∀ i, a i ≅ b i) → (tensorFn a ≅ tensorFn b)
  | 0, _, _, _ => eqToIso (by simp [tensorFn_zero])
  | _ + 1, a, b, e =>
    eqToIso (tensorFn_succ a) ≪≫ tensorIso (e 0) (tensorFnCongr fun i => e i.succ) ≪≫
      eqToIso (tensorFn_succ b).symm

/-- A functor compatible with tensor products and units up to isomorphism commutes with
`tensorFn` up to isomorphism. -/
private def tensorFnMap {C D : Type*} [Category C] [MonoidalCategory C] [Category D]
    [MonoidalCategory D] (F : C ⥤ D) (t : ∀ A B, F.obj (A ⊗ B) ≅ F.obj A ⊗ F.obj B)
    (u : F.obj (𝟙_ C) ≅ 𝟙_ D) :
    ∀ {s : ℕ} (a : Fin s → C), F.obj (tensorFn a) ≅ tensorFn (fun i => F.obj (a i))
  | 0, a => F.mapIso (eqToIso (tensorFn_zero a)) ≪≫ u ≪≫
      eqToIso (tensorFn_zero (fun i => F.obj (a i))).symm
  | _ + 1, a => F.mapIso (eqToIso (tensorFn_succ a)) ≪≫ t _ _ ≪≫
      tensorIso (Iso.refl _) (tensorFnMap F t u fun i => a i.succ) ≪≫
      eqToIso (tensorFn_succ (fun i => F.obj (a i))).symm

private lemma isFiniteLocallyFree_tensorFn {X : Scheme.{u}} :
    ∀ {s : ℕ} (a : Fin s → X.Modules) (_ : ∀ i, SheafOfModules.IsFiniteLocallyFree (a i)),
      SheafOfModules.IsFiniteLocallyFree (tensorFn (C := X.Modules) a)
  | 0, a, _ => by
    rw [tensorFn_zero]
    exact isFiniteLocallyFree_unit X
  | s + 1, a, h => by
    rw [tensorFn_succ]
    haveI := h 0
    haveI := isFiniteLocallyFree_tensorFn (fun i : Fin s => a i.succ) (fun i => h i.succ)
    exact Stacks.Chow.isFiniteLocallyFree_tensor (h 0) this

/-- A module locally isomorphic to `𝒪^{⊕ r}` is finite locally free. -/
private lemma isFiniteLocallyFree_of_isLocallyFreeOfRank {X : Scheme.{u}} {V : X.Modules}
    {r : ℕ} (hV : Intersection.Scheme.Modules.IsLocallyFreeOfRank V r) :
    SheafOfModules.IsFiniteLocallyFree.{u, u, u} V :=
  (Stacks.Modules.isFiniteLocallyFree_iff_localGenerators V).mp fun x =>
    let ⟨U, hx, e⟩ := hV x
    ⟨U, hx, ULift.{u} (Fin r), inferInstance, e⟩

/-- Pullback of modules commutes with the tensor product. -/
private def pbTensor {X Y : Scheme.{u}} (f : X ⟶ Y) (A B : Y.Modules) :
    (Scheme.Modules.pullback f).obj (A ⊗ B) ≅
      (Scheme.Modules.pullback f).obj A ⊗ (Scheme.Modules.pullback f).obj B :=
  Stacks.RelativeVeryAmple.pullbackTensorModulesIso f A B

/-- Pullback of modules preserves the unit. -/
private def pbUnit {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (Scheme.Modules.pullback f).obj (𝟙_ Y.Modules) ≅ 𝟙_ X.Modules :=
  Stacks.RingedSpace.pullbackObjUnitIso f.toLRSHom.toShHom

/-- Pullback along a composite is the composite of the pullbacks. -/
private def pbComp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules) :
    (Scheme.Modules.pullback (f ≫ g)).obj M ≅
      (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M) :=
  Stacks.PullbackCompMonoidal.comparisonIso g.toLRSHom.toShHom f.toLRSHom.toShHom M

/-- The tensor product of modules is commutative. -/
private def swapIso {X : Scheme.{u}} (A B : X.Modules) : A ⊗ B ≅ B ⊗ A :=
  Stacks.SheafOfModules.TensorPresentations.tensorSheafSwap X.toRingedSpace A B

section ProjectionFormula

open scoped Stacks.SmallDerivedModel

/-- The projection formula in degree zero: `f_*(F ⊗ f^* V) ≅ f_* F ⊗ V` for `V` finite locally
free. -/
private lemma pushforward_tensor_pullback_iso {X Y : Scheme.{u}} (f : Y ⟶ X) (V : X.Modules)
    [SheafOfModules.IsFiniteLocallyFree V] (F : Y.Modules) :
    Nonempty ((Scheme.Modules.pushforward f).obj (F ⊗ (Scheme.Modules.pullback f).obj V) ≅
      (Scheme.Modules.pushforward f).obj F ⊗ V) := by
  let e0 := Stacks.RightDerivedPlus.rightDerivedPlusZeroIso (Scheme.Modules.pushforward f)
  let pf := Stacks.ProjectionFormula.higherDirectImageTensorRightFiniteLocallyFreeIso f V 0
  exact ⟨(e0.app _).symm ≪≫ pf.app F ≪≫
    (Stacks.ProjectionFormula.tensorRightInvertible X V).mapIso (e0.app F)⟩

end ProjectionFormula

section BaseChange

attribute [local instance] HasDerivedCategory.standard

/-- Flat base change in degree zero, for an arbitrary universe. -/
private lemma pullback_pushforward_iso {Z Z' T T' : Scheme.{u}} {p : Z ⟶ T} {p' : Z' ⟶ T'}
    {u : T' ⟶ T} {u' : Z' ⟶ Z} (H : IsPullback u' p' p u) [Flat u] [QuasiCompact p]
    [QuasiSeparated p] (F : Z.Modules) [SheafOfModules.IsQuasicoherent F] :
    Nonempty ((Scheme.Modules.pullback u).obj ((Scheme.Modules.pushforward p).obj F) ≅
      (Scheme.Modules.pushforward p').obj ((Scheme.Modules.pullback u').obj F)) := by
  have h := Stacks.AlgebraicGeometry.FlatBaseChangeDerived.isIso_higherBaseChangeMap H F 0
  let φ := Stacks.AlgebraicGeometry.FlatBaseChangeDerived.higherBaseChangeMap H F 0
  let e0 := fun {A B : Scheme.{u}} (g : A ⟶ B) =>
    Stacks.RightDerivedPlus.rightDerivedPlusZeroIso (Scheme.Modules.pushforward g)
  have : IsIso φ := h
  let ψ := asIso φ
  exact ⟨(Scheme.Modules.pullback u).mapIso ((e0 p).app F).symm ≪≫ ψ ≪≫ (e0 p').app _⟩

end BaseChange

section WidePullback

variable {T : Scheme.{u}} {s : ℕ} {Z : Fin (s + 1) → Scheme.{u}} (g : ∀ i, Z i ⟶ T)

/-- The projection from the wide pullback of `s + 1` factors to that of the last `s` factors. -/
private def widePullbackTail :
    widePullback T Z g ⟶ widePullback T (fun i : Fin s => Z i.succ) (fun i => g i.succ) :=
  WidePullback.lift (WidePullback.base g) (fun i => WidePullback.π g i.succ)
    (fun i => WidePullback.π_arrow g i.succ)

@[reassoc]
private lemma widePullbackTail_π (i : Fin s) :
    widePullbackTail g ≫ WidePullback.π (fun i : Fin s => g i.succ) i =
      WidePullback.π g i.succ :=
  WidePullback.lift_π _ _ _ _ i

@[reassoc]
private lemma widePullbackTail_base :
    widePullbackTail g ≫ WidePullback.base (fun i : Fin s => g i.succ) =
      WidePullback.base g :=
  WidePullback.lift_base _ _ _ _

private lemma isPullback_widePullbackTail :
    IsPullback (WidePullback.π g 0) (widePullbackTail g) (g 0)
      (WidePullback.base (fun i : Fin s => g i.succ)) := by
  refine IsPullback.of_isLimit
    (c := PullbackCone.mk (WidePullback.π g 0) (widePullbackTail g)
      (by simp [widePullbackTail_base])) ?_
  refine PullbackCone.IsLimit.mk _ (fun c => WidePullback.lift (c.fst ≫ g 0)
    (Fin.cases (motive := fun j => c.pt ⟶ Z j) c.fst (fun i => c.snd ≫ WidePullback.π _ i))
    ?_) ?_ ?_ ?_
  · intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp
    · simp [c.condition]
  · intro c; simp
  · intro c
    refine WidePullback.hom_ext _ _ _ (fun i => ?_) ?_
    · simp [widePullbackTail_π]
    · simp [c.condition, widePullbackTail_base]
  · intro c m h1 h2
    refine WidePullback.hom_ext _ _ _ (fun j => ?_) ?_
    · refine Fin.cases ?_ (fun i => ?_) j
      · simpa using h1
      · simp [← h2, widePullbackTail_π]
    · simp [← h1]

end WidePullback

private lemma isIso_widePullback_base_zero {T : Scheme.{u}} {Z : Fin 0 → Scheme.{u}}
    (g : ∀ i, Z i ⟶ T) : IsIso (WidePullback.base g) :=
  ⟨⟨WidePullback.lift (𝟙 T) (fun i => i.elim0) (fun i => i.elim0), by
    refine WidePullback.hom_ext _ _ _ (fun i => i.elim0) ?_
    simp, by simp⟩⟩

/-- The structure morphism of a wide pullback of flat morphisms is flat. -/
private lemma flat_widePullback_base {T : Scheme.{u}} :
    ∀ {s : ℕ} {Z : Fin s → Scheme.{u}} (g : ∀ i, Z i ⟶ T) [∀ i, Flat (g i)],
      Flat (WidePullback.base g)
  | 0, _, g, _ => by haveI := isIso_widePullback_base_zero g; infer_instance
  | s + 1, _, g, _ => by
    haveI := flat_widePullback_base (fun i : Fin s => g i.succ)
    haveI : Flat (widePullbackTail g) :=
      MorphismProperty.of_isPullback (P := @Flat) (isPullback_widePullbackTail g) inferInstance
    rw [← widePullbackTail_base g]
    infer_instance

/-- The inductive step: for a fibre square `Z' = Z₀ ×_T W`, `b_* (p₀^* G₀ ⊗ q^* M) ≅ g₀_* G₀ ⊗
bW_* M` when `M` and `g₀_* G₀` are finite locally free and `bW` is flat. -/
private lemma kunneth_step {Z₀ Z' W T : Scheme.{u}} {g₀ : Z₀ ⟶ T} {p₀ : Z' ⟶ Z₀} {q : Z' ⟶ W}
    {bW : W ⟶ T} {b : Z' ⟶ T} (hb : q ≫ bW = b) (H : IsPullback p₀ q g₀ bW) [Flat bW]
    [QuasiCompact g₀] [QuasiSeparated g₀] (G₀ : Z₀.Modules)
    [SheafOfModules.IsFiniteLocallyFree G₀]
    [SheafOfModules.IsFiniteLocallyFree ((Scheme.Modules.pushforward g₀).obj G₀)]
    (M : W.Modules) [SheafOfModules.IsFiniteLocallyFree M] :
    Nonempty ((Scheme.Modules.pushforward b).obj
        ((Scheme.Modules.pullback p₀).obj G₀ ⊗ (Scheme.Modules.pullback q).obj M) ≅
      (Scheme.Modules.pushforward g₀).obj G₀ ⊗ (Scheme.Modules.pushforward bW).obj M) := by
  subst hb
  obtain ⟨e2⟩ := pushforward_tensor_pullback_iso q M ((Scheme.Modules.pullback p₀).obj G₀)
  obtain ⟨e3⟩ := (pullback_pushforward_iso H G₀)
  obtain ⟨e4⟩ := pushforward_tensor_pullback_iso bW ((Scheme.Modules.pushforward g₀).obj G₀) M
  have e1 : ∀ N : Z'.Modules, (Scheme.Modules.pushforward (q ≫ bW)).obj N =
      (Scheme.Modules.pushforward bW).obj ((Scheme.Modules.pushforward q).obj N) := fun N => by
    rw [← Stacks.AlgebraicGeometry.RelativeCechAcyclic.pushforward_comp]; rfl
  exact ⟨eqToIso (e1 _) ≪≫ (Scheme.Modules.pushforward bW).mapIso e2 ≪≫
    (Scheme.Modules.pushforward bW).mapIso (tensorIso e3.symm (Iso.refl M)) ≪≫
    (Scheme.Modules.pushforward bW).mapIso (swapIso _ _) ≪≫ e4 ≪≫ swapIso _ _⟩

section Induction

variable {T : Scheme.{u}} {s : ℕ} {Z : Fin (s + 1) → Scheme.{u}} (g : ∀ i, Z i ⟶ T)
  (G : ∀ i, (Z i).Modules)

/-- The tensor product of the pullbacks of the tail of a family to the wide pullback of the
tail. -/
private abbrev tailTensor :
    (widePullback T (fun i : Fin s => Z i.succ) (fun i => g i.succ)).Modules :=
  tensorFn fun i : Fin s => (Scheme.Modules.pullback
    (WidePullback.π (fun i : Fin s => g i.succ) i)).obj (G i.succ)

/-- The tensor product of the pullbacks of the tail of a family is the pullback along the
projection to the tail wide pullback of the corresponding tensor product. -/
private def tailIso :
    tensorFn (fun i : Fin s => (Scheme.Modules.pullback (WidePullback.π g i.succ)).obj
        (G i.succ)) ≅
      (Scheme.Modules.pullback (widePullbackTail g)).obj (tailTensor g G) :=
  tensorFnCongr (fun i => eqToIso (by rw [widePullbackTail_π]) ≪≫
    pbComp (widePullbackTail g) (WidePullback.π (fun i : Fin s => g i.succ) i) (G i.succ)) ≪≫
  (tensorFnMap (Scheme.Modules.pullback (widePullbackTail g)) (pbTensor _)
    (pbUnit _) _).symm

variable [∀ i, Flat (g i)] [∀ i, QuasiCompact (g i)] [∀ i, QuasiSeparated (g i)]

private lemma kunneth_succ (hG : ∀ i, SheafOfModules.IsFiniteLocallyFree (G i))
    (hgG : ∀ i, SheafOfModules.IsFiniteLocallyFree
      ((Scheme.Modules.pushforward (g i)).obj (G i)))
    (eIH : (Scheme.Modules.pushforward (WidePullback.base (fun i : Fin s => g i.succ))).obj
        (tailTensor g G) ≅
      tensorFn fun i : Fin s => (Scheme.Modules.pushforward (g i.succ)).obj (G i.succ)) :
    Nonempty ((Scheme.Modules.pushforward (WidePullback.base g)).obj
        (tensorFn fun i => (Scheme.Modules.pullback (WidePullback.π g i)).obj (G i)) ≅
      tensorFn fun i => (Scheme.Modules.pushforward (g i)).obj (G i)) := by
  haveI := flat_widePullback_base (fun i : Fin s => g i.succ)
  haveI := hG 0
  haveI := hgG 0
  haveI hH : SheafOfModules.IsFiniteLocallyFree (tailTensor g G) :=
    isFiniteLocallyFree_tensorFn _ fun i => by
      haveI := hG i.succ
      exact Stacks.ProjectionFormula.isFiniteLocallyFree_schemeModulesPullback _ _
  obtain ⟨e2⟩ := kunneth_step (widePullbackTail_base g) (isPullback_widePullbackTail g) (G 0)
    (tailTensor g G)
  let P := Scheme.Modules.pushforward (WidePullback.base g)
  let a : ∀ i, (widePullback T Z g).Modules := fun i =>
    (Scheme.Modules.pullback (WidePullback.π g i)).obj (G i)
  let b : ∀ i, T.Modules := fun i => (Scheme.Modules.pushforward (g i)).obj (G i)
  have i1 : P.obj (tensorFn a) ≅ P.obj (a 0 ⊗ tensorFn (fun i : Fin s => a i.succ)) :=
    P.mapIso (eqToIso (tensorFn_succ a))
  have i2 : P.obj (a 0 ⊗ tensorFn (fun i : Fin s => a i.succ)) ≅
      P.obj (a 0 ⊗ (Scheme.Modules.pullback (widePullbackTail g)).obj (tailTensor g G)) :=
    P.mapIso (tensorIso (Iso.refl _) (tailIso g G))
  have i3 : b 0 ⊗ (Scheme.Modules.pushforward (WidePullback.base
      (fun i : Fin s => g i.succ))).obj (tailTensor g G) ≅
      b 0 ⊗ tensorFn (fun i : Fin s => b i.succ) :=
    tensorIso (Iso.refl _) eIH
  have i4 : b 0 ⊗ tensorFn (fun i : Fin s => b i.succ) ≅ tensorFn b :=
    (eqToIso (tensorFn_succ b)).symm
  exact ⟨i1 ≪≫ i2 ≪≫ e2 ≪≫ i3 ≪≫ i4⟩

end Induction

private theorem kunneth_aux {T : Scheme.{u}} :
    ∀ {s : ℕ} {Z : Fin s → Scheme.{u}} (g : ∀ i, Z i ⟶ T) [∀ i, Flat (g i)]
      [∀ i, QuasiCompact (g i)] [∀ i, QuasiSeparated (g i)] (G : ∀ i, (Z i).Modules)
      (_ : ∀ i, SheafOfModules.IsFiniteLocallyFree (G i))
      (_ : ∀ i, SheafOfModules.IsFiniteLocallyFree ((Scheme.Modules.pushforward (g i)).obj (G i))),
      Nonempty ((Scheme.Modules.pushforward (WidePullback.base g)).obj
          (tensorFn fun i => (Scheme.Modules.pullback (WidePullback.π g i)).obj (G i)) ≅
        tensorFn fun i => (Scheme.Modules.pushforward (g i)).obj (G i))
  | 0, _, g, _, _, _, G, _, _ => by
    haveI := isIso_widePullback_base_zero g
    exact ⟨(Scheme.Modules.pushforward (WidePullback.base g)).mapIso (eqToIso (tensorFn_zero _)) ≪≫
      Scheme.Modules.pushforwardUnitIso (WidePullback.base g) ≪≫ eqToIso (tensorFn_zero _).symm⟩
  | s + 1, _, g, _, _, _, G, hG, hgG => by
    obtain ⟨eIH⟩ := kunneth_aux (fun i : Fin s => g i.succ) (fun i => G i.succ)
      (fun i => hG i.succ) (fun i => hgG i.succ)
    exact kunneth_succ g G hG hgG eIH

end Kunneth

/-- **Relative Künneth formula in degree zero.** Let `gᵢ : Zᵢ ⟶ T` (`i : Fin s`) be flat,
quasi-compact and quasi-separated, and `𝒢ᵢ` a locally free `𝒪_{Zᵢ}`-module of finite constant
rank with `gᵢ_* 𝒢ᵢ` locally free of finite constant rank. On `Z = Z₁ ×_T ⋯ ×_T Zₛ`, with
projections `pᵢ` and structure morphism `g`, `g_* (p₁^* 𝒢₁ ⊗ ⋯ ⊗ pₛ^* 𝒢ₛ)` is isomorphic to
`g₁_* 𝒢₁ ⊗ ⋯ ⊗ gₛ_* 𝒢ₛ`. -/
@[mmp "lem_wpos_relative_kunneth"]
public theorem nonempty_pushforward_tensor_pullback_widePullback_iso {T : Scheme.{u}} {s : ℕ}
    {Z : Fin s → Scheme.{u}} (g : ∀ i, Z i ⟶ T) [∀ i, Flat (g i)] [∀ i, QuasiCompact (g i)]
    [∀ i, QuasiSeparated (g i)] (𝒢 : ∀ i, (Z i).Modules) {r e : Fin s → ℕ}
    (h𝒢 : ∀ i, Intersection.Scheme.Modules.IsLocallyFreeOfRank (𝒢 i) (r i))
    (hg𝒢 : ∀ i, Intersection.Scheme.Modules.IsLocallyFreeOfRank
      ((Scheme.Modules.pushforward (g i)).obj (𝒢 i)) (e i)) :
    Nonempty ((Scheme.Modules.pushforward (WidePullback.base g)).obj
        ((List.ofFn fun i ↦ (Scheme.Modules.pullback (WidePullback.π g i)).obj (𝒢 i)).foldr
          (· ⊗ ·) (𝟙_ _)) ≅
      (List.ofFn fun i ↦ (Scheme.Modules.pushforward (g i)).obj (𝒢 i)).foldr
        (· ⊗ ·) (𝟙_ _)) :=
  Kunneth.kunneth_aux g 𝒢 (fun i => Kunneth.isFiniteLocallyFree_of_isLocallyFreeOfRank (h𝒢 i))
    (fun i => Kunneth.isFiniteLocallyFree_of_isLocallyFreeOfRank (hg𝒢 i))

end

end MMP
