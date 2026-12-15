module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Defs
public import MMP.AlgebraicGeometry.Toroidal.Quotient.CoarseModel.Defs
public import MMP.AlgebraicGeometry.Toroidal.Quotient.CoarseModel.CoarseDatum
public import MMP.AlgebraicGeometry.Toroidal.Quotient.CoarseModel.Factorization
public import MMP.AlgebraicGeometry.GoodQuotient.StableSubschemeImage
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.SimpleAction
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Normal
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.LogSmooth
public import MMP.AlgebraicGeometry.Toroidal.Torification.LogSmooth
public import MMP.AlgebraicGeometry.Toroidal.Torification.ToroidalAction
public import MMP.AlgebraicGeometry.Toroidal.Action.ToroidalQuotientLogSmooth
import all MMP.AlgebraicGeometry.Toroidal.Action.StableSubmanifoldSimple
import all MMP.AlgebraicGeometry.Toroidal.Quotient.CoarseModel.CoarseDatumExists
import all MMP.AlgebraicGeometry.Toroidal.Torification.ActionBoundary

/-!
# The log smooth coarse model is log smooth

Let `(B, D_B)` be an SNC base over an algebraically closed field `k` of characteristic zero, let
`(W_n, T_n) → ⋯ → (W_0, 1)` be a cobordant sequence (`CobordantSequence`) on a log smooth
`B`-scheme `(W_0, D_{W_0}, f_0)` with `W_0` quasi-projective over `k`, and let `Z ⊆ W_n` be an
irreducible `T_n`-stable closed `B`-submanifold (`IsSubmanifoldOverBase`). For a coarse datum of
`Z` (`CobordantSequence.CoarseDatum`) with log smooth coarse model `(Z♮, D♮, f♮, q)`
(`CobordantSequence.CoarseDatum.logSmoothCoarseModel`), the triple `(Z♮, D♮, f♮)` is a log
smooth `B`-scheme (`IsLogSmoothOver`).

Indeed `Z`, with the restricted boundary and action, is log smooth, integral, with a simple action
whose closed points have finite stabilizers; hence the torific blow-up `Z^tor` is log smooth with a
toroidal action with finite stabilizers, and its good quotient `π^tor : Z^tor → Y^tor = Z♮` is log
smooth with boundary `π^tor(D^tor)_red = D♮` and structure morphism `f♮`, as
`f♮ ∘ π^tor = f ∘ j ∘ b`.

## Main results

* `CobordantSequence.CoarseDatum.isLogSmoothOver_logSmoothCoarseModel`: the log smooth coarse
  model `(Z♮, D♮, f♮)` of a coarse datum is a log smooth `B`-scheme.

## Implementation notes

* Abramovich–Temkin–Włodarczyk work over `ℂ`; here `k` is any algebraically closed field of
  characteristic zero, and `(B, D_B)` is an SNC base (`IsSNCBase`). "`W_0` quasi-projective" is
  `AlgebraicGeometry.IsQuasiProjective` of `W_0 → B → Spec k`.
* The situation is that of `CobordantSequence.nonempty_coarseDatum`, except that the hypothesis
  that `T_n` acts freely on a dense open subset of `Z` is omitted: it is only used to construct
  the coarse datum, not to show that its coarse model is log smooth.
* The group `M` with `Spec k[M] ≅ T_n` is taken free of finite rank, as in
  `CobordantSequence.nonempty_coarseDatum`; this is forced by the isomorphism `φ`.
* `Z` is given by its ideal sheaf `H`, `Z` irreducible is `IrreducibleSpace H.subscheme`, and its
  codimension `m` as a submanifold is arbitrary.

## References

* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*]
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], App. A
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

attribute [local instance] Hom.group

namespace MMP

section CoarseModelLogSmoothAux

/-- The last scheme of a cobordant sequence carries a log action of its torus. -/
private theorem seq_isLogAction_cm {k : Type u} [Field k] {B W : Scheme.{u}}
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

/-- A log action of a monoid object `T'` induces one of any monoid object `G` acting through a
morphism `ψ : G ⟶ T'`. -/
private theorem isLogAction_of_smul_eq_cm {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {f : W ⟶ B} {DW : W.IdealSheafData}
    (G T' : Over (Spec (.of k))) [MonObj G] [MonObj T'] (ψ : G ⟶ T')
    [actG : ModObj G (Over.mk (f ≫ sB))] [actT : ModObj T' (Over.mk (f ≫ sB))]
    (hψ : actG.smul = (ψ ▷ Over.mk (f ≫ sB)) ≫ actT.smul) (h : IsLogAction T' sB f DW) :
    IsLogAction G sB f DW := by
  have hs : (snd G (Over.mk (f ≫ sB))).left =
      (ψ ▷ Over.mk (f ≫ sB)).left ≫ (snd T' (Over.mk (f ≫ sB))).left := by
    rw [← Over.comp_left]
    exact congrArg Over.Hom.left (whiskerRight_snd ψ (Over.mk (f ≫ sB))).symm
  refine ⟨?_, ?_⟩
  · rw [hψ, hs, Over.comp_left, Category.assoc, h.smul_comp, Category.assoc]
  · rw [hψ, hs, Over.comp_left, Scheme.IdealSheafData.comap_comp,
      Scheme.IdealSheafData.comap_comp, h.comap_eq]

/-- An equivariant morphism `i : Z₀ ⟶ X₀` for the action through `ψ : G ⟶ T'` intertwines the
actions. -/
private theorem smul_comp_tensorHom_cm {k : Type u} [Field k]
    (G T' : Over (Spec (.of k))) [MonObj G] [MonObj T'] {Z0 X0 : Over (Spec (.of k))}
    [ModObj G Z0] [actG : ModObj G X0] [actT : ModObj T' X0] (ψ : G ⟶ T') (i : Z0 ⟶ X0)
    [IsModHom G i] (hψ : actG.smul = (ψ ▷ X0) ≫ actT.smul) :
    ModObj.smul (M := G) (X := Z0) ≫ i = (ψ ⊗ₘ i) ≫ actT.smul := by
  rw [tensorHom_def', Category.assoc, ← hψ]
  exact IsModHom.smul_hom (A := G) (f := i)

/-- The stabilizers on the source of an equivariant morphism are contained in those of the
image points. -/
private theorem finite_stabilizer_of_isModHom_cm {k : Type u} [Field k]
    (G : Over (Spec (.of k))) [GrpObj G] {Z' X : Over (Spec (.of k))} [ModObj G Z'] [ModObj G X]
    (b : Z' ⟶ X) [IsModHom G b]
    (hfin : ∀ x : 𝟙_ (Over (Spec (.of k))) ⟶ X,
      (pointStabilizer G X x : Set (𝟙_ (Over (Spec (.of k))) ⟶ G)).Finite)
    (z : 𝟙_ (Over (Spec (.of k))) ⟶ Z') :
    (pointStabilizer G Z' z : Set (𝟙_ (Over (Spec (.of k))) ⟶ G)).Finite := by
  refine (hfin (z ≫ b)).subset fun g hg => ?_
  rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Hom.smul_def] at hg ⊢
  have e : lift g (z ≫ b) = lift g z ≫ (G ◁ b) := by
    rw [lift_whiskerLeft]
  have hm : (G ◁ b) ≫ ModObj.smul (M := G) (X := X) = ModObj.smul (M := G) (X := Z') ≫ b :=
    (IsModHom.smul_hom (A := G) (f := b)).symm
  rw [e, Category.assoc, hm, ← Category.assoc, hg]

/-- A log action of `T = Spec k[M]` on `X` restricts to a `T`-stable closed subscheme `Z = V(H)`,
with the reduced boundary `(D_X ∩ Z)_red`. -/
private theorem isLogAction_subscheme_cm {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
    [Module.Free ℤ M] [Module.Finite ℤ M] {B X : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {fX : X ⟶ B} {DX : X.IdealSheafData} {H : X.IdealSheafData}
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) (Over.mk (fX ≫ sB))]
    (hact : IsLogAction ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) sB fX DX)
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.mk ((H.subschemeι ≫ fX) ≫ sB))]
    [IsModHom ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.homMk H.subschemeι (Category.assoc _ _ _).symm :
        Over.mk ((H.subschemeι ≫ fX) ≫ sB) ⟶ Over.mk (fX ≫ sB))] :
    IsLogAction ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) sB
      (H.subschemeι ≫ fX) (DX.comap H.subschemeι).radical := by
  set T := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)) with hT
  haveI : Smooth T.hom := smooth_torus_hom_aux
  set i : Over.mk ((H.subschemeι ≫ fX) ≫ sB) ⟶ Over.mk (fX ≫ sB) :=
    Over.homMk H.subschemeι (Category.assoc _ _ _).symm with hi
  have h1 : (ModObj.smul (M := T) (X := Over.mk ((H.subschemeι ≫ fX) ≫ sB))).left ≫
      H.subschemeι = (T ◁ i).left ≫ (ModObj.smul (M := T) (X := Over.mk (fX ≫ sB))).left := by
    have := congrArg Over.Hom.left (IsModHom.smul_hom (A := T) (f := i))
    rw [Over.comp_left, Over.comp_left] at this
    exact this
  have h2 : (T ◁ i).left ≫ (snd T (Over.mk (fX ≫ sB))).left =
      (snd T (Over.mk ((H.subschemeι ≫ fX) ≫ sB))).left ≫ H.subschemeι := by
    have := congrArg Over.Hom.left (whiskerLeft_snd T i)
    rw [Over.comp_left, Over.comp_left] at this
    exact this
  haveI : Smooth (ModObj.smul (M := T) (X := Over.mk ((H.subschemeι ≫ fX) ≫ sB))).left :=
    smooth_smul_left_aux T _
  haveI : Smooth (snd T (Over.mk ((H.subschemeι ≫ fX) ≫ sB))).left :=
    smooth_snd_left_aux T _
  refine ⟨?_, ?_⟩
  · have e1 : (ModObj.smul (M := T) (X := Over.mk ((H.subschemeι ≫ fX) ≫ sB))).left ≫
        H.subschemeι ≫ fX = (T ◁ i).left ≫
          (ModObj.smul (M := T) (X := Over.mk (fX ≫ sB))).left ≫ fX := by
      simpa only [Category.assoc] using congrArg (· ≫ fX) h1
    have e2 : (T ◁ i).left ≫ (snd T (Over.mk (fX ≫ sB))).left ≫ fX =
        (snd T (Over.mk ((H.subschemeι ≫ fX) ≫ sB))).left ≫ H.subschemeι ≫ fX := by
      simpa only [Category.assoc] using congrArg (· ≫ fX) h2
    exact e1.trans ((congrArg ((T ◁ i).left ≫ ·) hact.smul_comp).trans e2)
  · have hE : (DX.comap H.subschemeι).comap
        (ModObj.smul (M := T) (X := Over.mk ((H.subschemeι ≫ fX) ≫ sB))).left =
        (DX.comap H.subschemeι).comap (snd T (Over.mk ((H.subschemeι ≫ fX) ≫ sB))).left := by
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, h1, ← h2,
        Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, hact.comap_eq]
    refine comap_radical_eq_of_smooth_aux _ _ _ (fun x => ?_)
    rw [← mem_support_comap_aux (DX.comap H.subschemeι) _ x,
      ← mem_support_comap_aux (DX.comap H.subschemeι) _ x, hE]

end CoarseModelLogSmoothAux

/-- **The log smooth coarse model is log smooth.** Let `S` be a cobordant sequence over an SNC
base on the log smooth `B`-scheme `(W, D_W, f)`, `W` quasi-projective over `k`, ending at
`W_n = X`, with `T_n` identified with `Spec k[M]` by `φ`, and let `Z = H.subscheme` be an
irreducible `T_n`-stable `B`-submanifold of `X`. Then for every coarse datum `d` of `Z`, the
log smooth coarse model `(Z♮, D♮, f♮)` of `d` is a log smooth `B`-scheme. -/
@[mmp "lem_tzn1_qt_coarse_model_log_smooth"]
public theorem CobordantSequence.CoarseDatum.isLogSmoothOver_logSmoothCoarseModel {k : Type u}
    [Field k] [IsAlgClosed k] [CharZero k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} (hB : IsSNCBase sB DB)
    (hW : IsQuasiProjective (f ≫ sB)) {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    {φ : Mon.mk ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) ≅
      Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n}
    [actM : ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.mk (fX ≫ sB))]
    {hφ : actM.smul = (φ.hom.hom ▷ Over.mk (fX ≫ sB)) ≫ act.smul}
    {H : X.IdealSheafData} {m : ℕ} (hH : IsSubmanifoldOverBase sB DB fX DX H m)
    [IrreducibleSpace H.subscheme]
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.mk (H.subschemeι ≫ fX ≫ sB))]
    [IsModHom ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.homMk H.subschemeι rfl :
        Over.mk (H.subschemeι ≫ fX ≫ sB) ⟶ Over.mk (fX ≫ sB))]
    (d : S.CoarseDatum M φ hφ H) :
    IsLogSmoothOver sB DB d.logSmoothCoarseModel.2.1 d.logSmoothCoarseModel.1 := by
  classical
  set T := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)) with hT
  haveI hlftB : LocallyOfFiniteType sB := hB.isVariety.toLocallyOfFiniteType
  have hlogX : IsLogSmoothOver sB DB fX DX := isLogSmoothOver_of_seq S
  haveI hlftX : LocallyOfFiniteType (fX ≫ sB) := locallyOfFiniteType_of_logSmooth_sm hlogX
  have hlogZ : IsLogSmoothOver sB DB (H.subschemeι ≫ fX) (DX.comap H.subschemeι).radical :=
    hlogX.subscheme_of_isSubmanifoldOverBase hH
  haveI hnormZ : IsNormal H.subscheme := hlogZ.isNormal
  haveI hlftZ : LocallyOfFiniteType ((H.subschemeι ≫ fX) ≫ sB) := by
    rw [Category.assoc]; infer_instance
  haveI : IsLocallyNoetherian H.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian ((H.subschemeι ≫ fX) ≫ sB)
  haveI hintZ : IsIntegral H.subscheme := by
    haveI : IsReduced H.subscheme := inferInstance
    exact isIntegral_of_irreducibleSpace_of_isReduced _
  letI instZ : ModObj T (Over.mk ((H.subschemeι ≫ fX) ≫ sB)) :=
    ‹ModObj T (Over.mk (H.subschemeι ≫ fX ≫ sB))›
  haveI hZm : IsModHom T (Over.homMk H.subschemeι (Category.assoc _ _ _).symm :
      Over.mk ((H.subschemeι ≫ fX) ≫ sB) ⟶ Over.mk (fX ≫ sB)) :=
    ‹IsModHom T (Over.homMk H.subschemeι rfl :
      Over.mk (H.subschemeι ≫ fX ≫ sB) ⟶ Over.mk (fX ≫ sB))›
  have hactX : IsLogAction T sB fX DX :=
    isLogAction_of_smul_eq_cm T _ φ.hom.hom hφ (seq_isLogAction_cm S)
  have hactZ : IsLogAction T sB (H.subschemeι ≫ fX) (DX.comap H.subschemeι).radical :=
    isLogAction_subscheme_cm hactX
  have hZ' : ModObj.smul (M := T) (X := Over.mk ((H.subschemeι ≫ fX) ≫ sB)) ≫
        Over.homMk (V := Over.mk (fX ≫ sB)) H.subschemeι =
      (φ.hom.hom ⊗ₘ Over.homMk (V := Over.mk (fX ≫ sB)) H.subschemeι) ≫ act.smul := by
    exact smul_comp_tensorHom_cm T _ φ.hom.hom
      (Over.homMk H.subschemeι (Category.assoc _ _ _).symm :
        Over.mk ((H.subschemeι ≫ fX) ≫ sB) ⟶ Over.mk (fX ≫ sB)) hφ
  have hsimple : ∀ x : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk ((H.subschemeι ≫ fX) ≫ sB),
      IsSimpleActionAt T ((H.subschemeι ≫ fX) ≫ sB) (DX.comap H.subschemeι).radical x :=
    fun x => CobordantSequence.isSimpleActionAt_subscheme hB S hH T φ.hom.hom hZ' x
  have hfin : ∀ z : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk ((H.subschemeι ≫ fX) ≫ sB),
      (pointStabilizer T (Over.mk ((H.subschemeι ≫ fX) ≫ sB)) z :
        Set (𝟙_ (Over (Spec (.of k))) ⟶ T)).Finite :=
    fun z => finite_stabilizer_aux _ act (CobordantSequence.isSimpleAction hB S) φ hφ
      H.subschemeι z
  have hZtor := IsLogSmoothOver.torificBlowUp (f := H.subschemeι ≫ fX) hB hlogZ hactZ hsimple
    hfin d.isGoodQuotient_πZ d.isTorificFamily d.finite_irreducibleComponents
  set b := normalizedBlowUp (torificIdeal (Over.mk (H.subschemeι ≫ fX ≫ sB)) d.πZ d.l)
    d.finite_irreducibleComponents with hbdef
  set Dtor := torificBoundary (Over.mk (H.subschemeι ≫ fX ≫ sB)) d.πZ d.l
    d.finite_irreducibleComponents (DX.comap H.subschemeι).radical with hDtor
  letI instTor : ModObj T (Over.mk ((b ≫ (H.subschemeι ≫ fX)) ≫ sB)) := d.actTor
  haveI hbm : IsModHom T (Over.homMk b (Category.assoc _ _ _) :
      Over.mk ((b ≫ (H.subschemeι ≫ fX)) ≫ sB) ⟶ Over.mk ((H.subschemeι ≫ fX) ≫ sB)) :=
    d.isModHom_b
  have hactTor : IsLogAction T sB (b ≫ (H.subschemeι ≫ fX)) Dtor := by
    refine ⟨?_, ?_⟩
    · have e1 := congrArg Over.Hom.left (IsModHom.smul_hom (A := T)
        (f := (Over.homMk b (Category.assoc _ _ _) :
          Over.mk ((b ≫ (H.subschemeι ≫ fX)) ≫ sB) ⟶ Over.mk ((H.subschemeι ≫ fX) ≫ sB))))
      have e2 := congrArg Over.Hom.left (whiskerLeft_snd T
        (Over.homMk b (Category.assoc _ _ _) :
          Over.mk ((b ≫ (H.subschemeι ≫ fX)) ≫ sB) ⟶ Over.mk ((H.subschemeι ≫ fX) ≫ sB)))
      rw [Over.comp_left, Over.comp_left] at e1 e2
      have h3 := congrArg (· ≫ (H.subschemeι ≫ fX)) e1
      have h4 := congrArg (· ≫ (H.subschemeι ≫ fX)) e2
      simp only [Category.assoc] at h3 h4
      refine h3.trans ?_
      rw [hactZ.smul_comp]
      exact h4
    · letI : ModObj T (Over.mk (b ≫ (Over.mk (H.subschemeι ≫ fX ≫ sB)).hom)) := d.actTor
      letI : IsModHom T (Over.homMk b rfl :
          Over.mk (b ≫ (Over.mk (H.subschemeι ≫ fX ≫ sB)).hom) ⟶
            Over.mk (H.subschemeι ≫ fX ≫ sB)) := d.isModHom_b
      exact IsGoodQuotient.torificBoundary_comap_smul_eq_comap_snd
        (Over.mk (H.subschemeι ≫ fX ≫ sB)) d.isGoodQuotient_πZ d.isTorificFamily.sum_eq_zero
        d.finite_irreducibleComponents _ hactZ.comap_eq
  have hfinTor : ∀ x : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk ((b ≫ (H.subschemeι ≫ fX)) ≫ sB),
      (pointStabilizer T (Over.mk ((b ≫ (H.subschemeι ≫ fX)) ≫ sB)) x :
        Set (𝟙_ (Over (Spec (.of k))) ⟶ T)).Finite :=
    fun x => finite_stabilizer_of_isModHom_cm T
      (Over.homMk b (Category.assoc _ _ _) :
        Over.mk ((b ≫ (H.subschemeι ≫ fX)) ≫ sB) ⟶ Over.mk ((H.subschemeι ≫ fX) ≫ sB)) hfin x
  letI instTor2 : ModObj T (Over.mk ((normalizedBlowUp
      (torificIdeal (Over.mk ((H.subschemeι ≫ fX) ≫ sB)) d.πZ d.l)
      d.finite_irreducibleComponents ≫ (H.subschemeι ≫ fX)) ≫ sB)) := d.actTor
  have htor : ∀ x : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk ((b ≫ (H.subschemeι ≫ fX)) ≫ sB),
      IsToroidalActionAt T ((b ≫ (H.subschemeι ≫ fX)) ≫ sB) Dtor x := fun x =>
    IsLogSmoothOver.isToroidalActionAt_torificBlowUp (f := H.subschemeι ≫ fX) hB hlogZ hactZ
      hsimple hfin d.isGoodQuotient_πZ d.isTorificFamily d.finite_irreducibleComponents hactTor
      hbm x
  haveI hqcX : QuasiCompact (fX ≫ sB) := by
    have hqcW : QuasiCompact (f ≫ sB) := hW.quasiCompact
    haveI : IsAffineHom d.πn := d.isGoodQuotient_πn.1
    haveI : QuasiCompact d.ρn := d.isGrothendieckProjective_ρn.quasiCompact
    have h0 : fX = d.πn ≫ d.ρn ≫ f := by
      have h := seq_fX_eq S
      rw [← d.πn_comp_ρn, Category.assoc] at h
      exact h
    have : fX ≫ sB = d.πn ≫ d.ρn ≫ f ≫ sB :=
      (congrArg (· ≫ sB) h0).trans (by simp only [Category.assoc])
    rw [this]
    infer_instance
  haveI hqcZ : QuasiCompact ((H.subschemeι ≫ fX) ≫ sB) := by
    rw [Category.assoc]; infer_instance
  haveI : IsLocallyNoetherian (Over.mk (H.subschemeι ≫ fX ≫ sB)).left :=
    inferInstanceAs (IsLocallyNoetherian H.subscheme)
  haveI hμ : IsProper (blowUpToBase (torificIdeal (Over.mk (H.subschemeι ≫ fX ≫ sB)) d.πZ d.l)) :=
    isProper_blowUpToBase _
  haveI hlft1 : LocallyOfFiniteType (blowUpToBase
      (torificIdeal (Over.mk (H.subschemeι ≫ fX ≫ sB)) d.πZ d.l) ≫ (H.subschemeι ≫ fX) ≫ sB) :=
    inferInstance
  haveI hfinν : IsFinite ((blowUp
      (torificIdeal (Over.mk (H.subschemeι ≫ fX ≫ sB)) d.πZ d.l)).normalization
        d.finite_irreducibleComponents) :=
    Scheme.isFinite_normalization (isNagataScheme_of_locallyOfFiniteType_over_field k
      (blowUpToBase (torificIdeal (Over.mk (H.subschemeι ≫ fX ≫ sB)) d.πZ d.l) ≫
        (H.subschemeι ≫ fX) ≫ sB)) d.finite_irreducibleComponents
  haveI hlftTor : LocallyOfFiniteType ((b ≫ (H.subschemeι ≫ fX)) ≫ sB) := by
    rw [Category.assoc]
    show LocallyOfFiniteType (((blowUp
      (torificIdeal (Over.mk (H.subschemeι ≫ fX ≫ sB)) d.πZ d.l)).normalization
        d.finite_irreducibleComponents ≫ blowUpToBase
          (torificIdeal (Over.mk (H.subschemeι ≫ fX ≫ sB)) d.πZ d.l)) ≫
            (H.subschemeι ≫ fX) ≫ sB)
    rw [Category.assoc]
    infer_instance
  haveI hqcTor : QuasiCompact ((b ≫ (H.subschemeι ≫ fX)) ≫ sB) := by
    rw [Category.assoc]
    show QuasiCompact (((blowUp
      (torificIdeal (Over.mk (H.subschemeι ≫ fX ≫ sB)) d.πZ d.l)).normalization
        d.finite_irreducibleComponents ≫ blowUpToBase
          (torificIdeal (Over.mk (H.subschemeι ≫ fX ≫ sB)) d.πZ d.l)) ≫
            (H.subschemeι ≫ fX) ≫ sB)
    rw [Category.assoc]
    infer_instance
  have hf : d.πtor ≫ d.logSmoothCoarseModel.2.1 = b ≫ (H.subschemeι ≫ fX) := by
    have h1 := congrArg (· ≫ f) d.πtor_comp_logSmoothCoarseModel_snd_snd
    simp only [Category.assoc] at h1
    rw [← seq_fX_eq S] at h1
    exact h1
  have hres := IsLogSmoothOver.of_isGoodQuotient (f := b ≫ (H.subschemeι ≫ fX)) (DW := Dtor)
    hZtor hactTor hfinTor htor d.isGoodQuotient_πtor hf
  have hD : d.logSmoothCoarseModel.1 = (Dtor.map d.πtor).radical := by
    letI := d.actTor
    have himg := IsGoodQuotient.image_support_eq_support_map d.isGoodQuotient_πtor Dtor
      hactTor.comap_eq
    have h1 : d.logSmoothCoarseModel.1 = Scheme.IdealSheafData.vanishingIdeal
        (TopologicalSpace.Closeds.closure (d.πtor.base '' (Dtor.support : Set _))) := rfl
    rw [h1, ← Scheme.IdealSheafData.vanishingIdeal_support (I := Dtor.map d.πtor)]
    congr 1
    refine TopologicalSpace.Closeds.ext ?_
    rw [TopologicalSpace.Closeds.coe_closure]
    exact (congrArg closure himg).trans (Scheme.IdealSheafData.support (Dtor.map d.πtor)).isClosed.closure_eq
  rw [hD]
  exact hres

end MMP
