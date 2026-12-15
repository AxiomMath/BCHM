module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Quotient.CoarseModel.CoarseDatum
public import MMP.AlgebraicGeometry.Morphisms.ClosedPointsFiniteTypeField
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.SimpleAction
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Normal
public import MMP.AlgebraicGeometry.GoodQuotient.ClosedInvariant
public import MMP.AlgebraicGeometry.Toroidal.Torification.ActionLift
public import MMP.AlgebraicGeometry.Toroidal.Torification.Quotient.GoodQuotientExists
public import MMP.AlgebraicGeometry.Toroidal.Torification.TorificFamilyExists
public import MMP.AlgebraicGeometry.Toroidal.QuotientTower.Tower
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.LogSmooth
import all MMP.AlgebraicGeometry.Toroidal.Action.StableSubmanifoldSimple

/-!
# Existence of coarse data for a cobordant sequence

Let `(B, D_B)` be an SNC base over an algebraically closed field `k` of characteristic zero, let
`(W_n, T_n) → ⋯ → (W_0, 1)` be a cobordant sequence (`CobordantSequence`) on a log smooth
`B`-scheme `(W_0, D_{W_0}, f_0)` with `W_0` quasi-projective over `k`, and let `Z ⊆ W_n` be an
irreducible `T_n`-stable closed `B`-submanifold (`IsSubmanifoldOverBase`) on a dense open subset
of which `T_n` acts freely. Then `Z` has a coarse datum (`CobordantSequence.CoarseDatum`): good
quotients `π_n : W_n → Y_n` and `π_Z : Z → Y_Z`, a projective `ρ_n : Y_n → W_0` lifting
`σ_{n,0}` which is an isomorphism over the untouched locus, a closed immersion `Y_Z → Y_n`, a
torific family for `Z` with an equivariant action on the torific blow-up `Z^tor → Z`, and a good
quotient `Z^tor → Y^tor` with `Y^tor` integral and projective and birational over `Y_Z`.

## Main results

* `CobordantSequence.nonempty_coarseDatum`: an irreducible `T_n`-stable `B`-submanifold of `W_n`,
  on a dense open subset of which `T_n` acts freely, has a coarse datum.

## Implementation notes

* Abramovich–Temkin–Włodarczyk work over `ℂ`; here `k` is any algebraically closed field of
  characteristic zero, and `(B, D_B)` is an SNC base (`IsSNCBase`), the standing assumption of
  Abramovich–Temkin–Włodarczyk.
  "`W_0` quasi-projective" is `AlgebraicGeometry.IsQuasiProjective` of `W_0 → B → Spec k`.
* As in `CobordantSequence.CoarseDatum`, the torus `T_n` is identified with `Spec k[M]` by an
  isomorphism of monoid objects `φ`, and `Spec k[M]` acts on `W_n` through `φ`. The group `M` is
  taken free of finite rank, the case `M = ℤⁿ` of Abramovich–Temkin–Włodarczyk; this is forced
  by `φ`, since `M` is the character group of `T_n ≅ 𝔾ₘⁿ`.
* `Z` is given by its ideal sheaf `H`; its `T_n`-stability is an action of `Spec k[M]` on
  `H.subscheme` for which the inclusion `H.subschemeι` is equivariant. The codimension `m` of the
  submanifold is arbitrary.
* "`T_n` acts freely on the open `U ⊆ Z`" is the scheme-theoretic condition that
  `T_n × U → W_n × W_n`, `(t, u) ↦ (t · u, u)`, is a monomorphism.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], App. A
* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*]
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial
open CategoryTheory.Limits

universe u

attribute [local instance] Hom.group

namespace MMP

section CoarseModelAux

/-- The structure morphism of the last scheme of a cobordant sequence is the structure morphism
of `W` composed with the composite of the blow-ups. -/
private theorem seq_fX_eq {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) :
    fX = (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
      (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S) ≫ f := by
  induction S with
  | nil _ => exact (Category.id_comp _).symm
  | @snoc n X fX DX act s₀ S K d hK cK cw X' σ s act' hc sc ss hX hA ih =>
    exact (congrArg (fun g => σ ≫ g) ih).trans (Category.assoc _ _ _).symm

/-- A locally Noetherian scheme has finitely many irreducible components in each quasi-compact
open. -/
private theorem finite_irreducibleComponents_aux {X : Scheme.{u}} [IsLocallyNoetherian X]
    (U : X.Opens) (hU : IsCompact (U : Set X)) : (irreducibleComponents U).Finite := by
  haveI : CompactSpace U := isCompact_iff_compactSpace.1 hU
  haveI : AlgebraicGeometry.IsNoetherian U.toScheme := {}
  haveI : TopologicalSpace.NoetherianSpace U := inferInstance
  exact TopologicalSpace.NoetherianSpace.finite_irreducibleComponents

/-- The blow-up of a locally Noetherian scheme has finitely many irreducible components in each
quasi-compact open. -/
private theorem finite_irreducibleComponents_blowUp_aux {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) :
    ∀ U : (blowUp I).Opens, IsCompact (U : Set (blowUp I)) →
      (irreducibleComponents U).Finite := by
  haveI : IsLocallyNoetherian (blowUp I) :=
    LocallyOfFiniteType.isLocallyNoetherian (blowUpToBase I)
  exact fun U hU => finite_irreducibleComponents_aux U hU

/-- The stabilizers of the `k`-points of a stable closed subscheme `Z ⊆ X` are finite when the
action of `T ≅ Spec k[M]` on `X` is simple. -/
private theorem finite_stabilizer_aux {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
    {X : Scheme.{u}} {p : X ⟶ Spec (.of k)} {DX : X.IdealSheafData}
    (T : Mon (Over (Spec (.of k)))) (act : ModObj T.X (Over.mk p))
    [LocallyOfFiniteType p]
    (hS : @IsSimpleAction k _ T.X _ X p act DX)
    (φ : Mon.mk ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) ≅ T)
    [actM : ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) (Over.mk p)]
    (hφ : actM.smul = (φ.hom.hom ▷ Over.mk p) ≫ act.smul)
    {Z : Scheme.{u}} (j : Z ⟶ X)
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) (Over.mk (j ≫ p))]
    [IsModHom ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.homMk j rfl : Over.mk (j ≫ p) ⟶ Over.mk p)]
    (z : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (j ≫ p)) :
    (pointStabilizer ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.mk (j ≫ p)) z : Set (𝟙_ (Over (Spec (.of k))) ⟶
        (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))).Finite := by
  set G := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)) with hG
  set i : Over.mk (j ≫ p) ⟶ Over.mk p := Over.homMk j rfl with hi
  set zj : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk p := z ≫ i with hzj
  set w : X := zj.left (IsLocalRing.closedPoint k) with hw
  have hwc : IsClosed ({w} : Set X) := by
    have := isClosed_image_of_lft_sm p (𝟙 (Spec (.of k))) zj.left
      (by simpa using Over.w zj) (IsLocalRing.closedPoint k)
      (IsLocalRing.isClosed_singleton_closedPoint k)
    exact this
  have hF := hS.finite_stabilizer w hwc
  have hinj : Function.Injective (fun t : 𝟙_ (Over (Spec (.of k))) ⟶ G => t ≫ φ.hom.hom) := by
    intro a b hab
    haveI : IsIso φ.hom.hom := inferInstance
    exact (cancel_mono φ.hom.hom).1 hab
  refine (hF.preimage (hinj.injOn)).subset ?_
  intro t ht
  rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Hom.smul_def] at ht
  show (lift (toUnit (Over.mk p) ≫ t ≫ φ.hom.hom) (𝟙 _) ≫
    ModObj.smul (M := T.X) (X := Over.mk p)).left w = w
  have hx : zj ≫ lift (toUnit (Over.mk p) ≫ t ≫ φ.hom.hom) (𝟙 _) ≫
      ModObj.smul (M := T.X) (X := Over.mk p) = zj := by
    rw [← Category.assoc, comp_lift, ← Category.assoc,
      Subsingleton.elim (zj ≫ toUnit _) (𝟙 _)]
    simp only [Category.id_comp, Category.comp_id]
    have e : lift (t ≫ φ.hom.hom) zj = lift t z ≫ (G ◁ i) ≫ (φ.hom.hom ▷ Over.mk p) := by
      rw [← Category.assoc, lift_whiskerLeft, lift_whiskerRight]
    have h2 : G ◁ i ≫ ModObj.smul (M := G) (X := Over.mk p) =
        ModObj.smul (M := G) (X := Over.mk (j ≫ p)) ≫ i :=
      (IsModHom.smul_hom (A := G) (f := i)).symm
    rw [e, Category.assoc, Category.assoc, ← hφ, h2, ← Category.assoc, ht]
  have := congrArg (fun g => g.left (IsLocalRing.closedPoint k)) hx
  exact this

/-- The unit of a monoid object acts trivially on a point. -/
private theorem lift_unit_smul_aux {k : Type u} [Field k] (T : Mon (Over (Spec (.of k))))
    (X' : Over (Spec (.of k))) [act : ModObj T.X X'] (x : 𝟙_ (Over (Spec (.of k))) ⟶ X') :
    lift (toUnit _ ≫ MonObj.one (X := T.X)) x ≫ act.smul = x := by
  have h1 := ModObj.one_smul (M := T.X) X'
  have h2 : lift (toUnit _ ≫ MonObj.one (X := T.X)) x =
      x ≫ (λ_ X').inv ≫ (MonObj.one (X := T.X) ▷ X') := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [h2]
  simp only [Category.assoc]
  have h3 : MonObj.one (X := T.X) ▷ X' ≫ ModObj.smul (M := T.X) (X := X') = (λ_ X').hom := h1
  rw [h3]
  simp

/-- If the action is free on a nonempty open subset of a stable closed subscheme, some `k`-point
of the subscheme has trivial stabilizer. -/
private theorem exists_free_point_aux {k : Type u} [Field k] [IsAlgClosed k] {M : Type u}
    [AddCommGroup M] {X : Scheme.{u}} {p : X ⟶ Spec (.of k)}
    (T : Mon (Over (Spec (.of k)))) (act : ModObj T.X (Over.mk p))
    (φ : Mon.mk ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) ≅ T)
    [actM : ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) (Over.mk p)]
    (hφ : actM.smul = (φ.hom.hom ▷ Over.mk p) ≫ act.smul)
    {Z : Scheme.{u}} (j : Z ⟶ X)
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) (Over.mk (j ≫ p))]
    [IsModHom ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.homMk j rfl : Over.mk (j ≫ p) ⟶ Over.mk p)]
    [LocallyOfFiniteType (j ≫ p)]
    (U : Z.Opens) (hU : (U : Set Z).Nonempty)
    (hmono : Mono (pullback.fst (snd T.X (Over.mk p)).left (U.ι ≫ j) ≫
      (lift act.smul (snd _ (Over.mk p))).left)) :
    ∃ z : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (j ≫ p),
      pointStabilizer ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
        (Over.mk (j ≫ p)) z = ⊥ := by
  classical
  set G := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)) with hG
  haveI : LocallyOfFiniteType (U.ι ≫ j ≫ p) := inferInstance
  obtain ⟨u, -, huc⟩ := (closedPoints_of_locallyOfFiniteType_field k).2.1 (U.ι ≫ j ≫ p) Set.univ
    isClosed_univ ⟨⟨hU.some, hU.some_mem⟩, trivial⟩
  set zU := pointOfClosedPoint (U.ι ≫ j ≫ p) u huc with hzU
  have hzU' : zU ≫ U.ι ≫ j ≫ p = 𝟙 _ := pointOfClosedPoint_comp _ _ _
  set z0 : Spec (.of k) ⟶ Z := zU ≫ U.ι with hz0
  let z : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (j ≫ p) :=
    Over.homMk z0 (by simpa [hz0] using hzU')
  refine ⟨z, ?_⟩
  rw [eq_bot_iff]
  intro t ht
  rw [Subgroup.mem_bot]
  rw [MulAction.mem_stabilizer_iff, Hom.smul_def] at ht
  set i : Over.mk (j ≫ p) ⟶ Over.mk p := Over.homMk j rfl with hi
  set zj : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk p := z ≫ i with hzj
  have h1 : lift (t ≫ φ.hom.hom) zj ≫ ModObj.smul (M := T.X) (X := Over.mk p) = zj := by
    have e : lift (t ≫ φ.hom.hom) zj = lift t z ≫ (G ◁ i) ≫ (φ.hom.hom ▷ Over.mk p) := by
      rw [← Category.assoc, lift_whiskerLeft, lift_whiskerRight]
    have h2 : G ◁ i ≫ ModObj.smul (M := G) (X := Over.mk p) =
        ModObj.smul (M := G) (X := Over.mk (j ≫ p)) ≫ i :=
      (IsModHom.smul_hom (A := G) (f := i)).symm
    rw [e, Category.assoc, Category.assoc, ← hφ, h2, ← Category.assoc, ht]
  have h2 : lift (toUnit _ ≫ MonObj.one (X := T.X)) zj ≫ ModObj.smul (M := T.X) (X := Over.mk p)
      = zj := lift_unit_smul_aux T (Over.mk p) zj
  have hc : ∀ t' : 𝟙_ (Over (Spec (.of k))) ⟶ T.X,
      lift t' zj ≫ ModObj.smul (M := T.X) (X := Over.mk p) = zj →
      ∃ a : Spec (.of k) ⟶ pullback (snd T.X (Over.mk p)).left (U.ι ≫ j),
        a ≫ pullback.fst _ _ ≫ (lift act.smul (snd _ (Over.mk p))).left =
          (lift zj zj).left ∧ a ≫ pullback.fst _ _ ≫ (fst T.X (Over.mk p)).left = t'.left := by
    intro t' ht'
    have hcond : (lift t' zj).left ≫ (snd T.X (Over.mk p)).left = zU ≫ U.ι ≫ j := by
      rw [← Over.comp_left, lift_snd]; rfl
    refine ⟨pullback.lift (lift t' zj).left zU hcond, ?_, ?_⟩
    · rw [pullback.lift_fst_assoc, ← Over.comp_left, comp_lift, ht', lift_snd]
    · rw [pullback.lift_fst_assoc, ← Over.comp_left, lift_fst]
  obtain ⟨a1, ha1, ha1'⟩ := hc _ h1
  obtain ⟨a2, ha2, ha2'⟩ := hc _ h2
  have : a1 = a2 := by
    rw [← cancel_mono (pullback.fst (snd T.X (Over.mk p)).left (U.ι ≫ j) ≫
      (lift act.smul (snd _ (Over.mk p))).left)]
    rw [ha1, ha2]
  have h3 : (t ≫ φ.hom.hom).left = (toUnit _ ≫ MonObj.one (X := T.X)).left := by
    rw [← ha1', ← ha2', this]
  have h4 : t ≫ φ.hom.hom = toUnit _ ≫ MonObj.one (X := T.X) := Over.OverMorphism.ext h3
  have h5 : (1 : 𝟙_ (Over (Spec (.of k))) ⟶ G) ≫ φ.hom.hom =
      toUnit _ ≫ MonObj.one (X := T.X) := by
    rw [Hom.one_def, Category.assoc]
    congr 1
    exact IsMonHom.one_hom φ.hom.hom
  exact (cancel_mono φ.hom.hom).1 (h4.trans h5.symm)

end CoarseModelAux

/-- **Existence of coarse data.** Let `S` be a cobordant sequence over an SNC base on the log
smooth `B`-scheme `(W, D_W, f)`, `W` quasi-projective over `k`, ending at `W_n = X` with the
action `act` of `T_n`, identified with `Spec k[M]` by `φ`. Let `Z = H.subscheme` be an
irreducible `T_n`-stable `B`-submanifold of `X` on a dense open subset `U` of which `T_n` acts
freely, i.e. `T_n × U ⟶ X × X`, `(t, u) ↦ (t · u, u)`, is a monomorphism. Then `Z` has a coarse
datum. -/
@[mmp "thm_tzn1_qt_coarse_model"]
public theorem CobordantSequence.nonempty_coarseDatum {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (hB : IsSNCBase sB DB) (hW : IsQuasiProjective (f ≫ sB)) {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s)
    (M : Type u) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (φ : Mon.mk ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) ≅
      Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n)
    [actM : ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.mk (fX ≫ sB))]
    (hφ : actM.smul = (φ.hom.hom ▷ Over.mk (fX ≫ sB)) ≫ act.smul)
    (H : X.IdealSheafData) {m : ℕ} (hH : IsSubmanifoldOverBase sB DB fX DX H m)
    [IrreducibleSpace H.subscheme]
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.mk (H.subschemeι ≫ fX ≫ sB))]
    [IsModHom ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.homMk H.subschemeι rfl :
        Over.mk (H.subschemeι ≫ fX ≫ sB) ⟶ Over.mk (fX ≫ sB))]
    (hfree : ∃ U : H.subscheme.Opens, Dense (U : Set H.subscheme) ∧
      Mono (pullback.fst
          (snd (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
            (Over.mk (fX ≫ sB))).left
          (U.ι ≫ H.subschemeι) ≫
        (lift act.smul (snd _ (Over.mk (fX ≫ sB)))).left)) :
    Nonempty (S.CoarseDatum M φ hφ H) := by
  classical
  have hlogX : IsLogSmoothOver sB DB fX DX := isLogSmoothOver_of_seq S
  haveI hlftX : LocallyOfFiniteType (fX ≫ sB) := locallyOfFiniteType_of_logSmooth_sm hlogX
  have hlogZ := hlogX.subscheme_of_isSubmanifoldOverBase hH
  haveI hnormZ : IsNormal H.subscheme := hlogZ.isNormal
  haveI hlftZ : LocallyOfFiniteType (H.subschemeι ≫ fX ≫ sB) := inferInstance
  haveI : IsLocallyNoetherian H.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (H.subschemeι ≫ fX ≫ sB)
  haveI hintZ : IsIntegral H.subscheme := by
    haveI : IsReduced H.subscheme := inferInstance
    exact isIntegral_of_irreducibleSpace_of_isReduced _
  obtain ⟨Yn, πn, ρn, hπn, hρn, hπρ, hρU⟩ :=
    S.exists_isGoodQuotient_isGrothendieckProjective hB hW M φ hφ
  haveI hπaff : IsAffineHom πn := hπn.1
  haveI hqcW : QuasiCompact (f ≫ sB) := hW.quasiCompact
  haveI hqcρ : QuasiCompact ρn := hρn.quasiCompact
  haveI hqcX : QuasiCompact (fX ≫ sB) := by
    have : fX ≫ sB = πn ≫ ρn ≫ f ≫ sB := by
      rw [seq_fX_eq S, ← hπρ]
      exact Category.assoc _ _ _
    rw [this]
    infer_instance
  haveI hqcZ : QuasiCompact (H.subschemeι ≫ fX ≫ sB) := inferInstance
  haveI : IsClosedImmersion
      (Over.homMk H.subschemeι rfl :
        Over.mk (H.subschemeι ≫ fX ≫ sB) ⟶ Over.mk (fX ≫ sB)).left :=
    inferInstanceAs (IsClosedImmersion H.subschemeι)
  have hπZ := IsGoodQuotient.toImage_comp hπn
    (Over.homMk H.subschemeι rfl : Over.mk (H.subschemeι ≫ fX ≫ sB) ⟶ Over.mk (fX ≫ sB))
  have hπZ' : IsGoodQuotient (X := Over.mk (H.subschemeι ≫ fX ≫ sB)) M
      (H.subschemeι ≫ πn).toImage := hπZ
  have hfin : ∀ z : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (H.subschemeι ≫ fX ≫ sB),
      (pointStabilizer ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
        (Over.mk (H.subschemeι ≫ fX ≫ sB)) z : Set (𝟙_ (Over (Spec (.of k))) ⟶
          (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))).Finite :=
    fun z => finite_stabilizer_aux _ act (CobordantSequence.isSimpleAction hB S) φ hφ
      H.subschemeι z
  obtain ⟨U, hUd, hUm⟩ := hfree
  have hfreept := exists_free_point_aux _ act φ hφ H.subschemeι U hUd.nonempty hUm
  haveI : AddGroup.FG M := Module.Finite.iff_addGroup_fg.1 inferInstance
  haveI : LocallyOfFiniteType (Over.mk (H.subschemeι ≫ fX ≫ sB)).hom := hlftZ
  haveI : QuasiCompact (Over.mk (H.subschemeι ≫ fX ≫ sB)).hom := hqcZ
  obtain ⟨m', l, hl⟩ := IsGoodQuotient.exists_isTorificFamily
    (Z := Over.mk (H.subschemeι ≫ fX ≫ sB)) hπZ' hfin
  have hl' : ∑ j, l j = 0 := hl.sum_eq_zero
  haveI : IsLocallyNoetherian (Over.mk (H.subschemeι ≫ fX ≫ sB)).left :=
    inferInstanceAs (IsLocallyNoetherian H.subscheme)
  have hI := finite_irreducibleComponents_blowUp_aux
    (torificIdeal (Over.mk (H.subschemeι ≫ fX ≫ sB)) (H.subschemeι ≫ πn).toImage l)
  haveI : IsNormal (Over.mk (H.subschemeι ≫ fX ≫ sB)).left := hnormZ
  obtain ⟨actTor, hb, -⟩ := IsGoodQuotient.existsUnique_torificBlowUp_action
    (Over.mk (H.subschemeι ≫ fX ≫ sB)) hπZ' hl' hI
  haveI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace (f ≫ sB)
  haveI : QuasiSeparated (f ≫ sB) := by
    obtain ⟨L, hL, hamp⟩ := hW.2
    haveI := hL
    exact hamp.quasiSeparated
  haveI : QuasiSeparatedSpace W := quasiSeparatedSpace_of_quasiSeparated (f ≫ sB)
  have hY : IsQuasiProjective ((H.subschemeι ≫ πn).imageι ≫ ρn ≫ f ≫ sB) := by
    have h1 : IsQuasiProjective ((H.subschemeι ≫ πn).imageι ≫ ρn) :=
      isQuasiProjective_of_isProjective
        (Stacks.QuasiProjectiveCompactification.isProjective_comp_of_isClosedImmersion _ _
          inferInstance hρn)
    have := IsQuasiProjective.comp _ _ h1 hW
    simpa only [Category.assoc] using this
  letI := actTor
  haveI : IsIntegral (Over.mk (H.subschemeι ≫ fX ≫ sB)).left := hintZ
  obtain ⟨Ytor, πtor, p, hgq, hint, hproj, hcomm, hOpen⟩ :=
    IsGoodQuotient.exists_isGoodQuotient_normalizedBlowUp_torificIdeal
      (Z := Over.mk (H.subschemeι ≫ fX ≫ sB)) hπZ' hY hfin hfreept hl' hI hb
  exact ⟨{
    Yn := Yn, πn := πn, ρn := ρn, isGoodQuotient_πn := hπn, isGrothendieckProjective_ρn := hρn,
    πn_comp_ρn := hπρ, isIso_ρn_restrict := hρU, YZ := (H.subschemeι ≫ πn).image,
    ι := (H.subschemeι ≫ πn).imageι, isClosedImmersion_ι := inferInstance,
    πZ := (H.subschemeι ≫ πn).toImage, isGoodQuotient_πZ := hπZ',
    πZ_comp_ι := Scheme.Hom.toImage_imageι _, m := m', l := l, isTorificFamily := hl,
    finite_irreducibleComponents := hI, actTor := actTor, isModHom_b := hb, Ytor := Ytor,
    πtor := πtor, isGoodQuotient_πtor := hgq, isIntegral_Ytor := hint, p := p,
    isGrothendieckProjective_p := hproj, πtor_comp_p := hcomm,
    exists_isIso_p_restrict := hOpen }⟩

end MMP
