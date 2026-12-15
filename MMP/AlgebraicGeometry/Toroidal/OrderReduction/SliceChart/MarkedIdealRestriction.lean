module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Functor.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.Defs
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.MaximalOrder
public import MMP.AlgebraicGeometry.Toroidal.Action.TorusAction
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.Dimension
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothDerivativeIdeals
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.MaximalOrderCriterion

/-!
# Slice restrictions of marked ideals of maximal order

Let `(B, D_B)` be an SNC base over a field `k` of characteristic zero, `(W_0, D_{W_0}, f)` a log
smooth `B`-scheme all of whose toroidal charts have relative logarithmic dimension at most `n`, and
let `W_i`, with its action of the torus `T_i`, be the end of a cobordant sequence on `W_0`
(`CobordantSequence`). Let `(J, b)` be a marked ideal on `W_i` of maximal order
(`MarkedIdeal.HasMaximalLogOrder`) with `b ≥ 1` and `J` stable under the action of `T_i`, and let
`ρ : T_i × S → W_i` be a slice chart (`SliceChart`), with unit section `ι : S → T_i × S`,
`x ↦ (1, x)`. Then the triple `(S, ι^* ρ^* J, b)` lies in the class `𝒞_n^max` of
`IsLogOrderReductionFunctor`: `(B, D_B)` is an SNC base, `S` is a log smooth `B`-scheme all of
whose toroidal charts have relative logarithmic dimension at most `n`, `b ≥ 1`, and
`(ι^* ρ^* J, b)` has maximal order.

## Main results

* `CobordantSequence.mem_maxOrderClass_of_sliceChart`: the slice restriction `(S, ι^* ρ^* J, b)`
  of a `T_i`-stable marked ideal of maximal order lies in `𝒞_n^max`.

## Implementation notes

* The class `𝒞_n^max` is the local predicate of `IsLogOrderReductionFunctor` (with
  `maxOrder = true`); the conclusion is its defining conjunction, written out.
* The pullback `ι^* ρ^* J` is `(J.comap ρ).comap ι`, with `ι = lift (toUnit S ≫ η) (𝟙 S)` in
  `Over (Spec k)`, and `T_i`-stability of `J` is `J.comap act = J.comap pr`, as in `IsLogAction`.
* No hypothesis `n ≥ 0` is imposed: for `n < 0` the dimension hypothesis forces `W_0` to be
  empty, and then so are `W_i` and `S`.
* The base is any field of characteristic zero rather than `ℂ`; characteristic zero is needed to
  compare relative logarithmic dimensions and derivative ideals along smooth morphisms.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*],
  arXiv:2007.13846
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

section SliceClass

/-- A `G`-stable ideal sheaf on `Y` pulls back along a chart `ρ : G × Z → Y`, equivariant for
translation on the first factor, to the pullback of its restriction to the unit section
`ι : z ↦ (1, z)`. -/
private theorem comap_eq_comap_snd_comap_lift_one {S₀ : Scheme.{u}} (G Z Y : Over S₀) [MonObj G]
    [ModObj G Y] (ρ : G ⊗ Z ⟶ Y)
    (hρ : (α_ G G Z).inv ≫ (MonObj.mul ▷ Z) ≫ ρ = (G ◁ ρ) ≫ ModObj.smul (M := G) (X := Y))
    {J : Y.left.IdealSheafData}
    (hJ : J.comap (ModObj.smul (M := G) (X := Y)).left = J.comap (snd G Y).left) :
    J.comap ρ.left = ((J.comap ρ.left).comap
      (lift (toUnit Z ≫ MonObj.one) (𝟙 Z) : Z ⟶ G ⊗ Z).left).comap (snd G Z).left := by
  have hstab : (J.comap ρ.left).comap ((α_ G G Z).inv ≫ (MonObj.mul ▷ Z)).left =
      (J.comap ρ.left).comap (snd G (G ⊗ Z)).left := by
    have h1 := congrArg (fun φ => J.comap φ.left) hρ
    simp only [Over.comp_left, Scheme.IdealSheafData.comap_comp] at h1
    have h2 : (G ◁ ρ) ≫ snd G Y = snd G (G ⊗ Z) ≫ ρ := by simp
    have h3 := congrArg (fun φ => J.comap φ.left) h2
    simp only [Over.comp_left, Scheme.IdealSheafData.comap_comp] at h3
    simp only [Over.comp_left, Scheme.IdealSheafData.comap_comp]
    rw [h1, hJ]
    exact h3
  let ι : Z ⟶ G ⊗ Z := lift (toUnit Z ≫ MonObj.one) (𝟙 Z)
  let g : G ⊗ Z ⟶ G ⊗ (G ⊗ Z) := lift (fst G Z) (snd G Z ≫ ι)
  have hg : g ≫ ((α_ G G Z).inv ≫ (MonObj.mul ▷ Z)) = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [g, ι]
    · simp [g, ι]
  have hg2 : g ≫ snd G (G ⊗ Z) = snd G Z ≫ ι := by simp [g]
  have h3 := congrArg (fun φ => (J.comap ρ.left).comap φ.left) hg
  have h4 := congrArg (fun φ => (J.comap ρ.left).comap φ.left) hg2
  simp only [Scheme.IdealSheafData.comap_comp, Over.comp_left, Over.id_left,
    Scheme.IdealSheafData.comap_id] at h3 h4
  have h5 := congrArg (fun K => K.comap g.left) hstab
  simp only [Scheme.IdealSheafData.comap_comp, Over.comp_left] at h5
  exact h3.symm.trans (h5.trans h4)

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

/-- The tori `T_i = 𝔾ₘ^i` are smooth over `k`. -/
private theorem smooth_torus_hom (k : Type u) [Field k] (i : ℕ) :
    Smooth (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X.hom := by
  induction i with
  | zero =>
    show Smooth (𝟙 (Spec (CommRingCat.of k)))
    infer_instance
  | succ i ih =>
    haveI := ih
    haveI : Smooth ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom := by
      haveI := smooth_laurent k
      show Smooth (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])))
      rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
      exact (RingHom.smooth_algebraMap (R := k) (S := k[T;T⁻¹])).2 this
    have h : (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (i + 1)).X.hom =
        (fst (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X
        ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left ≫ (Nat.rec
        (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X.hom :=
      (Over.w (fst (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X
        ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))))).symm
    rw [h, Over.fst_left]
    infer_instance

/-- Maximal order descends along a slice chart of a stable marked ideal. -/
private theorem hasMaximalLogOrder_sliceChart {k : Type u} [Field k] [CharZero k] {B X : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {fX : X ⟶ B} {DX : X.IdealSheafData}
    (hX : IsLogSmoothOver sB DB fX DX) (G : Over (Spec (.of k))) [MonObj G] [Smooth G.hom]
    [ModObj G (Over.mk (fX ≫ sB))] (ρ : SliceChart G sB DB fX DX) {𝔞 : MarkedIdeal X}
    (h𝔞 : 𝔞.HasMaximalLogOrder fX DX)
    (hJ : 𝔞.I.comap (ModObj.smul (M := G) (X := Over.mk (fX ≫ sB))).left =
      𝔞.I.comap (snd G (Over.mk (fX ≫ sB))).left) :
    MarkedIdeal.HasMaximalLogOrder ρ.fS ρ.DS
      ⟨(𝔞.I.comap ρ.ρ.left).comap
        (lift (toUnit _ ≫ MonObj.one) (𝟙 _) : Over.mk (ρ.fS ≫ sB) ⟶ _ ⊗ _).left, 𝔞.m⟩ := by
  have hL := comap_eq_comap_snd_comap_lift_one G (Over.mk (ρ.fS ≫ sB)) (Over.mk (fX ≫ sB))
    ρ.ρ ρ.smul_comp hJ
  rw [MarkedIdeal.hasMaximalLogOrder_iff_logDerivativeIdeal_eq_top]
  show logDerivativeIdeal ρ.fS ρ.DS 𝔞.m ((𝔞.I.comap ρ.ρ.left).comap
    (lift (toUnit _ ≫ MonObj.one) (𝟙 _) : Over.mk (ρ.fS ≫ sB) ⟶ _ ⊗ _).left) = ⊤
  have h1 := (MarkedIdeal.hasMaximalLogOrder_iff_logDerivativeIdeal_eq_top fX DX 𝔞).1 h𝔞
  haveI := ρ.etale
  have h2 : logDerivativeIdeal (ρ.ρ.left ≫ fX) (DX.comap ρ.ρ.left).radical 𝔞.m
      (𝔞.I.comap ρ.ρ.left) = ⊤ := by
    rw [hX.logDerivativeIdeal_comap_of_smooth ρ.ρ.left 𝔞.I 𝔞.m, h1]
    exact Scheme.IdealSheafData.comap_top _
  haveI : Smooth (snd G (Over.mk (ρ.fS ≫ sB))).left := by
    rw [Over.snd_left]
    infer_instance
  rw [ρ.comp_eq, ρ.comap_eq, hL] at h2
  rw [ρ.isLogSmoothOver.logDerivativeIdeal_comap_of_smooth _ _ _] at h2
  have hι : (lift (toUnit _ ≫ MonObj.one) (𝟙 _) : Over.mk (ρ.fS ≫ sB) ⟶ _ ⊗ _).left ≫
      (snd G (Over.mk (ρ.fS ≫ sB))).left = 𝟙 _ := by
    rw [← Over.comp_left]
    simp
  have h3 := congrArg (fun K => K.comap
    (lift (toUnit _ ≫ MonObj.one) (𝟙 _) : Over.mk (ρ.fS ≫ sB) ⟶ _ ⊗ _).left) h2
  simp only [Scheme.IdealSheafData.comap_top] at h3
  rw [← Scheme.IdealSheafData.comap_comp, hι, Scheme.IdealSheafData.comap_id] at h3
  exact h3

end SliceClass

/-- **Slice restrictions of maximal order lie in `𝒞_n^max`.** Let `(B, D_B)` be an SNC base,
`(W, D_W, f)` a log smooth `B`-scheme all of whose toroidal charts have relative logarithmic
dimension `≤ n`, and `S` a cobordant sequence on `W` ending at `(X, D_X, f_X)` with the action
`act` of `T_i`. If `(J, b)` is a marked ideal on `X` of maximal order with `b ≥ 1` and `J`
`T_i`-stable, and `ρ : T_i × S → X` is a slice chart with unit section `ι : x ↦ (1, x)`, then
`(S, ι^* ρ^* J, b)` lies in `𝒞_n^max`. -/
@[mmp "lem_tzn1_al_slice_class"]
public theorem CobordantSequence.mem_maxOrderClass_of_sliceChart {k : Type u} [Field k]
    [CharZero k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {i : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X
      (Over.mk (fX ≫ sB))}
    {s : Fin i → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW i X fX DX act s)
    (hB : IsSNCBase sB DB) {n : ℤ}
    (hdim : ∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n)
    {𝔞 : MarkedIdeal X} (h𝔞 : 𝔞.HasMaximalLogOrder fX DX) (h𝔞₁ : 1 ≤ 𝔞.m)
    (hJ : 𝔞.I.comap act.smul.left = 𝔞.I.comap (snd _ (Over.mk (fX ≫ sB))).left)
    (ρ : @SliceChart k _ B X (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X _ sB DB fX
      act DX) :
    IsSNCBase sB DB ∧ IsLogSmoothOver sB DB ρ.fS ρ.DS ∧
      (∀ (x : ρ.S) (c : ToroidalChartOverBase sB DB ρ.fS ρ.DS x),
        (c.relativeLogDimension : ℤ) ≤ n) ∧
      1 ≤ 𝔞.m ∧
      MarkedIdeal.HasMaximalLogOrder ρ.fS ρ.DS
        ⟨(𝔞.I.comap ρ.ρ.left).comap
          (lift (toUnit _ ≫ MonObj.one) (𝟙 _) : Over.mk (ρ.fS ≫ sB) ⟶ _ ⊗ _).left, 𝔞.m⟩ := by
  haveI := smooth_torus_hom k i
  have hX : IsLogSmoothOver sB DB fX DX := by
    cases S with
    | nil hW => exact hW
    | snoc _ _ _ _ _ _ _ _ _ _ _ _ hX' _ => exact hX'
  refine ⟨hB, ρ.isLogSmoothOver, fun x c => S.relativeLogDimension_le_of_sliceChart hdim ρ x c,
    h𝔞₁, ?_⟩
  letI := act
  exact hasMaximalLogOrder_sliceChart hX _ ρ h𝔞 hJ

end MMP

end
