module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Functor.Curable
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Functor.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.GeneralCase
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalOrder.MaximalOrderCase
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalOrder.Curable
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.OrderReductionClass
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Existence

/-!
# Existence of curable order reduction functors

For every integer `n` there is a curable order reduction functor in relative logarithmic dimension
`≤ n`: an assignment `F` of a labelled cobordant sequence or `none` to every triple `(W, ℐ, a)`
which is an order reduction functor on the class `𝒞_n` (`IsLogOrderReductionFunctor`) and whose
failures on quasi-projective `W` are all cured by base modifications
(`IsCurableLogOrderReductionFunctor`).

For `n < 0` the class `𝒞_n` contains only empty schemes, since toroidal charts have nonnegative
relative logarithmic dimension, and the assignment returning the empty sequence is one. For `n ≥ 0`
a curable order reduction functor in dimension `≤ n - 1` yields one on the maximal-order class
(`maximalOrderConstruction`), and the general construction applied to it is a curable order
reduction functor on `𝒞_n`.

## Main results

* `exists_isLogOrderReductionFunctor_isCurable`: for every `n`, there is an `F` with
  `IsLogOrderReductionFunctor k n false F` and `IsCurableLogOrderReductionFunctor k n false F`.

## Implementation notes

* [Włodarczyk] works over `ℂ`; here the base field `k` is any algebraically closed field of
  characteristic zero.
* [Włodarczyk] assumes `n ≥ -1`. The statement is made for every integer `n`: for `n ≤ -1` the
  class `𝒞_n` contains only empty schemes, as relative logarithmic dimensions are natural numbers.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- The empty-sequence assignment: the empty sequence on every log smooth `W`, `none` otherwise. -/
private noncomputable def tzn1Ex.emptyF (k : Type u) [Field k] :
    ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2}) :=
  fun {_ W} sB DB f DW _ ↦ by
    classical
    exact if h : IsLogSmoothOver sB DB f DW then
      some ⟨0, W, f, DW, ModObj.instTensorUnit _, Fin.elim0, ⟨(.nil h, Fin.elim0), .nil h⟩⟩
    else none

private theorem tzn1Ex.emptyF_of_isLogSmoothOver (k : Type u) [Field k] {B W : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B) (DW : W.IdealSheafData)
    (𝔞 : MarkedIdeal W) (h : IsLogSmoothOver sB DB f DW) :
    tzn1Ex.emptyF k sB DB f DW 𝔞 =
      some ⟨0, W, f, DW, ModObj.instTensorUnit _, Fin.elim0, ⟨(.nil h, Fin.elim0), .nil h⟩⟩ := by
  unfold tzn1Ex.emptyF
  exact dif_pos h

/-- For `n < 0` a log smooth `W` all of whose charts have relative log dimension `≤ n` is empty. -/
private theorem tzn1Ex.isEmpty {k : Type u} [Field k] {n : ℤ} (hn : n < 0) {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (h : IsLogSmoothOver sB DB f DW)
    (hdim : ∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n) :
    IsEmpty W := by
  refine ⟨fun w ↦ ?_⟩
  obtain ⟨c⟩ := h.nonempty_toroidalChartOverBase w
  have := hdim w c
  omega

/-- The identity of an SNC base is a base modification. -/
private theorem tzn1Ex.isBaseModification_id {k : Type u} [Field k] {B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} (h : IsSNCBase sB DB) :
    IsBaseModification sB sB DB DB (𝟙 B) where
  isSNCBase := h
  isSNCBase_source := h
  comp_eq := Category.id_comp _
  isGrothendieckProjective := AlgebraicGeometry.isProjective_id B
  isBirationalMorphism := Mori.isBirationalMorphism_of_isIso _
  preimage_supp_subset := fun _ hx ↦ hx
  isOpen_image_compl_supp := by
    have e : (𝟙 B : B ⟶ B).base '' (DB.supp : Set B)ᶜ = (DB.supp : Set B)ᶜ := by
      ext x
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
    rw [e]
    exact DB.supp.isClosed.isOpen_compl
  isBiregular := AlgebraicGeometry.instIsIsoSchemeMorphismRestrict (𝟙 B) _

/-- For `n < 0` the empty-sequence assignment is a curable order reduction functor. -/
private theorem tzn1Ex.base (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] {n : ℤ} (hn : n < 0) :
    IsLogOrderReductionFunctor k n false (tzn1Ex.emptyF k) ∧
      IsCurableLogOrderReductionFunctor k n false (tzn1Ex.emptyF k) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro B W sB DB f DW 𝔞 h𝔞 _
    beta_reduce
    exact tzn1Ex.emptyF_of_isLogSmoothOver k sB DB f DW 𝔞 h𝔞.2.1
  · intro B W sB DB f DW 𝔞 h𝔞 m X fX DX act s S l hl heq
    have hE := tzn1Ex.isEmpty hn h𝔞.2.1 h𝔞.2.2.1
    beta_reduce at heq
    rw [tzn1Ex.emptyF_of_isLogSmoothOver k sB DB f DW 𝔞 h𝔞.2.1] at heq
    cases heq
    exact ⟨⟨𝔞.I, .nil h𝔞.2.1⟩, Set.eq_empty_of_isEmpty _⟩
  · intro B W sB DB f DW 𝔞 h𝔞 B' Y sB' DB' fY DY g _ hC m X fX DX act s S l hl heq
    beta_reduce at heq
    rw [tzn1Ex.emptyF_of_isLogSmoothOver k sB DB f DW 𝔞 h𝔞.2.1] at heq
    cases heq
    exact ⟨0, Y, fY, DY, ModObj.instTensorUnit _, Fin.elim0, .nil hC.2.1, Fin.elim0, g,
      .nil h𝔞.2.1 hC.2.1, 0, Y, fY, DY, ModObj.instTensorUnit _, Fin.elim0, .nil hC.2.1,
      Fin.elim0, .nil hC.2.1, 𝟙 Y,
      tzn1Ex.emptyF_of_isLogSmoothOver k sB' DB' fY DY _ hC.2.1, rfl⟩
  · intro B W sB DB f DW 𝔞 h𝔞 _ _ _ _ _ _ _
    beta_reduce
    rw [tzn1Ex.emptyF_of_isLogSmoothOver k sB DB f DW 𝔞 h𝔞.2.1]
    exact Option.some_ne_none _
  · intro B W sB DB f DW 𝔞 h𝔞 _
    refine ⟨B, sB, DB, 𝟙 B, tzn1Ex.isBaseModification_id h𝔞.1, ?_⟩
    intro W'' g f'' DW'' hbc
    have hC := hbc.orderReductionClass (tzn1Ex.isBaseModification_id h𝔞.1) h𝔞.2.1 h𝔞.2.2.1
      h𝔞.2.2.2.1 h𝔞.2.2.2.2
    refine ⟨hC, ?_⟩
    beta_reduce
    rw [tzn1Ex.emptyF_of_isLogSmoothOver k sB DB f'' DW'' _ hC.2.1]
    exact Option.some_ne_none _

/-- A curable order reduction functor in dimension `≤ n - 1` yields one in dimension `≤ n`. -/
private theorem tzn1Ex.step (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] {n : ℤ}
    (hn : 0 ≤ n)
    (h : ∃ F : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2}),
      IsLogOrderReductionFunctor k (n - 1) false F ∧
        IsCurableLogOrderReductionFunctor k (n - 1) false F) :
    ∃ F : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2}),
      IsLogOrderReductionFunctor k n false F ∧ IsCurableLogOrderReductionFunctor k n false F := by
  obtain ⟨F', h⟩ := h
  have hM := IsLogOrderReductionFunctor.maximalOrderConstruction hn h.1
  have hMc : IsCurableLogOrderReductionFunctor k n true (MMP.maximalOrderConstruction k n F') :=
    IsCurableLogOrderReductionFunctor.maximalOrderConstruction hn h.1 h.2
  exact ⟨_, IsLogOrderReductionFunctor.generalConstruction hn hM,
    IsCurableLogOrderReductionFunctor.generalConstruction hn hM hMc⟩

private theorem tzn1Ex.nat (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (j : ℕ) :
    ∃ F : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2}),
      IsLogOrderReductionFunctor k j false F ∧ IsCurableLogOrderReductionFunctor k j false F := by
  induction j with
  | zero =>
    refine tzn1Ex.step k le_rfl ⟨_, tzn1Ex.base k (by norm_num)⟩
  | succ j ih =>
    refine tzn1Ex.step k (by positivity) ?_
    have e : ((j + 1 : ℕ) : ℤ) - 1 = j := by omega
    rw [e]
    exact ih

/-- For every integer `n` there is a curable order reduction functor in relative logarithmic
dimension `≤ n`: an assignment `F` which is an order reduction functor on the class `𝒞_n` and is
curable on it. -/
@[mmp "thm_tzn1_al_order_reduction_functor_exists"]
public theorem exists_isLogOrderReductionFunctor_isCurable (k : Type u) [Field k] [IsAlgClosed k]
    [CharZero k] (n : ℤ) :
    ∃ F : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2}),
      IsLogOrderReductionFunctor k n false F ∧ IsCurableLogOrderReductionFunctor k n false F := by
  rcases lt_or_ge n 0 with hn | hn
  · exact ⟨_, tzn1Ex.base k hn⟩
  · obtain ⟨F, hF⟩ := tzn1Ex.nat k n.toNat
    rw [Int.toNat_of_nonneg hn] at hF
    exact ⟨F, hF⟩

end MMP

end
