module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.Defs
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CentreDescent.TransversalChart
public import MMP.AlgebraicGeometry.Normalization.BlowupActionLiftAux
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CentreDescent.EulerDerivationAux
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.CentreDescent.SliceChartRestriction
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.CentreDescent.TorusReduction

/-!
# Centres descend from trivial torus factors

Let `k` be a field of characteristic zero, `B` a `k`-scheme with a divisor `D_B`, and
`(Y, D_Y, f_Y)` a log smooth scheme over `(B, D_B)` (`IsLogSmoothOver`). Let `e ≥ 0` and
`P = T × Y` with `T = 𝔾ₘᵉ` the split torus over `k`, with the projection `pr : P → Y`, the boundary
`pr⁻¹(D_Y)_red` and the structure morphism `f_Y ∘ pr`; by `IsLogSmoothOver.comp_of_smooth` this is
again log smooth over `(B, D_B)`. If `K ⊆ 𝒪_Y` is an ideal sheaf and `d ≥ 1` such that
`(pr^* K, d)` is a centre on `P` (`IsToroidalCentre`), then `(K, d)` is a centre on `Y`.

For a point `y ∈ Y`, the proof restricts an adapted chart of `P` at `(1, y)` to the slice
`{1} × Y`, after replacing one coordinate by `t - 1` for a coordinate `t` of the torus factor. This
coordinate is transversal to the slice because the Euler derivation `t ∂/∂t` is a logarithmic
derivation preserving the ideal `J_1(pr^* K, d)` of sections of weight `1` of `(pr^* K)^{1/d}`
(`weightedSectionIdeal`).

## Main results

* `IsToroidalCentre.of_comap_snd_torus`: if `(pr^* K, d)` is a centre on `𝔾ₘᵉ × Y`, then `(K, d)`
  is a centre on `Y`.

## Implementation notes

* The torus `𝔾ₘᵉ` is the monoid object of `Over (Spec k)` built as in `CobordantSequence`:
  `𝔾ₘ⁰ = 𝟙_` and `𝔾ₘ^{e+1} = 𝔾ₘᵉ ⊗ 𝔾ₘ` with `𝔾ₘ = Spec k[t, t⁻¹]`. The product `P` is the tensor
  product `𝔾ₘᵉ ⊗ Y` in `Over (Spec k)`, i.e. the fibre product over `Spec k`, and the projection
  `pr` is `CartesianMonoidalCategory.snd`. The torus factor is written first, as in `IsLogAction`.
* The pullback `pr^* K` is the scheme-theoretic preimage `K.comap pr`, and the boundary of `P` is
  the reduced preimage `(D_Y.comap pr).radical`, the boundary of `IsLogSmoothOver.comp_of_smooth`.
  Since `pr` is smooth and `D_Y` is reduced this is the scheme-theoretic preimage `pr⁻¹(D_Y)`.
* The hypothesis `d ≥ 1` is part of `IsToroidalCentre`. The base field is any field of
  characteristic zero, where J. Włodarczyk states the result over `ℂ`.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

namespace DescendAux

open SliceAux

/-- An ideal sheaf with reduced subscheme equals its radical. -/
private theorem idealSheaf_eq_radical {X : Scheme.{u}} (I : X.IdealSheafData)
    [IsReduced I.subscheme] : I = I.radical := by
  refine le_antisymm I.le_radical ?_
  rw [Scheme.IdealSheafData.le_def]
  intro U
  rw [Scheme.IdealSheafData.radical_ideal, ← Scheme.IdealSheafData.ker_subschemeι_app]
  intro x ⟨n, hn⟩
  rw [RingHom.mem_ker] at hn ⊢
  have : IsReduced Γ(I.subscheme, I.subschemeι ⁻¹ᵁ U.1) := inferInstance
  exact IsNilpotent.eq_zero ⟨n, by rw [← map_pow]; exact hn⟩

/-- One torus factor: if `(pr^* K, d)` is a centre on `𝔾ₘ × Y` then `(K, d)` is a centre on `Y`. -/
private theorem one_mk {k : Type u} [Field k] [CharZero k]
    {B Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {fY : Y ⟶ B}
    {DY : Y.IdealSheafData} (hY : IsLogSmoothOver sB DB fY DY) {K : Y.IdealSheafData} {d : ℕ}
    (hK : IsToroidalCentre sB DB
      ((snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (fY ≫ sB))).left ≫ fY)
      (DY.comap (snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Over.mk (fY ≫ sB))).left).radical
      (K.comap (snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (fY ≫ sB))).left) d) :
    IsToroidalCentre sB DB fY DY K d := by
  refine ⟨hK.pos, fun y hy => ?_⟩
  set Yo : Over (Spec (.of k)) := Over.mk (fY ≫ sB) with hYo
  have hxy : (sndP Yo).base ((sec Yo).base y) = y := by
    rw [← Scheme.Hom.comp_apply, sec_snd]; rfl
  have hx : (snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) Yo).left.base ((sec Yo).base y) ∈
      K.support := by
    change (sndP Yo).base ((sec Yo).base y) ∈ K.support
    rw [hxy]; exact hy
  have hxt : (sec Yo).base y ∉
      (((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) ⊗ Yo).left).basicOpen (tP Yo - 1) := by
    intro hmem
    have h0 : y ∈ (sec Yo) ⁻¹ᵁ (((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) ⊗ Yo).left).basicOpen
        (tP Yo - 1) := hmem
    rw [Scheme.preimage_basicOpen] at h0
    have h1 : (sec Yo).appTop (tP Yo - 1) = 0 := by
      rw [map_sub, sec_appTop_t, map_one, sub_self]
    have h2 : ((sec Yo).app ⊤) (tP Yo - 1) = 0 := h1
    rw [h2, Scheme.basicOpen_zero] at h0
    exact h0
  have ht := (Scheme.evaluation_eq_zero_iff_notMem_basicOpen _ (U := ⊤) ((sec Yo).base y) trivial
    (tP Yo - 1)).2 hxt
  obtain ⟨c, n, hn, r, q, hq, hadapt, -, c₀, hc₀n, hc₀⟩ :=
    hK.exists_adapted_chart_coord_eq_sub_one hY ((sec Yo).base y) hx ht
  obtain ⟨m₁, hm⟩ : ∃ m₁, m₁ + 1 = c.m := ⟨c.m - 1, by have := c₀.pos; omega⟩
  have hc : Fin.cast hm (Fin.cast hm.symm c₀) = c₀ := Fin.ext rfl
  have hn' : n ≤ (Fin.cast hm.symm c₀).val := hc₀n
  have hc₀' : c.ψ.appTop (AffineSpace.coord _ ⟨Fin.cast hm (Fin.cast hm.symm c₀)⟩) =
      c.φ.appTop (tP Yo - 1) := by
    have key : ∀ i : Fin c.m, i = c₀ →
        c.ψ.appTop (AffineSpace.coord _ ⟨i⟩) = c.φ.appTop (tP Yo - 1) := by
      rintro i rfl; exact hc₀
    exact key _ hc
  have hpos : 0 < d := hK.pos
  have H0 := @ToroidalChartOverBase.slice_torus_prod k _ B Y sB DB fY DY hY K d hpos y
  have H1 := H0 hxy
  have H2 := H1 hxt
  have H3 := H2 c n r q hm
  have H := H3 (Fin.cast hm.symm c₀) hn' hc₀' hadapt
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := H
  have hnm : n ≤ m₁ := by
    have := c₀.isLt
    have h' : n ≤ c₀.val := hc₀n
    omega
  let chart : ToroidalChartOverBase sB DB fY DY y :=
    ⟨c.V, c.r, c.u, h1, c.Q, c.θ, c.injective_gp, c.not_isAddUnit, m₁, _, _, h2, h3, h4,
    _, h5, h6, h7⟩
  exact ⟨chart, n, hnm, r, q, hq, h8⟩

/-- The one-factor descent for an arbitrary object `Yo` over `Spec k` whose structure map is
`f_Y ≫ s_B`. -/
private theorem one_gen {k : Type u} [Field k] [CharZero k]
    {B Yl : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} (Yh : Yl ⟶ Spec (.of k))
    {fY : Yl ⟶ B} {DY : Yl.IdealSheafData} (hfY : fY ≫ sB = Yh)
    (hY : IsLogSmoothOver sB DB fY DY) {K : Yl.IdealSheafData} {d : ℕ}
    (hK : IsToroidalCentre sB DB
      ((snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk Yh)).left ≫ fY)
      (DY.comap (snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk Yh)).left).radical
      (K.comap (snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk Yh)).left) d) :
    IsToroidalCentre sB DB fY DY K d := by
  subst hfY
  exact one_mk hY hK

/-- The case of the trivial torus `𝔾ₘ⁰`. -/
private theorem zero_case {k : Type u} [Field k]
    {B Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {fY : Y ⟶ B}
    {DY : Y.IdealSheafData} (hY : IsLogSmoothOver sB DB fY DY) {K : Y.IdealSheafData} {d : ℕ}
    (hK : IsToroidalCentre sB DB
      ((snd (𝟙_ (Over (Spec (.of k)))) (Over.mk (fY ≫ sB))).left ≫ fY)
      (DY.comap (snd (𝟙_ (Over (Spec (.of k)))) (Over.mk (fY ≫ sB))).left).radical
      (K.comap (snd (𝟙_ (Over (Spec (.of k)))) (Over.mk (fY ≫ sB))).left) d) :
    IsToroidalCentre sB DB fY DY K d := by
  haveI := hY.isReduced
  set Yo : Over (Spec (.of k)) := Over.mk (fY ≫ sB) with hYo
  let e : Yo ⟶ 𝟙_ (Over (Spec (.of k))) ⊗ Yo := lift (toUnit Yo) (𝟙 Yo)
  have hinv : e ≫ snd _ _ = 𝟙 Yo := lift_snd _ _
  have hinv' : snd _ _ ≫ e = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · exact toUnit_unique _ _
    · simp [e]
  haveI : IsIso e := ⟨snd _ _, hinv, hinv'⟩
  haveI : IsIso e.left := inferInstance
  have h1 : e.left ≫ (snd (𝟙_ (Over (Spec (.of k)))) Yo).left = 𝟙 _ := by
    rw [← Over.comp_left, hinv]; rfl
  have hrad : DY = DY.radical := idealSheaf_eq_radical DY
  refine transport_centre hK e.left (f := fY) ?_ ?_ ?_
  · rw [← Category.assoc, h1, Category.id_comp]
  · rw [rad_comap_rad, ← Scheme.IdealSheafData.comap_comp, h1, Scheme.IdealSheafData.comap_id]
    exact hrad
  · rw [← Scheme.IdealSheafData.comap_comp, h1, Scheme.IdealSheafData.comap_id]

/-- The torus `𝔾ₘᵉ`, as an object over `Spec k`. -/
private noncomputable abbrev torX (k : Type u) [Field k] (e : ℕ) : Over (Spec (.of k)) :=
  (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
    (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) e).X

private theorem smooth_torX (k : Type u) [Field k] (e : ℕ) : Smooth (torX k e).hom := by
  induction e with
  | zero =>
    change Smooth (𝟙 (Spec (.of k)))
    infer_instance
  | succ e ih =>
    haveI := ih
    haveI : Smooth ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom :=
      Helpers_lem_tzn1_al_centre_descends_euler.smooth_spec_laurent k
    haveI : Smooth (snd (torX k e) ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left :=
      Helpers_lem_tzn1_qt_normalized_blowup_action.smooth_snd_left_aux _ _
    have h : (torX k e ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom =
        (snd (torX k e) ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left ≫
          ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom := (Over.w (snd _ _)).symm
    change Smooth (torX k e ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom
    rw [h]
    infer_instance

/-- Descent of centres from `𝔾ₘᵉ × Y`, by induction on `e`. -/
private theorem descend_aux {k : Type u} [Field k] [CharZero k] (e : ℕ) :
    ∀ {B Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {fY : Y ⟶ B}
    {DY : Y.IdealSheafData}, IsLogSmoothOver sB DB fY DY → ∀ {K : Y.IdealSheafData} {d : ℕ},
    IsToroidalCentre sB DB ((snd (torX k e) (Over.mk (fY ≫ sB))).left ≫ fY)
      (DY.comap (snd (torX k e) (Over.mk (fY ≫ sB))).left).radical
      (K.comap (snd (torX k e) (Over.mk (fY ≫ sB))).left) d →
    IsToroidalCentre sB DB fY DY K d := by
  induction e with
  | zero => exact fun hY _ _ hK => zero_case hY hK
  | succ e ih =>
    intro B Y sB DB fY DY hY K d hK
    have hr := (IsToroidalCentre.tensor_reassoc_iff sB DB fY DY (torX k e)
      ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).2.2 K d
    have hK' := hr.1 hK
    haveI := smooth_torX k e
    haveI : Smooth (snd (torX k e) (Over.mk (fY ≫ sB))).left :=
      Helpers_lem_tzn1_qt_normalized_blowup_action.smooth_snd_left_aux _ _
    have hY' := hY.comp_of_smooth (snd (torX k e) (Over.mk (fY ≫ sB))).left
    have hfY' : ((snd (torX k e) (Over.mk (fY ≫ sB))).left ≫ fY) ≫ sB =
        (torX k e ⊗ Over.mk (fY ≫ sB)).hom := by
      rw [Category.assoc]; exact Over.w (snd (torX k e) (Over.mk (fY ≫ sB)))
    have h1 := one_gen (Yl := (torX k e ⊗ Over.mk (fY ≫ sB)).left)
      (torX k e ⊗ Over.mk (fY ≫ sB)).hom hfY' hY' hK'
    exact ih hY h1

end DescendAux

/-- **Centres descend from trivial torus factors.** Let `(Y, D_Y, f_Y)` be a log smooth
`B`-scheme and `pr : 𝔾ₘᵉ × Y ⟶ Y` the projection, the product carrying the boundary
`pr⁻¹(D_Y)_red` and the morphism `f_Y ∘ pr`. If `(pr^* K, d)` is a centre on `𝔾ₘᵉ × Y`, then
`(K, d)` is a centre on `Y`. -/
@[mmp "lem_tzn1_al_centre_descends"]
public theorem IsToroidalCentre.of_comap_snd_torus {k : Type u} [Field k] [CharZero k]
    {B Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {fY : Y ⟶ B}
    {DY : Y.IdealSheafData} (hY : IsLogSmoothOver sB DB fY DY) (e : ℕ) {K : Y.IdealSheafData}
    {d : ℕ}
    (hK : IsToroidalCentre sB DB
      ((snd (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) e).X
          (Over.mk (fY ≫ sB))).left ≫ fY)
      (DY.comap (snd (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) e).X
          (Over.mk (fY ≫ sB))).left).radical
      (K.comap (snd (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) e).X
          (Over.mk (fY ≫ sB))).left) d) :
    IsToroidalCentre sB DB fY DY K d :=
  DescendAux.descend_aux e hY hK

end MMP
