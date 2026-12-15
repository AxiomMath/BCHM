module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.MaximalContact
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.MaximalOrder
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Support
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.DerivativeMaximalOrder
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.MaximalOrderCriterion
public import MMP.AlgebraicGeometry.Toroidal.LogOrder.RelativeLogOrderUpperSemicontinuous
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.RelativeParameterCriterion
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothDerivativeIdeals
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothPullback
public import MMP.AlgebraicGeometry.Morphisms.Etale.DerivationExtension
public import MMP.AlgebraicGeometry.Morphisms.Etale.DerivationExtensionIdeal
public import MMP.AlgebraicGeometry.Toroidal.Chart.BoundaryIdealAux
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.DerivativeIdeal.ChartGeneratorsAux
import all MMP.AlgebraicGeometry.Toroidal.Submanifold.Defs

/-!
# Maximal contacts exist locally

Let `(W, D_W, f)` be a log smooth `B`-scheme over a field `k` of characteristic zero and `(ℐ, a)`
a marked ideal on `W` of maximal order (`MarkedIdeal.HasMaximalLogOrder`) with `a ≥ 1`. Then
every point `w` of the support `supp(ℐ, a)` (`MarkedIdeal.logSupport`) has an open neighbourhood
`U` carrying a maximal contact `H ⊆ U` for the restriction `(ℐ|_U, a)`
(`MarkedIdeal.IsMaximalContact`) with `w ∈ H`.

The maximal contact is a hypersurface `V(h)`, where `h` is a local section of
`𝒯 = 𝒟^{(≤ a - 1)}_{W/B}(ℐ)` with a log derivative `δ(h)` that is a unit at `w`: since
`(𝒯, 1)` again has maximal order, `𝒟^{(≤ 1)}_{W/B}(𝒯) = 𝒪_W`, while `𝒯_w ⊆ 𝔪_w` because `w`
lies in `supp(ℐ, a) = V(𝒯)`.

## Main results

* `MarkedIdeal.HasMaximalLogOrder.exists_isMaximalContact`: a marked ideal of maximal order
  with `a ≥ 1` has, near every point of its support, a maximal contact through that point.

## Implementation notes

* The open `U` is a `W.Opens` and the point `w ∈ U` is written `⟨w, hwU⟩` as a point of the
  scheme `U`. The restricted data on `U` are pulled back along the open immersion `U.ι`: the
  structure morphism is `U.ι ≫ f`, the boundary is `D_W.comap U.ι` and the marked ideal is
  `(ℐ.comap U.ι, a)`, the same restriction of ideal sheaves to opens used for log derivations
  (`IsLogDerivation`).
* Abramovich–Temkin–Włodarczyk work over `ℂ`; the characteristic-zero hypothesis `[CharZero k]`
  is what the parameter criterion `IsLogSmoothOver.isRelativeParameters_iff_exists_isUnit`
  needs. The hypothesis that `(B, D_B)` is an SNC base is not needed.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §6.1
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185], §3.7
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace MMP

private theorem mem_vanishingIdeal_ideal_iff {X : Scheme.{u}} (Z : TopologicalSpace.Closeds X)
    (U : X.affineOpens) (s : Γ(X, U.1)) :
    s ∈ (Scheme.IdealSheafData.vanishingIdeal Z).ideal U ↔
      ∀ p : PrimeSpectrum Γ(X, U.1), U.2.fromSpec p ∈ Z → s ∈ p.asIdeal := by
  have h : (Scheme.IdealSheafData.vanishingIdeal Z).ideal U =
      PrimeSpectrum.vanishingIdeal (U.2.fromSpec ⁻¹' (Z : Set X)) := rfl
  rw [h, PrimeSpectrum.mem_vanishingIdeal]
  exact Iff.rfl

/-- If the derivative ideal of order one of `I'` is the unit ideal and `w` lies in the support of
`I'`, then some logarithmic derivation `δ` over an open `W₀` has a value `δ(g)` of a section
`g ∈ I'` that is a unit at a point over `w`. -/
private theorem exists_unit_germ_data {W B : Scheme.{u}} (f : W ⟶ B)
    (DW I' : W.IdealSheafData) {w : W} (hw : w ∈ I'.support)
    (htop : logDerivativeIdeal f DW 1 I' = ⊤) :
    ∃ (W₀ : W.Opens)
      (δ : (PresheafOfModulesOfCommRing.unit W₀.toScheme.presheaf).Derivation (W₀.ι ≫ f).c)
      (_ : IsLogDerivation (DW.comap W₀.ι) δ) (V : W₀.toScheme.affineOpens)
      (g : Γ(W₀.toScheme, V.1)) (_ : g ∈ (I'.comap W₀.ι).ideal V)
      (y : W₀.toScheme) (hyV : y ∈ V.1), W₀.ι.base y = w ∧
        IsUnit (W₀.toScheme.presheaf.germ V.1 y hyV (δ.d (X := op V.1) g)) := by
  by_contra hcon
  push Not at hcon
  set T : TopologicalSpace.Closeds W := ⟨closure {w}, isClosed_closure⟩ with hT
  set J := Scheme.IdealSheafData.vanishingIdeal T with hJ
  have hTsub : T ≤ I'.support := by
    intro x hx
    exact (I'.support.isClosed.closure_subset_iff.2 (Set.singleton_subset_iff.2 hw)) hx
  have hI'J : I' ≤ J := by
    refine (I'.le_radical).trans ?_
    rw [← Scheme.IdealSheafData.vanishingIdeal_support]
    exact Scheme.IdealSheafData.vanishingIdeal_antimono hTsub
  have hle : logDerivativeIdeal f DW 1 I' ≤ J := by
    unfold logDerivativeIdeal
    refine sInf_le ?_
    intro W₀ l hl hlog V g hg
    match l, hl, hlog with
    | [], _, _ => exact Scheme.IdealSheafData.comap_mono W₀.ι hI'J V hg
    | [δ], _, hlog =>
      have hδ := (hlog δ (List.mem_singleton_self δ)).2
      show δ.d (X := op V.1) g ∈ (J.comap W₀.ι).ideal V
      set T' : TopologicalSpace.Closeds W₀.toScheme :=
        ⟨W₀.ι.base ⁻¹' (T : Set W), T.isClosed.preimage W₀.ι.continuous⟩ with hT'
      have hcomap : J.comap W₀.ι = Scheme.IdealSheafData.vanishingIdeal T' :=
        Helpers_lem_tsr_res2_chart_boundary_ideal.comap_vanishingIdeal_of_smooth W₀.ι T T' rfl
      rw [hcomap]
      obtain ⟨s, hs⟩ : ∃ s : Γ(W₀.toScheme, V.1), s = δ.d (X := op V.1) g := ⟨_, rfl⟩
      rw [← hs]
      refine (mem_vanishingIdeal_ideal_iff T' V s).2 ?_
      have hV : IsAffineOpen V.1 := V.2
      intro p hp
      by_contra hnot
      have hp1 : p ∈ PrimeSpectrum.basicOpen s := hnot
      rw [← hV.fromSpec_preimage_basicOpen] at hp1
      have hx1 : hV.fromSpec p ∈ W₀.toScheme.basicOpen s := hp1
      have hxT : W₀.ι.base (hV.fromSpec p) ∈ closure {w} := hp
      have hsp : w ⤳ W₀.ι.base (hV.fromSpec p) := specializes_iff_mem_closure.2 hxT
      have hwr : w ∈ Set.range W₀.ι.base :=
        hsp.mem_open W₀.ι.isOpenEmbedding.isOpen_range ⟨_, rfl⟩
      obtain ⟨y₀, hy₀⟩ := hwr
      have hsp' : y₀ ⤳ hV.fromSpec p := by
        rw [← W₀.ι.isOpenEmbedding.isInducing.specializes_iff, hy₀]
        exact hsp
      have hy1 : y₀ ∈ W₀.toScheme.basicOpen s :=
        hsp'.mem_open (W₀.toScheme.basicOpen _).isOpen hx1
      have hyV : y₀ ∈ V.1 := W₀.toScheme.basicOpen_le _ hy1
      have hu := (Scheme.mem_basicOpen W₀.toScheme _ y₀ hyV).1 hy1
      rw [hs] at hu
      exact hcon W₀ δ hδ V g hg y₀ hyV hy₀ hu
  rw [htop] at hle
  have : J = ⊤ := top_le_iff.1 hle
  have hws : w ∈ J.support := by
    have : (J.support : Set W) = T := Scheme.IdealSheafData.coe_support_vanishingIdeal T
    rw [← SetLike.mem_coe, this]
    exact subset_closure rfl
  rw [this, Scheme.IdealSheafData.support_top] at hws
  exact hws

/-- The value of a derivation of `𝒪_X` on a section over an open, as a section. -/
private abbrev dval {X S : Scheme.{u}} {g : X ⟶ S}
    (D : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c) (U : X.Opens)
    (a : Γ(X, U)) : Γ(X, U) := D.d (X := op U) a

/-- As `exists_unit_germ_data`, with `δ(g)` a unit on all of the affine open `V`. -/
private theorem exists_unit_data {W B : Scheme.{u}} (f : W ⟶ B) (DW I' : W.IdealSheafData)
    {w : W} (hw : w ∈ I'.support) (htop : logDerivativeIdeal f DW 1 I' = ⊤) :
    ∃ (W₀ : W.Opens)
      (δ : (PresheafOfModulesOfCommRing.unit W₀.toScheme.presheaf).Derivation (W₀.ι ≫ f).c)
      (_ : IsLogDerivation (DW.comap W₀.ι) δ) (V : W₀.toScheme.affineOpens)
      (g : Γ(W₀.toScheme, V.1)) (_ : g ∈ (I'.comap W₀.ι).ideal V)
      (y : W₀.toScheme) (_ : y ∈ V.1), W₀.ι.base y = w ∧
        IsUnit (dval δ V.1 g) := by
  obtain ⟨W₀, δ, hδ, V, g, hg, y, hyV, hyw, hu⟩ := exists_unit_germ_data f DW I' hw htop
  obtain ⟨r, hr⟩ : ∃ r : Γ(W₀.toScheme, V.1), r = δ.d (X := op V.1) g := ⟨_, rfl⟩
  rw [← hr] at hu
  have hyr : y ∈ W₀.toScheme.basicOpen r := (Scheme.mem_basicOpen W₀.toScheme r y hyV).2 hu
  let V' : W₀.toScheme.affineOpens := W₀.toScheme.affineBasicOpen r
  have hV'le : V'.1 ≤ V.1 := W₀.toScheme.basicOpen_le r
  have hg' : W₀.toScheme.presheaf.map (homOfLE hV'le).op g ∈ (I'.comap W₀.ι).ideal V' :=
    Scheme.IdealSheafData.ideal_le_comap_ideal _ hV'le hg
  refine ⟨W₀, δ, hδ, V', _, hg', y, hyr, hyw, ?_⟩
  have h1 := δ.d_map (homOfLE hV'le).op g
  have h2 : dval δ V'.1 (W₀.toScheme.presheaf.map (homOfLE hV'le).op g) =
      W₀.toScheme.presheaf.map (homOfLE hV'le).op (dval δ V.1 g) := h1
  have hr' : dval δ V.1 g = r := hr.symm
  show IsUnit (dval δ V'.1 (W₀.toScheme.presheaf.map (homOfLE hV'le).op g))
  rw [h2, hr']
  exact W₀.toScheme.toRingedSpace.isUnit_res_basicOpen r

private theorem exists_cast' {X S : Scheme.{u}} {g g' : X ⟶ S} (h : g = g')
    (D : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c) :
    ∃ D' : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g'.c,
      ∀ (Y : X.Opens) (s : Γ(X, Y)), D'.d (X := op Y) s = D.d (X := op Y) s := by
  subst h
  exact ⟨D, fun _ _ => rfl⟩

/-- Restricting a logarithmic derivation of `𝒪_{W₀}` to the open subscheme `U ⊆ W₀` (viewed as the
whole of `U`), with the value on sections coming from `V ⊆ W₀`. -/
private theorem restrictDer {B W : Scheme.{u}} {f : W ⟶ B} {DW : W.IdealSheafData}
    (W₀ : W.Opens) (δ : (PresheafOfModulesOfCommRing.unit W₀.toScheme.presheaf).Derivation
      (W₀.ι ≫ f).c) (hδ : IsLogDerivation (DW.comap W₀.ι) δ)
    (U : W.Opens) (hle : U ≤ W₀) (V : W₀.toScheme.Opens)
    (hV : ∀ y : U.toScheme, (W.homOfLE hle).base y ∈ V) :
    ∃ (δ₂ : (PresheafOfModulesOfCommRing.unit (⊤ : U.toScheme.Opens).toScheme.presheaf).Derivation
        ((⊤ : U.toScheme.Opens).ι ≫ U.ι ≫ f).c)
      (_ : IsLogDerivation ((DW.comap U.ι).comap (⊤ : U.toScheme.Opens).ι) δ₂)
      (le : (⊤ : (⊤ : U.toScheme.Opens).toScheme.Opens) ≤
        ((⊤ : U.toScheme.Opens).ι ≫ W.homOfLE hle) ⁻¹ᵁ V),
      ∀ a : Γ(W₀.toScheme, V),
        δ₂.d (X := op ⊤) (((⊤ : U.toScheme.Opens).ι ≫ W.homOfLE hle).appLE V ⊤ le a) =
          ((⊤ : U.toScheme.Opens).ι ≫ W.homOfLE hle).appLE V ⊤ le (δ.d (X := op V) a) := by
  set j : U.toScheme ⟶ W₀.toScheme := W.homOfLE hle with hjdef
  have hj : j ≫ W₀.ι = U.ι := Scheme.homOfLE_ι W hle
  set j₂ := (⊤ : U.toScheme.Opens).ι ≫ j with hj₂
  haveI : Etale j₂ := inferInstance
  obtain ⟨δ'', hδ''1, -⟩ := Etale.existsUnique_derivation_extension j₂ (W₀.ι ≫ f) δ
  have hcomp : j₂ ≫ W₀.ι ≫ f = (⊤ : U.toScheme.Opens).ι ≫ U.ι ≫ f := by
    rw [hj₂, Category.assoc, ← Category.assoc j, hj]
  obtain ⟨δ₂, hδ₂⟩ := exists_cast' hcomp δ''
  have hcomap : (DW.comap W₀.ι).comap j₂ = (DW.comap U.ι).comap (⊤ : U.toScheme.Opens).ι := by
    rw [← Scheme.IdealSheafData.comap_comp, hj₂, Category.assoc, hj,
      Scheme.IdealSheafData.comap_comp]
  have hlog'' := Etale.derivation_d_mem_ideal_comap j₂ (W₀.ι ≫ f) δ (DW.comap W₀.ι) hδ δ'' hδ''1
  have hlog : IsLogDerivation ((DW.comap U.ι).comap (⊤ : U.toScheme.Opens).ι) δ₂ := by
    intro V' a ha
    rw [← hcomap] at ha ⊢
    rw [hδ₂]
    exact hlog'' V' a ha
  have le : (⊤ : (⊤ : U.toScheme.Opens).toScheme.Opens) ≤ j₂ ⁻¹ᵁ V := fun z _ =>
    hV ((⊤ : U.toScheme.Opens).ι.base z)
  refine ⟨δ₂, hlog, le, fun a => ?_⟩
  have h3 := δ₂.d_map (homOfLE le).op (j₂.app V a)
  refine h3.trans ?_
  rw [hδ₂ _ _, hδ''1 V a]
  rfl

private theorem sections_link {W : Scheme.{u}} (W₀ : W.Opens) (U : W.Opens) (hle : U ≤ W₀)
    (V : W₀.toScheme.Opens) (e : V ≤ W₀.ι ⁻¹ᵁ U)
    (le : (⊤ : (⊤ : U.toScheme.Opens).toScheme.Opens) ≤
      ((⊤ : U.toScheme.Opens).ι ≫ W.homOfLE hle) ⁻¹ᵁ V)
    (le₁ : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U) (σ : Γ(W, U)) :
    (⊤ : U.toScheme.Opens).ι.appLE ⊤ ⊤ (fun _ _ => trivial) (U.ι.appLE U ⊤ le₁ σ) =
      ((⊤ : U.toScheme.Opens).ι ≫ W.homOfLE hle).appLE V ⊤ le (W₀.ι.appLE U V e σ) := by
  have h1 := Scheme.Hom.appLE_comp_appLE (⊤ : U.toScheme.Opens).ι U.ι U ⊤ ⊤ le₁
    (fun _ _ => trivial)
  have h2 := Scheme.Hom.appLE_comp_appLE ((⊤ : U.toScheme.Opens).ι ≫ W.homOfLE hle) W₀.ι U V ⊤ e le
  have h1' := congrArg (fun F => F.hom σ) h1
  have h2' := congrArg (fun F => F.hom σ) h2
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h1' h2'
  have hc : ((⊤ : U.toScheme.Opens).ι ≫ W.homOfLE hle) ≫ W₀.ι =
      (⊤ : U.toScheme.Opens).ι ≫ U.ι := by
    rw [Category.assoc, Scheme.homOfLE_ι W hle]
  have key : ∀ (g g' : (⊤ : U.toScheme.Opens).toScheme ⟶ W) (hg : g = g')
      (e1 : (⊤ : (⊤ : U.toScheme.Opens).toScheme.Opens) ≤ g ⁻¹ᵁ U)
      (e2 : (⊤ : (⊤ : U.toScheme.Opens).toScheme.Opens) ≤ g' ⁻¹ᵁ U),
      g.appLE U ⊤ e1 σ = g'.appLE U ⊤ e2 σ := by
    intro g g' hg e1 e2
    subst hg
    rfl
  rw [h1', h2']
  exact key _ _ hc.symm _ _

private theorem germ_stalkMap_appLE' {X Y : Scheme.{u}} (j : X ⟶ Y) (x : X) (V : Y.Opens)
    (hxV : j.base x ∈ V) (le : (⊤ : X.Opens) ≤ j ⁻¹ᵁ V) (a : Γ(Y, V)) :
    (j.stalkMap x).hom (Y.presheaf.germ V (j.base x) hxV a) =
      X.presheaf.germ ⊤ x trivial (j.appLE V ⊤ le a) := by
  have h1 := Scheme.Hom.germ_stalkMap_apply j V x hxV a
  refine h1.trans ?_
  exact (TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE le) x trivial (j.app V a)).symm

set_option maxHeartbeats 1600000 in
/-- From a logarithmic derivation `δ` and a section `g ∈ I'` over an affine open `V ⊆ W₀` with
`δ(g)` a unit on `V`, build the affine open `U = W₀ ∩ V` and the hypersurface `H = V(g) ⊆ U`,
which is a `B`-submanifold of codimension `1` contained in `I'|_U` and passing through `w`. -/
private theorem exists_submanifold_data {k : Type u} [Field k] [CharZero k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (hW : IsLogSmoothOver sB DB f DW) (I' : W.IdealSheafData) {w : W} (hw : w ∈ I'.support)
    (W₀ : W.Opens)
    (δ : (PresheafOfModulesOfCommRing.unit W₀.toScheme.presheaf).Derivation (W₀.ι ≫ f).c)
    (hδ : IsLogDerivation (DW.comap W₀.ι) δ) (V : W₀.toScheme.affineOpens)
    (g : Γ(W₀.toScheme, V.1)) (hg : g ∈ (I'.comap W₀.ι).ideal V)
    (y : W₀.toScheme) (hyV : y ∈ V.1) (hyw : W₀.ι.base y = w) (hu : IsUnit (dval δ V.1 g)) :
    ∃ (U : W.Opens) (hwU : w ∈ U) (H : U.toScheme.IdealSheafData),
      IsSubmanifoldOverBase sB DB (U.ι ≫ f) (DW.comap U.ι) H 1 ∧ H ≤ I'.comap U.ι ∧
        (⟨w, hwU⟩ : U.toScheme) ∈ H.support := by
  classical
  set U : W.Opens := W₀.ι ''ᵁ V.1 with hUdef
  have hUaff : IsAffineOpen U := V.2.image_of_isOpenImmersion W₀.ι
  haveI : IsAffine U.toScheme := hUaff
  have hle : U ≤ W₀ := W₀.ι_image_le V.1
  have hwU : w ∈ U := ⟨y, hyV, hyw⟩
  have hVU : ∀ z : U.toScheme, (W.homOfLE hle).base z ∈ V.1 := by
    intro z
    obtain ⟨z', hz', hzy⟩ := z.2
    have e : (W.homOfLE hle).base z = z' :=
      Subtype.ext ((Scheme.homOfLE_apply hle z).trans hzy.symm)
    rw [e]
    exact hz'
  obtain ⟨δ₂, hδ₂log, le, hδ₂⟩ := restrictDer W₀ δ hδ U hle V.1 hVU
  have e : V.1 ≤ W₀.ι ⁻¹ᵁ U := (W₀.ι.preimage_image_eq V.1).ge
  obtain ⟨σ, hσ, hσg⟩ : ∃ σ ∈ I'.ideal ⟨U, hUaff⟩, W₀.ι.appLE U V.1 e σ = g := by
    rw [Stacks.IdealSheaf.ideal_comap_appLE I' W₀.ι ⟨U, hUaff⟩ V e] at hg
    have hsurj : Function.Surjective (W₀.ι.appLE U V.1 e).hom := by
      have h := Scheme.Hom.appIso_hom' W₀.ι V.1
      have h2 : (W₀.ι.appLE U V.1 e) = (W₀.ι.appIso V.1).hom := h.symm
      rw [h2]
      exact (W₀.ι.appIso V.1).commRingCatIsoToRingEquiv.surjective
    exact (Ideal.mem_map_iff_of_surjective _ hsurj).1 hg
  have le₁ : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U := fun z _ => z.2
  set h' : Γ(U.toScheme, ⊤) := U.ι.appLE U ⊤ le₁ σ with hh'
  set H : U.toScheme.IdealSheafData := Scheme.IdealSheafData.ofIdealTop (Ideal.span {h'}) with hH
  have hTopAff : IsAffineOpen (⊤ : U.toScheme.Opens) := isAffineOpen_top _
  let A : U.toScheme.affineOpens := ⟨⊤, hTopAff⟩
  have hF1 : h' ∈ (I'.comap U.ι).ideal A := by
    rw [Stacks.IdealSheaf.ideal_comap_appLE I' U.ι ⟨U, hUaff⟩ A le₁]
    exact Ideal.mem_map_of_mem _ hσ
  have hF2 : H ≤ I'.comap U.ι := by
    intro A'
    show H.ideal A' ≤ (I'.comap U.ι).ideal A'
    rw [hH, Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_le_iff_le_comap, Ideal.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    exact Scheme.IdealSheafData.ideal_le_comap_ideal (I'.comap U.ι) (U := A') (V := A)
      (fun z _ => trivial) hF1
  have hwK : (⟨w, hwU⟩ : U.toScheme) ∈ (I'.comap U.ι).support := by
    rw [Scheme.IdealSheafData.support_comap]
    exact hw
  have hU : IsLogSmoothOver sB DB (U.ι ≫ f) (DW.comap U.ι) := by
    have := hW.comp_of_smooth U.ι
    rwa [Helpers_lem_tzn1_cb_monomial_center_derivations_chart_generators.radical_comap_eq
      hW.isReduced U.ι] at this
  refine ⟨U, hwU, H, ?_, hF2, Scheme.IdealSheafData.support_antitone hF2 hwK⟩
  intro u huH
  have huA : u ∈ A.1 := trivial
  have hAH : H.ideal A = Ideal.span (Set.range (fun _ : Fin 1 => h')) := by
    rw [hH, Scheme.IdealSheafData.ofIdealTop_ideal]
    have h1 : (homOfLE (le_top : (⊤ : U.toScheme.Opens) ≤ ⊤)).op = 𝟙 _ := rfl
    have h2 : (U.toScheme.presheaf.map (homOfLE (le_top : A.1 ≤ ⊤)).op).hom = RingHom.id _ := by
      show (U.toScheme.presheaf.map (homOfLE (le_top : (⊤ : U.toScheme.Opens) ≤ ⊤)).op).hom = _
      rw [h1, CategoryTheory.Functor.map_id]
      rfl
    rw [h2, Ideal.map_id, Set.range_const]
  refine ⟨A, huA, fun _ => h', ?_, hAH⟩
  have hmem : u ∈ U.toScheme.zeroLocus (U := A.1) (H.ideal A) :=
    (Scheme.IdealSheafData.mem_support_iff_of_mem huA).1 huH
  have hh'H : h' ∈ H.ideal A := by
    rw [hAH]
    exact Ideal.subset_span ⟨0, rfl⟩
  have hnb : u ∉ U.toScheme.basicOpen h' :=
    (Scheme.mem_zeroLocus_iff U.toScheme (H.ideal A : Set Γ(U.toScheme, A.1)) u).1 hmem h' hh'H
  have hmax : U.toScheme.presheaf.germ ⊤ u trivial h' ∈
      IsLocalRing.maximalIdeal (U.toScheme.presheaf.stalk u) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hunit
    exact hnb ((Scheme.mem_basicOpen _ h' u trivial).2 hunit)
  set s'' : Γ((⊤ : U.toScheme.Opens).toScheme, ⊤) :=
    (⊤ : U.toScheme.Opens).ι.appLE ⊤ ⊤ (fun _ _ => trivial) h' with hs''
  let x₀ : (⊤ : U.toScheme.Opens).toScheme := ⟨u, trivial⟩
  have hs1 : ((⊤ : U.toScheme.Opens).ι.stalkMap x₀).hom
      (U.toScheme.presheaf.germ ⊤ u trivial h') =
      (⊤ : U.toScheme.Opens).toScheme.presheaf.germ ⊤ x₀ trivial s'' :=
    germ_stalkMap_appLE' _ x₀ ⊤ trivial (fun _ _ => trivial) h'
  have hs''eq : s'' = ((⊤ : U.toScheme.Opens).ι ≫ W.homOfLE hle).appLE V.1 ⊤ le g := by
    rw [← hσg]
    exact sections_link W₀ U hle V.1 e le le₁ σ
  have hd : δ₂.d (X := op ⊤) s'' =
      ((⊤ : U.toScheme.Opens).ι ≫ W.homOfLE hle).appLE V.1 ⊤ le (dval δ V.1 g) := by
    rw [hs''eq]
    exact hδ₂ g
  have hs2 : IsUnit ((⊤ : U.toScheme.Opens).toScheme.presheaf.germ ⊤ x₀ trivial
      (δ₂.d (X := op ⊤) s'')) := by
    rw [hd]
    exact (hu.map (((⊤ : U.toScheme.Opens).ι ≫ W.homOfLE hle).appLE V.1 ⊤ le).hom).map _
  have hrel := (hU.isRelativeParameters_iff_exists_isUnit hmax).2
    ⟨⊤, trivial, δ₂, hδ₂log, s'', hs1, hs2⟩
  have heq : (fun i : Fin 1 => U.toScheme.presheaf.germ A.1 u huA h') =
      ![U.toScheme.presheaf.germ ⊤ u trivial h'] := by
    funext i
    fin_cases i
    rfl
  exact Eq.mpr (congrArg (IsRelativeParameters sB DB (U.ι ≫ f) (DW.comap U.ι)) heq) hrel

namespace MarkedIdeal

/-- Let `(W, D_W, f)` be a log smooth `B`-scheme in characteristic zero and `(ℐ, a)` a marked
ideal of maximal order with `a ≥ 1`. Every point `w ∈ supp(ℐ, a)` has an open neighbourhood `U`
with a maximal contact `H ⊆ U` for the restriction `(ℐ|_U, a)` passing through `w`. -/
@[mmp "lem_tzn1_mk_maximal_contact_exists"]
public theorem HasMaximalLogOrder.exists_isMaximalContact {k : Type u} [Field k] [CharZero k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW) {a : MarkedIdeal W}
    (ha : a.HasMaximalLogOrder f DW) (ha₁ : 1 ≤ a.m) {w : W} (hw : w ∈ a.logSupport f DW) :
    ∃ (U : W.Opens) (hwU : w ∈ U) (H : U.toScheme.IdealSheafData),
      IsMaximalContact sB DB (U.ι ≫ f) (DW.comap U.ι) ⟨a.I.comap U.ι, a.m⟩ H ∧
        (⟨w, hwU⟩ : U.toScheme) ∈ H.support := by
  set 𝒯 := MMP.logDerivativeIdeal f DW (a.m - 1) a.I with h𝒯
  have hw' : w ∈ 𝒯.support := by
    have h1 := setOf_le_logOrder_eq_support f DW a.I ha₁
    have h2 : w ∈ {w : W | (a.m : ℕ∞) ≤ logOrder f DW a.I w} := hw
    rw [h1] at h2
    exact h2
  have htop : MMP.logDerivativeIdeal f DW 1 𝒯 = ⊤ := by
    have h1 := HasMaximalLogOrder.logDerivativeIdeal hW ha (a.m - 1)
    rw [hasMaximalLogOrder_iff_logDerivativeIdeal_eq_top] at h1
    have h2 : a.m - (a.m - 1) = 1 := by omega
    change MMP.logDerivativeIdeal f DW (a.m - (a.m - 1)) 𝒯 = ⊤ at h1
    rwa [h2] at h1
  obtain ⟨W₀, δ, hδ, V, g, hg, y, hyV, hyw, hu⟩ := exists_unit_data f DW 𝒯 hw' htop
  obtain ⟨U, hwU, H, hsub, hHle, hwH⟩ :=
    exists_submanifold_data hW 𝒯 hw' W₀ δ hδ V g hg y hyV hyw hu
  refine ⟨U, hwU, H, ⟨hsub, ?_⟩, hwH⟩
  show H ≤ MMP.logDerivativeIdeal (U.ι ≫ f) (DW.comap U.ι) (a.m - 1) (a.I.comap U.ι)
  have hrad := Helpers_lem_tzn1_cb_monomial_center_derivations_chart_generators.radical_comap_eq
    hW.isReduced U.ι
  have h3 := hW.logDerivativeIdeal_comap_of_smooth U.ι a.I (a.m - 1)
  rw [hrad] at h3
  rw [h3]
  exact hHle

end MarkedIdeal

end MMP

end
