module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Defs
public import MMP.AlgebraicGeometry.GoodQuotient.Defs
public import MMP.AlgebraicGeometry.Toroidal.Action.SimpleAction
public import MMP.AlgebraicGeometry.Toroidal.Torification.TorificBlowup
public import MMP.AlgebraicGeometry.Toroidal.Torification.TorificFamily
public import MMP.AlgebraicGeometry.Toroidal.Torification.SliceData
public import MMP.AlgebraicGeometry.Toroidal.Torification.ActionLift
public import MMP.AlgebraicGeometry.Toroidal.TorifiedSlice.Charts
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothChart
public import MMP.AlgebraicGeometry.Toroidal.TorifiedSlice.FiniteType
import all MMP.AlgebraicGeometry.Toroidal.Torification.SliceThroughClosedPoint
import all MMP.AlgebraicGeometry.Toroidal.TorifiedSlice.Charts
import all MMP.AlgebraicGeometry.Toroidal.Quotient.EquivariantChart.EtaleNeighbourhood
import all MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.OffNonmonomialLocus
import all MMP.AlgebraicGeometry.Toroidal.Torification.ActionLift

/-!
# Torific blow-ups are log smooth

Let $(B, D_B)$ be an SNC base over an algebraically closed field $k$ of characteristic zero and let
the split torus $T = \operatorname{Spec} k[M]$ act (`IsLogAction`) on a log smooth $B$-scheme
$(Z, D_Z, f)$ (`IsLogSmoothOver`), with $Z$ integral and locally of finite type over $k$. Assume
the action is simple at every closed point (`IsSimpleActionAt`), every closed point has finite
stabilizer (`pointStabilizer`), and $\pi : Z \to Y$ is a good quotient (`IsGoodQuotient`). Let
$S = (l_1, \dots, l_k)$ be a torific family (`IsTorificFamily`), $b : Z^{tor} \to Z$ the normalized
blow-up of $Z$ along the torific ideal $\mathcal{I}_S$ (`normalizedBlowUp`, `torificIdeal`) and
$D^{tor}$ the torific boundary (`torificBoundary`). Then the torific blow-up
$(Z^{tor}, D^{tor}, f \circ b)$ is again a log smooth $B$-scheme.

## Main results

* `IsLogSmoothOver.torificBlowUp`: the torific blow-up of a log smooth `B`-scheme with a simple
  torus action, finite closed stabilizers and a good quotient is log smooth over `B`.

## Implementation notes

* As in `IsGoodQuotient.existsUnique_torificBlowUp_action`, the torus is $\operatorname{Spec} k[M]$
  for a free $\mathbb{Z}$-module $M$ of finite rank, acting on `Z` viewed over `Spec k` through
  `f ≫ sB` by a `CategoryTheory.ModObj` structure. Closed points are `k`-points
  `𝟙_ ⟶ Over.mk (f ≫ sB)`, so "simple" is `IsSimpleActionAt` at every `k`-point and "every closed
  stabilizer is finite" is finiteness of `pointStabilizer` at every `k`-point.
* Abramovich and Temkin work over `ℂ`; here `k` is any algebraically closed field of characteristic
  zero. "Of finite type" is weakened to locally of finite type over `k`: log smoothness is local,
  and the argument only uses affine opens $\pi^{-1} V$ of $Z$.
* The torific blow-up is the triple of `torificBoundary`: the scheme is the source of
  `normalizedBlowUp (torificIdeal (Over.mk (f ≫ sB)) π l) hI`, the structure morphism is `b ≫ f`
  and the boundary is `torificBoundary (Over.mk (f ≫ sB)) π l hI D_Z`. The argument `hI` (finitely
  many irreducible components of quasi-compact opens of the blow-up) is the hypothesis of the
  normalization.
* The conclusion involves no action on $Z^{tor}$.

## References

* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*]
* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

attribute [local instance] Hom.group

universe u

namespace MMP

/-! ### Charts: specialization, smooth pull-back -/

private lemma isOpen_range_of_etale {X Y : Scheme.{u}} (φ : X ⟶ Y) [Etale φ] :
    IsOpen (Set.range φ.base) := by
  haveI : Flat φ := inferInstance
  haveI : LocallyOfFinitePresentation φ := inferInstance
  haveI : UniversallyOpen φ := UniversallyOpen.of_flat φ
  exact φ.isOpenMap.isOpen_range

/-- A toroidal chart at `w₀` is a toroidal chart at every generization `w` of `w₀`. -/
private theorem nonempty_chart_of_specializes {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {w w₀ : W} (h : w ⤳ w₀) (c : ToroidalChartOverBase sB DB f DW w₀) :
    Nonempty (ToroidalChartOverBase sB DB f DW w) := by
  haveI := c.etale_φ
  have hopen : IsOpen (Set.range c.φ.base) := isOpen_range_of_etale c.φ
  have hmem : w ∈ Set.range c.φ.base := h.mem_open hopen c.mem_range
  obtain ⟨x, hx⟩ := hmem
  have hV : f.base w ∈ (c.V : Set B) := by
    refine c.range_subset ⟨x, ?_⟩
    rw [← hx]; rfl
  exact ⟨{ c with
    mem_range := ⟨x, hx⟩
    isBaseChart := ⟨hV, c.isBaseChart.smooth, c.isBaseChart.comap_monoidToricBoundary⟩ }⟩

/-- Every point of a scheme locally of finite type over a field specializes to a closed point. -/
private theorem exists_isClosed_specializes {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] (w : X) :
    ∃ w₀ : X, IsClosed ({w₀} : Set X) ∧ w ⤳ w₀ := by
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace s
  obtain ⟨w₀, hw₀, hcl⟩ := nonempty_inter_closedPoints (X := X) (Z := closure {w})
    ⟨w, subset_closure rfl⟩ isClosed_closure.isLocallyClosed
  exact ⟨w₀, hcl, specializes_iff_mem_closure.2 hw₀⟩

/-- Charts along a smooth morphism, at one point: a chart of `(W, D_W, f)` at `g w'` gives a chart
of `(W', g⁻¹(D_W)_red, g ≫ f)` at `w'`. -/
private theorem nonempty_chart_comp_of_smooth {k : Type u} [Field k] {B W W' : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (g : W' ⟶ W) [Smooth g] (w' : W') (c : ToroidalChartOverBase sB DB f DW (g.base w')) :
    Nonempty (ToroidalChartOverBase sB DB (g ≫ f) (DW.comap g).radical w') := by
  obtain ⟨n, U'', ψ'', h1, h2, h3, h4, h5, h6, -⟩ :=
    ToroidalChartOverBase.exists_chart_of_smooth g w' c
  exact ⟨@ToroidalChartOverBase.mk _ _ _ _ sB DB (g ≫ f) (DW.comap g).radical w' c.V c.r c.u
    c.isBaseChart c.Q _ _ c.θ c.injective_gp c.not_isAddUnit (c.m + n) U''
    (U''.ι ≫ Limits.pullback.snd c.φ g) h2 h3 h4 ψ'' h1 h5 h6⟩

/-- Charts along a smooth morphism at a point `w'` with `g w' = w`. -/
private theorem nonempty_chart_comp_of_smooth_of_eq {k : Type u} [Field k] {B W W' : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (g : W' ⟶ W) [Smooth g] (w' : W') (w : W) (hw : g.base w' = w)
    (c : ToroidalChartOverBase sB DB f DW w) :
    Nonempty (ToroidalChartOverBase sB DB (g ≫ f) (DW.comap g).radical w') := by
  subst hw
  exact nonempty_chart_comp_of_smooth g w' c

/-- Transport of a chart along equalities of the structure morphism, the boundary and the point. -/
private theorem nonempty_chart_congr {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f f' : W ⟶ B} {DW DW' : W.IdealSheafData}
    {w w' : W} (hf : f = f') (hD : DW = DW') (hw : w = w')
    (c : ToroidalChartOverBase sB DB f DW w) :
    Nonempty (ToroidalChartOverBase sB DB f' DW' w') := by
  subst hf hD hw
  exact ⟨c⟩

private lemma isReduced_subscheme_radical {Y : Scheme.{u}} (I : Y.IdealSheafData) :
    IsReduced I.radical.subscheme := by
  have := Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal I.support
  rwa [Scheme.IdealSheafData.vanishingIdeal_support] at this

/-- A chain of commuting squares, in an arbitrary category. -/
private lemma comp_chain_aux {C : Type*} [Category C] {P Q Z B R₁ R₂ S₀ S₁ : C}
    (a : P ⟶ Q) (b : Q ⟶ Z) (f : Z ⟶ B) (u : P ⟶ R₁) (w : R₁ ⟶ R₂) (s : R₂ ⟶ Z) (n : R₂ ⟶ Z)
    (n₀ : R₁ ⟶ S₀) (j : S₀ ⟶ Z) (g : P ⟶ S₁) (b₀ : S₁ ⟶ S₀)
    (hw : a ≫ b = u ≫ w ≫ s) (hsm : s ≫ f = n ≫ f) (e2 : w ≫ n = n₀ ≫ j)
    (e1 : u ≫ n₀ = g ≫ b₀) : a ≫ b ≫ f = g ≫ b₀ ≫ j ≫ f := by
  calc a ≫ b ≫ f = (a ≫ b) ≫ f := (Category.assoc _ _ _).symm
    _ = (u ≫ w ≫ s) ≫ f := by rw [hw]
    _ = u ≫ w ≫ s ≫ f := by simp only [Category.assoc]
    _ = u ≫ w ≫ n ≫ f := by rw [hsm]
    _ = u ≫ (w ≫ n) ≫ f := by simp only [Category.assoc]
    _ = u ≫ (n₀ ≫ j) ≫ f := by rw [e2]
    _ = (u ≫ n₀) ≫ j ≫ f := by simp only [Category.assoc]
    _ = (g ≫ b₀) ≫ j ≫ f := by rw [e1]
    _ = g ≫ b₀ ≫ j ≫ f := by simp only [Category.assoc]

/-- The composite of a smooth chart pull-back and an étale map: if `a : P ⟶ Q` is étale,
`g : P ⟶ W` is smooth, `a ≫ F = g ≫ F₀` and `a⁻¹(D_Q) = g⁻¹(E)` with `E` reduced, a chart of
`(W, E, F₀)` at `g p` gives a chart of `(Q, D_Q, F)` at `a p`. -/
private theorem nonempty_chart_of_etale_of_smooth {k : Type u} [Field k] {B P Q W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} (a : P ⟶ Q) [Etale a] (g : P ⟶ W) [Smooth g]
    {F : Q ⟶ B} {F₀ : W ⟶ B} {DQ : Q.IdealSheafData} {E : W.IdealSheafData}
    (hF : a ≫ F = g ≫ F₀) (hD : DQ.comap a = E.comap g) (hE : IsReduced E.subscheme)
    (p : P) (w : W) (hw : g.base p = w) (c : ToroidalChartOverBase sB DB F₀ E w) :
    Nonempty (ToroidalChartOverBase sB DB F DQ (a.base p)) := by
  haveI := hE
  obtain ⟨c1⟩ := nonempty_chart_comp_of_smooth_of_eq g p w hw c
  have hrad : (E.comap g).radical = E.comap g := radical_comap_eq_comap_of_smooth' E g
  have hD' : DQ.comap a = (E.comap g).radical := hD.trans hrad.symm
  obtain ⟨c2⟩ := nonempty_chart_congr hF.symm hD'.symm rfl c1
  exact ⟨ToroidalChartOverBase.ofEtale a c2⟩

/-- An element of the stabilizer of a `k`-point `x` fixes `x` as an automorphism of `X`. -/
private lemma comp_lift_smul_of_mem_pointStabilizer {k : Type u} [Field k]
    (G X : Over (Spec (.of k))) [GrpObj G] [ModObj G X] (x : 𝟙_ (Over (Spec (.of k))) ⟶ X)
    (g : 𝟙_ (Over (Spec (.of k))) ⟶ G) (hg : g ∈ pointStabilizer G X x) :
    x ≫ lift (toUnit X ≫ g) (𝟙 X) ≫ ModObj.smul (M := G) (X := X) = x := by
  rw [MulAction.mem_stabilizer_iff, Hom.smul_def] at hg
  have t : x ≫ toUnit X = 𝟙 _ := toUnit_unique _ _
  have e : x ≫ lift (toUnit X ≫ g) (𝟙 X) = lift g x := by
    rw [comp_lift, ← Category.assoc, t, Category.id_comp, Category.comp_id]
  rw [← Category.assoc, e]
  exact hg

set_option maxHeartbeats 800000 in
/-- **Torific blow-ups are log smooth.** Let the split torus `T = Spec k[M]` act on the log smooth
`B`-scheme `(Z, D_Z, f)`, with `Z` integral and locally of finite type over `k`, such that the
action is simple at every `k`-point, every `k`-point has finite stabilizer, and `π : Z → Y` is a
good quotient. Let `l` be a torific family and `b : Z^tor → Z` the normalized blow-up of the
torific ideal `𝓘_l`. Then the torific blow-up `(Z^tor, D^tor, f ∘ b)` is a log smooth
`B`-scheme. -/
@[mmp "lem_tzn1_qt_torific_log_smooth"]
public theorem IsLogSmoothOver.torificBlowUp {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    {B Z : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : Z ⟶ B}
    {DZ : Z.IdealSheafData} (hB : IsSNCBase sB DB) (hZ : IsLogSmoothOver sB DB f DZ)
    [IsIntegral Z] [LocallyOfFiniteType (f ≫ sB)]
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) (Over.mk (f ≫ sB))]
    (hact : IsLogAction ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) sB f DZ)
    (hsimple : ∀ x : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (f ≫ sB),
      IsSimpleActionAt ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) (f ≫ sB) DZ x)
    (hfin : ∀ z : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (f ≫ sB),
      (pointStabilizer ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
        (Over.mk (f ≫ sB)) z :
        Set (𝟙_ (Over (Spec (.of k))) ⟶ (Spec (.of (AddMonoidAlgebra k M))).asOver
          (Spec (.of k)))).Finite)
    {Y : Scheme.{u}} {π : Z ⟶ Y} (hπ : IsGoodQuotient (X := Over.mk (f ≫ sB)) M π)
    {ι : Type*} [Fintype ι] {l : ι → M} (hl : IsTorificFamily (Over.mk (f ≫ sB)) l)
    (hI : ∀ U : (blowUp (torificIdeal (Over.mk (f ≫ sB)) π l)).Opens,
      IsCompact (U : Set (blowUp (torificIdeal (Over.mk (f ≫ sB)) π l))) →
        (irreducibleComponents U).Finite) :
    IsLogSmoothOver sB DB (normalizedBlowUp (torificIdeal (Over.mk (f ≫ sB)) π l) hI ≫ f)
      (torificBoundary (Over.mk (f ≫ sB)) π l hI DZ) := by
  classical
  haveI hlftB : LocallyOfFiniteType sB := hB.isVariety.toLocallyOfFiniteType
  haveI hlnZ : IsLocallyNoetherian (Over.mk (f ≫ sB)).left :=
    LocallyOfFiniteType.isLocallyNoetherian (f ≫ sB)
  haveI hnormZ : IsNormal (Over.mk (f ≫ sB)).left := hZ.isNormal
  haveI hlftX : LocallyOfFiniteType (Over.mk (f ≫ sB)).hom :=
    inferInstanceAs (LocallyOfFiniteType (f ≫ sB))
  obtain ⟨actTor, hb, -⟩ := IsGoodQuotient.existsUnique_torificBlowUp_action
    (Over.mk (f ≫ sB)) hπ hl.sum_eq_zero hI
  letI := actTor
  have hμ : IsProper (blowUpToBase (torificIdeal (Over.mk (f ≫ sB)) π l)) :=
    isProper_blowUpToBase _
  haveI hlft1 : LocallyOfFiniteType
      (blowUpToBase (torificIdeal (Over.mk (f ≫ sB)) π l) ≫ f ≫ sB) := inferInstance
  have hfinν : IsFinite ((blowUp (torificIdeal (Over.mk (f ≫ sB)) π l)).normalization hI) :=
    Scheme.isFinite_normalization (isNagataScheme_of_locallyOfFiniteType_over_field k
      (blowUpToBase (torificIdeal (Over.mk (f ≫ sB)) π l) ≫ f ≫ sB)) hI
  haveI hlftZtor : LocallyOfFiniteType
      (normalizedBlowUp (torificIdeal (Over.mk (f ≫ sB)) π l) hI ≫ f ≫ sB) := by
    haveI := hfinν
    show LocallyOfFiniteType (((blowUp (torificIdeal (Over.mk (f ≫ sB)) π l)).normalization hI ≫
      blowUpToBase (torificIdeal (Over.mk (f ≫ sB)) π l)) ≫ f ≫ sB)
    rw [Category.assoc]
    infer_instance
  have key : ∀ (z'' : 𝟙_ (Over (Spec (.of k))) ⟶
        Over.mk (normalizedBlowUp (torificIdeal (Over.mk (f ≫ sB)) π l) hI ≫ f ≫ sB))
      (w₀ : ((blowUp (torificIdeal (Over.mk (f ≫ sB)) π l)).normalizationScheme hI)),
      z''.left (IsLocalRing.closedPoint k) = w₀ →
      Nonempty (ToroidalChartOverBase sB DB
        (normalizedBlowUp (torificIdeal (Over.mk (f ≫ sB)) π l) hI ≫ f)
        (torificBoundary (Over.mk (f ≫ sB)) π l hI DZ) w₀) := by
    intro z'' w₀ hw₀
    subst hw₀
    let T := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))
    let X : Over (Spec (.of k)) := Over.mk (f ≫ sB)
    let b := normalizedBlowUp (torificIdeal X π l) hI
    let Ztor : Over (Spec (.of k)) := Over.mk (b ≫ f ≫ sB)
    let Dtor := torificBoundary X π l hI DZ
    let z : 𝟙_ (Over (Spec (.of k))) ⟶ X := z'' ≫ (Over.homMk b rfl : Ztor ⟶ X)
    obtain ⟨V, hV, hVU, hzV, n, χ, u, hli, hu, hFI, hstab, hsub, hAff, hLS, inst, z₀, hequiv,
      hlog, hz₀, hfix, ⟨a₀, ha₀, -, ha₀et, -⟩, -, hsimp⟩ :=
      IsGoodQuotient.exists_slice hZ hact hfin hπ z
    haveI hFI' : (AddSubgroup.closure (Set.range χ)).FiniteIndex := hFI
    haveI hfinq : Finite (M ⧸ AddSubgroup.closure (Set.range χ)) := inferInstance
    have hcomp := IsGoodQuotient.torificIdeal_comap_slice_eq hπ z (hfin z) hl hV
      (fun i => ⟨(hu i).1, (hu i).2.1⟩) hstab hequiv
    let S₀ : (π ⁻¹ᵁ V).toScheme.IdealSheafData := Scheme.IdealSheafData.ofIdealTop
      (Ideal.span (Set.range fun i ↦ (π ⁻¹ᵁ V).topIso.inv (u i) - 1))
    let j : S₀.subscheme ⟶ Z := S₀.subschemeι ≫ (π ⁻¹ᵁ V).ι
    let X₀ : Over (Spec (.of k)) := Over.mk ((j ≫ f) ≫ sB)
    let ι₀ : X₀ ⟶ X := Over.homMk j (Category.assoc j f sB).symm
    let H := (Spec (.of (AddMonoidAlgebra k (M ⧸ AddSubgroup.closure (Set.range χ))))).asOver
      (Spec (.of k))
    let D₀ := ((DZ.comap (π ⁻¹ᵁ V).ι).comap S₀.subschemeι).radical
    let J : S₀.subscheme.IdealSheafData := Scheme.IdealSheafData.ofIdealTop
      (∏ i, Ideal.span (homogeneousSections
        (QuotientAddGroup.mk (l i) : M ⧸ AddSubgroup.closure (Set.range χ)) X₀ ⊤ :
          Set Γ(X₀.left, ⊤)) : Ideal Γ(S₀.subscheme, ⊤))
    haveI hlftS : LocallyOfFiniteType ((j ≫ f) ≫ sB) := by
      show LocallyOfFiniteType (((S₀.subschemeι ≫ (π ⁻¹ᵁ V).ι) ≫ f) ≫ sB)
      simp only [Category.assoc]; infer_instance
    haveI : IsAffine S₀.subscheme := hAff
    obtain ⟨-, hqcS⟩ := (finiteType_normalizedBlowUp_and_models k).2.2.1 hLS
    haveI := hqcS
    have hI₀ : ∀ U : (blowUp J).Opens, IsCompact (U : Set (blowUp J)) →
        (irreducibleComponents U).Finite := fun U _ =>
      ((finiteType_normalizedBlowUp_and_models k).1 ((j ≫ f) ≫ sB) J).2.1 U
    have hetale : Etale (T ◁ ι₀ ≫ ModObj.smul (M := T) (X := X)).left := by
      rw [← ha₀]; infer_instance
    obtain ⟨a, haet, harange, hpb, hDa⟩ :=
      IsGoodQuotient.exists_isPullback_torificBlowUp_slice hact.comap_eq hπ z (hfin z) hl hI hV
        (fun i => ⟨(hu i).1, (hu i).2.1⟩) hstab hetale hequiv hI₀
    haveI : IsLocallyNoetherian S₀.subscheme :=
      LocallyOfFiniteType.isLocallyNoetherian ((j ≫ f) ≫ sB)
    haveI : UniversallyInjective ι₀.left :=
      inferInstanceAs (UniversallyInjective (S₀.subschemeι ≫ (π ⁻¹ᵁ V).ι))
    let b₀ := normalizedBlowUp J hI₀
    let S₀tor : Over (Spec (.of k)) := Over.mk (b₀ ≫ (j ≫ f) ≫ sB)
    let b₀' : S₀tor ⟶ X₀ := Over.homMk b₀ rfl
    obtain ⟨-, hlift⟩ := injective_and_exists_lift_of_isPullback_smul ι₀ b₀'
      (Over.homMk b rfl : Ztor ⟶ X) a hpb
    obtain ⟨s', hs'b, hs'a⟩ := hlift (𝟙_ _) z₀ z''
      ((show z'' ≫ (Over.homMk b rfl : Ztor ⟶ X) = z from rfl).trans hz₀.symm)
    have hlu : lift (toUnit (𝟙_ (Over (Spec (.of k)))) ≫
        (MonObj.one : 𝟙_ (Over (Spec (.of k))) ⟶ T)) s' =
        lift (MonObj.one : 𝟙_ (Over (Spec (.of k))) ⟶ T) s' := by
      rw [toUnit_unit, Category.id_comp]
    have hs'a' : lift (MonObj.one : 𝟙_ (Over (Spec (.of k))) ⟶ T) s' ≫ a = z'' := by
      rw [← hlu]; exact hs'a
    have hz : lift (𝟙 H) (toUnit H ≫ z₀) ≫ ModObj.smul (M := H) (X := X₀) = toUnit H ≫ z₀ :=
      (fixed_iff_forall_pts (k := k) (N := M ⧸ AddSubgroup.closure (Set.range χ)) (X := X₀)
        z₀).2 (fun h => comp_lift_smul_of_mem_pointStabilizer H X₀ z₀ h (hfix h))
    let lbar : Fin (Fintype.card ι) → M ⧸ AddSubgroup.closure (Set.range χ) :=
      fun i => QuotientAddGroup.mk (l ((Fintype.equivFin ι).symm i))
    have hlbar : ∀ ν : M ⧸ AddSubgroup.closure (Set.range χ), ν ≠ 0 → ∃ i, lbar i = ν := by
      intro ν hν
      obtain ⟨i, hi⟩ := hcomp.2.2.1 ν hν
      exact ⟨Fintype.equivFin ι i, by simp [lbar, hi]⟩
    have hchart := IsSimpleActionAt.nonempty_toroidalChartOverBase_normalizedBlowUp hB hLS hlog
      z₀ hz (hsimp hsimple) lbar hlbar
    let J' : S₀.subscheme.IdealSheafData := Scheme.IdealSheafData.ofIdealTop
      (∏ m : Fin (Fintype.card ι), Ideal.span (homogeneousSections (lbar m)
        (Over.mk ((j ≫ f) ≫ sB)) ⊤ : Set Γ((Over.mk ((j ≫ f) ≫ sB)).left, ⊤)))
    have hJeq : J' = J :=
      congrArg Scheme.IdealSheafData.ofIdealTop
        (Fintype.prod_equiv (Fintype.equivFin ι).symm _ _ (fun m => rfl))
    have hI₀' : ∀ U : (blowUp J').Opens, IsCompact (U : Set (blowUp J')) →
        (irreducibleComponents U).Finite := fun U _ =>
      ((finiteType_normalizedBlowUp_and_models k).1 ((j ≫ f) ≫ sB) J').2.1 U
    let P : ∀ J₀ : S₀.subscheme.IdealSheafData, (∀ U : (blowUp J₀).Opens,
        IsCompact (U : Set (blowUp J₀)) → (irreducibleComponents U).Finite) → Prop :=
      fun J₀ hX => ∀ s'' : (blowUp J₀).normalizationScheme hX, IsClosed ({s''} : Set _) →
        (normalizedBlowUp J₀ hX).base s'' = z₀.left (IsLocalRing.closedPoint k) →
        Nonempty (ToroidalChartOverBase sB DB (normalizedBlowUp J₀ hX ≫ (j ≫ f))
          ((D₀.comap (normalizedBlowUp J₀ hX) ⊓ J₀.comap (normalizedBlowUp J₀ hX)).radical) s'')
    have hP : ∀ (J₁ J₂ : S₀.subscheme.IdealSheafData) (_ : J₁ = J₂)
        (h₁ : ∀ U : (blowUp J₁).Opens, IsCompact (U : Set (blowUp J₁)) →
          (irreducibleComponents U).Finite)
        (h₂ : ∀ U : (blowUp J₂).Opens, IsCompact (U : Set (blowUp J₂)) →
          (irreducibleComponents U).Finite), P J₁ h₁ → P J₂ h₂ := by
      intro J₁ J₂ e
      subst e
      intro h₁ h₂ h
      exact h
    have hPJ : P J hI₀ := hP J' J hJeq hI₀' hI₀ (hchart hI₀')
    haveI hlftS0 : LocallyOfFiniteType (b₀ ≫ (j ≫ f) ≫ sB) := by
      have := ((finiteType_normalizedBlowUp_and_models k).1 ((j ≫ f) ≫ sB) J).2.2.1 hI₀
      have h2 := this.2.1
      show LocallyOfFiniteType (((blowUp J).normalization hI₀ ≫ blowUpToBase J) ≫ (j ≫ f) ≫ sB)
      rw [Category.assoc]
      exact h2
    have hcl : IsClosed ({s'.left (IsLocalRing.closedPoint k)} : Set _) :=
      isClosed_image_of_lft_sm' (b₀ ≫ (j ≫ f) ≫ sB) (𝟙 (Spec (.of k))) s'.left (Over.w s')
        (IsLocalRing.closedPoint k) (IsLocalRing.isClosed_singleton_closedPoint k)
    have hbase : b₀.base (s'.left (IsLocalRing.closedPoint k)) =
        z₀.left (IsLocalRing.closedPoint k) :=
      congrArg (fun φ : 𝟙_ (Over (Spec (.of k))) ⟶ X₀ => φ.left (IsLocalRing.closedPoint k)) hs'b
    obtain ⟨c0⟩ := hPJ _ hcl hbase
    haveI hTsm : Smooth T.hom := smooth_torus_hom_aux
    haveI hgsm : Smooth (snd T S₀tor).left := smooth_snd_left' T S₀tor
    have hls : (lift (MonObj.one : 𝟙_ (Over (Spec (.of k))) ⟶ T) s').left ≫
        (snd T S₀tor).left = s'.left :=
      congrArg Over.Hom.left (lift_snd (MonObj.one : 𝟙_ (Over (Spec (.of k))) ⟶ T) s')
    have hgw : (snd T S₀tor).left.base
        ((lift (MonObj.one : 𝟙_ (Over (Spec (.of k))) ⟶ T) s').left
          (IsLocalRing.closedPoint k)) = s'.left (IsLocalRing.closedPoint k) :=
      (Scheme.Hom.comp_apply _ _ _).symm.trans
        (congrArg (fun φ => φ (IsLocalRing.closedPoint k)) hls)
    have hfa : a.left ≫ b ≫ f = (snd T S₀tor).left ≫ b₀ ≫ (j ≫ f) :=
      comp_chain_aux a.left b f (T ◁ b₀').left (T ◁ ι₀).left
        (ModObj.smul (M := T) (X := X)).left (snd T X).left (snd T X₀).left j
        (snd T S₀tor).left b₀ hpb.w hact.smul_comp
        (congrArg Over.Hom.left (whiskerLeft_snd (X := T) ι₀))
        (congrArg Over.Hom.left (whiskerLeft_snd (X := T) b₀'))
    haveI := haet
    have hred : IsReduced (D₀.comap b₀ ⊓ J.comap b₀).radical.subscheme :=
      isReduced_subscheme_radical _
    obtain ⟨c3⟩ := nonempty_chart_of_etale_of_smooth a.left (snd T S₀tor).left hfa hDa hred _ _
      hgw c0
    have h1 : (lift (MonObj.one : 𝟙_ (Over (Spec (.of k))) ⟶ T) s').left ≫ a.left =
        z''.left := congrArg Over.Hom.left hs'a'
    have hpt : a.left.base ((lift (MonObj.one : 𝟙_ (Over (Spec (.of k))) ⟶ T) s').left
        (IsLocalRing.closedPoint k)) = z''.left (IsLocalRing.closedPoint k) :=
      (Scheme.Hom.comp_apply _ _ _).symm.trans
        (congrArg (fun φ => φ (IsLocalRing.closedPoint k)) h1)
    exact nonempty_chart_congr rfl rfl hpt c3
  refine ⟨?_, fun w => ?_⟩
  · unfold torificBoundary
    rw [← Scheme.IdealSheafData.vanishingIdeal_support]
    exact Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _
  · obtain ⟨w₀, hw₀, hsp⟩ := exists_isClosed_specializes
      (normalizedBlowUp (torificIdeal (Over.mk (f ≫ sB)) π l) hI ≫ f ≫ sB) w
    obtain ⟨a, ha, haw⟩ := exists_kPoint_of_isClosed
      (normalizedBlowUp (torificIdeal (Over.mk (f ≫ sB)) π l) hI ≫ f ≫ sB) w₀ hw₀
    obtain ⟨c⟩ := key (Over.homMk a (by exact ha)) w₀ haw
    exact nonempty_chart_of_specializes hsp c

end MMP
