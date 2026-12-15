module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Functor.Defs
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothDerivativeIdeals
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.MaximalOrderCriterion
import all MMP.AlgebraicGeometry.Toroidal.LogDerivation.DerivativeIdealComp
import all MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothDerivativeIdeals

/-!
# Étale pullback of log smooth schemes with marked ideals

Write `𝒞_n` for the class of triples `(W, ℐ, a)` in which `W` is a log smooth `B`-scheme, with
structure morphism `f : W ⟶ B` and boundary `D_W`, over an SNC base `(B, D_B)`, every toroidal
chart of `W` has relative logarithmic dimension at most `n`, and `(ℐ, a)` is a marked ideal on `W`
with `a ≥ 1`; write `𝒞_n^max` for the subclass in which `(ℐ, a)` has maximal order. These are the
classes on which `IsLogOrderReductionFunctor` is defined. Let `(W, ℐ, a)` lie in `𝒞_n` and let
`g : Y ⟶ W` be étale, and give `Y` the structure morphism `g ≫ f` and the boundary
`g⁻¹(D_W)_red`. Then `(Y, g^*ℐ, a)` lies in `𝒞_n` as well, and if `(ℐ, a)` has maximal order, so
does `(g^*ℐ, a)`; that is, `𝒞_n^max` is preserved too.

## Main results

* `MarkedIdeal.logOrderReductionClass_comap_of_etale`: étale pullback preserves `𝒞_n`, resp.
  `𝒞_n^max`.

## Implementation notes

* Membership in `𝒞_n` (`maxOrder = false`), resp. `𝒞_n^max` (`maxOrder = true`), is spelled out as
  the conjunction defining the class in `IsLogOrderReductionFunctor`. The pullback `g^*(ℐ, a)`
  is `⟨ℐ.comap g, a⟩`.
* No lower bound on `n` is assumed: for `n < 0` the class `𝒞_n` contains only empty schemes, and
  the statement still holds.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

namespace MarkedIdeal

/-- Derivative ideals commute with étale pullback. -/
private theorem logDerivativeIdeal_comap_of_etale {k : Type u} [Field k] {B W W' : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} (h : IsLogSmoothOver sB DB f DW) (g : W' ⟶ W)
    [Smooth g] (I : W.IdealSheafData) (a : ℕ) :
    logDerivativeIdeal (g ≫ f) (DW.comap g).radical a (I.comap g) =
      (logDerivativeIdeal f DW a I).comap g := by
  have hW' := h.comp_of_smooth g
  have H : ∀ w' : W', ∃ (R : B.affineOpens) (V : W.affineOpens) (hV : V.1 ≤ f ⁻¹ᵁ R.1)
      (V' : W'.affineOpens) (hV' : V'.1 ≤ g ⁻¹ᵁ V.1), w' ∈ V'.1 := by
    intro w'
    obtain ⟨R, hR, hxR, -⟩ := exists_isAffineOpen_mem_and_subset (X := B) (x := f (g w'))
      (U := ⊤) trivial
    obtain ⟨V, hV, hxV, hVsub⟩ := exists_isAffineOpen_mem_and_subset (X := W) (x := g w')
      (U := f ⁻¹ᵁ R) hxR
    obtain ⟨V', hV', hxV', hV'sub⟩ := exists_isAffineOpen_mem_and_subset (X := W') (x := w')
      (U := g ⁻¹ᵁ V) hxV
    exact ⟨⟨R, hR⟩, ⟨V, hV⟩, hVsub, ⟨V', hV'⟩, hV'sub, hxV'⟩
  choose R V hV V' hV' hmem using H
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top V' ?_ fun w' => ?_
  · refine top_unique fun x _ => ?_
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨x, hmem x⟩
  · have hgood : (V' w').1 ≤ (g ≫ f) ⁻¹ᵁ (R w').1 := (hV' w').trans (g.preimage_mono (hV w'))
    rw [DerivCompAux.logDerivativeIdeal_eq_Qsheaf hW' (I.comap g) a,
      DerivCompAux.Qsheaf_ideal_of_good hW' (I.comap g) a (V' w') ⟨R w', hgood⟩,
      Stacks.IdealSheaf.ideal_comap_appLE _ g (V w') (V' w') (hV' w'),
      DerivCompAux.logDerivativeIdeal_eq_Qsheaf h I a,
      DerivCompAux.Qsheaf_ideal_of_good h I a (V w') ⟨R w', hV w'⟩]
    exact StrictSmoothDerivAux.Aid_comap_eq h g I a (R w') (V w') (hV w') (V' w') (hV' w')

private theorem comap_comp_eq_radical {W Y U : Scheme.{u}} {DW : W.IdealSheafData}
    (hred : IsReduced DW.subscheme) (g : Y ⟶ W) [Smooth g] (φ : U ⟶ Y) :
    DW.comap (φ ≫ g) = (DW.comap g).radical.comap φ := by
  rw [StrictSmoothDerivAux.radical_comap_eq hred g, Scheme.IdealSheafData.comap_comp]

/-- A toroidal chart of `Y` over `(B, D_B)` with boundary `g⁻¹(D_W)_red` is a toroidal chart of `W`
at `g y`, with the same numerical data, when `g` is smooth and `D_W` is reduced. -/
private noncomputable def chartOfComap {k : Type u} [Field k] {B W Y : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (hred : IsReduced DW.subscheme) (g : Y ⟶ W) [Etale g] {y : Y}
    (c : ToroidalChartOverBase sB DB (g ≫ f) (DW.comap g).radical y) :
    ToroidalChartOverBase sB DB f DW (g.base y) :=
  haveI := c.etale_φ
  { V := c.V
    r := c.r
    u := c.u
    isBaseChart := c.isBaseChart
    Q := c.Q
    addCommMonoid := c.addCommMonoid
    isToricAddMonoid := c.isToricAddMonoid
    θ := c.θ
    injective_gp := c.injective_gp
    not_isAddUnit := c.not_isAddUnit
    m := c.m
    U := c.U
    φ := c.φ ≫ g
    etale_φ := inferInstance
    mem_range := by
      obtain ⟨x, hx⟩ := c.mem_range
      exact ⟨x, by simp [hx]⟩
    range_subset := by simpa using c.range_subset
    ψ := c.ψ
    etale_ψ := c.etale_ψ
    pr_comp_ψ := by simpa using c.pr_comp_ψ
    comap_eq := by
      exact (comap_comp_eq_radical hred g c.φ).trans c.comap_eq }

/-- Étale pullback preserves the classes `𝒞_n` and `𝒞_n^max`: if `(W, ℐ, a) ∈ 𝒞_n` (resp.
`𝒞_n^max`, when `maxOrder = true`) and `g : Y ⟶ W` is étale, then `(Y, g^*ℐ, a) ∈ 𝒞_n` (resp.
`𝒞_n^max`), where `Y` is a `B`-scheme via `g ≫ f` with boundary `g⁻¹(D_W)_red`. -/
@[mmp "lem_tzn1_al_etale_class"]
public theorem logOrderReductionClass_comap_of_etale {k : Type u} [Field k] (n : ℤ)
    (maxOrder : Bool) {B W Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} {𝔞 : MarkedIdeal W}
    (h : IsSNCBase sB DB ∧ IsLogSmoothOver sB DB f DW ∧
      (∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n) ∧
      1 ≤ 𝔞.m ∧ (maxOrder = true → 𝔞.HasMaximalLogOrder f DW))
    (g : Y ⟶ W) [Etale g] :
    IsSNCBase sB DB ∧ IsLogSmoothOver sB DB (g ≫ f) (DW.comap g).radical ∧
      (∀ (y : Y) (c : ToroidalChartOverBase sB DB (g ≫ f) (DW.comap g).radical y),
        (c.relativeLogDimension : ℤ) ≤ n) ∧
      1 ≤ (⟨𝔞.I.comap g, 𝔞.m⟩ : MarkedIdeal Y).m ∧
      (maxOrder = true →
        MarkedIdeal.HasMaximalLogOrder (g ≫ f) (DW.comap g).radical ⟨𝔞.I.comap g, 𝔞.m⟩) := by
  obtain ⟨hB, hW, hdim, hm, hmax⟩ := h
  refine ⟨hB, hW.comp_of_smooth g, fun y c => ?_, hm, fun hmo => ?_⟩
  · have := hdim (g.base y) (chartOfComap hW.isReduced g c)
    exact this
  · have h1 := (hasMaximalLogOrder_iff_logDerivativeIdeal_eq_top f DW 𝔞).1 (hmax hmo)
    refine (hasMaximalLogOrder_iff_logDerivativeIdeal_eq_top _ _ _).2 ?_
    show logDerivativeIdeal (g ≫ f) (DW.comap g).radical 𝔞.m (𝔞.I.comap g) = ⊤
    rw [logDerivativeIdeal_comap_of_etale hW g, h1]
    exact Scheme.IdealSheafData.comap_top g

end MarkedIdeal

end MMP

end
