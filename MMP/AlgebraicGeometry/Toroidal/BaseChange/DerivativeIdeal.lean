module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.LogSmooth
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.DerivativeIdeal
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothDerivativeIdeals
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.DerivativeIdealChart
public import MMP.AlgebraicGeometry.IdealSheafFlat

/-!
# Derivative ideals under base change

Let `(W, D_W, f)` be a log smooth `B`-scheme over an SNC base `(B, D_B)`,
`β : (B'', D'') ⟶ (B, D_B)` a base modification, and `(W'', D_{W''}, f'')` with `g : W'' ⟶ W` the
base change of `W` along `β`, which is a log smooth `B''`-scheme
(`IsNormalizedBaseChange.isLogSmoothOver`). Then forming logarithmic derivative ideals commutes
with the base change: for every ideal sheaf `ℐ ⊆ 𝒪_W` and every `a ≥ 0`,
`𝒟^{(≤ a)}_{W''/B''}(ℐ 𝒪_{W''}) = 𝒟^{(≤ a)}_{W/B}(ℐ) 𝒪_{W''}`.

Locally, a toroidal chart of `W` at `g(w'')` induces a toroidal chart of `W''` at `w''` whose
basis logarithmic derivations are compatible with those of `W` along the chart map; the two
ideals then have the same generators on the chart, and agree at `w''` by étale descent.

## Main results

* `IsNormalizedBaseChange.logDerivativeIdeal_comap`:
  `logDerivativeIdeal f'' D_{W''} a (ℐ.comap g) = (logDerivativeIdeal f D_W a ℐ).comap g`.

## Implementation notes

* The base change is given by the characteristic predicate `IsNormalizedBaseChange`, so the
  statement holds for every `(W'', g, f'', D_{W''})` satisfying it.
* The extension `ℐ 𝒪_{W''}` of an ideal sheaf `ℐ` along `g` is its pullback `ℐ.comap g`, the
  ideal sheaf of the scheme-theoretic preimage of the closed subscheme cut out by `ℐ`.
* The derivative ideals are `logDerivativeIdeal` with its default family of derivations, i.e.
  all logarithmic derivations relative to the base.
* Abramovich–Temkin–Włodarczyk work over `ℂ`. The charts of `W''` are built by extracting roots
  of units and splitting group algebras of finite abelian groups, as in
  `IsNormalizedBaseChange.isLogSmoothOver`; the base field is therefore an arbitrary algebraically
  closed field of characteristic `0`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

namespace BaseChangeDerivAux

open CategoryTheory.Limits

private theorem isOpen_range_of_etale {X U : Scheme.{u}} (p : U ⟶ X) (hp : Etale p) :
    IsOpen (Set.range p.base) := by
  haveI := hp
  haveI : Flat p := inferInstance
  haveI : LocallyOfFinitePresentation p := inferInstance
  haveI : UniversallyOpen p := UniversallyOpen.of_flat p
  exact (Scheme.Hom.isOpenMap p).isOpen_range

/-- If two ideal sheaves have the same pullback along an étale morphism `p`, they have the same
pullback to the open image of `p`. -/
private theorem comap_ι_eq_of_comap_eq {X U : Scheme.{u}} (p : U ⟶ X) [Etale p]
    (O : X.Opens) (hO : (O : Set X) = Set.range p.base) (I J : X.IdealSheafData)
    (h : I.comap p = J.comap p) : I.comap O.ι = J.comap O.ι := by
  have hr : Set.range p.base ⊆ Set.range O.ι.base := by
    rw [Scheme.Opens.range_ι, hO]
  let φ' : U ⟶ O.toScheme := IsOpenImmersion.lift O.ι p hr
  have hφ' : φ' ≫ O.ι = p := IsOpenImmersion.lift_fac _ _ _
  haveI : Flat φ' := by
    have hpb : IsPullback (𝟙 U) φ' p O.ι := by
      refine IsPullback.of_horiz_isIso_mono ⟨?_⟩
      simp [hφ']
    exact MorphismProperty.of_isPullback hpb (inferInstance : Flat p)
  haveI : Surjective φ' := by
    refine ⟨fun y => ?_⟩
    have hy : y.1 ∈ Set.range p.base := hO ▸ y.2
    obtain ⟨u, hu⟩ := hy
    refine ⟨u, Subtype.ext ?_⟩
    rw [← hu, ← hφ']
    rfl
  have h2 : (I.comap O.ι).comap φ' = (J.comap O.ι).comap φ' := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hφ']
    exact h
  rw [← (I.comap O.ι).map_comap_of_flat_of_surjective φ', h2,
    Scheme.IdealSheafData.map_comap_of_flat_of_surjective]

/-- Ideal sheaves whose pullbacks along étale morphisms covering the scheme agree are equal. -/
private theorem ext_of_etale_cover {X : Scheme.{u}} (I J : X.IdealSheafData)
    (h : ∀ x : X, ∃ (U : Scheme.{u}) (p : U ⟶ X), Etale p ∧ x ∈ Set.range p.base ∧
      I.comap p = J.comap p) : I = J := by
  choose U p hp hx hIJ using h
  have hopen : ∀ x, IsOpen (Set.range (p x).base) := fun x =>
    isOpen_range_of_etale (p x) (hp x)
  let O : X → X.Opens := fun x => ⟨Set.range (p x).base, hopen x⟩
  have hOIJ : ∀ x, I.comap (O x).ι = J.comap (O x).ι := fun x =>
    haveI := hp x
    comap_ι_eq_of_comap_eq (p x) (O x) rfl I J (hIJ x)
  have hxO : ∀ x, x ∈ O x := hx
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (ι := Σ x : X, (O x).toScheme.affineOpens)
    (fun i => ⟨(O i.1).ι ''ᵁ i.2.1, i.2.2.image_of_isOpenImmersion _⟩) ?_ ?_
  · refine top_unique fun y _ => ?_
    obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (X := (O y).toScheme)
      (x := ⟨y, hxO y⟩) (U := ⊤) trivial
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨y, ⟨V, hV⟩⟩, ⟨_, hyV, rfl⟩⟩
  · rintro ⟨x, u⟩
    have h1 := congrArg (fun K : (O x).toScheme.IdealSheafData => K.ideal u) (hOIJ x)
    simp only [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion] at h1
    exact Ideal.comap_injective_of_surjective _
      (ConcreteCategory.bijective_of_isIso ((O x).ι.appIso u).inv).2 h1

end BaseChangeDerivAux

/-- **Derivative ideals under base change.** If `(W, D_W, f)` is a log smooth `B`-scheme,
`β : (B'', D'') ⟶ (B, D_B)` is a base modification over an algebraically closed field of
characteristic `0`, and `(W'', D_{W''}, f'')` with `g : W'' ⟶ W` is the base change of
`(W, D_W, f)` along `β`, then for every ideal sheaf `ℐ` on `W` and every `a`,
`𝒟^{(≤ a)}_{W''/B''}(ℐ 𝒪_{W''}) = 𝒟^{(≤ a)}_{W/B}(ℐ) 𝒪_{W''}`. -/
@[mmp "lem_tzn1_base_change_derivations"]
public theorem IsNormalizedBaseChange.logDerivativeIdeal_comap {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {B W B'' W'' : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {sB'' : B'' ⟶ Spec (.of k)} {DB : Mori.Divisor B} {D'' : Mori.Divisor B''} {f : W ⟶ B}
    {DW : W.IdealSheafData} {β : B'' ⟶ B} {g : W'' ⟶ W} {f'' : W'' ⟶ B''}
    {DW'' : W''.IdealSheafData} (hbc : IsNormalizedBaseChange f DW β D'' g f'' DW'')
    (hW : IsLogSmoothOver sB DB f DW) (hβ : IsBaseModification sB sB'' DB D'' β)
    (I : W.IdealSheafData) (a : ℕ) :
    logDerivativeIdeal f'' DW'' a (I.comap g) = (logDerivativeIdeal f DW a I).comap g := by
  have hlog : IsLogSmoothOver sB'' D'' f'' DW'' := hbc.isLogSmoothOver hW hβ
  refine BaseChangeDerivAux.ext_of_etale_cover _ _ fun w'' => ?_
  obtain ⟨c⟩ := hW.nonempty_toroidalChartOverBase (g.base w'')
  obtain ⟨c'', γ, hét, hφ, H⟩ :=
    ToroidalChartOverBase.exists_chart_of_isNormalizedBaseChange_logDerivativeIdeal hW hβ hbc
      w'' c
  refine ⟨c''.U, c''.φ, c''.etale_φ, c''.mem_range, ?_⟩
  haveI := c.etale_φ
  haveI := c''.etale_φ
  have e1 := hlog.logDerivativeIdeal_comap_of_smooth c''.φ (I.comap g) a
  have e2 := hW.logDerivativeIdeal_comap_of_smooth c.φ I a
  have hsq : c''.φ ≫ g = (γ ≫ Limits.pullback.fst c.φ g) ≫ c.φ := by
    rw [← hφ]
    simp only [Category.assoc]
    rw [Limits.pullback.condition]
  rw [← e1, H I a, e2, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
    hsq]

end MMP
