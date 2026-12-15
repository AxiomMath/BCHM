module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.Defs
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.Defs
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.Chart

/-!
# Monomiality on an open subset under base change

Let `(W, D_W, f)` be a log smooth `B`-scheme over an SNC base `(B, D_B)`, `O ⊆ W` an open
subset, `β : (B'', D'') ⟶ (B, D_B)` a base modification, and `(W'', D_{W''}, f'')` with
`g : W'' ⟶ W` the base change of `W` along `β`. If the restriction `𝒩|_O` of an ideal
`𝒩 ⊆ 𝒪_W` is a monomial ideal of the open subscheme `(O, D_W ∩ O, f|_O)`, then the extended
ideal `𝒩 𝒪_{W''}` is monomial on the open subscheme `g⁻¹(O)` of `W''`.

The open subscheme `O` is again a log smooth `B`-scheme, and its base change along `β` is
`g⁻¹(O)`: closure and normalization commute with restriction to open subschemes, and the
boundaries restrict. The statement is then the base change of monomial ideals,
`IsMonomialIdeal.comap_of_isNormalizedBaseChange`, applied to `𝒩|_O` on `O`.

## Main results

* `IsMonomialIdeal.comap_preimage_of_isNormalizedBaseChange`: monomiality of an ideal on an
  open subset `O` passes to the extended ideal on `g⁻¹(O)` in a base change.

## Implementation notes

* An open subscheme `O` of `W` carries the boundary `D_W.comap O.ι` and the structure morphism
  `O.ι ≫ f`, and the restriction of `𝒩` is `𝒩.comap O.ι`; likewise on `g⁻¹(O)` with
  `D_{W''}`, `f''` and `𝒩.comap g`.
* The ideal is an ideal sheaf `𝒩 : W.IdealSheafData`; such an ideal sheaf is quasi-coherent,
  hence coherent on the locally noetherian `W`, so coherence is not a separate hypothesis.
* The base field is an arbitrary algebraically closed field `k` of characteristic `0` rather
  than `ℂ`, as for `IsMonomialIdeal.comap_of_isNormalizedBaseChange`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

/-- A toroidal chart of an open subscheme `O` at `w` is a toroidal chart of the ambient scheme at
`i w`, with `φ` composed with the open immersion `i : O ⟶ W`. -/
private def ofOpenImmersionChart {k : Type u} [Field k] {B W O : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (i : O ⟶ W) [IsOpenImmersion i] {w : O} {x : W} (hx : i.base w = x)
    (c : ToroidalChartOverBase sB DB (i ≫ f) (DW.comap i) w) :
    ToroidalChartOverBase sB DB f DW x where
  V := c.V
  r := c.r
  u := c.u
  isBaseChart := by subst hx; exact c.isBaseChart
  Q := c.Q
  addCommMonoid := c.addCommMonoid
  isToricAddMonoid := c.isToricAddMonoid
  θ := c.θ
  injective_gp := c.injective_gp
  not_isAddUnit := c.not_isAddUnit
  m := c.m
  U := c.U
  φ := c.φ ≫ i
  etale_φ := by haveI := c.etale_φ; infer_instance
  mem_range := by
    subst hx
    obtain ⟨y, hy⟩ := c.mem_range
    exact ⟨y, by simp [hy]⟩
  range_subset := by
    rw [Category.assoc]; exact c.range_subset
  ψ := c.ψ
  etale_ψ := c.etale_ψ
  pr_comp_ψ := by
    rw [Category.assoc]; exact c.pr_comp_ψ
  comap_eq := by
    rw [Scheme.IdealSheafData.comap_comp]; exact c.comap_eq

/-- A toroidal chart of the ambient scheme `W` whose étale map lands in an open subscheme `O` is a
toroidal chart of `O`, with `φ` lifted along the open immersion `i : O ⟶ W`. -/
private noncomputable def toOpenImmersionChart {k : Type u} [Field k] {B W O : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (i : O ⟶ W) [IsOpenImmersion i] {w : O} {x : W} (hx : i.base w = x)
    (c : ToroidalChartOverBase sB DB f DW x) (hr : Set.range c.φ.base ⊆ Set.range i.base) :
    ToroidalChartOverBase sB DB (i ≫ f) (DW.comap i) w where
  V := c.V
  r := c.r
  u := c.u
  isBaseChart := by subst hx; exact c.isBaseChart
  Q := c.Q
  addCommMonoid := c.addCommMonoid
  isToricAddMonoid := c.isToricAddMonoid
  θ := c.θ
  injective_gp := c.injective_gp
  not_isAddUnit := c.not_isAddUnit
  m := c.m
  U := c.U
  φ := IsOpenImmersion.lift i c.φ hr
  etale_φ := by
    haveI := c.etale_φ
    have h1 : IsOpenImmersion.lift i c.φ hr ≫ i = c.φ := IsOpenImmersion.lift_fac _ _ _
    have h2 : Etale (IsOpenImmersion.lift i c.φ hr ≫ i) := by rwa [h1]
    exact Etale.of_comp (IsOpenImmersion.lift i c.φ hr) i
  mem_range := by
    subst hx
    obtain ⟨y, hy⟩ := c.mem_range
    refine ⟨y, i.isOpenEmbedding.injective ?_⟩
    have h1 : IsOpenImmersion.lift i c.φ hr ≫ i = c.φ := IsOpenImmersion.lift_fac _ _ _
    exact (congrArg (fun φ : c.U ⟶ W => φ.base y) h1).trans hy
  range_subset := by
    have h1 : IsOpenImmersion.lift i c.φ hr ≫ i = c.φ := IsOpenImmersion.lift_fac _ _ _
    rw [← Category.assoc (IsOpenImmersion.lift i c.φ hr) i f, h1]; exact c.range_subset
  ψ := c.ψ
  etale_ψ := c.etale_ψ
  pr_comp_ψ := by
    have h1 : IsOpenImmersion.lift i c.φ hr ≫ i = c.φ := IsOpenImmersion.lift_fac _ _ _
    rw [← Category.assoc (IsOpenImmersion.lift i c.φ hr) i f, h1]; exact c.pr_comp_ψ
  comap_eq := by
    have h1 : IsOpenImmersion.lift i c.φ hr ≫ i = c.φ := IsOpenImmersion.lift_fac _ _ _
    rw [← Scheme.IdealSheafData.comap_comp, h1]; exact c.comap_eq

/-- The inverse image of the ideal sheaf generated by a set of global sections of an affine scheme
is the ideal sheaf generated by the pull-backs of these sections. -/
private theorem comap_ofIdealTop_span_image_aux' {X A : Scheme.{u}} [IsAffine A]
    (G : Set Γ(A, ⊤)) (h : X ⟶ A) :
    (Scheme.IdealSheafData.ofIdealTop (Ideal.span G)).comap h =
      Scheme.IdealSheafData.ofIdealTop (Ideal.span (h.appTop '' G)) := by
  refine Scheme.IdealSheafData.ext (funext fun V => ?_)
  have h1 : (Scheme.IdealSheafData.ofIdealTop (Ideal.span G)).ideal
      ⟨⊤, isAffineOpen_top A⟩ = Ideal.span G := by
    rw [Scheme.IdealSheafData.ofIdealTop_ideal]
    simp
  rw [Stacks.IdealSheaf.ideal_comap_appLE _ h ⟨⊤, isAffineOpen_top A⟩ V le_top, h1,
    Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Ideal.map_span, Set.image_image]
  rfl

/-- Pulling back the ideal generated by the pull-backs along `a` of sections of an affine scheme
`A` along `p` gives the ideal generated by the pull-backs along `p ≫ a`. -/
private theorem comap_ofIdealTop_span_image {X U A : Scheme.{u}} [IsAffine A] {ι : Type*}
    (F : ι → Γ(A, ⊤)) (s : Set ι) (a : U ⟶ A) (p : X ⟶ U) (a' : X ⟶ A) (h : p ≫ a = a') :
    (Scheme.IdealSheafData.ofIdealTop (Ideal.span ((fun i ↦ a.appTop (F i)) '' s))).comap p =
      Scheme.IdealSheafData.ofIdealTop (Ideal.span ((fun i ↦ a'.appTop (F i)) '' s)) := by
  have e1 : (fun i ↦ a.appTop (F i)) '' s = a.appTop '' (F '' s) := (Set.image_image _ _ _).symm
  have e2 : (fun i ↦ a'.appTop (F i)) '' s = a'.appTop '' (F '' s) := (Set.image_image _ _ _).symm
  rw [e1, e2, ← comap_ofIdealTop_span_image_aux', ← comap_ofIdealTop_span_image_aux',
    ← Scheme.IdealSheafData.comap_comp, h]

/-- Generators that differ by units span the same ideal. -/
private theorem span_image_eq_of_unit {R : Type*} [CommRing R] {ι₁ ι₂ : Type*} (S : Finset ι₁)
    (j : ι₁ → ι₂) (x : ι₁ → R) (y : ι₂ → R) (e : ι₁ → Rˣ)
    (h : ∀ q, x q = ↑(e q) * y (j q)) [DecidableEq ι₂] :
    Ideal.span (x '' (S : Set ι₁)) = Ideal.span (y '' ((S.image j : Finset ι₂) : Set ι₂)) := by
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · rintro _ ⟨q, hq, rfl⟩
    rw [h q]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j q, by simpa using ⟨q, hq, rfl⟩, rfl⟩)
  · rintro _ ⟨q', hq', rfl⟩
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hq'
    have : y (j q) = ↑(e q)⁻¹ * x q := by
      rw [h q, ← mul_assoc, Units.inv_mul, one_mul]
    rw [this]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨q, hq, rfl⟩)

set_option maxHeartbeats 1600000 in
/-- **Monomiality on an open subset survives base change.** Let `(W, D_W, f)` be a log smooth
`B`-scheme, `β : (B'', D'') ⟶ (B, D_B)` a base modification over an algebraically closed field of
characteristic `0`, and `(W'', D_{W''}, f'')` with `g : W'' ⟶ W` the base change of `(W, D_W, f)`
along `β`. If `O ⊆ W` is open and the restriction `𝒩|_O` is a monomial ideal of
`(O, D_W ∩ O, f|_O)`, then the extended ideal `𝒩 𝒪_{W''}` restricted to `g⁻¹(O)` is a monomial
ideal of `(g⁻¹(O), D_{W''} ∩ g⁻¹(O), f''|_{g⁻¹(O)})`. -/
@[mmp "lem_tzn1_or_monomial_open_pullback"]
public theorem IsMonomialIdeal.comap_preimage_of_isNormalizedBaseChange {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {B W B'' W'' : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {sB'' : B'' ⟶ Spec (.of k)} {DB : Mori.Divisor B} {D'' : Mori.Divisor B''} {f : W ⟶ B}
    {DW : W.IdealSheafData} {β : B'' ⟶ B} {g : W'' ⟶ W} {f'' : W'' ⟶ B''}
    {DW'' : W''.IdealSheafData} {O : W.Opens} {N : W.IdealSheafData}
    (hN : IsMonomialIdeal sB DB (O.ι ≫ f) (DW.comap O.ι) (N.comap O.ι))
    (hW : IsLogSmoothOver sB DB f DW) (hβ : IsBaseModification sB sB'' DB D'' β)
    (hbc : IsNormalizedBaseChange f DW β D'' g f'' DW'') :
    IsMonomialIdeal sB'' D'' ((g ⁻¹ᵁ O).ι ≫ f'') (DW''.comap (g ⁻¹ᵁ O).ι)
      ((N.comap g).comap (g ⁻¹ᵁ O).ι) := by
  classical
  intro w3
  have hgO : g.base ((g ⁻¹ᵁ O).ι.base w3) ∈ O := by
    exact (Scheme.Hom.mem_preimage g (U := O)).1 w3.2
  obtain ⟨w, hw⟩ : ∃ w : O, O.ι.base w = g.base ((g ⁻¹ᵁ O).ι.base w3) :=
    ⟨⟨_, hgO⟩, rfl⟩
  obtain ⟨c, S, hS⟩ := hN w
  let c' : ToroidalChartOverBase sB DB f DW (g.base ((g ⁻¹ᵁ O).ι.base w3)) :=
    ofOpenImmersionChart O.ι hw c
  obtain ⟨c'', -, -, -, -, ι, γ, -, -, -, -, -, hγet, hγsnd, hχ, -⟩ :=
    ToroidalChartOverBase.exists_chart_of_isNormalizedBaseChange hW hβ hbc
      ((g ⁻¹ᵁ O).ι.base w3) c'
  have hr : Set.range c''.φ.base ⊆ Set.range (g ⁻¹ᵁ O).ι.base := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    show g.base (c''.φ.base y) ∈ O
    have h1 : c''.φ ≫ g = γ ≫ pullback.fst c'.φ g ≫ c'.φ := by
      rw [← hγsnd, Category.assoc, ← pullback.condition]
    have h2 := congrArg (fun φ => φ.base y) h1
    have h3 : g.base (c''.φ.base y) = O.ι.base (c.φ.base
        ((γ ≫ pullback.fst c'.φ g).base y)) := h2
    rw [h3]
    exact (Scheme.Opens.range_ι O).subset ⟨_, rfl⟩
  let c3 : ToroidalChartOverBase sB'' D'' ((g ⁻¹ᵁ O).ι ≫ f'') (DW''.comap (g ⁻¹ᵁ O).ι) w3 :=
    toOpenImmersionChart (g ⁻¹ᵁ O).ι rfl c'' hr
  refine ⟨c3, S.image ι, ?_⟩
  have h3 : ((N.comap g).comap (g ⁻¹ᵁ O).ι).comap c3.φ = (N.comap g).comap c''.φ := by
    rw [← Scheme.IdealSheafData.comap_comp]
    congr 1
    exact IsOpenImmersion.lift_fac _ _ _
  rw [h3]
  have e : (N.comap g).comap c''.φ = (N.comap c'.φ).comap (γ ≫ pullback.fst c'.φ g) := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp]
    congr 1
    rw [← hγsnd, Category.assoc, Category.assoc, ← pullback.condition]
  have hS' : N.comap c'.φ = (N.comap O.ι).comap c.φ :=
    Scheme.IdealSheafData.comap_comp N c.φ O.ι
  rw [e, hS', hS]
  refine (comap_ofIdealTop_span_image _ _ _ (γ ≫ pullback.fst c'.φ g) _ rfl).trans ?_
  refine congrArg _ ?_
  exact span_image_eq_of_unit S ι _ _ (fun q => (hχ q).choose) fun q => (hχ q).choose_spec.1

end MMP
