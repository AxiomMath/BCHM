module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.ToricBoundary
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Defs
public import MMP.AlgebraicGeometry.Toroidal.ToroidalChart
public import MMP.AlgebraicGeometry.Morphisms.Smooth.EtaleLocallyAffineSpace
public import MMP.AlgebraicGeometry.Toroidal.Chart.BoundaryIdealAux

/-!
# Toroidal charts along a smooth morphism

Let `(V, u, Q, θ, m, φ, ψ)` be a toroidal chart (`ToroidalChartOverBase`) of `(W, D_W, f)` at
`g(w')`, where `g : W' → W` is a smooth morphism and `w' ∈ W'`, with `φ : U → W` and model
`M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m`. Then there are `n ≥ 0`, an open subscheme `U''` of `U ×_W W'`, with
projections `p : U'' → U` and `φ'' : U'' → W'`, and an étale morphism
`ψ'' : U'' → V ×_{𝔸^r} 𝔸_Q × 𝔸^{m+n}` such that `(V, u, Q, θ, m + n, φ'', ψ'')` is a toroidal
chart of `(W', g⁻¹(D_W)_red, f ∘ g)` at `w'`. Moreover `ψ''` agrees with `ψ ∘ p` on the monomials
`χ^q` and on the coordinates `z_1, …, z_m`, and the new coordinates are vertical for `g`:
`(p, ψ''^* z_{m+1}, …, ψ''^* z_{m+n}) : U'' → U × 𝔸^n` is étale.

## Main results

* `ToroidalChartOverBase.exists_chart_of_smooth`: a toroidal chart at `g(w')` induces a toroidal
  chart of the smooth pullback at `w'` with the same base chart, monoid and `θ`.

## Implementation notes

* The new chart is given by its data `n`, `U''`, `ψ''` together with the conditions of
  `ToroidalChartOverBase` for the data `(V, r, u, Q, θ, m + n, U'', φ'', ψ'')`; the remaining
  fields (base chart at `(f ∘ g)(w') = f(g(w'))`, injectivity of `θᵍᵖ`, no `θ(e_i)` a unit) are
  those of the given chart. The model `𝔸(ULift (Fin (m + n)); V ×_{𝔸^r} 𝔸_Q)` is written exactly
  as in `ToroidalChartOverBase`, so the data assemble into a term of that structure.
* The reduced closed subscheme `g⁻¹(D_W)_red` is `(D_W.comap g).radical`.
* The condition `ψ''^* χ^q = p^* ψ^* χ^q` for all `q ∈ Q` is stated as the equality of the two
  morphisms `U'' → 𝔸_Q`; it is equivalent, as both are morphisms over `k` into the affine scheme
  `𝔸_Q = Spec k[Q]` and the `χ^q` span `k[Q]`. The coordinate `z_j` (`j ≤ m`) of the new model is
  `AffineSpace.coord _ ⟨Fin.castAdd n j⟩`, and the new coordinates are
  `AffineSpace.coord _ ⟨Fin.natAdd m i⟩`. The morphism `(p, ψ''^* z_{m+1}, …)` is
  `AffineSpace.homOfVector`.
* The result holds for an arbitrary toroidal chart: no log smoothness of `(W, D_W, f)` and no
  SNC hypothesis on the base is assumed.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

/-- Over `S`, let `σ : X ⟶ 𝔸^n_S` be étale and `g : U ⟶ 𝔸^d_X` étale. Then the morphism
`U ⟶ 𝔸^{n+d}_S` whose first `n` coordinates are those of `σ` and whose last `d` coordinates are the
fibre coordinates of `g` is étale, being the composite of `g` and the base change of `σ`. -/
private theorem exists_etale_affineSpace_add_of_etale {S X U : Scheme.{u}} (n d : ℕ) (f : X ⟶ S)
    (σ : X ⟶ 𝔸(ULift.{u} (Fin n); S)) [Etale σ] (hσ : σ ≫ 𝔸(ULift.{u} (Fin n); S) ↘ S = f)
    (g : U ⟶ 𝔸(ULift.{u} (Fin d); X)) [Etale g] :
    ∃ e : U ⟶ 𝔸(ULift.{u} (Fin (n + d)); S), Etale e ∧
      e ≫ 𝔸(ULift.{u} (Fin (n + d)); S) ↘ S = g ≫ 𝔸(ULift.{u} (Fin d); X) ↘ X ≫ f ∧
      (∀ l : Fin n, e.appTop (AffineSpace.coord S ⟨Fin.castAdd d l⟩) =
        g.appTop ((𝔸(ULift.{u} (Fin d); X) ↘ X).appTop (σ.appTop (AffineSpace.coord S ⟨l⟩)))) ∧
      ∀ j : Fin d, e.appTop (AffineSpace.coord S ⟨Fin.natAdd n j⟩) =
        g.appTop (AffineSpace.coord X ⟨j⟩) := by
  let π : 𝔸(ULift.{u} (Fin d); X) ⟶ X := 𝔸(ULift.{u} (Fin d); X) ↘ X
  let ρ : 𝔸(ULift.{u} (Fin (n + d)); S) ⟶ 𝔸(ULift.{u} (Fin n); S) :=
    AffineSpace.homOfVector (𝔸(ULift.{u} (Fin (n + d)); S) ↘ S)
      (fun l => AffineSpace.coord S ⟨Fin.castAdd d l.down⟩)
  let ψ : 𝔸(ULift.{u} (Fin d); X) ⟶ 𝔸(ULift.{u} (Fin (n + d)); S) :=
    AffineSpace.homOfVector (π ≫ f)
      (fun j => Fin.addCases (motive := fun _ => Γ(𝔸(ULift.{u} (Fin d); X), ⊤))
        (fun l => π.appTop (σ.appTop (AffineSpace.coord S ⟨l⟩)))
        (fun j => AffineSpace.coord X ⟨j⟩) j.down)
  have hψS : ψ ≫ 𝔸(ULift.{u} (Fin (n + d)); S) ↘ S = π ≫ f := AffineSpace.homOfVector_over _ _
  have hρS : ρ ≫ 𝔸(ULift.{u} (Fin n); S) ↘ S = 𝔸(ULift.{u} (Fin (n + d)); S) ↘ S :=
    AffineSpace.homOfVector_over _ _
  have hψl : ∀ l : Fin n, ψ.appTop (AffineSpace.coord S ⟨Fin.castAdd d l⟩) =
      π.appTop (σ.appTop (AffineSpace.coord S ⟨l⟩)) := by
    intro l
    simp only [ψ, AffineSpace.homOfVector_appTop_coord, Fin.addCases_left]
  have hψr : ∀ j : Fin d, ψ.appTop (AffineSpace.coord S ⟨Fin.natAdd n j⟩) =
      AffineSpace.coord X ⟨j⟩ := by
    intro j
    simp only [ψ, AffineSpace.homOfVector_appTop_coord, Fin.addCases_right]
  have hρl : ∀ l : Fin n, ρ.appTop (AffineSpace.coord S ⟨l⟩) =
      AffineSpace.coord S ⟨Fin.castAdd d l⟩ := fun l => AffineSpace.homOfVector_appTop_coord _ _ _
  have hw : π ≫ σ = ψ ≫ ρ := by
    refine AffineSpace.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, hρS, hψS, hσ]
    · rintro ⟨l⟩
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
      simp only [CommRingCat.hom_comp, RingHom.comp_apply]
      rw [hρl, hψl]
  have hP : IsPullback π ψ σ ρ := by
    refine IsPullback.of_isLimit' ⟨hw⟩ (PullbackCone.IsLimit.mk hw
      (fun s => AffineSpace.homOfVector s.fst
        (fun j => s.snd.appTop (AffineSpace.coord S ⟨Fin.natAdd n j.down⟩))) ?_ ?_ ?_)
    · intro s
      exact AffineSpace.homOfVector_over _ _
    · intro s
      have hl : AffineSpace.homOfVector s.fst
          (fun j : ULift.{u} (Fin d) => s.snd.appTop (AffineSpace.coord S ⟨Fin.natAdd n j.down⟩))
            ≫ π = s.fst := AffineSpace.homOfVector_over _ _
      refine AffineSpace.hom_ext ?_ ?_
      · rw [Category.assoc, hψS, ← Category.assoc, hl, ← hσ, ← Category.assoc, s.condition,
          Category.assoc, hρS]
      · rintro ⟨i⟩
        induction i using Fin.addCases with
        | left l =>
          rw [Scheme.Hom.comp_appTop]
          simp only [CommRingCat.hom_comp, RingHom.comp_apply]
          rw [hψl l, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hl,
            ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, s.condition,
            Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hρl]
        | right j =>
          rw [Scheme.Hom.comp_appTop]
          simp only [CommRingCat.hom_comp, RingHom.comp_apply]
          rw [hψr j, AffineSpace.homOfVector_appTop_coord]
    · intro s m h1 h2
      refine AffineSpace.hom_ext ?_ ?_
      · rw [AffineSpace.homOfVector_over, h1]
      · rintro ⟨j⟩
        rw [AffineSpace.homOfVector_appTop_coord, ← h2, Scheme.Hom.comp_appTop]
        simp only [CommRingCat.hom_comp, RingHom.comp_apply]
        rw [hψr j]
  haveI : Etale ψ := MorphismProperty.of_isPullback (P := @Etale) hP ‹Etale σ›
  refine ⟨g ≫ ψ, inferInstance, ?_, ?_, ?_⟩
  · rw [Category.assoc, hψS]
  · intro l
    rw [Scheme.Hom.comp_appTop]
    simp only [CommRingCat.hom_comp, RingHom.comp_apply]
    rw [hψl l]
  · intro j
    rw [Scheme.Hom.comp_appTop]
    simp only [CommRingCat.hom_comp, RingHom.comp_apply]
    rw [hψr j]

/-- If the preimage of an ideal sheaf `I` along a smooth morphism `h` is the preimage of a reduced
closed subscheme along a smooth morphism `k`, then so is the preimage of the radical of `I`. -/
private theorem radical_comap_eq_of_comap_eq {X Y Z : Scheme.{u}} (I : Y.IdealSheafData)
    (Tb : TopologicalSpace.Closeds Z) (h : X ⟶ Y) [Smooth h] (k : X ⟶ Z) [Smooth k]
    (hJ : I.comap h = (Scheme.IdealSheafData.vanishingIdeal Tb).comap k) :
    I.radical.comap h = (Scheme.IdealSheafData.vanishingIdeal Tb).comap k := by
  have h1 : I.radical.comap h = Scheme.IdealSheafData.vanishingIdeal
      (⟨h.base ⁻¹' (I.support : Set Y), I.support.isClosed.preimage h.continuous⟩ :
        TopologicalSpace.Closeds X) := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_support (I := I)]
    exact Helpers_lem_tsr_res2_chart_boundary_ideal.comap_vanishingIdeal_of_smooth h _ _ rfl
  have h2 : (Scheme.IdealSheafData.vanishingIdeal Tb).comap k = Scheme.IdealSheafData.vanishingIdeal
      (⟨k.base ⁻¹' (Tb : Set Z), Tb.isClosed.preimage k.continuous⟩ :
        TopologicalSpace.Closeds X) :=
    Helpers_lem_tsr_res2_chart_boundary_ideal.comap_vanishingIdeal_of_smooth k Tb _ rfl
  rw [h1, h2]
  congr 1
  refine TopologicalSpace.Closeds.ext ?_
  have h3 : h.base ⁻¹' (I.support : Set Y) =
      k.base ⁻¹' ((Scheme.IdealSheafData.vanishingIdeal Tb).support : Set Z) := by
    have := congrArg (fun J : X.IdealSheafData => (J.support : Set X)) hJ
    simp only [Scheme.IdealSheafData.support_comap] at this
    exact this
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at h3
  exact h3

/-- The chart construction, for an abstract model `𝔸^m_S` with a smooth map `qS : S ⟶ Z` and a
boundary `vanishingIdeal Tb` of `Z`. -/
private theorem exists_chart_aux {W' W U S Z B : Scheme.{u}} (g : W' ⟶ W) [Smooth g]
    (cφ : U ⟶ W) [Etale cφ] (m : ℕ) (ψ0 : U ⟶ 𝔸(ULift.{u} (Fin m); S)) [Etale ψ0]
    (qS : S ⟶ Z) [Smooth qS] (prV : S ⟶ B) (f : W ⟶ B) (T : Set B)
    (DW : W.IdealSheafData) (Tb : TopologicalSpace.Closeds Z)
    (hcomap : DW.comap cφ = ((Scheme.IdealSheafData.vanishingIdeal Tb).comap
      ((𝔸(ULift.{u} (Fin m); S) ↘ S) ≫ qS)).comap ψ0)
    (hpr : ψ0 ≫ (𝔸(ULift.{u} (Fin m); S) ↘ S) ≫ prV = cφ ≫ f)
    (hT : Set.range (cφ ≫ f).base ⊆ T) (w' : W') (hw' : g.base w' ∈ Set.range cφ.base) :
    ∃ (n : ℕ) (U'' : (pullback cφ g).Opens)
      (ψ'' : U''.toScheme ⟶ 𝔸(ULift.{u} (Fin (m + n)); S)),
      Etale ψ'' ∧
      Etale (U''.ι ≫ pullback.snd cφ g) ∧
      w' ∈ Set.range (U''.ι ≫ pullback.snd cφ g).base ∧
      Set.range ((U''.ι ≫ pullback.snd cφ g) ≫ g ≫ f).base ⊆ T ∧
      ψ'' ≫ (𝔸(ULift.{u} (Fin (m + n)); S) ↘ S) ≫ prV = (U''.ι ≫ pullback.snd cφ g) ≫ g ≫ f ∧
      (DW.comap g).radical.comap (U''.ι ≫ pullback.snd cφ g) =
        ((Scheme.IdealSheafData.vanishingIdeal Tb).comap
          ((𝔸(ULift.{u} (Fin (m + n)); S) ↘ S) ≫ qS)).comap ψ'' ∧
      ψ'' ≫ (𝔸(ULift.{u} (Fin (m + n)); S) ↘ S) ≫ qS =
        (U''.ι ≫ pullback.fst cφ g) ≫ ψ0 ≫ (𝔸(ULift.{u} (Fin m); S) ↘ S) ≫ qS ∧
      (∀ j : Fin m, ψ''.appTop (AffineSpace.coord _ ⟨Fin.castAdd n j⟩) =
        (U''.ι ≫ pullback.fst cφ g).appTop (ψ0.appTop (AffineSpace.coord _ ⟨j⟩))) ∧
      Etale (AffineSpace.homOfVector (U''.ι ≫ pullback.fst cφ g)
        fun i : ULift.{u} (Fin n) ↦ ψ''.appTop (AffineSpace.coord _ ⟨Fin.natAdd m i.down⟩)) := by
  obtain ⟨x, hx⟩ := hw'
  obtain ⟨x', hx1, hx2⟩ := Scheme.Pullback.exists_preimage_pullback (f := cφ) (g := g) x w' hx
  obtain ⟨A, hAaff, hxA, -⟩ := exists_isAffineOpen_mem_and_subset (X := U) (x := x)
    (U := ⊤) trivial
  haveI : Smooth ((⊤ : (pullback cφ g).Opens).ι ≫ pullback.fst cφ g) := inferInstance
  obtain ⟨d, U₀, hU₀, hx'U₀, -, hU₀A, g₀, hg₀, hg₀o⟩ := exists_etale_affineSpace_of_smooth
    (pullback.fst cφ g) (W := ⊤) (y' := x') trivial (V := A) hAaff (by rw [hx1]; exact hxA)
  haveI : Etale (A.ι ≫ ψ0) := inferInstance
  obtain ⟨e, he, heo, hel, her⟩ :=
    exists_etale_affineSpace_add_of_etale m d
    (A.ι ≫ ψ0 ≫ 𝔸(ULift.{u} (Fin m); S) ↘ S) (A.ι ≫ ψ0) (by simp) g₀
  have hcomp : g₀ ≫ (𝔸(ULift.{u} (Fin d); A) ↘ A) ≫ A.ι = U₀.ι ≫ pullback.fst cφ g := by
    rw [← Category.assoc, hg₀o, Scheme.Hom.resLE_comp_ι]
  have hover : e ≫ (𝔸(ULift.{u} (Fin (m + d)); S) ↘ S) =
      U₀.ι ≫ pullback.fst cφ g ≫ ψ0 ≫ (𝔸(ULift.{u} (Fin m); S) ↘ S) := by
    rw [heo]
    have := congrArg (· ≫ ψ0 ≫ (𝔸(ULift.{u} (Fin m); S) ↘ S)) hcomp
    simpa only [Category.assoc] using this
  have hcond : (U₀.ι ≫ pullback.snd cφ g) ≫ g ≫ f =
      U₀.ι ≫ pullback.fst cφ g ≫ cφ ≫ f := by
    rw [Category.assoc, ← Category.assoc (pullback.snd cφ g) g f, ← pullback.condition,
      Category.assoc]
  have h7 : e ≫ (𝔸(ULift.{u} (Fin (m + d)); S) ↘ S) ≫ qS =
      (U₀.ι ≫ pullback.fst cφ g) ≫ ψ0 ≫ (𝔸(ULift.{u} (Fin m); S) ↘ S) ≫ qS := by
    rw [← Category.assoc, hover]
    simp only [Category.assoc]
  haveI : Etale e := he
  refine ⟨d, U₀, e, he, inferInstance, ⟨⟨x', hx'U₀⟩, ?_⟩, ?_, ?_, ?_, h7, ?_, ?_⟩
  · exact hx2
  · rw [hcond]
    rintro _ ⟨z, rfl⟩
    refine hT ⟨(U₀.ι ≫ pullback.fst cφ g) z, ?_⟩
    simp [Scheme.Hom.comp_apply]
  · rw [← Category.assoc, hover, hcond]
    simp only [Category.assoc]
    rw [hpr]
  · have hJ : (DW.comap g).comap (U₀.ι ≫ pullback.snd cφ g) =
        (Scheme.IdealSheafData.vanishingIdeal Tb).comap
          (e ≫ (𝔸(ULift.{u} (Fin (m + d)); S) ↘ S) ≫ qS) := by
      calc (DW.comap g).comap (U₀.ι ≫ pullback.snd cφ g)
          = DW.comap ((U₀.ι ≫ pullback.snd cφ g) ≫ g) :=
            (Scheme.IdealSheafData.comap_comp DW _ g).symm
        _ = DW.comap ((U₀.ι ≫ pullback.fst cφ g) ≫ cφ) := by
            rw [Category.assoc, ← pullback.condition, Category.assoc]
        _ = (DW.comap cφ).comap (U₀.ι ≫ pullback.fst cφ g) :=
            Scheme.IdealSheafData.comap_comp DW _ cφ
        _ = (((Scheme.IdealSheafData.vanishingIdeal Tb).comap
              ((𝔸(ULift.{u} (Fin m); S) ↘ S) ≫ qS)).comap ψ0).comap
              (U₀.ι ≫ pullback.fst cφ g) := by rw [hcomap]
        _ = (Scheme.IdealSheafData.vanishingIdeal Tb).comap
              ((U₀.ι ≫ pullback.fst cφ g) ≫ ψ0 ≫ (𝔸(ULift.{u} (Fin m); S) ↘ S) ≫ qS) := by
            rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp]
            simp only [Category.assoc]
        _ = (Scheme.IdealSheafData.vanishingIdeal Tb).comap
              (e ≫ (𝔸(ULift.{u} (Fin (m + d)); S) ↘ S) ≫ qS) := by rw [h7]
    rw [← Scheme.IdealSheafData.comap_comp]
    exact radical_comap_eq_of_comap_eq _ Tb _ _ hJ
  · intro j
    rw [hel j, ← hcomp]
    simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
  · have key : AffineSpace.homOfVector (U₀.ι ≫ pullback.fst cφ g)
        (fun i : ULift.{u} (Fin d) ↦ e.appTop (AffineSpace.coord S ⟨Fin.natAdd m i.down⟩)) =
        g₀ ≫ AffineSpace.map (ULift.{u} (Fin d)) A.ι := by
      refine AffineSpace.hom_ext ?_ ?_
      · rw [AffineSpace.homOfVector_over, Category.assoc, (AffineSpace.isPullback_map A.ι).w,
          ← hcomp]
      · rintro ⟨i⟩
        rw [AffineSpace.homOfVector_appTop_coord, Scheme.Hom.comp_appTop]
        simp only [CommRingCat.hom_comp, RingHom.comp_apply]
        rw [AffineSpace.map_appTop_coord, her i]
    rw [key]
    haveI : Etale (AffineSpace.map (ULift.{u} (Fin d)) A.ι) :=
      MorphismProperty.of_isPullback (P := @Etale) (AffineSpace.isPullback_map A.ι).flip
        inferInstance
    infer_instance

/-- **Charts along a smooth morphism.** Let `c = (V, u, Q, θ, m, φ, ψ)` be a toroidal chart of
`(W, D_W, f)` at `g(w')`, where `g : W' ⟶ W` is smooth. Then there are `n : ℕ`, an open `U''` of
`U ×_W W'` with projections `p : U'' ⟶ U` and `φ'' : U'' ⟶ W'`, and an étale
`ψ'' : U'' ⟶ V ×_{𝔸^r} 𝔸_Q × 𝔸^{m+n}` such that `(V, u, Q, θ, m + n, φ'', ψ'')` is a toroidal
chart of `(W', g⁻¹(D_W)_red, f ∘ g)` at `w'` (`φ''` étale, `w' ∈ φ''(U'')`,
`(f ∘ g)(φ''(U'')) ⊆ V`, `pr_V ∘ ψ'' = f ∘ g ∘ φ''`, `φ''⁻¹(g⁻¹(D_W)_red) = ψ''⁻¹(∂M'')`), such
that `ψ''` and `ψ ∘ p` have the same projection to `𝔸_Q` and the same first `m` coordinates, and
such that `(p, ψ''^* z_{m+1}, …, ψ''^* z_{m+n}) : U'' ⟶ U × 𝔸^n` is étale. -/
@[mmp "lem_tzn1_strict_smooth_chart"]
public theorem ToroidalChartOverBase.exists_chart_of_smooth {k : Type u} [Field k]
    {B W W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (g : W' ⟶ W) [Smooth g] (w' : W')
    (c : ToroidalChartOverBase sB DB f DW (g.base w')) :
    ∃ (n : ℕ) (U'' : (pullback c.φ g).Opens)
      (ψ'' : U''.toScheme ⟶ 𝔸(ULift.{u} (Fin (c.m + n)); pullback
        (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
            fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
            CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
              Γ(c.V.toScheme, ⊤)))
        (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))))),
      Etale ψ'' ∧
      Etale (U''.ι ≫ pullback.snd c.φ g) ∧
      w' ∈ Set.range (U''.ι ≫ pullback.snd c.φ g).base ∧
      Set.range ((U''.ι ≫ pullback.snd c.φ g) ≫ g ≫ f).base ⊆ (c.V : Set B) ∧
      ψ'' ≫ (𝔸(ULift.{u} (Fin (c.m + n)); _) ↘ _) ≫ pullback.fst
        (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
            fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
            CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
              Γ(c.V.toScheme, ⊤)))
        (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))) ≫ c.V.ι =
        (U''.ι ≫ pullback.snd c.φ g) ≫ g ≫ f ∧
      (DW.comap g).radical.comap (U''.ι ≫ pullback.snd c.φ g) =
        ((monoidToricBoundary k c.Q).comap
          ((𝔸(ULift.{u} (Fin (c.m + n)); _) ↘ _) ≫ pullback.snd
            (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
              (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
                fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
                CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
                  Γ(c.V.toScheme, ⊤)))
            (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))))).comap
          ψ'' ∧
      ψ'' ≫ (𝔸(ULift.{u} (Fin (c.m + n)); _) ↘ _) ≫ pullback.snd
        (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
            fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
            CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
              Γ(c.V.toScheme, ⊤)))
        (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))) =
        (U''.ι ≫ pullback.fst c.φ g) ≫ c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫
          pullback.snd
            (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
              (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
                fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
                CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
                  Γ(c.V.toScheme, ⊤)))
            (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))) ∧
      (∀ j : Fin c.m, ψ''.appTop (AffineSpace.coord _ ⟨Fin.castAdd n j⟩) =
        (U''.ι ≫ pullback.fst c.φ g).appTop (c.ψ.appTop (AffineSpace.coord _ ⟨j⟩))) ∧
      Etale (AffineSpace.homOfVector (U''.ι ≫ pullback.fst c.φ g)
        fun i : ULift.{u} (Fin n) ↦ ψ''.appTop (AffineSpace.coord _ ⟨Fin.natAdd c.m i.down⟩)) := by
  haveI := c.etale_φ
  haveI := c.etale_ψ
  haveI := c.isBaseChart.smooth
  exact exists_chart_aux g c.φ c.m c.ψ (pullback.snd _ _) (pullback.fst _ _ ≫ c.V.ι) f
    (c.V : Set B) DW
    ⟨closure (Set.range (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
      (Algebra.GrothendieckAddGroup.of (M := c.Q))))).base)ᶜ, isClosed_closure⟩
    c.comap_eq c.pr_comp_ψ c.range_subset w' c.mem_range

end MMP
