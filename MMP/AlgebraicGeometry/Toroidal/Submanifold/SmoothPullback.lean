module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.Defs
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothPullback
public import MMP.AlgebraicGeometry.Morphisms.Smooth.EtaleLocallyAffineSpace
public import MMP.AlgebraicGeometry.Toroidal.Chart.BoundaryIdealAux
import all MMP.AlgebraicGeometry.Toroidal.Submanifold.Defs
import all MMP.AlgebraicGeometry.Toroidal.RelativeParameters

/-!
# Smooth pullback of a `B`-submanifold

Let `(W, D_W, f)` be a `B`-scheme over a base `(B, D_B)` and `H ⊆ W` a `B`-submanifold of
codimension `n` (`IsSubmanifoldOverBase`). If `g : Y → W` is a smooth morphism and `Y` carries the
boundary `g⁻¹(D_W)_red` and the structure morphism `f ∘ g` (as in
`IsLogSmoothOver.comp_of_smooth`), then the scheme-theoretic preimage `g⁻¹(H) = V(𝓘_H 𝒪_Y)` is a
`B`-submanifold of `Y` of codimension `n`: relative parameters `t_1, …, t_n` generating `𝓘_H` near
`g(y)` pull back to relative parameters generating `𝓘_H 𝒪_Y` near `y`, for the toroidal chart of
`Y` induced by `ToroidalChartOverBase.exists_chart_of_smooth`.

## Main results

* `IsSubmanifoldOverBase.comap_of_smooth`: the preimage of a `B`-submanifold of codimension `n`
  along a smooth morphism is a `B`-submanifold of codimension `n`.

## Implementation notes

* The preimage `g⁻¹(H) = V(𝓘_H 𝒪_Y)` is the ideal sheaf `H.comap g`, and the boundary
  `g⁻¹(D_W)_red` of `Y` is `(D_W.comap g).radical`.
* Log smoothness of `(W, D_W, f)` and the SNC hypothesis on `(B, D_B)` are not needed: at points
  of `g⁻¹(H)` the submanifold condition itself supplies the toroidal charts that are pulled back.
* The relative parameters of `H` at `g(y)` are witnessed by a toroidal chart `c` of `W` and a
  point `x` of its source, and the germ identities of `IsRelativeParameters` hold at `x`. The chart
  of `Y` is therefore built as in `ToroidalChartOverBase.exists_chart_of_smooth`, but through a
  prescribed point of `U ×_W Y` lying over `(x, y)`, so that the identities at `x` are carried to
  the corresponding identities at that point.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

/-- Over `S`, let `σ : X ⟶ 𝔸^n_S` be étale and `g : U ⟶ 𝔸^d_X` étale. Then the morphism
`U ⟶ 𝔸^{n+d}_S` whose first `n` coordinates are those of `σ` and whose last `d` coordinates are the
fibre coordinates of `g` is étale, being the composite of `g` and the base change of `σ`. -/
private theorem exists_etale_affineSpace_add {S X U : Scheme.{u}} (n d : ℕ) (f : X ⟶ S)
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

/-- The chart construction along a smooth morphism, for an abstract model `𝔸^m_S` with a smooth
map `qS : S ⟶ Z` and a boundary `vanishingIdeal Tb` of `Z`, run through a prescribed point `x` of
the chart source over `g w'`: the new chart source contains a point over `(x, w')`. -/
private theorem exists_chart_comap_of_smooth {W' W U S Z B : Scheme.{u}} (g : W' ⟶ W) [Smooth g]
    (cφ : U ⟶ W) [Etale cφ] (m : ℕ) (ψ0 : U ⟶ 𝔸(ULift.{u} (Fin m); S)) [Etale ψ0]
    (qS : S ⟶ Z) [Smooth qS] (prV : S ⟶ B) (f : W ⟶ B) (T : Set B)
    (DW : W.IdealSheafData) (Tb : TopologicalSpace.Closeds Z)
    (hcomap : DW.comap cφ = ((Scheme.IdealSheafData.vanishingIdeal Tb).comap
      ((𝔸(ULift.{u} (Fin m); S) ↘ S) ≫ qS)).comap ψ0)
    (hpr : ψ0 ≫ (𝔸(ULift.{u} (Fin m); S) ↘ S) ≫ prV = cφ ≫ f)
    (hT : Set.range (cφ ≫ f).base ⊆ T) (w' : W') (x : U) (hx : cφ.base x = g.base w') :
    ∃ (n : ℕ) (U'' : (pullback cφ g).Opens)
      (ψ'' : U''.toScheme ⟶ 𝔸(ULift.{u} (Fin (m + n)); S)),
      Etale ψ'' ∧
      Etale (U''.ι ≫ pullback.snd cφ g) ∧
      (∃ z : U''.toScheme, (U''.ι ≫ pullback.fst cφ g).base z = x ∧
        (U''.ι ≫ pullback.snd cφ g).base z = w') ∧
      Set.range ((U''.ι ≫ pullback.snd cφ g) ≫ g ≫ f).base ⊆ T ∧
      ψ'' ≫ (𝔸(ULift.{u} (Fin (m + n)); S) ↘ S) ≫ prV = (U''.ι ≫ pullback.snd cφ g) ≫ g ≫ f ∧
      (DW.comap g).radical.comap (U''.ι ≫ pullback.snd cφ g) =
        ((Scheme.IdealSheafData.vanishingIdeal Tb).comap
          ((𝔸(ULift.{u} (Fin (m + n)); S) ↘ S) ≫ qS)).comap ψ'' ∧
      (∀ j : Fin m, ψ''.appTop (AffineSpace.coord _ ⟨Fin.castAdd n j⟩) =
        (U''.ι ≫ pullback.fst cφ g).appTop (ψ0.appTop (AffineSpace.coord _ ⟨j⟩))) := by
  obtain ⟨x', hx1, hx2⟩ := Scheme.Pullback.exists_preimage_pullback (f := cφ) (g := g) x w' hx
  obtain ⟨A, hAaff, hxA, -⟩ := exists_isAffineOpen_mem_and_subset (X := U) (x := x)
    (U := ⊤) trivial
  haveI : Smooth ((⊤ : (pullback cφ g).Opens).ι ≫ pullback.fst cφ g) := inferInstance
  obtain ⟨d, U₀, hU₀, hx'U₀, -, hU₀A, g₀, hg₀, hg₀o⟩ := exists_etale_affineSpace_of_smooth
    (pullback.fst cφ g) (W := ⊤) (y' := x') trivial (V := A) hAaff (by rw [hx1]; exact hxA)
  haveI : Etale (A.ι ≫ ψ0) := inferInstance
  obtain ⟨e, he, heo, hel, her⟩ := exists_etale_affineSpace_add m d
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
  refine ⟨d, U₀, e, he, inferInstance, ⟨⟨x', hx'U₀⟩, hx1, hx2⟩, ?_, ?_, ?_, ?_⟩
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

/-- Stalk maps are compatible with a commuting square. -/
private theorem stalkMap_square {X Y Z T : Scheme.{u}} (q : T ⟶ X) (φ : X ⟶ Z) (φ'' : T ⟶ Y)
    (g : Y ⟶ Z) (hc : q ≫ φ = φ'' ≫ g) (z : T) (h1 : φ.base (q.base z) = g.base (φ''.base z))
    (t : Z.presheaf.stalk (g.base (φ''.base z))) :
    (q.stalkMap z).hom ((φ.stalkMap (q.base z)).hom
      ((Z.presheaf.stalkCongr (.of_eq h1)).inv.hom t)) =
      (φ''.stalkMap z).hom ((g.stalkMap (φ''.base z)).hom t) := by
  have e := Scheme.Hom.stalkMap_congr_hom (q ≫ φ) (φ'' ≫ g) hc z
  rw [Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp] at e
  have e2 : (q.stalkMap z).hom ((φ.stalkMap (q.base z)).hom
      ((Z.presheaf.stalkCongr (.of_eq h1)).inv.hom t)) =
      (φ''.stalkMap z).hom ((g.stalkMap (φ''.base z)).hom
        ((Z.presheaf.stalkCongr (.of_eq (by rw [hc] : (q ≫ φ).base z = (φ'' ≫ g).base z))).hom.hom
      ((Z.presheaf.stalkCongr (.of_eq h1)).inv.hom t))) :=
    congrArg (fun F => F.hom ((Z.presheaf.stalkCongr (.of_eq h1)).inv.hom t)) e
  refine e2.trans ?_
  congr 2
  exact (Z.presheaf.stalkCongr (.of_eq h1)).inv_hom_id_apply t

/-- The evaluation of a pulled back section at `x` vanishes iff the evaluation of the section at
`h x` does. -/
private theorem evaluation_appTop_eq_zero_iff {X Z : Scheme.{u}} (h : X ⟶ Z) (x : X)
    (s : Γ(Z, ⊤)) :
    X.evaluation ⊤ x trivial (h.appTop s) = 0 ↔ Z.evaluation ⊤ (h.base x) trivial s = 0 := by
  have := Scheme.evaluation_naturality_apply h x (V := ⊤) trivial s
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · apply (h.residueFieldMap x).hom.injective
    rw [map_zero]
    exact this.trans h0
  · rw [h0, map_zero] at this
    exact this.symm

private theorem stalkCongr_inv_rfl {X : TopCat.{u}} (F : TopCat.Presheaf CommRingCat.{u} X) (p : X)
    (a : F.stalk p) : (F.stalkCongr (.of_eq (rfl : p = p))).inv.hom a = a := by simp

/-- Stalk maps along a commuting square, with the points given up to equality. -/
private theorem stalkMap_square' {X Y Z T : Scheme.{u}} (q : T ⟶ X) (φ : X ⟶ Z) (φ'' : T ⟶ Y)
    (g : Y ⟶ Z) (hc : q ≫ φ = φ'' ≫ g) (z : T) (y : Y)
    (hy : φ''.base z = y) (w : Z) (hxw : φ.base (q.base z) = w) (hyw : g.base y = w)
    (t : Z.presheaf.stalk w) :
    (φ''.stalkMap z).hom ((Y.presheaf.stalkCongr (.of_eq hy)).inv.hom
      ((g.stalkMap y).hom ((Z.presheaf.stalkCongr (.of_eq hyw)).inv.hom t))) =
    (q.stalkMap z).hom ((φ.stalkMap (q.base z)).hom
      ((Z.presheaf.stalkCongr (.of_eq hxw)).inv.hom t)) := by
  subst hy hyw
  have := stalkMap_square q φ φ'' g hc z hxw t
  rw [stalkCongr_inv_rfl, stalkCongr_inv_rfl]
  exact this.symm

/-- Transport of the germ and vanishing conditions of a relative parameter along a commuting
square of morphisms. -/
private theorem germ_and_evaluation_of_square {X Y W T S S' : Scheme.{u}} (g : Y ⟶ W) (φ : X ⟶ W)
    (ψ : X ⟶ S) (q : T ⟶ X) (φ'' : T ⟶ Y) (ψ'' : T ⟶ S') (hq : q ≫ φ = φ'' ≫ g)
    (a : Γ(S, ⊤)) (a'' : Γ(S', ⊤)) (ha : ψ''.appTop a'' = q.appTop (ψ.appTop a))
    (U : W.Opens) (U' : Y.Opens) (hU'le : U' ≤ g ⁻¹ᵁ U) (s : Γ(W, U)) (z : T) (y : Y)
    (hz2 : φ''.base z = y) (hyU' : y ∈ U') (hgyU : g.base y ∈ U)
    (hx : φ.base (q.base z) = g.base y)
    (hc : (φ.stalkMap (q.base z)).hom ((W.presheaf.stalkCongr (.of_eq hx)).inv.hom
          (W.presheaf.germ U (g.base y) hgyU s)) =
        X.presheaf.germ ⊤ (q.base z) trivial (ψ.appTop.hom a) ∧
      S.evaluation ⊤ (ψ.base (q.base z)) trivial a = 0) :
    (φ''.stalkMap z).hom ((Y.presheaf.stalkCongr (.of_eq hz2)).inv.hom
        (Y.presheaf.germ U' y hyU' (g.appLE U U' hU'le s))) =
      T.presheaf.germ ⊤ z trivial (ψ''.appTop.hom a'') ∧
    S'.evaluation ⊤ (ψ''.base z) trivial a'' = 0 := by
  constructor
  · have hgerm : Y.presheaf.germ U' y hyU' (g.appLE U U' hU'le s) =
        (g.stalkMap y).hom (W.presheaf.germ U (g.base y) hgyU s) := by
      rw [Scheme.Hom.germ_stalkMap_apply]
      simp only [Scheme.Hom.appLE, CommRingCat.comp_apply]
      exact TopCat.Presheaf.germ_res_apply _ _ _ _ _
    have e1 := stalkMap_square' q φ φ'' g hq z y hz2 (g.base y) hx rfl
      (W.presheaf.germ U (g.base y) hgyU s)
    rw [stalkCongr_inv_rfl] at e1
    rw [hgerm, e1, hc.1]
    refine (Scheme.Hom.germ_stalkMap_apply q ⊤ z trivial _).trans ?_
    rw [ha]
    rfl
  · refine (evaluation_appTop_eq_zero_iff ψ'' z _).1 ?_
    rw [ha]
    exact (evaluation_appTop_eq_zero_iff q z _).2 ((evaluation_appTop_eq_zero_iff ψ _ _).2 hc.2)

/-- **Smooth pullback of a `B`-submanifold.** If `H` is a `B`-submanifold of codimension `n` of
`(W, D_W, f)` and `g : Y ⟶ W` is smooth, then `g⁻¹(H)` is a `B`-submanifold of codimension `n` of
`(Y, g⁻¹(D_W)_red, f ∘ g)`. -/
@[mmp "lem_tzn1_al_submanifold_smooth_pullback"]
public theorem IsSubmanifoldOverBase.comap_of_smooth {k : Type u} [Field k] {B W Y : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {H : W.IdealSheafData} {n : ℕ} (hH : IsSubmanifoldOverBase sB DB f DW H n)
    (g : Y ⟶ W) [Smooth g] :
    IsSubmanifoldOverBase sB DB (g ≫ f) (DW.comap g).radical (H.comap g) n := by
  intro y hy
  have hgy : g.base y ∈ H.support := by
    rw [Scheme.IdealSheafData.support_comap] at hy
    exact hy
  obtain ⟨U, hgyU, s, hrel, hI⟩ := hH (g.base y) hgy
  obtain ⟨c, x, hx, hn, hc⟩ := hrel
  haveI := c.etale_φ
  haveI := c.etale_ψ
  haveI := c.isBaseChart.smooth
  obtain ⟨n', U'', ψ'', h1, h2, ⟨z, hz1, hz2⟩, h4, h5, h6, h8⟩ :=
    exists_chart_comap_of_smooth g c.φ c.m c.ψ (pullback.snd _ _) (pullback.fst _ _ ≫ c.V.ι) f
      (c.V : Set B) DW
      ⟨closure (Set.range (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
        (Algebra.GrothendieckAddGroup.of (M := c.Q))))).base)ᶜ, isClosed_closure⟩
      c.comap_eq c.pr_comp_ψ c.range_subset y x hx
  subst hz1
  let c'' : ToroidalChartOverBase sB DB (g ≫ f) (DW.comap g).radical y :=
    @ToroidalChartOverBase.mk _ _ _ _ sB DB (g ≫ f) (DW.comap g).radical _ c.V c.r c.u
      c.isBaseChart c.Q _ _ c.θ c.injective_gp c.not_isAddUnit (c.m + n') U''
      (U''.ι ≫ pullback.snd c.φ g) h2 ⟨z, hz2⟩ h4 ψ'' h1 h5 h6
  obtain ⟨U', hU'aff, hyU', hU'le⟩ := exists_isAffineOpen_mem_and_subset
    (X := Y) (x := y) (U := g ⁻¹ᵁ U.1) hgyU
  have hq : (U''.ι ≫ pullback.fst c.φ g) ≫ c.φ = (U''.ι ≫ pullback.snd c.φ g) ≫ g := by
    rw [Category.assoc, pullback.condition, Category.assoc]
  refine ⟨⟨U', hU'aff⟩, hyU', fun i => g.appLE U.1 U' hU'le (s i), ?_, ?_⟩
  · refine ⟨c'', z, hz2, hn.trans (Nat.le_add_right _ _), fun i => ?_⟩
    exact germ_and_evaluation_of_square g c.φ c.ψ (U''.ι ≫ pullback.fst c.φ g)
      (U''.ι ≫ pullback.snd c.φ g) ψ'' hq
      (AffineSpace.coord _ ⟨Fin.castLE hn i⟩)
      (AffineSpace.coord _ ⟨Fin.castLE (hn.trans (Nat.le_add_right _ _)) i⟩)
      (h8 (Fin.castLE hn i)) U.1 U' hU'le (s i) z y hz2 hyU' hgyU hx (hc i)
  · rw [Stacks.IdealSheaf.ideal_comap_appLE H g U ⟨U', hU'aff⟩ hU'le, hI, Ideal.map_span,
      ← Set.range_comp]
    rfl

end MMP
