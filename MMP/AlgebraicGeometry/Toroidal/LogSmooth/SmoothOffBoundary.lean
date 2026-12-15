module
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Defs
public import MMP.AlgebraicGeometry.Toroidal.ChartModel.SmoothOffBoundary
public import StacksFrontier.AlgebraicGeometry.Descent.SmoothDescent

/-!
# Log smooth schemes are smooth off the boundary

If `(B, D_B)` is a base over a field `k` of characteristic zero and `(W, D_W, f)` is a log smooth
`B`-scheme (`IsLogSmoothOver`), then `f` restricts to a smooth morphism `W ∖ D_W → B ∖ D_B`.
Smoothness of `f` on `W ∖ D_W` is checked locally on `W`: at a point `w ∉ D_W` take a toroidal
chart `φ : U ⟶ W`, `ψ : U ⟶ M` with `M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m`. On `U° = φ⁻¹(W ∖ D_W) = ψ⁻¹(M ∖ ∂M)`
the composite `f ∘ φ = pr_V ∘ ψ` is the composite of an étale morphism and the smooth projection
`M ∖ ∂M → V`, so `f ∘ φ` is smooth on `U°`; since `φ : U° → φ(U) ∖ D_W` is an étale surjection and
smoothness is local on the source in the smooth topology, `f` is smooth on the open neighbourhood
`φ(U) ∖ D_W` of `w`.

## Main results

* `IsLogSmoothOver.smooth_compl_boundary`: the restriction of `f` to the open subscheme `W ∖ D_W`
  is smooth.

## Implementation notes

* The open subscheme `W ∖ D_W` is the complement of the support of the ideal sheaf `D_W`.
* [AK00] states smoothness of `W ∖ D_W → B ∖ D_B`. The morphism `f` maps `W ∖ D_W` into the open
  subscheme `B ∖ D_B` (because `f⁻¹(D_B) ⊆ D_W`), and a morphism into an open subscheme is smooth
  if and only if its composite with the inclusion is; so `IsLogSmoothOver.smooth_compl_boundary`
  concerns the morphism `W ∖ D_W → B`.
* [AK00] works over `ℂ`. Characteristic zero is needed: over a field of characteristic `p > 0`,
  `f : 𝔸^1 → 𝔸^1`, `t ↦ t^p` with `D_W = D_B = {0}` is log smooth (chart with `r = 1`, `Q = ℕ`,
  `θ = p • id`, `m = 0`), but its restriction `𝔾_m → 𝔾_m` is not smooth.
* The proof of `IsLogSmoothOver.smooth_compl_boundary` uses neither that `(B, D_B)` is an SNC base
  nor that `D_W` is reduced.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
* [Stacks Project, Tag 036U](https://stacks.math.columbia.edu/tag/036U)
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- A morphism is smooth as soon as every point has an open neighbourhood on which it is smooth. -/
private theorem smooth_of_forall_exists_opens {X Y : Scheme.{u}} (g : X ⟶ Y)
    (H : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧ Smooth (V.ι ≫ g)) : Smooth g := by
  choose V hxV hV using H
  have : IsZariskiLocalAtSource @Smooth := HasRingHomProperty.instIsZariskiLocalAtSource
  exact (IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @Smooth) (f := g) V
    (eq_top_iff.2 fun x _ => TopologicalSpace.Opens.mem_iSup.2 ⟨x, hxV x⟩)).2 hV

/-- Descent of smoothness along an étale morphism: if `h : X ⟶ Y` is étale and `h ≫ g` is smooth,
then `g` is smooth on an open subscheme of `Y` containing the image of `h`. -/
private theorem exists_opens_smooth_of_etale_comp {X Y B : Scheme.{u}} (g : Y ⟶ B) (h : X ⟶ Y)
    [Etale h] [Smooth (h ≫ g)] :
    ∃ V : Y.Opens, Set.range h.base ⊆ V ∧ Smooth (V.ι ≫ g) := by
  have : UniversallyOpen h := UniversallyOpen.of_flat h
  let V : Y.Opens := ⟨_, h.isOpenMap _ (⊤ : X.Opens).2⟩
  have e : (⊤ : X.Opens) ≤ h ⁻¹ᵁ V := fun z hz => ⟨z, hz, rfl⟩
  have hf : h.resLE V ⊤ e ≫ V.ι = (⊤ : X.Opens).ι ≫ h := Scheme.Hom.resLE_comp_ι _ _
  have : Surjective (h.resLE V ⊤ e) :=
    ⟨fun ⟨_, z, hz, rfl⟩ => ⟨⟨z, hz⟩, Subtype.ext (by simp)⟩⟩
  have : Smooth (h.resLE V ⊤ e ≫ V.ι ≫ g) := by
    rw [← Category.assoc, hf, Category.assoc]
    infer_instance
  refine ⟨V, ?_, Stacks.Smooth.smooth_of_comp_surjective_smooth (h.resLE V ⊤ e) (V.ι ≫ g)⟩
  rintro _ ⟨z, rfl⟩
  exact ⟨z, trivial, rfl⟩

/-- Restricting a chart to the complement of the boundary: if `φ : U ⟶ W` and `ψ : U ⟶ M` are
morphisms with `ψ` étale, `ψ ≫ P₁ ≫ P₂ ≫ Vi = φ ≫ f`, the pullbacks of the boundaries agree and
`P₁ ≫ P₂` is smooth off the boundary of `M`, then `f ∘ φ` is smooth on `φ⁻¹(W ∖ D_W)`. -/
private theorem smooth_restrict_compl_of_chart {U M Vs W B : Scheme.{u}} (φ : U ⟶ W)
    (ψ : U ⟶ M) [Etale ψ] {N : Scheme.{u}} (P₁ : M ⟶ N) (P₂ : N ⟶ Vs) (Vi : Vs ⟶ B) [Smooth Vi]
    (f : W ⟶ B) (hcomp : ψ ≫ P₁ ≫ P₂ ≫ Vi = φ ≫ f) (DW : W.IdealSheafData)
    (DM : M.IdealSheafData) (hD : DW.comap φ = DM.comap ψ)
    (hM : Smooth (Scheme.Opens.ι DM.support.compl ≫ P₁ ≫ P₂)) :
    Smooth (Scheme.Opens.ι (φ ⁻¹ᵁ DW.support.compl) ≫ φ ≫ f) := by
  have hle : φ ⁻¹ᵁ DW.support.compl ≤ ψ ⁻¹ᵁ DM.support.compl := by
    intro u hu
    have h1 : u ∉ (DW.comap φ).support := by
      rw [Scheme.IdealSheafData.support_comap]
      exact hu
    rw [hD, Scheme.IdealSheafData.support_comap] at h1
    exact h1
  have hι := Scheme.Hom.resLE_comp_ι ψ hle
  rw [← hcomp, ← Category.assoc _ ψ, ← hι]
  simp only [Category.assoc]
  haveI : Smooth (ψ.resLE DM.support.compl (φ ⁻¹ᵁ DW.support.compl) hle) := inferInstance
  have : Smooth (Scheme.Opens.ι DM.support.compl ≫ P₁ ≫ P₂ ≫ Vi) := by
    have : Smooth ((Scheme.Opens.ι DM.support.compl ≫ P₁ ≫ P₂) ≫ Vi) := inferInstance
    simpa only [Category.assoc] using this
  infer_instance

/-- **Log smooth `B`-schemes are smooth off the boundary.** Over a field of characteristic zero,
if `(W, D_W, f)` is a log smooth `B`-scheme, then the restriction of `f` to the open subscheme
`W ∖ D_W` is smooth. -/
@[mmp "lem_tzn1_log_smooth_smooth_off_boundary"]
public theorem IsLogSmoothOver.smooth_compl_boundary {k : Type u} [Field k] [CharZero k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (h : IsLogSmoothOver sB DB f DW) :
    Smooth (Scheme.Opens.ι DW.support.compl ≫ f) := by
  refine smooth_of_forall_exists_opens _ fun x => ?_
  obtain ⟨c⟩ := h.nonempty_toroidalChartOverBase x.1
  haveI := c.etale_φ
  haveI := c.etale_ψ
  have hU := smooth_restrict_compl_of_chart c.φ c.ψ _ _ c.V.ι f c.pr_comp_ψ DW _ c.comap_eq
    (smooth_toroidalModel_compl_boundary sB c.V c.u c.Q c.θ c.injective_gp c.m)
  let W' : W.Opens := DW.support.compl
  let φ' := c.φ.resLE W' (c.φ ⁻¹ᵁ W') le_rfl
  haveI : Etale φ' := inferInstance
  have hι : φ' ≫ W'.ι = (c.φ ⁻¹ᵁ W').ι ≫ c.φ := Scheme.Hom.resLE_comp_ι _ _
  haveI : Smooth (φ' ≫ W'.ι ≫ f) := by
    rw [← Category.assoc, hι, Category.assoc]
    exact hU
  obtain ⟨V, hV, hsm⟩ := exists_opens_smooth_of_etale_comp (W'.ι ≫ f) φ'
  refine ⟨V, hV ?_, hsm⟩
  obtain ⟨u, hu⟩ := c.mem_range
  have hu' : u ∈ c.φ ⁻¹ᵁ W' := by
    show c.φ.base u ∈ W'
    rw [hu]
    exact x.2
  refine ⟨⟨u, hu'⟩, Subtype.ext ?_⟩
  have e : (φ' ≫ W'.ι).base ⟨u, hu'⟩ = ((c.φ ⁻¹ᵁ W').ι ≫ c.φ).base ⟨u, hu'⟩ := by rw [hι]
  exact e.trans hu

end MMP
