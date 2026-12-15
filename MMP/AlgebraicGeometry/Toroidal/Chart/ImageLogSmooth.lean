module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Defs
public import MMP.AlgebraicGeometry.Toroidal.ChartModel.LogSmooth

/-!
# The image of a toroidal chart is log smooth

Let `k` be a field, `B` a `k`-scheme with a divisor `D_B`, `f : W → B` a morphism of schemes and
`D_W` a closed subscheme of `W`. A toroidal chart of `(W, D_W, f)` at a point `w ∈ W`
(`ToroidalChartOverBase`) consists of an open `V ⊆ B` with functions `u_1, …, u_r` on `V`, defining
`u = (u_1, …, u_r) : V → 𝔸^r`, that form a base chart of `(B, D_B)` at `f(w)` (`IsBaseChart`), a
toric monoid `Q` with a homomorphism `θ : ℕ^r → Q`, a number `m`, a scheme `U`, an étale morphism
`φ : U → W` whose image contains `w`, and an étale morphism `ψ : U → M`, where
`M = (V ×_{𝔸^r} 𝔸_Q) × 𝔸^m` is the product with affine `m`-space of the fibre product of `u` and
the morphism `𝔸_Q = Spec k[Q] → 𝔸^r` induced by `θ`. The boundary of `M` is the preimage of the
toric boundary of `𝔸_Q` (`monoidToricBoundary`) under the projection `M → 𝔸_Q`, and a toroidal
chart requires that `φ⁻¹(D_W)` equals the preimage under `ψ` of the boundary of `M`.

Given such a chart, since `φ` is étale it is an open map, so `W₁ = φ(U)` is an open subscheme of
`W`, and `φ` factors through an étale surjection `φ₁ : U → W₁`. The triple
`(W₁, D_W ∩ W₁, f|_{W₁})` is a log smooth `B`-scheme (`IsLogSmoothOver`): the boundary `D_W ∩ W₁`
is reduced, because `φ₁⁻¹(D_W ∩ W₁)` equals the preimage under `ψ` of the boundary of `M`, the
boundary of `M` is reduced (`IsBaseChart.isLogSmoothOver_toroidalModel`), and reducedness descends
along flat surjections; and every point of `W₁` has a toroidal chart given by `V`, `u`, `Q`, `θ`,
`m`, `ψ` and `φ₁`.

## Main results

* `ToroidalChartOverBase.isLogSmoothOver_image`: for a toroidal chart of `(W, D_W, f)` with étale
  morphism `φ : U → W`, the triple `(φ(U), D_W ∩ φ(U), f|_{φ(U)})` is a log smooth `B`-scheme.

## Implementation notes

* The open subscheme `φ(U)` is given as an open `W₁ : W.Opens` together with the hypothesis
  that its underlying set is `Set.range φ`; such an open exists because étale morphisms are open.
* `D_W ∩ W₁` is the scheme-theoretic preimage `Scheme.IdealSheafData.comap D_W W₁.ι` and the
  restriction of `f` is `W₁.ι ≫ f`.
* No hypothesis on `(B, D_B)` or on `D_W` is needed: reducedness of `D_W ∩ W₁` follows from the
  toroidal chart alone.

## References

* D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*, Invent. Math. 139
  (2000), 241–273.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- Reducedness descends along a flat surjective morphism: the stalk maps are faithfully flat,
hence injective. -/
private theorem isReduced_of_flat_of_surjective {X Y : Scheme.{u}} (p : X ⟶ Y) [Flat p]
    [Surjective p] [IsReduced X] : IsReduced Y := by
  haveI : ∀ y : Y, _root_.IsReduced (Y.presheaf.stalk y) := by
    intro y
    obtain ⟨x, rfl⟩ := Surjective.surj (f := p) y
    have hf : (p.stalkMap x).hom.Flat := Flat.stalkMap p x
    have hinj : Function.Injective (p.stalkMap x).hom := by
      letI := (p.stalkMap x).hom.toAlgebra
      haveI : Module.Flat (Y.presheaf.stalk (p x)) (X.presheaf.stalk x) := hf
      haveI : IsLocalHom (algebraMap (Y.presheaf.stalk (p x)) (X.presheaf.stalk x)) :=
        inferInstanceAs (IsLocalHom (p.stalkMap x).hom)
      haveI : Module.FaithfullyFlat (Y.presheaf.stalk (p x)) (X.presheaf.stalk x) :=
        Module.FaithfullyFlat.of_flat_of_isLocalHom (A := Y.presheaf.stalk (p x))
          (B := X.presheaf.stalk x)
      exact FaithfulSMul.algebraMap_injective _ _
    exact isReduced_of_injective (p.stalkMap x).hom hinj
  exact isReduced_of_isReduced_stalk (X := Y)

/-- The scheme-theoretic preimage of a reduced closed subscheme under a smooth morphism is
reduced. -/
private theorem isReduced_comap_of_smooth {X Y : Scheme.{u}} (I : Y.IdealSheafData)
    [IsReduced I.subscheme] (g : X ⟶ Y) [Smooth g] : IsReduced (I.comap g).subscheme := by
  haveI : IsReduced (Limits.pullback g I.subschemeι) :=
    isReduced_of_smooth (Limits.pullback.snd g I.subschemeι)
  exact isReduced_of_isOpenImmersion (I.comapIso g).hom

/-- **The image of a toroidal chart is log smooth.** If `c = (V, u, Q, θ, m, φ, ψ)` is a toroidal
chart of `(W, D_W, f)` at `w` and `W₁` is the open subscheme `φ(U)` of `W`, then
`(W₁, D_W ∩ W₁, f|_{W₁})` is a log smooth `B`-scheme. -/
@[mmp "lem_tzn1_log_derivations_chart_image_log_smooth"]
public theorem ToroidalChartOverBase.isLogSmoothOver_image {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {w : W} (c : ToroidalChartOverBase sB DB f DW w)
    (W₁ : W.Opens) (hW₁ : (W₁ : Set W) = Set.range c.φ.base) :
    IsLogSmoothOver sB DB (W₁.ι ≫ f) (DW.comap W₁.ι) := by
  haveI := c.etale_φ
  have hsub : Set.range c.φ.base ⊆ Set.range W₁.ι.base := by
    rw [Scheme.Opens.range_ι, hW₁]
  obtain ⟨φ₁, hφ₁⟩ : ∃ φ₁ : c.U ⟶ W₁.toScheme, φ₁ ≫ W₁.ι = c.φ :=
    ⟨IsOpenImmersion.lift W₁.ι c.φ hsub, IsOpenImmersion.lift_fac _ _ _⟩
  haveI : Etale (φ₁ ≫ W₁.ι) := hφ₁ ▸ c.etale_φ
  haveI : Etale φ₁ := Etale.of_comp φ₁ W₁.ι
  have hsurj : ∀ w' : W₁, ∃ x : c.U, φ₁ x = w' := by
    intro w'
    have : (w' : W) ∈ Set.range c.φ.base := hW₁ ▸ w'.2
    obtain ⟨x, hx⟩ := this
    refine ⟨x, W₁.ι.isOpenEmbedding.injective ?_⟩
    calc W₁.ι (φ₁ x) = c.φ x := by rw [← hφ₁]; rfl
      _ = (w' : W) := hx
      _ = W₁.ι w' := rfl
  haveI : Surjective φ₁ := ⟨fun w' => by
    obtain ⟨x, hx⟩ := hsurj w'
    exact ⟨x, hx⟩⟩
  have hM := (c.isBaseChart.isLogSmoothOver_toroidalModel c.Q c.θ c.injective_gp
    c.not_isAddUnit c.m).isReduced
  haveI := c.etale_ψ
  haveI := hM
  have hU : IsReduced ((DW.comap W₁.ι).comap φ₁).subscheme := by
    rw [← Scheme.IdealSheafData.comap_comp, hφ₁, c.comap_eq]
    exact isReduced_comap_of_smooth _ c.ψ
  refine ⟨?_, fun w' => ?_⟩
  · haveI : IsReduced (Limits.pullback φ₁ (DW.comap W₁.ι).subschemeι) :=
      isReduced_of_isOpenImmersion ((DW.comap W₁.ι).comapIso φ₁).inv
    exact isReduced_of_flat_of_surjective (Limits.pullback.snd φ₁ (DW.comap W₁.ι).subschemeι)
  · obtain ⟨x, hx⟩ := hsurj w'
    have hmem : (W₁.ι ≫ f) w' ∈ c.V := by
      apply c.range_subset
      refine ⟨x, ?_⟩
      rw [← hx, ← hφ₁]
      rfl
    refine ⟨⟨c.V, c.r, c.u, { c.isBaseChart with mem := hmem }, c.Q, c.θ, c.injective_gp,
      c.not_isAddUnit, c.m, c.U, φ₁, inferInstance, ⟨x, hx⟩, ?_, c.ψ, c.etale_ψ, ?_, ?_⟩⟩
    · have := c.range_subset
      rwa [← hφ₁, Category.assoc] at this
    · exact c.pr_comp_ψ.trans (by rw [← hφ₁, Category.assoc])
    · rw [← Scheme.IdealSheafData.comap_comp, hφ₁]
      exact c.comap_eq

end MMP
