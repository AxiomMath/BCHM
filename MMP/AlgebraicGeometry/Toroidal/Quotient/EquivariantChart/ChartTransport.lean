module
public import MMP.AlgebraicGeometry.Toroidal.ToroidalChart

/-!
# Transporting a toroidal chart along an étale map and a smaller base chart

Let `k` be a field, `B` a `k`-scheme with a divisor `D_B`, `f : W → B` a morphism, `D_W ⊆ W` a
closed subscheme and `w ∈ W`. For a commutative monoid `Q` write `𝔸_Q = Spec k[Q]`, so that
`𝔸^r = 𝔸_{ℕ^r}`, and write `𝔸^m` for affine `m`-space.

Let `c` be a toroidal chart of `(W, D_W, f)` at `w` (`ToroidalChartOverBase`). It consists of an
open `V ⊆ B` with sections `u_1, …, u_r` of `B` over `V` forming a base chart of `(B, D_B)` at
`f(w)` (`IsBaseChart`), which give a morphism `u : V → 𝔸^r`; a toric monoid `Q` with a
homomorphism `θ : ℕ^r → Q`, which induces `𝔸_Q → 𝔸^r`; an integer `m ≥ 0`; and étale morphisms
`φ : U → W` and `ψ₀ : U → M` (the fields `c.φ` and `c.ψ`), where `M = (V ×_{𝔸^r} 𝔸_Q) × 𝔸^m`.

Let `V' ⊆ V` be open, write `u|_{V'}` for the restrictions of the `u_i` to `V'`, let
`M' = (V' ×_{𝔸^r} 𝔸_Q) × 𝔸^m` and let `ι : M' → M` be the open immersion induced by `V' ⊆ V`.
If `g : Ũ → U` is étale, `w ∈ φ(g(Ũ))` and `f(φ(g(Ũ))) ⊆ V'`, then `ψ₀ ∘ g` factors as `ι ∘ ψ`
with `ψ : Ũ → M'` étale, and `(V', u|_{V'}, Q, θ, m, φ ∘ g, ψ)` is a toroidal chart of
`(W, D_W, f)` at `w`.

## Main results

* `ToroidalChartOverBase.exists_etale_comp_of_le`: a toroidal chart can be transported along an
  étale map `g` into its source and restricted to a smaller open `V'` of its base chart.

## Implementation notes

* The new chart is spelled out by the fields of `ToroidalChartOverBase` for the data
  `(V', u|_{V'}, Q, θ, m, Ũ, φ ∘ g, ψ)`, so that `r`, `Q`, `θ` and `m` are literally those of
  `c`. The fields `ToroidalChartOverBase.injective_gp` and `ToroidalChartOverBase.not_isAddUnit`
  hold because they hold for `c`, and `w ∈ φ(g(Ũ))`, `f(φ(g(Ũ))) ⊆ V'` are hypotheses. The
  restriction `u|_{V'}` is the restriction of sections along `V' ≤ V`.
* The equation `ι ∘ ψ = ψ₀ ∘ g` is stated componentwise, which is equivalent: a morphism to the
  relative affine space `𝔸^m` over `V ×_{𝔸^r} 𝔸_Q` is determined by its composite with the
  structure morphism and by the pull-backs of the coordinates `z_1, …, z_m`
  (`AlgebraicGeometry.AffineSpace.coord`), a morphism to the fibre product by its two
  projections, and `ι` is the identity on `𝔸_Q` and on the coordinates. The component in `V` of
  both sides is `f ∘ φ ∘ g` (followed by `V ⊆ B`), by `ToroidalChartOverBase.pr_comp_ψ`.
* That `V'` contains `f(w)` is a consequence of `w ∈ φ(g(Ũ))` and `f(φ(g(Ũ))) ⊆ V'`, so it is not
  a hypothesis.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*, alg-geom/9707012]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

/-- The restriction of sections along `V' ≤ V` commutes with the identifications of the global
sections of the open subschemes. -/
private theorem topIso_homOfLE {B : Scheme.{u}} (V' V : B.Opens) (hV' : V' ≤ V) :
    B.presheaf.map (homOfLE hV').op ≫ V'.topIso.inv =
      V.topIso.inv ≫ (B.homOfLE hV').appTop := by
  rw [← cancel_mono V'.topIso.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Category.assoc, Iso.eq_inv_comp]
  simp only [Scheme.Opens.topIso_hom, Scheme.homOfLE_appTop]
  refine (B.presheaf.map_comp _ _).symm.trans
    (Eq.trans (congrArg B.presheaf.map ?_) (B.presheaf.map_comp _ _))
  exact Subsingleton.elim _ _

/-- The map `V' → 𝔸^r` of the restricted base chart is the composite `V' ⊆ V → 𝔸^r`. -/
private theorem toSpecΓ_comp_eval₂Hom_homOfLE {k : Type u} [Field k] {B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k))
    (V' V : B.Opens) (hV' : V' ≤ V) (r : ℕ) (u : Fin r → Γ(B, V)) :
    V'.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V'.ι ≫ sB).appTop).hom
            fun i : ULift.{u} (Fin r) ↦
              V'.topIso.inv (B.presheaf.map (homOfLE hV').op (u i.down))) :
            CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶
              Γ(V'.toScheme, ⊤)) =
      B.homOfLE hV' ≫ V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
        fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
        CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤)) := by
  rw [← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc]
  congr 1
  refine (congrArg Spec.map ?_).trans (Spec.map_comp _ _)
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro x
    refine (MvPolynomial.eval₂Hom_C _ _ _).trans (Eq.trans ?_
      (congrArg (Scheme.Hom.appTop (B.homOfLE hV')).hom (MvPolynomial.eval₂Hom_C _ _ _)).symm)
    rw [← Scheme.homOfLE_ι B hV']
    simp only [Scheme.Hom.comp_appTop, Category.assoc, CommRingCat.hom_comp, RingHom.comp_apply]
    rfl
  · intro i
    refine (MvPolynomial.eval₂Hom_X' _ _ _).trans (Eq.trans ?_
      (congrArg (Scheme.Hom.appTop (B.homOfLE hV')).hom (MvPolynomial.eval₂Hom_X' _ _ _)).symm)
    exact congrArg (fun φ => φ.hom (u i.down)) (topIso_homOfLE V' V hV')

/-- Restricting the base of a relative affine space over a fibre product along an open
immersion `V' → V`: an étale morphism into the big model that lies over `V'` lifts to an étale
morphism into the small model. -/
private theorem exists_etale_lift_affineSpace_pullback {A V' V Q U' : Scheme.{u}} {n : Type u}
    (h : V' ⟶ V) [IsOpenImmersion h]
    (a : V' ⟶ A) (a₀ : V ⟶ A) (b : Q ⟶ A) (ha : h ≫ a₀ = a)
    (ψ₀ : U' ⟶ 𝔸(n; pullback a₀ b)) [Etale ψ₀] (q : U' ⟶ V')
    (hq : q ≫ h = ψ₀ ≫ (𝔸(n; pullback a₀ b) ↘ pullback a₀ b) ≫ pullback.fst a₀ b) :
    ∃ ψ : U' ⟶ 𝔸(n; pullback a b), Etale ψ ∧
      ψ ≫ (𝔸(n; pullback a b) ↘ pullback a b) ≫ pullback.fst a b = q ∧
      ψ ≫ (𝔸(n; pullback a b) ↘ pullback a b) ≫ pullback.snd a b =
        ψ₀ ≫ (𝔸(n; pullback a₀ b) ↘ pullback a₀ b) ≫ pullback.snd a₀ b ∧
      ∀ j : n, ψ.appTop (AffineSpace.coord (pullback a b) j) =
        ψ₀.appTop (AffineSpace.coord (pullback a₀ b) j) := by
  have hc : q ≫ a = (ψ₀ ≫ (𝔸(n; pullback a₀ b) ↘ pullback a₀ b) ≫ pullback.snd a₀ b) ≫ b := by
    rw [← ha, ← Category.assoc, hq]
    simp [pullback.condition]
  let pm : pullback a b ⟶ pullback a₀ b :=
    pullback.map a b a₀ b h (𝟙 Q) (𝟙 A) (by simp [ha]) (by simp)
  have hpm : IsOpenImmersion pm := by
    have h1 : IsPullback pm (pullback.fst a b) (pullback.fst a₀ b) h := by
      have hR : IsPullback (pullback.snd a₀ b) (pullback.fst a₀ b) b a₀ :=
        (IsPullback.of_hasPullback a₀ b).flip
      have hO : IsPullback (pullback.snd a b) (pullback.fst a b) b (h ≫ a₀) := by
        rw [ha]; exact (IsPullback.of_hasPullback a b).flip
      refine IsPullback.of_right (h₁₁ := pm) (h₁₂ := pullback.snd a₀ b) (h₂₁ := h) (h₂₂ := a₀)
        ?_ ?_ hR
      · simpa [pm] using hO
      · simp [pm]
    exact MorphismProperty.of_isPullback h1.flip (inferInstance : IsOpenImmersion h)
  let p : U' ⟶ pullback a b := pullback.lift q
    (ψ₀ ≫ (𝔸(n; pullback a₀ b) ↘ pullback a₀ b) ≫ pullback.snd a₀ b) hc
  let ψ : U' ⟶ 𝔸(n; pullback a b) :=
    AffineSpace.homOfVector p (fun j => ψ₀.appTop (AffineSpace.coord (pullback a₀ b) j))
  have hp : p ≫ pm = ψ₀ ≫ (𝔸(n; pullback a₀ b) ↘ pullback a₀ b) := by
    apply pullback.hom_ext
    · simp [p, pm, hq]
    · simp [p, pm]
  have hψ : ψ ≫ AffineSpace.map n pm = ψ₀ := by
    have : ψ₀ = AffineSpace.homOfVector (ψ₀ ≫ (𝔸(n; pullback a₀ b) ↘ pullback a₀ b))
        (fun j => ψ₀.appTop (AffineSpace.coord (pullback a₀ b) j)) := by
      apply AffineSpace.hom_ext
      · simp [AffineSpace.homOfVector_over]
      · intro i; simp [AffineSpace.homOfVector_appTop_coord]
    conv_rhs => rw [this]
    rw [AffineSpace.map, AffineSpace.comp_homOfVector]
    congr 1
    · simp [ψ, AffineSpace.homOfVector_over, hp]
    · funext j; simp [ψ, AffineSpace.homOfVector_appTop_coord]
  have hι : IsOpenImmersion (AffineSpace.map n pm) :=
    MorphismProperty.of_isPullback (AffineSpace.isPullback_map pm).flip hpm
  have hover : ψ ≫ (𝔸(n; pullback a b) ↘ pullback a b) = p :=
    AffineSpace.homOfVector_over _ _
  refine ⟨ψ, ?_, ?_, ?_, ?_⟩
  · have h2 : Etale (ψ ≫ AffineSpace.map n pm) := by rw [hψ]; infer_instance
    exact MorphismProperty.of_postcomp (@Etale) (W' := @Etale) _ _
      (inferInstance : Etale (AffineSpace.map n pm)) h2
  · rw [reassoc_of% hover]; simp [p]
  · rw [reassoc_of% hover]; simp [p]
  · intro j; simp [ψ, AffineSpace.homOfVector_appTop_coord]

/-- **Transport of a toroidal chart.** Let `c = (V, u, Q, θ, m, φ, ψ₀)` be a toroidal chart of
`(W, D_W, f)` at `w`, `V' ≤ V` an open subset of the base and `g : Ũ ⟶ U` étale with
`w ∈ φ(g(Ũ))` and `f(φ(g(Ũ))) ⊆ V'`. Then `(V', u|_{V'})` is a base chart at `f w`, and there is an
étale `ψ : Ũ ⟶ V' ×_{𝔸^r} 𝔸_Q × 𝔸^m` lifting `ψ₀ ∘ g` (same projection to `𝔸_Q` and same
coordinates) such that `(V', u|_{V'}, Q, θ, m, φ ∘ g, ψ)` is a toroidal chart at `w`. -/
@[mmp "lem_tzn1_qt_equivariant_neighbourhood_chart_transport"]
public theorem ToroidalChartOverBase.exists_etale_comp_of_le {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {w : W} (c : ToroidalChartOverBase sB DB f DW w)
    (V' : B.Opens) (hV' : V' ≤ c.V) {U' : Scheme.{u}} (g : U' ⟶ c.U) [Etale g]
    (hw : w ∈ Set.range (g ≫ c.φ).base) (hrange : Set.range (g ≫ c.φ ≫ f).base ⊆ (V' : Set B)) :
    IsBaseChart sB DB (f.base w) V' (fun i ↦ B.presheaf.map (homOfLE hV').op (c.u i)) ∧
      let a : V'.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) :=
        V'.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V'.ι ≫ sB).appTop).hom
            fun i : ULift.{u} (Fin c.r) ↦
              V'.topIso.inv (B.presheaf.map (homOfLE hV').op (c.u i.down))) :
            CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
              Γ(V'.toScheme, ⊤))
      let a₀ : c.V.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) :=
        c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
            fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
            CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
              Γ(c.V.toScheme, ⊤))
      let b : Spec (.of (AddMonoidAlgebra k c.Q)) ⟶
          Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) :=
        Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))
      ∃ ψ : U' ⟶ 𝔸(ULift.{u} (Fin c.m); pullback a b), Etale ψ ∧
        ψ ≫ (𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫ pullback.fst a b ≫ V'.ι =
          (g ≫ c.φ) ≫ f ∧
        DW.comap (g ≫ c.φ) = ((monoidToricBoundary k c.Q).comap
          ((𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫ pullback.snd a b)).comap ψ ∧
        ψ ≫ (𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫ pullback.snd a b =
          g ≫ c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); pullback a₀ b) ↘ pullback a₀ b) ≫
            pullback.snd a₀ b ∧
        ∀ j : ULift.{u} (Fin c.m),
          ψ.appTop (AffineSpace.coord (pullback a b) j) =
            (g ≫ c.ψ).appTop (AffineSpace.coord (pullback a₀ b) j) := by
  obtain ⟨x, hx⟩ := hw
  have hmem : f.base w ∈ V' := hrange ⟨x, congrArg f.base hx⟩
  have hsq := toSpecΓ_comp_eval₂Hom_homOfLE sB V' c.V hV' c.r c.u
  have hbase : IsBaseChart sB DB (f.base w) V'
      (fun i ↦ B.presheaf.map (homOfLE hV').op (c.u i)) := by
    refine ⟨hmem, ?_, ?_⟩
    · rw [hsq]
      haveI := c.isBaseChart.smooth
      infer_instance
    · rw [hsq, Scheme.IdealSheafData.comap_comp, c.isBaseChart.comap_monoidToricBoundary,
        ← Scheme.IdealSheafData.comap_comp, Scheme.homOfLE_ι]
  refine ⟨hbase, ?_⟩
  intro a a₀ b
  haveI := c.etale_ψ
  haveI := c.etale_φ
  have hq := IsOpenImmersion.lift_fac V'.ι (g ≫ c.φ ≫ f) (by rw [Scheme.Opens.range_ι]; exact hrange)
  have hq' : IsOpenImmersion.lift V'.ι (g ≫ c.φ ≫ f)
      (by rw [Scheme.Opens.range_ι]; exact hrange) ≫ B.homOfLE hV' =
      (g ≫ c.ψ) ≫ (𝔸(ULift.{u} (Fin c.m); pullback a₀ b) ↘ pullback a₀ b) ≫
        pullback.fst a₀ b := by
    rw [← cancel_mono c.V.ι, Category.assoc, Scheme.homOfLE_ι, hq]
    have := c.pr_comp_ψ
    simp only [Category.assoc] at this ⊢
    rw [this]
  obtain ⟨ψ, hψe, hfst, hsnd, hcoord⟩ := exists_etale_lift_affineSpace_pullback
    (B.homOfLE hV') (a := a) (a₀ := a₀) (b := b) hsq.symm (g ≫ c.ψ) _ hq'
  refine ⟨ψ, hψe, ?_, ?_, by rw [hsnd, Category.assoc], hcoord⟩
  · calc ψ ≫ (𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫ pullback.fst a b ≫ V'.ι
        = (ψ ≫ (𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫ pullback.fst a b) ≫
            V'.ι := by simp only [Category.assoc]
      _ = _ := by rw [hfst, hq]; simp
  · rw [Scheme.IdealSheafData.comap_comp, c.comap_eq, ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      hsnd]

end MMP
