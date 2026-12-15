module
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.StrictTransform
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.HomExt
public import MMP.AlgebraicGeometry.Resolution.BirationalTransformTriple

/-!
# Pulling back a strict transform along a lift with trivial exceptional coordinate

Let `σ : W' → W` be a cobordant blow-up with exceptional coordinate `s`, let `H' ⊆ W` be a closed
subscheme with ideal sheaf `𝓘_{H'}`, and let `H'_1 = V(σ^c(𝓘_{H'}, 1)) ⊆ W'` be its strict
transform (`cobordantStrictTransform`). Let `h : Y → W` be a morphism which lifts to `h' : Y → W'`
with `σ ∘ h' = h` and `h'^* s = 1`. Since every section `y` of `σ^c(𝓘_{H'}, 1)` has
`s y ∈ 𝓘_{H'} 𝒪_{W'}`, and `h'^* s = 1`, the extension of `𝓘_{H'_1}` along `h'` is the extension
`𝓘_{H'} 𝒪_Y` of `𝓘_{H'}` along `h`: the closed subscheme `H_Y = V(𝓘_{H'} 𝒪_Y)` is `h'^{-1}(H'_1)`,
and `h'` restricts to `h'|_{H_Y} : H_Y → H'_1`.

Let further `ε : H' → H`, let `σ_H : H_1 → H` be the cobordant blow-up of `H` along `K_H^{1/d}`
with exceptional coordinate `s_H` (`IsCobordantBlowup`), and `ε_1 : H'_1 → H_1` a morphism over `ε`
with `ε_1^* s_H = s|_{H'_1}`. If `φ : H_Y → Z`, `h_Z : Z → H` and `h'_Z : Z → H_1` satisfy
`h_Z ∘ φ = ε ∘ h|_{H_Y}`, `σ_H ∘ h'_Z = h_Z` and `h'^*_Z s_H = 1`, then
`h'_Z ∘ φ = ε_1 ∘ h'|_{H_Y}`, since both lie over `ε ∘ h|_{H_Y}` and pull `s_H` back to `1`
(`IsCobordantBlowup.hom_ext`).

## Main results

* `exists_comap_cobordantStrictTransform_eq_of_appTop_eq_one`: the extension of the ideal of the
  strict transform along `h'` is `𝓘_{H'} 𝒪_Y`, and `h'_Z ∘ φ = ε_1 ∘ h'|_{H_Y}`.

## Implementation notes

* The closed subschemes are given by their ideal sheaves: `H_Y` is `I.comap h`, the restriction
  `h|_{H_Y} : H_Y → H'` is `Scheme.IdealSheafData.subschemeMap` for
  `Scheme.IdealSheafData.le_map_comap`, and `h'|_{H_Y} : H_Y → H'_1` is the `subschemeMap` for the
  inclusion `𝓘_{H'_1} 𝒪_Y ⊆ 𝓘_{H'} 𝒪_Y`. The restriction `σ|_{H'_1} : H'_1 → H'` is a morphism `g`
  with `g ≫ ι_{H'} = ι_{H'_1} ≫ σ`, as in `CobordantSequence.IsPushforward`.
* Abramovich, Temkin and Włodarczyk work with a centre `(K, d)` on a log smooth `B`-scheme `W`, a
  `B`-submanifold `H'` with `𝓘_{H'} ⊆ J_1(K, d)`, the cobordant blow-up `σ` along `K^{1/d}`,
  isomorphisms `ε` and `φ`, a centre `(K_H, d)` on a log smooth `B`-scheme `H`, and a morphism `h`
  with `K 𝒪_Y = 𝒪_Y`. None of these hypotheses is used: the equality `𝓘_{H'_1} 𝒪_Y = 𝓘_{H'} 𝒪_Y`
  holds for every morphism `σ` and section `s` with `h'^* s = 1`, and the equality
  `h'_Z ∘ φ = ε_1 ∘ h'|_{H_Y}` only uses that `σ_H` is the cobordant blow-up of some `K_H^{1/d}`.
  They are dropped, and `H` is a scheme over `Spec k` through an arbitrary `p_H`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- If `h'^* s = 1`, the extension along `h'` of the quotient `(ℐ 𝒪_{W'} : s)` is `ℐ 𝒪_Y`
for the composite `h' ≫ σ`. -/
private theorem comap_cobordantStrictTransform_aux {W W' Y : Scheme.{u}} (σ : W' ⟶ W)
    (s : Γ(W', ⊤)) (I : W.IdealSheafData) (h' : Y ⟶ W') (hh's : h'.appTop s = 1) :
    (cobordantStrictTransform σ s I).comap h' = I.comap (h' ≫ σ) := by
  rw [Scheme.IdealSheafData.comap_comp]
  have hge : (I.comap σ).comap h' ≤ (cobordantStrictTransform σ s I).comap h' :=
    Scheme.IdealSheafData.comap_mono h' (Resolution.le_idealColon _ _)
  symm
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (ι := {V : Y.affineOpens // ∃ U : W'.affineOpens, V.1 ≤ h' ⁻¹ᵁ U.1}) (fun V => V.1) ?_ ?_
  · refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset
      (x := h' x) (U := (⊤ : W'.Opens)) trivial
    obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset
      (x := x) (U := h' ⁻¹ᵁ U) hxU
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨⟨V, hV⟩, ⟨U, hU⟩, hVU⟩, hxV⟩
  · rintro ⟨V, U, hVU⟩
    refine le_antisymm (Scheme.IdealSheafData.le_def.1 hge V) ?_
    rw [Stacks.IdealSheaf.ideal_comap_appLE _ h' U V hVU,
      Stacks.IdealSheaf.ideal_comap_appLE _ h' U V hVU]
    refine Ideal.map_le_iff_le_comap.2 fun y hy => ?_
    have hy' := Scheme.IdealSheafData.ideal_ofIdeals_le _ U hy
    have hsU : W'.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op s ∈
        (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ 1})).ideal U := by
      rw [Scheme.IdealSheafData.ofIdealTop_ideal]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp))
    have hmul := Submodule.mem_colon.1 hy' _ hsU
    rw [smul_eq_mul] at hmul
    have e1 := congrArg (fun φ => φ.hom s)
      (Scheme.Hom.map_appLE h' hVU (homOfLE (le_top : U.1 ≤ ⊤)).op)
    have e2 : (h'.appLE U.1 V.1 hVU).hom (W'.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op s) = 1 := by
      refine Eq.trans ?_ (map_one (Y.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op).hom)
      rw [← hh's]
      refine Eq.trans ?_ e1
      simp only [Scheme.Hom.appLE, Scheme.Hom.appTop, CommRingCat.comp_apply]
    rw [Ideal.mem_comap]
    have := Ideal.mem_map_of_mem (h'.appLE U.1 V.1 hVU).hom hmul
    rwa [map_mul, e2, mul_one] at this

/-- Let `H'_1 = V(σ^c(𝓘_{H'}, 1))` be the strict transform of the closed subscheme `H' = V(I)` of
`W` along `σ : W' ⟶ W` with exceptional coordinate `s`, with restriction `g : H'_1 ⟶ H'` of `σ`.
Let `σ_H : H_1 ⟶ H` be the cobordant blow-up of `H` along `K_H^{1/d}` with exceptional coordinate
`s_H`, and `ε_1 : H'_1 ⟶ H_1` a morphism over `ε : H' ⟶ H` with `ε_1^* s_H = s|_{H'_1}`. Let
`h' : Y ⟶ W'` satisfy `h' ≫ σ = h` and `h'^* s = 1`, put `H_Y = V(I 𝒪_Y)`, and let
`φ : H_Y ⟶ Z`, `h_Z : Z ⟶ H`, `h'_Z : Z ⟶ H_1` satisfy `h_Z ∘ φ = ε ∘ h|_{H_Y}`,
`σ_H ∘ h'_Z = h_Z` and `h'^*_Z s_H = 1`. Then the extension of `𝓘_{H'_1}` along `h'` is `I 𝒪_Y`,
and `h'_Z ∘ φ = ε_1 ∘ h'|_{H_Y}`. -/
@[mmp "lem_tzn1_al_pushforward_pullback_deleted_step"]
public theorem exists_comap_cobordantStrictTransform_eq_of_appTop_eq_one
    {k : Type u} [Field k] {W W' H H₁ Y Z : Scheme.{u}}
    {σ : W' ⟶ W} {s : Γ(W', ⊤)} {I : W.IdealSheafData}
    {g : (cobordantStrictTransform σ s I).subscheme ⟶ I.subscheme}
    (hg : g ≫ I.subschemeι = (cobordantStrictTransform σ s I).subschemeι ≫ σ)
    {ε : I.subscheme ⟶ H} {pH : H ⟶ Spec (.of k)} {KH : H.IdealSheafData} {d : ℕ}
    {σH : H₁ ⟶ H} {sH : Γ(H₁, ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σH ≫ pH))]
    (hσH : IsCobordantBlowup pH KH d σH sH)
    {ε₁ : (cobordantStrictTransform σ s I).subscheme ⟶ H₁}
    (hε₁ : ε₁ ≫ σH = g ≫ ε)
    (hε₁s : ε₁.appTop sH = (cobordantStrictTransform σ s I).subschemeι.appTop s)
    {h : Y ⟶ W} {h' : Y ⟶ W'} (hh' : h' ≫ σ = h) (hh's : h'.appTop s = 1)
    {φ : (I.comap h).subscheme ⟶ Z} {hZ : Z ⟶ H} {hZ' : Z ⟶ H₁}
    (hφ : φ ≫ hZ = (I.comap h).subschemeMap I h (I.le_map_comap h) ≫ ε)
    (hZσ : hZ' ≫ σH = hZ) (hZs : hZ'.appTop sH = 1) :
    ∃ hI : (cobordantStrictTransform σ s I).comap h' = I.comap h,
      φ ≫ hZ' = (I.comap h).subschemeMap (cobordantStrictTransform σ s I) h'
        (Scheme.IdealSheafData.le_map_iff_comap_le.2 hI.le) ≫ ε₁ := by
  have hI : (cobordantStrictTransform σ s I).comap h' = I.comap h := by
    rw [comap_cobordantStrictTransform_aux σ s I h' hh's, hh']
  refine ⟨hI, ?_⟩
  set a := (I.comap h).subschemeMap (cobordantStrictTransform σ s I) h'
    (Scheme.IdealSheafData.le_map_iff_comap_le.2 hI.le)
  have haι : a ≫ (cobordantStrictTransform σ s I).subschemeι = (I.comap h).subschemeι ≫ h' :=
    Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _
  have hag : a ≫ g = (I.comap h).subschemeMap I h (I.le_map_comap h) := by
    rw [← cancel_mono I.subschemeι, Category.assoc, hg, ← Category.assoc, haι,
      Category.assoc, hh', Scheme.IdealSheafData.subschemeMap_subschemeι]
  have h1 : (φ ≫ hZ').appTop sH = 1 := by
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hZs, map_one]
  refine IsCobordantBlowup.hom_ext hσH (f₁ := φ ≫ hZ') (f₂ := a ≫ ε₁) ?_ ?_ ?_
  · rw [Category.assoc, Category.assoc, hZσ, hε₁, ← Category.assoc, hag, hφ]
  · have h2 : (a ≫ ε₁).appTop sH = 1 := by
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hε₁s, ← CommRingCat.comp_apply,
        ← Scheme.Hom.comp_appTop, haι, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hh's,
        map_one]
    rw [h1, h2]
  · intro O
    rw [h1]
    have h2 : ((1 : Γ((I.comap h).subscheme, ⊤)) |_ O) = 1 := map_one _
    rw [h2]
    exact one_mem _

end MMP

end
