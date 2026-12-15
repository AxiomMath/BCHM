module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Divisor.Basic
public import MMP.AlgebraicGeometry.Morphisms.ProjectiveEmbeddingProductBase
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
public import MMP.AlgebraicGeometry.Morphisms.SteinFactorization
public import MMP.AlgebraicGeometry.Morphisms.HProjective
public import MMP.AlgebraicGeometry.Variety.SmoothEmbedding

/-!
# Compactifying a projective morphism

Let `Ū` be a projective variety over a field `k`, `U` an open subscheme of `Ū`, `X` a normal
integral scheme and `π : X ⟶ U` a projective morphism. Then `π` extends to a projective morphism
`π̄ : X̄ ⟶ Ū` from a normal projective variety: there is an open immersion `j : X ⟶ X̄` with
`π̄ ∘ j = π` and `j(X) = π̄⁻¹(U)`.

The construction embeds `X` as a closed subscheme of `ℙᴹ × U` over `U` and lets `X̄` be the
normalization of `ℙᴹ × Ū` in `X` along the quasi-compact immersion `X ⟶ ℙᴹ × U ⟶ ℙᴹ × Ū`.
Over the open subscheme `ℙᴹ × U` this normalization is `X` itself, which gives `j(X) = π̄⁻¹(U)`.

## Main results

* `IsGrothendieckProjective.exists_normal_projective_compactification`: a projective morphism from
  a normal integral scheme to an open subscheme of a projective variety is the restriction, over
  that open subscheme, of a projective morphism from a normal projective variety.

## Implementation notes

The open subset `U ⊆ Ū` is given as an open immersion `ι : U ⟶ Ū`; then `π̄ ∘ j = π` reads
`j ≫ π̄ = π ≫ ι`, and `j(X) = π̄⁻¹(U)` reads `j.opensRange = π̄ ⁻¹ᵁ ι.opensRange`. The variety
`X̄` carries the structure morphism `π̄ ≫ sŪ`. Of `X` only integrality and normality are
assumed: `X` is then of finite type and separated over `k` through `π ≫ ι ≫ sŪ`, because `π`
is projective and `ι` is a quasi-compact open immersion into a noetherian scheme, so no
structure morphism of `X` is fixed. In [BCHM10] the base field is `ℂ`; here it is arbitrary.

## References

* [BCHM10] C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for
  varieties of log general type*, §2.4.
* [Stacks Project, Tag 0B45](https://stacks.math.columbia.edu/tag/0B45)
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace MMP

open CategoryTheory.Limits

section Aux

attribute [-instance] AlgebraicGeometry.IsVariety.toIsIntegral

/-- The normalization of `P` in a normal integral scheme `X` along a quasi-compact immersion
`e : X ⟶ P`, where `P ⟶ B` is H-projective and `B` is H-projective over a field, is normal
and H-projective over `B`, and contains `X` as an open subscheme. -/
private theorem normalization_isProjectiveMorphism_aux {k : Type u} [Field k]
    {X P B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (hB : IsProjectiveMorphism sB) (g : P ⟶ B)
    (hg : IsProjectiveMorphism g) (e : X ⟶ P) [IsImmersion e] [QuasiCompact e]
    [IsIntegral X] [IsNormal X] [IsLocallyNoetherian X] :
    IsOpenImmersion e.toNormalization ∧ IsNormal e.normalization ∧
      IsIntegral e.normalization ∧ IsProjectiveMorphism (e.fromNormalization ≫ g) ∧
      IsProjectiveMorphism (e.fromNormalization ≫ g ≫ sB) := by
  have : IsProper g := isProper_of_isProjectiveMorphism g hg
  have : IsProper sB := isProper_of_isProjectiveMorphism sB hB
  have hNagata : IsNagataScheme P := isNagataScheme_of_locallyOfFiniteType_over_field k (g ≫ sB)
  have hfin : IsFinite e.fromNormalization :=
    isFinite_fromNormalization_of_locallyOfFiniteType e hNagata
  have hcomp : ∀ V : X.Opens, IsCompact (V : Set X) → (irreducibleComponents V).Finite :=
    fun V hV => by
      have : IsNoetherian V :=
        { toIsLocallyNoetherian := inferInstance
          toCompactSpace := isCompact_iff_compactSpace.mp hV }
      exact finite_irreducibleComponents_of_isNoetherian
  have hproj : IsProjective (e.fromNormalization ≫ g ≫ sB) :=
    (Stacks.FiniteMorphismProjective.isProjective_of_isFinite e.fromNormalization).comp
      (hg.comp hB).isProjective
  have h2 : IsProjectiveMorphism (e.fromNormalization ≫ g ≫ sB) :=
    isProjectiveMorphism_of_isProjective _ (Stacks.Ample.unitModule (Spec (.of k)))
      (Stacks.Ample.isAmple_unitModule_of_isAffine (Spec (.of k))) hproj
  refine ⟨inferInstance, isNormal_normalization e hcomp, inferInstance,
    IsProjectiveMorphism.of_comp _ sB (by simpa using h2), h2⟩

/-- Normalizing along a closed immersion followed by an open immersion `e = i ≫ u` changes
nothing over the open: the square `X ⟶ X̃`, `X ⟶ P'`, `X̃ ⟶ P`, `P' ⟶ P` is a pull-back. -/
private theorem isPullback_toNormalization_aux {X P' P : Scheme.{u}} (i : X ⟶ P')
    [IsClosedImmersion i] (u : P' ⟶ P) [IsOpenImmersion u] [QuasiCompact (i ≫ u)]
    [QuasiSeparated (i ≫ u)] :
    IsPullback (i ≫ u).toNormalization i (i ≫ u).fromNormalization u := by
  set e := i ≫ u with he
  have hsnd : pullback.snd e u = pullback.fst e u ≫ i := by
    rw [← cancel_mono u, Category.assoc, ← he, pullback.condition]
  have : IsIntegralHom (pullback.snd e u) := by rw [hsnd]; infer_instance
  refine IsPullback.of_iso_pullback ⟨by rw [Scheme.Hom.toNormalization_fromNormalization]⟩
    (asIso (inv (pullback.fst e u) ≫ (pullback.snd e u).toNormalization ≫
      e.normalizationPullback u)) ?_ ?_
  · simp only [asIso_hom, Category.assoc]
    rw [IsIso.inv_comp_eq]
    exact Scheme.Hom.toNormalization_normalizationPullback_fst e u
  · simp only [asIso_hom, Category.assoc]
    rw [IsIso.inv_comp_eq, Scheme.Hom.normalizationPullback_snd,
      Scheme.Hom.toNormalization_fromNormalization, hsnd]

/-- An H-projective morphism `S ⟶ T` from a normal integral scheme extends over an open
immersion `T ⟶ T̄` into a projective variety to an H-projective morphism `S₀ ⟶ T̄` from a normal
integral scheme, with `S = S₀ ×_{T̄} T`. -/
private theorem exists_normal_projective_extension_aux {k : Type u} [Field k]
    {T Tbar : Scheme.{u}} (sTbar : Tbar ⟶ Spec (.of k))
    (hTbar : Mori.IsProjectiveVariety k sTbar) (ι : T ⟶ Tbar)
    [IsOpenImmersion ι] [QuasiCompact ι]
    {S : Scheme.{u}} [IsIntegral S] [IsLocallyNoetherian S] [IsNormal S]
    (f : S ⟶ T) (hf : IsProjectiveMorphism f) :
    ∃ (S₀ : Scheme.{u}) (_ : IsIntegral S₀) (_ : IsLocallyNoetherian S₀) (_ : IsNormal S₀)
      (f₀ : S₀ ⟶ Tbar) (j₀ : S ⟶ S₀) (_ : IsOpenImmersion j₀),
      Mori.IsProjectiveVariety k (f₀ ≫ sTbar) ∧
      IsProjectiveMorphism f₀ ∧ IsPullback j₀ f f₀ ι := by
  obtain ⟨N, i, hi, hif⟩ := hf
  have := hi
  have hTbarv := (Mori.isProjectiveVariety_iff k sTbar).1 hTbar
  have := hTbarv.1.toIsIntegral
  set π := projectiveSpaceOver N Tbar ↘ Tbar with hπ
  set u := pullback.fst π ι with hu
  set i' : S ⟶ pullback π ι := i ≫ (projectiveSpaceOverBaseChangeIso N ι).inv with hi'
  have hi'f : i' ≫ pullback.snd π ι = f := by
    rw [hi', Category.assoc, ← projectiveSpaceOverBaseChangeIso_hom_over N ι, Iso.inv_hom_id_assoc,
      hif]
  have : IsClosedImmersion i' := inferInstance
  have hπp : IsProjectiveMorphism π := ⟨N, 𝟙 _, inferInstance, Category.id_comp _⟩
  obtain ⟨hopen, hnorm, hint, hf₀, hs₀⟩ := normalization_isProjectiveMorphism_aux sTbar
    hTbarv.2 π hπp (i' ≫ u)
  have : IsProper ((i' ≫ u).fromNormalization ≫ π ≫ sTbar) :=
    isProper_of_isProjectiveMorphism _ hs₀
  have hv : AlgebraicGeometry.IsVariety k ((i' ≫ u).fromNormalization ≫ π ≫ sTbar) := { }
  have : IsLocallyNoetherian (i' ≫ u).normalization :=
    LocallyOfFiniteType.isLocallyNoetherian ((i' ≫ u).fromNormalization ≫ π ≫ sTbar)
  refine ⟨_, hint, inferInstance, hnorm, (i' ≫ u).fromNormalization ≫ π,
    (i' ≫ u).toNormalization, hopen, (Mori.isProjectiveVariety_iff _ _).mpr ⟨hv, hs₀⟩,
    hf₀, ?_⟩
  have h := (isPullback_toNormalization_aux i' u).paste_vert (IsPullback.of_hasPullback π ι)
  rwa [hi'f] at h

end Aux

/-- **Compactifying a projective morphism.** Let `sUbar : Ubar ⟶ Spec k` be a projective
variety, `ι : U ⟶ Ubar` an open immersion, `X` a normal integral scheme and `π : X ⟶ U` a
projective morphism. Then there are a normal scheme `Xbar`, a projective morphism
`πbar : Xbar ⟶ Ubar` making `Xbar` a projective variety over `k` through `πbar ≫ sUbar`, and
an open immersion `j : X ⟶ Xbar` with `j ≫ πbar = π ≫ ι` and `j(X) = πbar⁻¹(ι(U))`. -/
@[mmp "lem_bqp_compactify_morphism"]
public theorem IsGrothendieckProjective.exists_normal_projective_compactification
    {k : Type u} [Field k] {Ubar U X : Scheme.{u}} {sUbar : Ubar ⟶ Spec (.of k)}
    (hUbar : Mori.IsProjectiveVariety k sUbar) (ι : U ⟶ Ubar) [IsOpenImmersion ι]
    [IsIntegral X] [IsNormal X] {π : X ⟶ U} (hπ : IsGrothendieckProjective π) :
    ∃ (Xbar : Scheme.{u}) (πbar : Xbar ⟶ Ubar) (j : X ⟶ Xbar) (_ : IsOpenImmersion j),
      IsNormal Xbar ∧ Mori.IsProjectiveVariety k (πbar ≫ sUbar) ∧
      IsGrothendieckProjective πbar ∧ j ≫ πbar = π ≫ ι ∧
      j.opensRange = πbar ⁻¹ᵁ ι.opensRange := by
  obtain ⟨hVar, hPM⟩ := (Mori.isProjectiveVariety_iff k sUbar).1 hUbar
  have hVar' : AlgebraicGeometry.IsVariety k sUbar := hVar
  have : IsIntegral Ubar := hVar'.toIsIntegral
  have : IsLocallyNoetherian Ubar :=
    @LocallyOfFiniteType.isLocallyNoetherian _ _ sUbar hVar'.toLocallyOfFiniteType _
  have : CompactSpace Ubar :=
    @QuasiCompact.compactSpace_of_compactSpace _ _ sUbar hVar'.toQuasiCompact _
  have : IsNoetherian Ubar := ⟨⟩
  have : Nonempty U := ⟨π (Classical.arbitrary X)⟩
  have : IsIntegral U := isIntegral_of_isOpenImmersion ι
  have hUv : AlgebraicGeometry.IsVariety k (ι ≫ sUbar) := { }
  have hUq : Mori.IsQuasiProjectiveVariety k (ι ≫ sUbar) := by
    obtain ⟨n, i, hi, hio⟩ := hPM
    have : IsImmersion i := inferInstance
    refine (isQuasiProjectiveVariety_iff_isHQuasiProjective k _).2
      ⟨hUv, n, ι ≫ i, @IsImmersion.comp _ _ _ _ _ inferInstance inferInstance,
        inferInstance, by rw [Category.assoc, hio]⟩
  have hHP : IsProjectiveMorphism π :=
    isProjectiveMorphism_of_isGrothendieckProjective_of_isQuasiProjectiveVariety k _ hUq π hπ
  have : IsProper π := isProper_of_isProjectiveMorphism π hHP
  have : LocallyOfFiniteType (π ≫ ι ≫ sUbar) := inferInstance
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (π ≫ ι ≫ sUbar)
  obtain ⟨S₀, hint, hln, hnorm, f₀, j₀, hj₀, hvar, hproj, hpb⟩ :=
    exists_normal_projective_extension_aux sUbar hUbar ι π hHP
  refine ⟨S₀, f₀, j₀, hj₀, hnorm, hvar, IsProjectiveMorphism.isProjective hproj, hpb.w, ?_⟩
  have hr : Set.range j₀ = f₀ ⁻¹' Set.range ι := by
    rw [← Scheme.Pullback.range_fst f₀ ι, ← hpb.isoPullback_hom_fst]
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      (Scheme.Hom.surjective hpb.isoPullback.hom).range_eq, Set.image_univ]
  ext y
  have := congrArg (y ∈ ·) hr
  simpa using this

end MMP
