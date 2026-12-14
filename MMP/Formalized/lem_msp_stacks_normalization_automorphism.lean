module
public import Mathlib
public import MMP.Attr
public import MMP.Formalized.lem_msp_stacks_normalization_in_extension

/-!
# Automorphisms of a field extension act on the normalization

Let `Z` be an integral scheme with function field `K(Z)`, let `L` be a field extension of `K(Z)`
and let `g : Z^L ⟶ Z` be the normalization of `Z` in `L` (`Scheme.fromNormalizationIn Z L`).
Every automorphism `σ` of `L` over `K(Z)` lifts uniquely to an automorphism `σ̂` of `Z^L` over
`Z` whose pullback on rational functions is `σ`.

## Main results

* `Scheme.existsUnique_iso_fromNormalizationIn`: an automorphism `σ` of `L` over `K(Z)`
  induces a unique automorphism `σ̂` of `Z^L` with `σ̂ ≫ g = g` and `σ̂^* = σ` on `L`.

## Implementation notes

The scheme `Z^L` is the relative normalization of `Z` in `j : Spec L ⟶ Spec K(Z) ⟶ Z`, and the
canonical morphism `j.toNormalization : Spec L ⟶ Z^L` is the generic point of `Z^L`; it is through
this morphism that the function field of `Z^L` is identified with `L`. The condition
"`σ̂^* u = σ(u)` for every `u ∈ L`" is therefore stated as the commutativity
`j.toNormalization ≫ σ̂ = Spec σ ≫ j.toNormalization`.

The result is stated for an arbitrary integral scheme `Z` and an arbitrary field extension `L`
of `K(Z)`, with no normality or finiteness hypothesis: the automorphism is obtained from the
universal property of the relative normalization
(`AlgebraicGeometry.Scheme.Hom.normalizationDesc`) applied to `Spec σ ≫ j.toNormalization`, and
its uniqueness from `AlgebraicGeometry.Scheme.Hom.normalization.hom_ext`.

## References

* [Stacks Project, Tag 035H](https://stacks.math.columbia.edu/tag/035H)
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Scheme

/-- **Automorphisms of `L` over `K(Z)` act on the normalization of `Z` in `L`.** Let `Z` be an
integral scheme, `L` a field extension of `K(Z)` and `g : Z^L ⟶ Z` the normalization of `Z` in
`L`, the relative normalization of `j : Spec L ⟶ Spec K(Z) ⟶ Z`. For every automorphism `σ` of
`L` over `K(Z)` there is a unique automorphism `σ̂` of `Z^L` with `σ̂ ≫ g = g` and
`j.toNormalization ≫ σ̂ = Spec σ ≫ j.toNormalization`, i.e. `σ̂^* u = σ(u)` for `u ∈ L`. -/
@[mmp "lem_msp_stacks_normalization_automorphism"]
public theorem existsUnique_iso_fromNormalizationIn (Z : AlgebraicGeometry.Scheme.{u})
    [IsIntegral Z] (L : Type u) [Field L] [Algebra Z.functionField L]
    (σ : L ≃ₐ[Z.functionField] L) :
    ∃! σ' : (Spec.map (CommRingCat.ofHom (algebraMap Z.functionField L)) ≫
        Z.fromSpecStalk (genericPoint Z)).normalization ≅
        (Spec.map (CommRingCat.ofHom (algebraMap Z.functionField L)) ≫
        Z.fromSpecStalk (genericPoint Z)).normalization,
      σ'.hom ≫ fromNormalizationIn Z L = fromNormalizationIn Z L ∧
      (Spec.map (CommRingCat.ofHom (algebraMap Z.functionField L)) ≫
          Z.fromSpecStalk (genericPoint Z)).toNormalization ≫ σ'.hom =
        Spec.map (CommRingCat.ofHom (σ : L →+* L)) ≫
          (Spec.map (CommRingCat.ofHom (algebraMap Z.functionField L)) ≫
            Z.fromSpecStalk (genericPoint Z)).toNormalization := by
  set f := Spec.map (CommRingCat.ofHom (algebraMap Z.functionField L)) ≫
    Z.fromSpecStalk (genericPoint Z) with hf
  have hτ : ∀ τ : L ≃ₐ[Z.functionField] L,
      f = (Spec.map (CommRingCat.ofHom (τ : L →+* L)) ≫ f.toNormalization) ≫
        f.fromNormalization := by
    intro τ
    rw [Category.assoc, Scheme.Hom.toNormalization_fromNormalization, hf, ← Category.assoc,
      ← Spec.map_comp]
    congr 3
    ext x
    exact (τ.commutes x).symm
  have hinv : ∀ τ : L ≃ₐ[Z.functionField] L,
      Spec.map (CommRingCat.ofHom (τ.symm : L →+* L)) ≫
        Spec.map (CommRingCat.ofHom (τ : L →+* L)) = 𝟙 _ := by
    intro τ
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext x
    simp
  let e : f.normalization ≅ f.normalization :=
    { hom := f.normalizationDesc _ _ (hτ σ)
      inv := f.normalizationDesc _ _ (hτ σ.symm)
      hom_inv_id := by
        refine Scheme.Hom.normalization.hom_ext f _ _ f.fromNormalization ?_
          (by simp) (by simp)
        rw [← Category.assoc, Scheme.Hom.toNormalization_normalizationDesc, Category.assoc,
          Scheme.Hom.toNormalization_normalizationDesc, ← Category.assoc,
          Category.comp_id]
        convert Category.id_comp _
        simpa using hinv σ.symm
      inv_hom_id := by
        refine Scheme.Hom.normalization.hom_ext f _ _ f.fromNormalization ?_
          (by simp) (by simp)
        rw [← Category.assoc, Scheme.Hom.toNormalization_normalizationDesc, Category.assoc,
          Scheme.Hom.toNormalization_normalizationDesc, ← Category.assoc,
          Category.comp_id, hinv σ, Category.id_comp] }
  refine ⟨e, ⟨Scheme.Hom.normalizationDesc_comp (H := hτ σ),
    Scheme.Hom.toNormalization_normalizationDesc (H := hτ σ)⟩, fun e' ⟨h₁, h₂⟩ => ?_⟩
  ext1
  exact Scheme.Hom.normalization.hom_ext f _ _ f.fromNormalization
    (h₂.trans (Scheme.Hom.toNormalization_normalizationDesc (H := hτ σ)).symm) h₁
    (Scheme.Hom.normalizationDesc_comp (H := hτ σ))

end MMP.Scheme
