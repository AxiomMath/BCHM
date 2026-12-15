module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.RootCover.RootFieldAction

/-!
# The root cover of a klt-trivial fibration

Let `f : (X, B) → Y` be a klt-trivial fibration (`Flips.IsKltTrivialFibration`) over a field `k`
with normalized data `(b, φ, D)` (`Flips.IsNormalizedData`). Let `L = k(X)[t]/(t^b - φ)`, let
`ψ ∈ L` be the class of `t`, and for `g` in the group `μ_b(k)` of `b`-th roots of unity of `k` let
`σ_g` be the `k(X)`-algebra automorphism of `L` with `σ_g(ψ) = g ψ` (`Flips.rootFieldAction`). The
*root cover* of `f` is the normalization `π : X̃ → X` of `X` in `L`, together with
`f̃ = f ∘ π : X̃ → Y` and the action of `μ_b(k)` on `X̃` over `X` by the automorphisms `ĝ` induced
by the `σ_g`, so that `ĝ^* u = σ_g(u)` for `u ∈ L`; in particular `ĝ^* ψ = g ψ`.

## Main definitions

* `Flips.rootCoverAut`: for an integral scheme `X`, `a ∈ k(X)` and `g ∈ μ_b(k)`, the automorphism
  `ĝ` of the normalization `X̃` of `X` in `k(X)[t]/(t^b - a)` induced by `σ_g`.

## Implementation notes

The normalization of `X` in `L` is the relative normalization
`AlgebraicGeometry.Scheme.Hom.normalization` of the morphism `j : Spec L ⟶ Spec k(X) ⟶ X`, the
composite of `Spec` of the algebra map with `AlgebraicGeometry.Scheme.fromSpecStalk` at the
generic point of `X`; the morphism `π` is `AlgebraicGeometry.Scheme.Hom.fromNormalization` of `j`
and `f̃` is the composite `π ≫ f`, so neither gets a separate name. The relative normalization
exists for any `k(X)`-algebra `L`, so the construction does not need `L` to be a field.

The automorphism `ĝ` is obtained from the universal property of the relative normalization
(`AlgebraicGeometry.Scheme.Hom.normalizationDesc`) applied to `Spec σ_g ≫ ι`, with inverse the one
obtained from `σ_g⁻¹`, where `ι : Spec L ⟶ X̃` is `AlgebraicGeometry.Scheme.Hom.toNormalization`
of `j`. The morphism `ι` is the generic point of `X̃`, through which its rational functions are
identified with `L`, so the condition `ĝ^* u = σ_g(u)` for `u ∈ L` is the equation
`ι ≫ ĝ = Spec σ_g ≫ ι` (`AlgebraicGeometry.Scheme.Hom.toNormalization_normalizationDesc`), and `ĝ`
lies over `X` by `AlgebraicGeometry.Scheme.Hom.normalizationDesc_comp`.

The construction only uses the integral scheme `X`, a `k`-algebra structure on its function field,
`b` and an element `a` of `k(X)`, so it is made in that generality. For the fibration, with
structure morphism `sX : X ⟶ Spec k`, one takes the `k`-algebra structure
`Mori.functionFieldAlgebra sX` and `a` the image of `φ` under
`Mori.rationalFunctionsEquivFunctionField X`. The construction in [Ambro2004] is over `ℂ`; here `k`
is an arbitrary field and `μ_b(k)` is `rootsOfUnity b k`.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry Polynomial

namespace MMP.Flips

/-- For a field `k`, an integral scheme `X` whose function field `k(X)` is a `k`-algebra, `b : ℕ`,
`a ∈ k(X)` and `g ∈ μ_b(k) = rootsOfUnity b k`, the automorphism `ĝ` over `X` of the relative
normalization `X̃` of `j : Spec L ⟶ Spec k(X) ⟶ X`, where `L = k(X)[t]/(t^b - a)`, induced by the
`k(X)`-algebra automorphism `σ_g = rootFieldAction k b a g` of `L`. Writing `π : X̃ ⟶ X` and
`ι : Spec L ⟶ X̃` for `AlgebraicGeometry.Scheme.Hom.fromNormalization` and
`AlgebraicGeometry.Scheme.Hom.toNormalization` of `j`, it is characterized by `ĝ ≫ π = π` and
`ι ≫ ĝ = Spec σ_g ≫ ι`, i.e. `ĝ^* u = σ_g(u)` for `u ∈ L`. -/
@[mmp "def_msp_root_cover"]
public noncomputable def rootCoverAut (k : Type*) [Field k] (X : Scheme.{u}) [IsIntegral X]
    [Algebra k X.functionField] (b : ℕ) (a : X.functionField) (g : rootsOfUnity b k) :
    (Spec.map (CommRingCat.ofHom
        (algebraMap X.functionField (AdjoinRoot (Polynomial.X ^ b - C a)))) ≫
      X.fromSpecStalk (genericPoint X)).normalization ≅
    (Spec.map (CommRingCat.ofHom
        (algebraMap X.functionField (AdjoinRoot (Polynomial.X ^ b - C a)))) ≫
      X.fromSpecStalk (genericPoint X)).normalization :=
  have hτ : ∀ τ : AdjoinRoot (Polynomial.X ^ b - C a) ≃ₐ[X.functionField]
      AdjoinRoot (Polynomial.X ^ b - C a),
      Spec.map (CommRingCat.ofHom
          (algebraMap X.functionField (AdjoinRoot (Polynomial.X ^ b - C a)))) ≫
        X.fromSpecStalk (genericPoint X) =
      (Spec.map (CommRingCat.ofHom (τ : AdjoinRoot (Polynomial.X ^ b - C a) →+* _)) ≫
        (Spec.map (CommRingCat.ofHom
          (algebraMap X.functionField (AdjoinRoot (Polynomial.X ^ b - C a)))) ≫
          X.fromSpecStalk (genericPoint X)).toNormalization) ≫
      (Spec.map (CommRingCat.ofHom
          (algebraMap X.functionField (AdjoinRoot (Polynomial.X ^ b - C a)))) ≫
          X.fromSpecStalk (genericPoint X)).fromNormalization := fun τ => by
    rw [Category.assoc, Scheme.Hom.toNormalization_fromNormalization, ← Category.assoc,
      ← Spec.map_comp]
    congr 3
    ext x
    exact (τ.commutes x).symm
  have hinv : ∀ τ : AdjoinRoot (Polynomial.X ^ b - C a) ≃ₐ[X.functionField]
      AdjoinRoot (Polynomial.X ^ b - C a),
      Spec.map (CommRingCat.ofHom (τ.symm : AdjoinRoot (Polynomial.X ^ b - C a) →+* _)) ≫
        Spec.map (CommRingCat.ofHom (τ : AdjoinRoot (Polynomial.X ^ b - C a) →+* _)) = 𝟙 _ :=
    fun τ => by
      rw [← Spec.map_comp, ← Spec.map_id]
      congr 1
      exact CommRingCat.hom_ext (RingHom.ext fun x => by simp)
  { hom := Scheme.Hom.normalizationDesc _ _ _ (hτ (rootFieldAction k b a g))
    inv := Scheme.Hom.normalizationDesc _ _ _ (hτ (rootFieldAction k b a g).symm)
    hom_inv_id := by
      refine Scheme.Hom.normalization.hom_ext _ _ _ (Scheme.Hom.fromNormalization _) ?_
        (by rw [Category.assoc, Scheme.Hom.normalizationDesc_comp,
          Scheme.Hom.normalizationDesc_comp]) (Category.id_comp _)
      rw [← Category.assoc, Scheme.Hom.toNormalization_normalizationDesc, Category.assoc,
        Scheme.Hom.toNormalization_normalizationDesc, ← Category.assoc, Category.comp_id]
      convert Category.id_comp _
      simpa using hinv (rootFieldAction k b a g).symm
    inv_hom_id := by
      refine Scheme.Hom.normalization.hom_ext _ _ _ (Scheme.Hom.fromNormalization _) ?_
        (by rw [Category.assoc, Scheme.Hom.normalizationDesc_comp,
          Scheme.Hom.normalizationDesc_comp]) (Category.id_comp _)
      rw [← Category.assoc, Scheme.Hom.toNormalization_normalizationDesc, Category.assoc,
        Scheme.Hom.toNormalization_normalizationDesc, ← Category.assoc, Category.comp_id,
        hinv, Category.id_comp] }

end MMP.Flips
