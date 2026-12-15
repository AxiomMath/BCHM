module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.RootCover.Defs

/-!
# The root cover carries an action of `μ_b`

Let `X` be an integral scheme whose function field `k(X)` is a `k`-algebra, let `b : ℕ` and
`a ∈ k(X)`, and let `X̃` be the normalization of `X` in `L = k(X)[t]/(t^b - a)`. For
`g ∈ μ_b(k)` let `ĝ` be the automorphism of `X̃` over `X` induced by the automorphism `σ_g` of
`L` (`rootCoverAut`). The assignment `g ↦ ĝ` is multiplicative: `ĝ ∘ ĝ' = (g g')^`, so
`μ_b(k)` acts on `X̃` over `X`.

## Main results

* `rootCoverAut_mul`: `ĝ ∘ ĝ' = (g g')^` for `g, g' ∈ μ_b(k)`.

## Implementation notes

Composition of isomorphisms is written in diagrammatic order, so `ĝ ∘ ĝ'` (first `ĝ'`, then
`ĝ`) is `rootCoverAut k X b a g' ≪≫ rootCoverAut k X b a g`. Since `μ_b(k)` is commutative,
the order is immaterial for the truth of the statement.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry Polynomial

namespace MMP.Flips

/-- The automorphisms `ĝ` of the root cover compose like the roots of unity inducing them:
`ĝ ∘ ĝ' = (g g')^` for `g, g' ∈ μ_b(k)`. -/
@[mmp "lem_msp_root_cover_action"]
public theorem rootCoverAut_mul (k : Type*) [Field k] (X : Scheme.{u}) [IsIntegral X]
    [Algebra k X.functionField] (b : ℕ) (a : X.functionField) (g g' : rootsOfUnity b k) :
    rootCoverAut k X b a g' ≪≫ rootCoverAut k X b a g = rootCoverAut k X b a (g * g') := by
  refine Iso.ext ?_
  refine Scheme.Hom.normalization.hom_ext _ _ _ (Scheme.Hom.fromNormalization _) ?_
    (by dsimp only [Iso.trans_hom]; rw [Category.assoc]; dsimp only [rootCoverAut]
        rw [Scheme.Hom.normalizationDesc_comp, Scheme.Hom.normalizationDesc_comp])
    (by dsimp only [rootCoverAut]; rw [Scheme.Hom.normalizationDesc_comp])
  dsimp only [Iso.trans_hom]
  dsimp only [rootCoverAut]
  rw [← Category.assoc, Scheme.Hom.toNormalization_normalizationDesc, Category.assoc,
    Scheme.Hom.toNormalization_normalizationDesc, ← Category.assoc, ← Spec.map_comp]
  rw [Scheme.Hom.toNormalization_normalizationDesc]
  congr 2
  rw [mul_comm g g', map_mul]
  rfl

end MMP.Flips
