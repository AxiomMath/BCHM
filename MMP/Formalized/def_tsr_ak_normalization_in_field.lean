module
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Normalization
public import MMP.Attr

/-!
# The normalization of an integral scheme in a field extension of its function field

Let $B$ be an integral scheme with function field $K(B)$ and let $L$ be a field extension of
$K(B)$. The *normalization of $B$ in $L$* is the morphism $p : B^L \to B$, where
$B^L = \operatorname{Spec}_B \mathcal{A}_L$ is the relative spectrum of the sheaf
$\mathcal{A}_L \subseteq L$ of $\mathcal{O}_B$-algebras of elements of $L$ integral over
$\mathcal{O}_B$. Over an affine open $U = \operatorname{Spec} A$ of $B$ it is the spectrum of the
integral closure of $A$ in $L$.

This is the relative normalization `AlgebraicGeometry.Scheme.Hom.normalization` of $B$ in the
morphism $\operatorname{Spec} L \to \operatorname{Spec} K(B) \to B$.

## Main definitions

* `Scheme.fromNormalizationIn`: the normalization $B^L \to B$ of $B$ in $L$.

## Implementation notes

The definition is an abbreviation for `AlgebraicGeometry.Scheme.Hom.fromNormalization` of the
composite $\operatorname{Spec} L \to \operatorname{Spec} K(B) \to B$, so that the API of relative
normalization applies directly; for instance, its sections over an affine open are computed by
`AlgebraicGeometry.Scheme.Hom.normalizationObjIso`. The scheme $B^L$ is the source of this
morphism. Neither normality of $B$ nor finiteness of $L$ over $K(B)$ is needed for the
construction.

## References

* [Stacks Project, Tag 035H](https://stacks.math.columbia.edu/tag/035H)
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Scheme

/-- The *normalization of an integral scheme `B` in a field extension `L` of its function field*:
the morphism $B^L \to B$ from the relative spectrum of the sheaf of elements of `L` integral over
$\mathcal{O}_B$. It is the relative normalization of `B` in the composite
$\operatorname{Spec} L \to \operatorname{Spec} K(B) \to B$. -/
@[mmp "def_tsr_ak_normalization_in_field"]
public noncomputable abbrev fromNormalizationIn (B : AlgebraicGeometry.Scheme.{u}) [IsIntegral B]
    (L : Type u) [Field L] [Algebra B.functionField L] :
    (Spec.map (CommRingCat.ofHom (algebraMap B.functionField L)) ≫
      B.fromSpecStalk (genericPoint B)).normalization ⟶ B :=
  (Spec.map (CommRingCat.ofHom (algebraMap B.functionField L)) ≫
    B.fromSpecStalk (genericPoint B)).fromNormalization

end MMP.Scheme
