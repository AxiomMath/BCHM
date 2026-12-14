module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Normalization.IntegralScheme

/-!
# The normalization of a scheme is integral

Let $X$ be a scheme every quasi-compact open of which has finitely many irreducible components,
for instance a noetherian scheme. Its normalization $\nu : X^\nu \to X$ is the relative
normalization of $X$ in $\coprod_\eta \operatorname{Spec} \kappa(\eta)$, the coproduct over the
generic points $\eta$ of the irreducible components of $X$. Then $\nu$ is an integral morphism.

## Main results

* `isIntegralHom_normalization`: the normalization `AlgebraicGeometry.Scheme.normalization` of
  `X` is an integral morphism.

## Implementation notes

The normalization is `AlgebraicGeometry.Scheme.normalization X hX`, where `hX` says that every
quasi-compact open of `X` has finitely many irreducible components. This hypothesis holds when
`X` is noetherian.

## References

* [Stacks Project, Tag 035Q](https://stacks.math.columbia.edu/tag/035Q)
-/

@[expose] public section

universe u

open AlgebraicGeometry

namespace MMP

/-- The normalization of a scheme `X` whose quasi-compact opens have finitely many irreducible
components (for instance a noetherian scheme) is an integral morphism. -/
@[mmp "lem_tzn1_qt_normalization_integral"]
public theorem isIntegralHom_normalization (X : Scheme.{u})
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite) :
    IsIntegralHom (X.normalization hX) :=
  inferInstance

end MMP

end
