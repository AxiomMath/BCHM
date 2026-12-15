module
public import MMP.Attr
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.NormalizationPurelyInseparable
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ProperGlobalSections

/-!
# Geometric integrality of proper normal schemes with constant global functions

Let `k` be a perfect field and `f : X ⟶ Spec k` a proper morphism from a normal scheme such that
the natural map `k → Γ(X, 𝒪_X)` is an isomorphism. Then for every field extension `L / k` the
base change `X ×_{Spec k} Spec L` is integral.

Since `k` is perfect and `X` is normal, `X` is geometrically normal over `k`. For a proper
geometrically normal scheme over `k`, the equality `Γ(X, 𝒪_X) = k` is equivalent to geometric
integrality, so every base change to a field is integral.

## Main results

* `AlgebraicGeometry.isIntegral_pullback_of_isIso_globalSections`: the statement above.

## Implementation notes

The natural map `k → Γ(X, 𝒪_X)` is `(Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop`, and the base
change is `pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L)))`. The source assumes `X`
integral; this is not needed as a hypothesis, since it is the case `L = k` of the conclusion.

## References

* [Stacks Project, Tag 038O](https://stacks.math.columbia.edu/tag/038O)
* [Stacks Project, Tag 0FD3](https://stacks.math.columbia.edu/tag/0FD3)
-/

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

/-- Let `k` be a perfect field and `f : X ⟶ Spec k` proper with `X` normal and `k → Γ(X, 𝒪_X)` an
isomorphism. Then `X ×_{Spec k} Spec L` is integral for every field extension `L / k`. -/
@[mmp "lem_bfd_stacks_geometrically_integral"]
public theorem isIntegral_pullback_of_isIso_globalSections {k : Type u} [Field k]
    [PerfectField k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] [IsNormal X]
    [IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)] (L : Type u) [Field L] [Algebra k L] :
    IsIntegral (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L)))) := by
  have h := (isIso_globalSections_tfae_geometricallyConnected_irreducible_integral k f
    (isGeometricallyNormal_of_isNormal_of_perfectField k f)).out 1 4
  have hGI : GeometricallyIntegral f := h.mp ‹_›
  exact hGI.geometrically_isIntegral _ _ _ (IsPullback.of_hasPullback _ _)

end AlgebraicGeometry
