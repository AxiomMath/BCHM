module

public import MMP.Attr
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.BaseChange

/-!
# Base change of relative differentials

For morphisms of schemes $f : X \to S$ and $g : S' \to S$, write $X' = X \times_S S'$ for the fibre
product, with projections $p : X' \to X$ and $f' : X' \to S'$. The commutative square
$f \circ p = g \circ f'$ induces a canonical morphism of sheaves of $\mathcal{O}_{X'}$-modules
$p^*\Omega_{X/S} \to \Omega_{X'/S'}$, the unique one sending the universal differential of a local
section of $\mathcal{O}_X$ to the universal differential of its pull-back. This morphism is an
isomorphism.

## Main results

* `isIso_relativeDifferentialsMap_pullback`: the canonical morphism
  $p^*\Omega_{X/S} \to \Omega_{X'/S'}$ is an isomorphism.

## Implementation notes

The sheaf $\Omega_{X/S}$ is `AlgebraicGeometry.Scheme.Hom.relativeDifferentials f`, and the
canonical morphism of a commutative square is
`AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap`. The fibre product is
`CategoryTheory.Limits.pullback f g`; the statement is the specialization to this chosen fibre
product of `AlgebraicGeometry.Scheme.Hom.isIso_relativeDifferentialsMap_of_isPullback`, which
holds for an arbitrary cartesian square.

## References

* [Stacks Project, Tag 01V0](https://stacks.math.columbia.edu/tag/01V0)
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MMP.Scheme

/-- **Base change of relative differentials.** For morphisms of schemes `f : X ⟶ S` and
`g : S' ⟶ S`, the canonical morphism $(\mathrm{pr}_1)^*\Omega_{X/S} \to \Omega_{X \times_S S'/S'}$,
where $\mathrm{pr}_1 : X \times_S S' \to X$ is the first projection `pullback.fst f g`, is an
isomorphism. -/
@[mmp "lem_bfd_stacks_differentials_base_change"]
public theorem isIso_relativeDifferentialsMap_pullback {X S S' : AlgebraicGeometry.Scheme.{u}}
    (f : X ⟶ S) (g : S' ⟶ S) :
    IsIso (Scheme.Hom.relativeDifferentialsMap (pullback.fst f g) f (pullback.snd f g) g
      pullback.condition) :=
  Scheme.Hom.isIso_relativeDifferentialsMap_of_isPullback _ _ _ _ (IsPullback.of_hasPullback f g)

end MMP.Scheme
