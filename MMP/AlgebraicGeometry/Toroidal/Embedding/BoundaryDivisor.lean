module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.PreimageDivisor

/-!
# The boundary divisor of an open subset

Let `X` be a scheme and `U ⊆ X` an open subset. The *boundary* `D_U` of `U` in `X` is the reduced
divisor on `X` that is the sum of those irreducible components of the closed complement `X ∖ U`
that are prime divisors of `X`, each with coefficient one.

## Main definitions

* `Mori.boundaryDivisor`: the boundary divisor `D_U` of an open subset `U` of `X`.

## Implementation notes

In [KKMS73] the boundary is defined for an open subset of a normal variety. The divisor can be
formed without assuming that `X` is normal or that `X` is a variety, so `Mori.boundaryDivisor` is
defined for an open subset of an arbitrary scheme. It is an abbreviation for
`Mori.preimageDivisor (𝟙 X) U.compl`, the divisorial part of the preimage of `X ∖ U` under the
identity morphism.

## References

* [G. Kempf, F. Knudsen, D. Mumford, B. Saint-Donat, *Toroidal Embeddings I*][KKMS73]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace MMP.Mori

/-- The *boundary* `D_U` of an open subset `U` of a scheme `X`: the reduced divisor on `X` that is
the sum of the irreducible components of `X ∖ U` that are prime divisors of `X`, each with
coefficient one. -/
@[mmp "def_tsr_sing_boundary"]
public noncomputable abbrev boundaryDivisor {X : Scheme.{u}} (U : X.Opens) : Divisor X :=
  preimageDivisor (𝟙 X) U.compl

end MMP.Mori

end
