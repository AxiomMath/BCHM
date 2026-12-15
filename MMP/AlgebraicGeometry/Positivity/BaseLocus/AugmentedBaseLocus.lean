module
public import MMP.AlgebraicGeometry.Positivity.BaseLocus.StableBaseLocus
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree

/-!
# The augmented base locus of an `ℝ`-divisor over a base

Let `π : X ⟶ U` be a morphism from a normal variety `X` and `D` an `ℝ`-divisor on `X`. The
*augmented base locus* of `D` over `U` is the closed subset
`𝐁₊(D/U) = ⋂_A 𝐁((D - A)/U) ⊆ X`,
the intersection of the stable base loci of `D - A` over `U`, where `A` runs over the
`ℝ`-Cartier divisors on `X` which are ample over `U`.

## Main definitions

* `Mori.RDivisor.augmentedBaseLocusOver`: the augmented base locus `𝐁₊(D/U)`.

## Implementation notes

The stable base locus `𝐁(D/U)` is `Mori.RDivisor.stableBaseLocusOver`, valued in the complete
lattice `TopologicalSpace.Closeds X`, and `𝐁₊(D/U)` is an infimum in `TopologicalSpace.Closeds X`,
which is the intersection of the underlying closed sets. Ampleness over `U` of an `ℝ`-divisor `A`
is `Flips.IsRelativelyAmple π A`: `A` is a positive real combination of `π`-ample Cartier divisors,
and any such combination is `ℝ`-Cartier. If no `ℝ`-divisor on `X` is ample over `U`, then
`𝐁₊(D/U) = X`; when `π` is projective, ample divisors over `U` exist.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, Definition 3.5.1][BCHM]
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace MMP.Mori

namespace RDivisor

variable {X U : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

/-- The *augmented base locus* `𝐁₊(D/U)` of an `ℝ`-divisor `D` on `X` over `U` along
`π : X ⟶ U`: the intersection of the stable base loci `𝐁((D - A)/U)` over all `ℝ`-Cartier
divisors `A` on `X` which are ample over `U`. -/
@[expose, mmp "def_voc_augmented_base_locus"]
public noncomputable def augmentedBaseLocusOver (π : X ⟶ U) (D : RDivisor X) : Closeds X :=
  ⨅ (A : RDivisor X) (_ : MMP.Flips.IsRelativelyAmple π A), stableBaseLocusOver π (D - A)

/-- The augmented base locus lies in the stable base locus of `D - A` for every `A` ample over
`U`. -/
public theorem augmentedBaseLocusOver_le_stableBaseLocusOver {π : X ⟶ U} {D A : RDivisor X}
    (hA : MMP.Flips.IsRelativelyAmple π A) :
    augmentedBaseLocusOver π D ≤ stableBaseLocusOver π (D - A) :=
  iInf₂_le A hA

/-- A closed set lies in the augmented base locus iff it lies in the stable base locus of `D - A`
for every `A` ample over `U`. -/
public theorem le_augmentedBaseLocusOver_iff {π : X ⟶ U} {D : RDivisor X} {Z : Closeds X} :
    Z ≤ augmentedBaseLocusOver π D ↔
      ∀ A : RDivisor X, MMP.Flips.IsRelativelyAmple π A → Z ≤ stableBaseLocusOver π (D - A) :=
  le_iInf₂_iff

end RDivisor

end MMP.Mori
