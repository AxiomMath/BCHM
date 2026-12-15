module
public import MMP.Attr
public import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.UniversalProperty

/-!
# The universal property of the normalization

Let `X` be a scheme whose quasi-compact opens have finitely many irreducible components (for
instance a noetherian scheme), and let `X.normalization hX : X.normalizationScheme hX ⟶ X` be its
normalization, the normalization of `X` in the disjoint union of the spectra of the residue fields
at the generic points of its irreducible components. A morphism `g : Y ⟶ X` from a normal scheme
`Y` such that every irreducible component of `Y` dominates an irreducible component of `X` factors
uniquely through the normalization.

## Main results

* `existsUnique_lift_normalization`: the unique factorization through the normalization.

## Implementation notes

* The normalization `AlgebraicGeometry.Scheme.normalization X hX` is defined when every
  quasi-compact open of `X` has finitely many irreducible components, and the statement takes a
  proof `hX` of this as an argument instead of assuming `X` noetherian. Every noetherian scheme,
  and more generally every locally noetherian scheme, satisfies it.
* "Every irreducible component of `Y` dominates an irreducible component of `X`" is stated as: the
  generic point of every irreducible component of `Y` is mapped to the generic point of an
  irreducible component of `X`. The two are equivalent since schemes are sober: the closure of the
  image of an irreducible component is the closure of the image of its generic point.

## References

* [Stacks Project, Tag 035Q](https://stacks.math.columbia.edu/tag/035Q)
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace MMP

/-- **Universal property of the normalization** (Stacks, Tag 035Q). Let `X` be a scheme whose
quasi-compact opens have finitely many irreducible components. A morphism `g : Y ⟶ X` from a
normal scheme carrying the generic points of the irreducible components of `Y` to generic points
of irreducible components of `X` factors uniquely through the normalization
`X.normalization hX : X.normalizationScheme hX ⟶ X`. -/
@[mmp "lem_tzn1_qt_normalization_universal"]
public theorem existsUnique_lift_normalization {X Y : Scheme.{u}}
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite)
    [IsNormal Y] (g : Y ⟶ X) (hg : ∀ η ∈ genericPoints Y, g η ∈ genericPoints X) :
    ∃! h : Y ⟶ X.normalizationScheme hX, h ≫ X.normalization hX = g :=
  Scheme.existsUnique_lift_normalization hX g fun η => hg η.1 η.2

end MMP
