module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.Basic

/-!
# The divisorial part of a preimage

Let `f : X ⟶ B` be a morphism of schemes and `Z ⊆ B` a closed subset. The *divisorial part*
`f⁻¹(Z)_red` of the preimage `f⁻¹(Z)` is the reduced divisor on `X` whose prime components, each
with coefficient one, are the irreducible components of `f⁻¹(Z)` of codimension one in `X`.

## Main definitions

* `Mori.preimageDivisor f Z`: the divisorial part `f⁻¹(Z)_red` of `f⁻¹(Z)`.

## Implementation notes

A prime divisor `E` of `X` is a component of `f⁻¹(Z)` when `E.support` is a maximal irreducible
subset of `f⁻¹(Z)`, and `preimageDivisor f Z` is the `finsum` of `Finsupp.single E 1` over the
prime divisors `E` of `X` that are components of `f⁻¹(Z)`. When `X` is noetherian, `f⁻¹(Z)` has
finitely many irreducible components, so `preimageDivisor f Z` is a finite sum. When infinitely
many prime divisors of `X` are components of `f⁻¹(Z)`, `preimageDivisor f Z` is `0`, since a
`finsum` with infinitely many nonzero terms is `0`.

Kempf, Knudsen, Mumford and Saint-Donat [KKMS73] define `f⁻¹(Z)_red` for a morphism of varieties
`f : X ⟶ B` with `X` normal. `preimageDivisor f Z` is defined for every morphism of schemes
`f : X ⟶ B` and every closed subset `Z ⊆ B`, with no hypothesis on `X` or `B`.

## References

* [G. Kempf, F. Knudsen, D. Mumford, B. Saint-Donat, *Toroidal Embeddings I*][KKMS73]
-/

@[expose] public section

open AlgebraicGeometry TopologicalSpace

universe u

namespace MMP.Mori

/-- The *divisorial part* `f⁻¹(Z)_red` of the preimage of a closed subset `Z ⊆ B` under a morphism
`f : X ⟶ B`: the reduced divisor on `X` whose prime components, each with coefficient one, are the
irreducible components of `f⁻¹(Z)` of codimension one in `X`. If infinitely many prime divisors of
`X` are components of `f⁻¹(Z)`, then `preimageDivisor f Z = 0`. -/
@[mmp "def_tsr_tor_preimage_divisor"]
public noncomputable def preimageDivisor {X B : Scheme.{u}} (f : X ⟶ B) (Z : Closeds B) :
    Divisor X :=
  ∑ᶠ (E : PrimeDivisor X)
    (_ : Maximal (fun W : Set X => IsIrreducible W ∧ W ⊆ f.base ⁻¹' (Z : Set B)) E.support),
    Finsupp.single E 1

end MMP.Mori

end
