module
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleOfComp

/-!
# Relative ampleness over an intermediate base

Let `f : X ⟶ Z` and `g : Z ⟶ U` be morphisms of schemes and `L` a Cartier divisor on `X`. If
`L` is `(f ≫ g)`-ample, then `L` is `f`-ample.

## Main results

* `isRelativelyAmpleCartier_of_isRelativelyAmpleCartier_comp`: a Cartier divisor that is ample
  relative to `f ≫ g` is ample relative to `f`.

## Implementation notes

Stacks Lemma 29.38.10 assumes `f` quasi-compact, while
`isRelativelyAmpleCartier_of_isRelativelyAmpleCartier_comp` has no quasi-compactness hypothesis
on `f`. The definition of `IsRelativelyAmpleCartier` requires `X` to be a normal, compact,
locally Noetherian scheme, so every open subset of `X` is quasi-compact and `f` is automatically
quasi-compact.

## References

* [The Stacks project], Tag 01VG, Lemma 29.38.10
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-- **Relative ampleness over an intermediate base.** If a Cartier divisor `L` on `X` is
`(f ≫ g)`-ample for morphisms `f : X ⟶ Z` and `g : Z ⟶ U`, then `L` is `f`-ample. -/
@[mmp "lem_bfm_stacks_ample_factor"]
public theorem isRelativelyAmpleCartier_of_isRelativelyAmpleCartier_comp {X Z U : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] (f : X ⟶ Z) (g : Z ⟶ U)
    {L : Divisor X} (hL : IsRelativelyAmpleCartier (f ≫ g) L) :
    IsRelativelyAmpleCartier f L :=
  IsRelativelyAmpleCartier.of_comp f g hL

end MMP.Flips
