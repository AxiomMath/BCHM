module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.Composition

/-!
# Composition of projective morphisms

Let `f : X ⟶ Y` and `g : Y ⟶ S` be projective morphisms of schemes, where `S` is quasi-compact
and quasi-separated. Then `f ≫ g` is projective.

## Main results

* `isProjective_comp`: the composite of projective morphisms over a quasi-compact quasi-separated
  base is projective.

## Implementation notes

Projectivity is `AlgebraicGeometry.IsProjective`: `f : X ⟶ S` is projective if it factors as a
closed immersion into `ℙ(ℰ)` followed by the structure morphism, for some quasi-coherent
`𝒪_S`-module `ℰ` of finite type. Quasi-compactness and quasi-separatedness of `S` are the
instances `CompactSpace S` and `QuasiSeparatedSpace S`.

## References

* [Stacks Project, Tag 0C4P](https://stacks.math.columbia.edu/tag/0C4P)
-/

universe u

open AlgebraicGeometry CategoryTheory

namespace MMP

/-- **Composition of projective morphisms.** If `f : X ⟶ Y` and `g : Y ⟶ S` are projective and
`S` is quasi-compact and quasi-separated, then `f ≫ g` is projective. -/
@[mmp "lem_bfd_stacks_projective_composition"]
public theorem isProjective_comp {X Y S : Scheme.{u}} [CompactSpace S] [QuasiSeparatedSpace S]
    {f : X ⟶ Y} {g : Y ⟶ S} (hf : IsProjective f) (hg : IsProjective g) :
    IsProjective (f ≫ g) :=
  hf.comp hg

end MMP
