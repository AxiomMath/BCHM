module

public import MMP.Attr
public import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.Basic

/-!
# Projective morphisms

A morphism `π : X ⟶ U` of schemes is *projective* if there are a quasi-coherent `𝒪_U`-module `ℰ`
of finite type (a coherent module, over the noetherian bases of interest) and a closed immersion
`i : X ⟶ ℙ_U(ℰ) = Proj_U (Sym ℰ)` with `i ≫ p = π`, where `p : ℙ_U(ℰ) ⟶ U` is the structure
morphism of the projective bundle. A scheme `X` is *projective over `U`* when its structure
morphism `X ⟶ U` is projective.

## Main definitions

* `IsGrothendieckProjective`: the morphism `π : X ⟶ U` factors as a closed immersion into the
  projective bundle `ℙ_U(ℰ)` of a quasi-coherent `𝒪_U`-module `ℰ` of finite type, followed by the
  structure morphism.

## Implementation notes

`IsGrothendieckProjective` is a reducible alias of `AlgebraicGeometry.IsProjective`, whose
definition carries, besides `ℰ` quasi-coherent of finite type, the condition that every graded
piece of `Sym ℰ` is quasi-coherent, which is what the construction of `Proj_U (Sym ℰ)` uses; it
holds for every quasi-coherent `ℰ`, so it does not restrict the notion. This is the projectivity of
[Stacks, Tag 01W8] and EGA II 5.5.2, not the stronger H-projectivity
`AlgebraicGeometry.IsProjectiveMorphism` (a closed immersion into some `ℙⁿ_U`); the two agree
when `U` carries an ample invertible sheaf.

The notion is stated for arbitrary schemes: varieties over `ℂ` are a special case.

## References

* [Stacks, Tag 01W8]
* [EGA II, 5.5.2]
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace MMP

/-- A morphism `π : X ⟶ U` is projective: there are a quasi-coherent `𝒪_U`-module `ℰ` of finite
type and a closed immersion `i : X ⟶ ℙ_U(ℰ) = Proj_U (Sym ℰ)` with `i ≫ p = π`, where `p` is the
structure morphism of the projective bundle. A scheme `X` over `U` is projective over `U` when
`IsGrothendieckProjective (X ↘ U)` holds. -/
@[mmp "def_voc_projective_morphism"]
public abbrev IsGrothendieckProjective {X U : Scheme.{u}} (π : X ⟶ U) : Prop :=
  AlgebraicGeometry.IsProjective π

end MMP

end
