module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.CompleteIntersection.SectionZeroScheme

/-!
# Smooth complete-intersection sequences

Let `f : X ⟶ S` be a morphism of schemes, `L` an invertible `𝒪_X`-module and `s = (s₁, …, s_r)` a
sequence of global sections of `L`. The sequence is a *smooth complete-intersection sequence* if
every zero scheme `W_j(s)`, `0 ≤ j ≤ r`, of its first `j` members is a smooth integral scheme over
`S`, and for `0 ≤ j < r` the restriction of `s_{j+1}` to `W_j(s)` is not zero.

## Main definitions

* `IsSmoothCISequence`: `s` is a smooth complete-intersection sequence for `L` over `S`.

## Implementation notes

The sequence is `s : Fin r → Γ(L, ⊤)`, indexed from `0`, so `s_{j+1}` is `s j`, and `W_j(s)` is
the closed subscheme `(sectionZeroScheme L s j).subscheme`, with its closed immersion `subschemeι`
into `X`.

The condition that `s_{j+1}` restricts to zero on the closed subscheme `W` with ideal sheaf `I` is
that `s_{j+1}` is a section of `I · L`; since `L` is locally free of rank one, this says exactly
that the ideal sheaf of the zero scheme `Z(s_{j+1})` (`AlgebraicGeometry.zeroScheme`) is contained
in `I`. The nonvanishing condition is therefore stated as
`¬ zeroScheme X L (s j) ≤ sectionZeroScheme L s j`, equivalently `W_{j+1}(s) ≠ W_j(s)`.

The definition is stated for any morphism `f : X ⟶ S` and any invertible module `L`. The classical
case is `S = Spec ℂ`, `X` a normal projective variety and `L = 𝒪_X(H)` for a Cartier divisor `H`;
neither the base field nor these hypotheses on `X` enter the definition.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*](https://arxiv.org/abs/math/0610203)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace MMP.Intersection

/-- A sequence `s = (s₀, …, s_{r-1})` of global sections of an invertible `𝒪_X`-module `L` is a
*smooth complete-intersection sequence* over `S` (via `f : X ⟶ S`) if every zero scheme
`W_j(s)`, `0 ≤ j ≤ r`, is integral and smooth over `S`, and for `j < r` the section `s j` does not
vanish identically on `W_j(s)`, i.e. the ideal sheaf of its zero scheme is not contained in that of
`W_j(s)`. -/
@[mmp "def_nud_ci_sequence"]
public structure IsSmoothCISequence {X S : Scheme.{u}} (f : X ⟶ S) (L : X.Modules)
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] {r : ℕ}
    (s : Fin r → Γ(L, ⊤)) : Prop where
  /-- Each `W_j(s)`, `j ≤ r`, is an integral scheme. -/
  isIntegral : ∀ j ≤ r, IsIntegral (sectionZeroScheme L s j).subscheme
  /-- Each `W_j(s)`, `j ≤ r`, is smooth over `S`. -/
  smooth : ∀ j ≤ r, Smooth ((sectionZeroScheme L s j).subschemeι ≫ f)
  /-- For `j < r`, the restriction of `s j` to `W_j(s)` is not zero. -/
  not_zeroScheme_le : ∀ j : Fin r, ¬ zeroScheme X L (s j) ≤ sectionZeroScheme L s j

end MMP.Intersection

end
