module
public import MMP.Attr
public import StacksFrontier.AlgebraicGeometry.Blowup.ReesAlgebra.BlowUp

/-!
# The blow-up of a scheme along a closed subscheme, as an `X`-scheme

Let `X` be a scheme and `Z ⊆ X` a closed subscheme with quasi-coherent ideal sheaf `I`. The
*blow-up* of `X` along `Z` (or of `I`) is the relative projective spectrum
`π : B_I X = Proj_X (⨁_{n ≥ 0} Iⁿ) ⟶ X` of the Rees algebra of `I`, regarded as a scheme over `X`.

## Main definitions

* `AlgebraicGeometry.Scheme.IdealSheafData.blowUpOver`: the blow-up `π : B_I X ⟶ X` as an object
  of `Over X`.

## Implementation notes

Closed subschemes of `X` are recorded by their ideal sheaves,
`AlgebraicGeometry.Scheme.IdealSheafData`. The underlying scheme `B_I X` and the morphism `π` are
`AlgebraicGeometry.blowUp I` and `AlgebraicGeometry.blowUpToBase I`, the relative `Proj` of the
Rees algebra `AlgebraicGeometry.reesSituation I`; this file only packages them as an `X`-scheme. No
Noetherian hypothesis is needed for the construction. The blow-up `B_p X` at a closed point `p` is
the case where `I` is the vanishing ideal of the reduced point `{p}`.

## References

* [J. Kollár, *Lectures on resolution of singularities*][kollar2007]
-/

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- The *blow-up* of `X` along the closed subscheme with ideal sheaf `I`, as an `X`-scheme: the
structure morphism `π : B_I X = Proj_X (⨁_{n ≥ 0} Iⁿ) ⟶ X`. -/
@[mmp "def_kr2a_blowup_closed_subscheme"]
public noncomputable abbrev blowUpOver {X : Scheme.{u}} (I : X.IdealSheafData) : Over X :=
  Over.mk (blowUpToBase I)

end AlgebraicGeometry.Scheme.IdealSheafData
