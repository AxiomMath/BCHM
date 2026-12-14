module

public import MMP.Attr
public import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.TotalQuotient

/-!
# The sheaf of meromorphic functions on a scheme

Let `X` be a scheme. For an open `U ⊆ X`, let `S(U) ⊆ Γ(U, 𝒪_X)` be the multiplicative set of
sections whose germ at every point `x ∈ U` is a non-zero-divisor of `𝒪_{X,x}`. The sheaf of
(total quotient rings of) rational functions, or meromorphic functions, `𝓜_X` is the
sheafification of the presheaf of rings `U ↦ S(U)⁻¹ Γ(U, 𝒪_X)`. The localisation maps
`Γ(U, 𝒪_X) → S(U)⁻¹ Γ(U, 𝒪_X)` make it a sheaf of `𝒪_X`-algebras. `𝓜_X^*` is its subsheaf of
units.

## Main definitions

* `meromorphicFunctionSheaf X`: the sheaf `𝓜_X` together with its structure morphism `𝒪_X ⟶ 𝓜_X`,
  as an object of `Under X.sheaf`.

## Implementation notes

A sheaf of commutative `𝒪_X`-algebras is an object of `Under X.sheaf`, the category of sheaves
of commutative rings under `𝒪_X`. The presheaf `U ↦ S(U)⁻¹ Γ(U, 𝒪_X)` is
`TopCat.Presheaf.totalQuotientPresheaf`, the localisation of `𝒪_X` at the sections whose germs
are non-zero-divisors in every stalk. Its sheafification is
`AlgebraicGeometry.Scheme.totalQuotientSheaf`, with structure morphism
`AlgebraicGeometry.Scheme.toTotalQuotientSheaf`; these are definitionally
`(meromorphicFunctionSheaf X).right` and `(meromorphicFunctionSheaf X).hom`. The sheaf of units
`𝓜_X^*` is `Intersection.Scheme.totalQuotientSheafUnits X`, which is definitionally
`Intersection.TopCat.Sheaf.units (meromorphicFunctionSheaf X).right`.

## References

* R. Lazarsfeld, *Positivity in Algebraic Geometry I: Classical Setting: Line Bundles and Linear
  Series*, Ergebnisse der Mathematik und ihrer Grenzgebiete 48, Springer-Verlag, Berlin, 2004,
  Section 1.1.A.
* The Stacks Project, *Meromorphic functions and sections*,
  [Tag 01X1](https://stacks.math.columbia.edu/tag/01X1).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace MMP.Intersection.Scheme

/-- The sheaf `𝓜_X` of meromorphic functions on a scheme `X`, regarded as a sheaf of
`𝒪_X`-algebras. It is the sheafification of `U ↦ S(U)⁻¹ Γ(U, 𝒪_X)`, where `S(U)` is the set of
sections whose germ at every point of `U` is a non-zero-divisor of the stalk. The structure
morphism `𝒪_X ⟶ 𝓜_X` is induced by the localisation maps. The underlying sheaf of rings is
`(meromorphicFunctionSheaf X).right = X.totalQuotientSheaf`. -/
@[mmp "def_p01a_meromorphic_function_sheaf"]
public abbrev meromorphicFunctionSheaf (X : AlgebraicGeometry.Scheme.{u}) : Under X.sheaf :=
  Under.mk X.toTotalQuotientSheaf

end MMP.Intersection.Scheme

end
