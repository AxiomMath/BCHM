module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Intersection.OneCycles
public import MMP.AlgebraicGeometry.Intersection.EulerPolynomialTopPart

/-!
# Intersection numbers are additive over top-dimensional components

Let `X` be proper over a field `k`, let `W ⊆ X` be a closed subscheme with `dim W ≤ d` and let
`L₁, …, L_d` be invertible sheaves on `X`. If `W₁, …, W_s` are the irreducible components of `W`
of dimension exactly `d`, with the reduced structure, `η_j` the generic point of `W_j` and
`ℓ_j = length 𝒪_{W,η_j}`, then `(L₁ ⋯ L_d · W) = ∑_j ℓ_j (L₁ ⋯ L_d · W_j)`; an empty sum is `0`.

## Main results

* `Mori.sheafIntersectionNumber_eq_finsum_dimComponents`: the intersection number of `L₁, …, L_d`
  with `W` is the sum, over the `d`-dimensional components `W_j` of `W`, of the generic length of
  `W` along `W_j` times the intersection number with `W_j`.

## Implementation notes

The closed subscheme `W` is a closed immersion `i : W ⟶ X`, and the intersection number is
`Mori.sheafIntersectionNumber`. The components are indexed by the type
`AlgebraicGeometry.DimIntegralSubscheme (i_* 𝒪_W) d` of integral closed subschemes of `X` of
dimension exactly `d` contained in the support of `i_* 𝒪_W`; the support of `i_* 𝒪_W` is `W`. As
`dim W ≤ d`, the integral closed subschemes of `X` of dimension `d` contained in `W` are exactly
the irreducible components of `W` of dimension `d`, with the reduced structure. The multiplicity
`Stacks.Chow.sheafMultiplicity (i_* 𝒪_W) η_j` is the length of `(i_* 𝒪_W)_{η_j} = 𝒪_{W,η_j}` over
`𝒪_{X,η_j}`. Since `𝒪_{X,η_j} → 𝒪_{W,η_j}` is surjective, the length of `𝒪_{W,η_j}` over
`𝒪_{X,η_j}` equals the length of `𝒪_{W,η_j}` over `𝒪_{W,η_j}`. Arbitrary invertible sheaves
`L₁, …, L_d` take the place of the Cartier divisors `D₁, …, D_d` of [KollarMori] 1.36; a Cartier
divisor `D` enters as `CartierDivisor.sheaf D`.

## References

* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KollarMori], 1.36
* [Stacks Project, Tag 0BEN](https://stacks.math.columbia.edu/tag/0BEN)
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

/-- **Intersection numbers are additive over the top-dimensional components, weighted by generic
lengths** (Kollár–Mori 1.36). For `X` proper over `k`, a closed subscheme `i : W ⟶ X` with
`dim W ≤ d` and invertible sheaves `L₁, …, L_d` on `X`,
`(L₁ ⋯ L_d · W) = ∑_j ℓ_j (L₁ ⋯ L_d · W_j)`, the sum over the integral closed subschemes `W_j`
of `X` of dimension `d` lying in `W`, with `ℓ_j` the length of `𝒪_W` at the generic point of
`W_j`. -/
@[mmp "lem_mmp_foundation_km_intersection_generic_lengths"]
public theorem sheafIntersectionNumber_eq_finsum_dimComponents (k : Type u) [Field k]
    {X W : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] (i : W ⟶ X) [IsClosedImmersion i]
    (d : ℕ) (hd : topologicalKrullDim W ≤ d) (L : Fin d → X.Modules)
    [∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L j)] :
    sheafIntersectionNumber k f i d hd L =
      ∑ᶠ V : DimIntegralSubscheme
          ((Scheme.Modules.pushforward i).obj (SheafOfModules.unit W.ringCatSheaf)) d,
        Stacks.Chow.sheafMultiplicity
            ((Scheme.Modules.pushforward i).obj (SheafOfModules.unit W.ringCatSheaf))
            V.genericPt *
          sheafIntersectionNumber k f V.1.subschemeι d V.2.2.2.le L := by
  simp only [Snapper.sheafIntersectionNumber_eq_intersectionNumber]
  exact intersectionNumber_eq_sum_dimComponents k f i d hd L

end MMP.Mori
