module
public import MMP.AlgebraicGeometry.Singularities.DivisorOver

/-!
# The centre of a divisor is the unique dominated point

Let `X` be a variety over a field `k` and `(V, g, F)` a divisor over `X`, with valuation
`ν = ord_F` of `k(X)`, valuation ring `𝒪_ν` and maximal ideal `𝔪_ν`. Then `g(η_F)` is the only
point `x ∈ X` whose local ring is dominated by `𝒪_ν`, that is, with `𝒪_{X,x} ⊆ 𝒪_ν` and
`𝔪_{X,x} = 𝔪_ν ∩ 𝒪_{X,x}`.

The point `g(η_F)` is dominated because `g` induces the local homomorphism
`𝒪_{X,g(η_F)} → 𝒪_{V,η_F} = 𝒪_ν`, compatible with the identification of function fields; it is
the only such point by the valuative criterion of separatedness.

## Main results

* `DivisorOver.dominates_iff_eq_map_genericPoint`: the local ring of `x ∈ X` is dominated by
  the valuation ring of `ν` if and only if `x = g(η_F)`.

## Implementation notes

* [BCHM] works over `ℂ` with `X` normal and `g` proper. Neither normality of `X` nor properness
  of `g` is used, so the statement is for an arbitrary variety over a field `k` and a divisor
  `(V, g, F)` over `X` with `g` birational but not necessarily proper.
* Domination of `𝒪_{X,x}` is written out as `ν ≤ 1` on `𝒪_{X,x}` and `ν < 1` on `𝔪_{X,x}`. Given
  the first condition, the second is equivalent to `𝔪_{X,x} = 𝔪_ν ∩ 𝒪_{X,x}`, since `ν = 1` on
  the units of `𝒪_{X,x}`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.10
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.DivisorOver

/-- **The centre of a divisor is the unique dominated point.** Let `X` be a variety over `k` and
`D = (V, g, F)` a divisor over `X`, with valuation `ν = ord_F` of `k(X)`. Then the local ring
`𝒪_{X,x}` of a point `x ∈ X` is dominated by the valuation ring of `ν` (`ν ≤ 1` on `𝒪_{X,x}` and
`ν < 1` on its maximal ideal) if and only if `x = g(η_F)`. -/
@[mmp "lem_bcv_scaling_centre_point"]
public theorem dominates_iff_eq_map_genericPoint {X : Scheme.{u}} {k : Type u} [Field k]
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] (hX : IsVariety k sX) (D : DivisorOver k sX) (x : X) :
    ((∀ a : X.presheaf.stalk x, D.valuation (algebraMap _ X.functionField a) ≤ 1) ∧
      ∀ a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x),
        D.valuation (algebraMap _ X.functionField a) < 1) ↔
      x = D.f D.E.genericPoint := by
  haveI := hX.toIsSeparated
  constructor
  · rintro ⟨h1, h2⟩
    exact MMP.Positivity.DivisorOver.eq_of_dominates sX D.valuation h1 h2
      (MMP.Positivity.DivisorOver.valuation_algebraMap_le_one D _ rfl)
      (MMP.Positivity.DivisorOver.valuation_algebraMap_lt_one D _ rfl)
  · rintro rfl
    exact ⟨MMP.Positivity.DivisorOver.valuation_algebraMap_le_one D _ rfl,
      MMP.Positivity.DivisorOver.valuation_algebraMap_lt_one D _ rfl⟩

end MMP.Mori.DivisorOver
