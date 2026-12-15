module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyDefs
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Intersection.QCartierCurveProjection
import MMP.AlgebraicGeometry.MMP.MinimalModel.NefWeakModelStep

/-!
# Pull-backs of `ℝ`-Cartier divisors along a composition of morphisms

Let `g : Z ⟶ Y` and `f : Y ⟶ X` be dominant morphisms of normal integral schemes, with `Z`
quasi-compact, and let `D` be an `ℝ`-Cartier divisor on `X` with pull-back `G = f^*D` on `Y`.
Then pulling back `D` along `g ≫ f` is the same as pulling back `G` along `g`:
`(f ∘ g)^*D = g^*(f^*D)`.

## Main results

* `Flips.IsRCartierPullback.comp_iff`: if `G` is a pull-back of `D` along `f`, then an
  `ℝ`-divisor `G'` on `Z` is a pull-back of `D` along `g ≫ f` if and only if it is a pull-back of
  `G` along `g`.

## Implementation notes

A pull-back of an `ℝ`-Cartier divisor is the relation `Flips.IsRCartierPullback f D G`, which
carries a presentation of `D` as a real combination of Cartier divisors; the pull-back is
unique when it exists. Given `G = f^*D`, the equality `(f ∘ g)^*D = g^*(f^*D)` is stated as the
equivalence of `IsRCartierPullback (g ≫ f) D G'` and `IsRCartierPullback g G G'`. In particular,
`g^*(f^*D)` is a pull-back of `D` along `g ≫ f`.
-/

open CategoryTheory AlgebraicGeometry MMP.Mori

universe u

namespace MMP.Flips

/-- **Pull-backs compose**: for dominant morphisms `g : Z ⟶ Y`, `f : Y ⟶ X` of normal integral
schemes with `Z` quasi-compact, and `G = f^*D` a pull-back of the `ℝ`-Cartier divisor `D`, an
`ℝ`-divisor `G'` on `Z` is `(g ≫ f)^*D` if and only if it is `g^*G`; that is,
`(f ∘ g)^*D = g^*(f^*D)`. -/
@[mmp "lem_nak_pullback_composition"]
public theorem IsRCartierPullback.comp_iff {X Y Z : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z] {f : Y ⟶ X}
    {g : Z ⟶ Y} [IsDominant f] [IsDominant g] {D : RDivisor X} {G : RDivisor Y}
    (h : IsRCartierPullback f D G) {G' : RDivisor Z} :
    IsRCartierPullback (g ≫ f) D G' ↔ IsRCartierPullback g G G' := by
  refine ⟨fun h' => ?_, IsRCartierPullback.comp h⟩
  have hc : IsCartierCombination G := by
    obtain ⟨m, r, L, L', hLc, -, hpb, rfl⟩ := h
    exact ⟨m, r, L', fun j => Divisor.IsPullback.isCartier (hpb j).2 (hLc j), rfl⟩
  obtain ⟨G'', hG'', -⟩ := existsUnique_isRCartierPullback g hc
  have h2 := IsRCartierPullback.comp h hG''
  obtain rfl := IsRCartierPullback.eq (g ≫ f) h' h2
  exact hG''

end MMP.Flips
