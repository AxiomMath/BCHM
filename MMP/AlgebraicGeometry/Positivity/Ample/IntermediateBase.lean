module
public import MMP.AlgebraicGeometry.Positivity.Ample.CartierIntermediateBase

/-!
# Relative ampleness of `ℝ`-divisors over an intermediate base

For morphisms of schemes `f : X ⟶ Z` and `g : Z ⟶ U`, an `ℝ`-Cartier divisor
`A = ∑ r_j A_j` on `X`, with `r_j > 0` and each Cartier divisor `A_j` being `(f ≫ g)`-ample, is
`f`-ample: each `A_j` is `f`-ample, and `A` is a positive combination of them.

## Main results

* `IsRelativelyAmple.of_comp`: an `ℝ`-divisor which is `(f ≫ g)`-ample is `f`-ample.

## Implementation notes

No projectivity is assumed: `X` is only required to be a compact, locally Noetherian, normal
scheme, the setting in which `IsRelativelyAmple` is defined. Ampleness of a Cartier divisor
descends from `f ≫ g` to `f` whenever `f` is quasi-compact, which holds since `X` is
quasi-compact.

## References

* [Stacks: Tag 01VG](https://stacks.math.columbia.edu/tag/01VG)
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-- **Relative ampleness over an intermediate base.** If an `ℝ`-divisor `A` on `X` is
`(f ≫ g)`-ample for morphisms `f : X ⟶ Z` and `g : Z ⟶ U`, then `A` is `f`-ample. -/
@[mmp "lem_bfm_ample_intermediate"]
public theorem IsRelativelyAmple.of_comp {X Z U : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] (f : X ⟶ Z) (g : Z ⟶ U) {A : RDivisor X}
    (hA : IsRelativelyAmple (f ≫ g) A) : IsRelativelyAmple f A := by
  obtain ⟨m, r, L, hm, hr, hL, rfl⟩ := hA
  exact ⟨m, r, L, hm, hr, fun j => isRelativelyAmpleCartier_of_isRelativelyAmpleCartier_comp f g
    (hL j), rfl⟩

end MMP.Flips
