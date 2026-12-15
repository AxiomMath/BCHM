module
public import MMP.AlgebraicGeometry.Divisor.Arithmetic
public import MMP.AlgebraicGeometry.Divisor.RestrictAlongDominant

/-!
# Restriction of divisors commutes with round-down

Let `f : X ⟶ Y` be a dominant morphism of schemes, with `X` irreducible and Noetherian, and let `D`
be a divisor on `Y` with coefficients in a floor ring `R` (for instance an `ℝ`-divisor). Write
`f^♮ G` for the restriction `restrictAlong f G` of a divisor `G` on `Y`. For a prime divisor `Q` of
`X`, let `Z` be the closure of the image under `f` of the generic point of `Q`. The coefficient of
`f^♮ G` at `Q` is the coefficient of `G` at `Z` when `Z` is a prime divisor of `Y`, and `0`
otherwise. Since `⌊m · 0⌋ = 0`, comparing coefficients gives `f^♮ ⌊m D⌋ = ⌊m f^♮ D⌋` for every
integer `m`.

## Main results

* `DivisorWithCoeffs.restrictAlong_roundDown_smul`: `f^♮ ⌊m D⌋ = ⌊m f^♮ D⌋`.

## Implementation notes

In [BCHM] the morphism is the inclusion `j : X_η ⟶ X` of the generic fibre of a projective morphism
`π : X ⟶ U` of normal complex varieties, and `D` is an `ℝ`-divisor on `X`.
`restrictAlong_roundDown_smul` allows any dominant morphism `f` from an irreducible Noetherian
scheme and any ordered floor ring `R` of coefficients; taking `f = π.fiberι (genericPoint U)` and
`R = ℝ` gives `j^♮ ⌊m D⌋ = ⌊m j^♮ D⌋`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace MMP.Mori.DivisorWithCoeffs

/-- Restriction along a dominant morphism commutes with round-down: `f^♮ ⌊m D⌋ = ⌊m f^♮ D⌋` for
every integer `m`. -/
@[mmp "lem_bpr_generic_fibre_round_down"]
public theorem restrictAlong_roundDown_smul {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R]
    [FloorRing R] {X Y : Scheme.{u}} [NoetherianSpace X] [IrreducibleSpace X] (f : X ⟶ Y)
    [IsDominant f] (D : DivisorWithCoeffs R Y) (m : ℤ) :
    restrictAlong f (roundDown ((m : R) • D)) = roundDown ((m : R) • restrictAlong f D) := by
  classical
  ext Q
  rw [coeff_roundDown]
  simp only [restrictAlong, coeff, Finsupp.ofSupportFinite_coe, Finsupp.smul_apply]
  split_ifs with h
  · have := coeff_roundDown ((m : R) • D) (AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ h)
    simp only [coeff] at this
    rw [this]; rfl
  · simp

end MMP.Mori.DivisorWithCoeffs
