module
public import MMP.AlgebraicGeometry.Divisor.ExceptionalNullDivisor

/-!
# Two definitions of the degree of a Cartier divisor on a curve

Let `X` be a normal scheme, quasi-compact over a field `k` (for instance a normal projective
variety), `L` a Cartier divisor on `X` and `C ⊆ X` a proper irreducible curve. The intersection
number `L · C = deg_{C̃} ν^* 𝒪_X(L)`, computed on a normalization `ν : C̃ ⟶ C`
(`Flips.IsCartierIntersectionNumber`), agrees with the intersection number
`(L · C) = χ(C, 𝒪_X(L)|_C) - χ(C, 𝒪_C)` (`Mori.QDivisor.intersectionNumber` of the `ℚ`-divisor of
`L`), which is the number entering nefness `Mori.QDivisor.IsNef`.

## Main results

* `Flips.isCartierIntersectionNumber_iff_eq_intersectionNumber`: `d` is `L · C` if and only if
  `d = (L · C)`.

## Implementation notes

`L · C` is a relation `Flips.IsCartierIntersectionNumber k sX C L hL d`, since it is defined
through a choice of normalization; the comparison is therefore stated as an equivalence, which
says both that `L · C` is well defined and that its value is `(L · C)`. For a Cartier divisor the
Cartier index is one, so `(L · C)` is the integer `χ(C, i^* 𝒪_X(L)) - χ(C, 𝒪_C)` along the
closed immersion `i : C ⟶ X`, viewed in `ℚ`.

## References

* [J. Kollár et al., *Flips and abundance for algebraic threefolds*][KollarFlips], 2.11.2
* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KollarMori], Notation 0.4
-/

universe u

open CategoryTheory AlgebraicGeometry

attribute [-instance] AlgebraicGeometry.IsVariety.toIsIntegral

namespace MMP.Flips

open MMP.Mori

variable (k : Type u) [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [QuasiCompact sX]
  [IsLocallyNoetherian X] [IsNormal X]

/-- **The two curve degrees agree.** For a Cartier divisor `L` on a normal scheme `X`,
quasi-compact over `k`, and a proper irreducible curve `C ⊆ X`, an integer `d` is the
intersection number `L · C = deg_{C̃} ν^* 𝒪_X(L)` computed on a normalization of `C` if and only
if it equals the intersection number `(L · C) = χ(C, 𝒪_X(L)|_C) - χ(C, 𝒪_C)`. -/
@[mmp "lem_vlm_curve_degree_dictionary"]
public theorem isCartierIntersectionNumber_iff_eq_intersectionNumber (C : ProperCurve sX)
    (L : Divisor X) (hL : L.IsCartier) (d : ℤ) :
    IsCartierIntersectionNumber k sX C L hL d ↔
      (d : ℚ) = (Divisor.toQDivisor L).intersectionNumber k sX C.ι C.dim_le
        (QDivisor.isQCartier_toQDivisor hL) := by
  rw [QDivisor.intersectionNumber_toQDivisor k sX C.ι C.dim_le L hL, Int.cast_inj]
  refine ⟨fun h => h.eq_degreeOn, fun h => ?_⟩
  obtain ⟨d', hd'⟩ := exists_isCartierIntersectionNumber (k := k) C L hL
  rwa [h, ← hd'.eq_degreeOn]

end MMP.Flips
