module
public import MMP.AlgebraicGeometry.Divisor.ExceptionalNullDivisor

/-!
# The two degrees of a Cartier divisor along a curve agree

Let `X` be a normal scheme over a field `k` and `C ⊆ X` a proper curve. For a Cartier divisor `L`
on `X` there are two degrees of `L` along `C`: the intersection number
`L · C = deg_{C̃} ν^* 𝒪_X(L)` of [KollarFlips], computed on a normalization `ν : C̃ ⟶ C`
(`Flips.IsCartierIntersectionNumber`), and the degree of [KollarMori]
`deg_C 𝒪_X(L) = χ(C, 𝒪_X(L)|_C) - χ(C, 𝒪_C)` (`Mori.Divisor.degreeOn`). They agree: an integer `d`
is the intersection number `L · C` if and only if `d = deg_C 𝒪_X(L)`.

## Main results

* `Flips.isCartierIntersectionNumber_iff_eq_degreeOn`: `L · C = d ↔ d = deg_C 𝒪_X(L)`.

## Implementation notes

Both references assume `X` is a normal projective variety over `k`. The statement keeps only
the hypotheses under which the two sides are defined: `X` is locally Noetherian and normal (so that
divisors and the Cartier condition make sense) and quasi-compact over `k` (so that `𝒪_X(L)` is
invertible). The curve is a `Mori.ProperCurve`, an integral closed curve of `X` proper over `k`,
which every integral closed curve of a projective `X` is.

Since `L · C` is a relation between `L`, `C` and an integer, the equality `L · C = deg_C 𝒪_X(L)`
is stated as an equivalence: it contains both that `deg_C 𝒪_X(L)` is an intersection number of
`L` and `C`, and that every intersection number of `L` and `C` is `deg_C 𝒪_X(L)`.

## References

* [J. Kollár et al., *Flips and abundance for algebraic threefolds*][KollarFlips], 2.11.2
* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KollarMori], Notation 0.4
-/

open CategoryTheory AlgebraicGeometry MMP.Mori

universe u

namespace MMP.Flips

/-- **The two curve degrees agree.** For a Cartier divisor `L` on a normal scheme `X` over `k`
and a proper curve `C ⊆ X`, an integer `d` is the intersection number `L · C` (computed on a
normalization of `C`) if and only if it is the degree `deg_C 𝒪_X(L)` along `C`. -/
@[mmp "lem_nud_curve_degree_bridge"]
public theorem isCartierIntersectionNumber_iff_eq_degreeOn {k : Type u} [Field k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [QuasiCompact sX] [IsLocallyNoetherian X]
    [IsNormal X] (C : ProperCurve sX) (L : Divisor X) (hL : L.IsCartier) (d : ℤ) :
    IsCartierIntersectionNumber k sX C L hL d ↔ d = L.degreeOn k sX C.ι C.dim_le hL := by
  refine ⟨fun h => h.eq_degreeOn, fun h => ?_⟩
  obtain ⟨d', hd'⟩ := exists_isCartierIntersectionNumber (k := k) C L hL
  have := hd'.eq_degreeOn
  rw [h, ← this]
  exact hd'

end MMP.Flips
