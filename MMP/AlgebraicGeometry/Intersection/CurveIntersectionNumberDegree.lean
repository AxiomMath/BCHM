module
public import MMP.AlgebraicGeometry.Intersection.OneCycles

/-!
# The intersection number with a curve is the degree

Let `X` be a proper scheme over a field `k`, `C ⊆ X` a closed subscheme of dimension at most one
and `L` an invertible sheaf on `X` (for instance `𝒪_X(D)` for a Cartier divisor `D`). The
intersection number `(L · C) = χ(C, 𝒪_C) - χ(C, 𝒪_C(-L))` of [KollarMori], Notation 1.33–1.34,
agrees with the degree `deg_C L = χ(C, L|_C) - χ(C, 𝒪_C)` of [KollarMori], Notation 0.4.

## Main results

* `Mori.sheafIntersectionNumber_one_eq_degreeOn`: `(L · C) = deg_C L`.

## Implementation notes

The statement is made for an arbitrary invertible sheaf `L` on `X`; the case of a Cartier divisor
`D` on `X` is `L = CartierDivisor.sheaf D`, which is invertible by
`Mori.isInvertible_cartierSheaf`. The curve is only required to have dimension at most one.

## References

* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KollarMori], 0.4, 1.33–1.34
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

/-- **The intersection number with a curve is the degree.** For a proper `k`-scheme `X`, a closed
subscheme `i : C ⟶ X` of dimension at most one and an invertible sheaf `L` on `X`, the
intersection number `(L · C)` equals the degree `deg_C L`. -/
@[mmp "lem_km1b_intersection_number_curve_agrees"]
public theorem sheafIntersectionNumber_one_eq_degreeOn (k : Type u) [Field k] {X C : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] (i : C ⟶ X) [IsClosedImmersion i]
    (hdim : topologicalKrullDim C ≤ 1) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] :
    sheafIntersectionNumber k f i 1 hdim (fun _ => L) = degreeOn k f i hdim L :=
  (Snapper.sheafIntersectionNumber_eq_intersectionNumber k f i 1 hdim _).trans
    (AlgebraicGeometry.intersectionNumber_one_eq_invertibleCurveDegree k f i hdim L)

end MMP.Mori
