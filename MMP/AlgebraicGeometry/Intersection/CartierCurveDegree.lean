module

public import MMP.AlgebraicGeometry.Intersection.CurveDegreeAdditive
public import MMP.AlgebraicGeometry.Intersection.OneCycles
public import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.BaseChange

/-!
# Degrees of Cartier divisors on curves, and morphisms of projective varieties

For a Cartier divisor `A` on a normal locally noetherian scheme `Y` and a Weil divisor `w` whose
divisorial sheaf is isomorphic to `𝒪_Y(A)`, the intersection number `A · C` with a proper curve
`C` is the degree `deg_C 𝒪_Y(w)`.

A morphism `f : X ⟶ Y` over a field `k` from a projective `k`-variety to a separated `k`-scheme
is projective, by cancellation of projective morphisms against the separated `Y ⟶ Spec k`.

## Main results

* `MMP.Mori.ProperCurve.intersectionNumber_ofCartier_eq_degreeOn`: `A · C = deg_C 𝒪_Y(w)` when
  `𝒪_Y(A) ≅ 𝒪_Y(w)`.
* `AlgebraicGeometry.IsProjectiveVariety.isProjective_of_comp_eq`: a `k`-morphism from a
  projective `k`-variety to a separated `k`-scheme is projective.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.ProperCurve

variable {k : Type u} [Field k] {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [QuasiCompact sY]
  [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]

/-- The intersection number of a Cartier divisor `A` with a proper curve `C` is the degree on `C`
of any Cartier Weil divisor `w` whose divisorial sheaf is isomorphic to `𝒪_Y(A)`. -/
theorem intersectionNumber_ofCartier_eq_degreeOn (C : ProperCurve sY) (A : Y.CartierDivisor)
    {w : Divisor Y} (hw : w.IsCartier) (e : MMP.CartierDivisor.sheaf A ≅ w.divisorialSheaf) :
    (C.cycle ℝ).intersectionNumber (KCartierDivisor.ofCartier ℝ A) =
      (w.degreeOn k sY C.ι C.dim_le hw : ℝ) := by
  haveI := hw.isInvertibleModule_divisorialSheaf
  rw [OneCycle.intersectionNumber_ofCartier, OneCycle.cartierDegree, OneCycle.degree_cycle]
  exact_mod_cast degreeOn_eq_of_iso k sY C.ι C.dim_le e

end MMP.Mori.ProperCurve

namespace AlgebraicGeometry.IsProjectiveVariety

/-- A morphism over `k` from a projective `k`-variety to a separated `k`-scheme is projective. -/
theorem isProjective_of_comp_eq {k : Type u} [Field k] {X Y : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} (hX : IsProjectiveVariety k sX)
    [IsSeparated sY] {f : X ⟶ Y} (hf : f ≫ sY = sX) : IsProjective f :=
  IsProjective.of_comp f sY (hf ▸ hX.isProjective.isProjective)

end AlgebraicGeometry.IsProjectiveVariety
