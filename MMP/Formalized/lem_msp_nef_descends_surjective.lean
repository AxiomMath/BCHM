module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.Pullback
public import MMP.AlgebraicGeometry.Intersection.Nef
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforwardSections

/-!
# Nefness descends along proper surjective morphisms

Let `c : Y ⟶ Z` be a proper surjective morphism over a field `k`, with `Y` an integral normal
scheme of finite type over `k` and `Z` a normal scheme proper over `k`, and let `L` be a
`ℚ`-Cartier `ℚ`-divisor on `Z`. If the pull-back `c^*L` is nef, then `L` is nef: every closed
curve `C ⊆ Z` is the image of a closed curve `C₁ ⊆ Y` proper over `k`, and the projection
formula gives `(c^*L · C₁) = [k(C₁) : k(C)] (L · C)`.

## Main results

* `QDivisor.IsPullback.isNef_of_surjective`: if `c^*L` is nef, so is `L`.

## Implementation notes

The base is an arbitrary field `k`, with structure morphisms `sY : Y ⟶ Spec k` and
`sZ : Z ⟶ Spec k` satisfying `c ≫ sZ = sY`. The pull-back `c^*L` is represented by a `ℚ`-divisor
`B` with `L.IsPullback c hLB B`, which is unique when it exists. The hypothesis `hLB` of
`QDivisor.IsPullback`, that `c` maps no generic point of an irreducible component of `Y` into
`L.supp`, holds for every surjective `c` from an integral `Y`, since the generic point of `Y` maps
to the generic point of `Z`. Integrality of `Z` is not assumed: it follows from surjectivity of `c`
and normality of `Z`.

## References

* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KM98], Notation 0.4
-/

public section

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori

/-- **Nefness descends along a proper surjective morphism.** Let `c : Y ⟶ Z` be a proper
surjective `k`-morphism with `Y` integral and normal of finite type over `k` and `Z` normal and
proper over `k`, and let `L` be a `ℚ`-Cartier `ℚ`-divisor on `Z` with pull-back `B = c^*L`. If
`B` is nef, then `L` is nef. -/
@[mmp "lem_msp_nef_descends_surjective"]
public theorem QDivisor.IsPullback.isNef_of_surjective {k : Type} [Field k]
    {Y Z : Scheme.{0}} {sY : Y ⟶ Spec (.of k)} {sZ : Z ⟶ Spec (.of k)}
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [LocallyOfFiniteType sY] [QuasiCompact sY]
    [IsLocallyNoetherian Z] [IsNormal Z] [LocallyOfFiniteType sZ] [IsProper sZ]
    (c : Y ⟶ Z) (hc : c ≫ sZ = sY) [IsProper c] [Surjective c]
    {L : QDivisor Z} (hL : L.IsQCartier)
    {hLB : ∀ W : irreducibleComponents Y, c (componentGenericPoint Y W) ∉ L.supp}
    {B : QDivisor Y} (hB : L.IsPullback c hLB B) (hBn : B.IsNef k sY) :
    L.IsNef k sZ := by
  exact QDivisor.isNef_of_isPullback_of_surjective c hc hL hB hBn

end MMP.Mori
