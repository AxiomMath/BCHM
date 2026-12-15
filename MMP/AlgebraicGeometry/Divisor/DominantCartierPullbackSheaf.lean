module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.DivisorialPullback
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties

/-!
# The divisorial sheaf of the pull-back of a Cartier divisor

Let `f : Y ⟶ X` be a dominant morphism from a normal integral Noetherian scheme `Y` to a normal
Noetherian scheme `X`, and let `B` be a Cartier divisor on `X`. Since `f` is dominant, the generic
point of `Y` maps outside the support of `B`, so the pull-back `f^*B` is defined. The divisor
`f^*B` is Cartier, and the divisorial sheaf `𝒪_Y(f^*B)` is isomorphic to the pull-back `f^*𝒪_X(B)`
of the divisorial sheaf `𝒪_X(B)` of `B`.

## Main results

* `IsCartier.isCartier_pullback_and_nonempty_divisorialSheaf_pullback_iso`: for a dominant morphism
  `f : Y ⟶ X` and a Cartier divisor `B` on `X`, the pull-back `f^*B` is Cartier and
  `𝒪_Y(f^*B) ≅ f^*𝒪_X(B)`.

## Implementation notes

The schemes are quasi-compact, locally Noetherian and normal, with no base field, rather than
normal varieties over a field `k`: `Y` is moreover integral, while `X` need not be. The isomorphism
`𝒪_Y(f^*B) ≅ f^*𝒪_X(B)` of `𝒪_Y`-modules is stated as `Nonempty` of the type of isomorphisms
between `𝒪_Y(f^*B)` and `f^*𝒪_X(B)`.

## References

* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KollarMori], Notation 0.4(5)
* [R. Hartshorne, *Algebraic geometry*][Har77], II.6.13
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.Divisor

/-- **The pull-back of a Cartier divisor and its divisorial sheaf.** For a dominant morphism
`f : Y ⟶ X` from a normal integral Noetherian scheme to a normal Noetherian scheme and a Cartier
divisor `B` on `X`, the pull-back `f^*B` is a Cartier divisor on `Y` and
`𝒪_Y(f^*B) ≅ f^*𝒪_X(B)`. -/
@[mmp "lem_mov_pullback_divisorial_sheaf"]
public theorem IsCartier.isCartier_pullback_and_nonempty_divisorialSheaf_pullback_iso
    {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    (f : Y ⟶ X) [IsDominant f] {B : Divisor X} (hB : B.IsCartier) :
    (B.pullback hB (MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant f B)).IsCartier ∧
      Nonempty ((B.pullback hB
          (MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant f B)).divisorialSheaf ≅
        (Scheme.Modules.pullback f).obj B.divisorialSheaf) :=
  ⟨hB.isCartier_pullback f _, nonempty_divisorialSheaf_pullback_iso hB f _⟩

end MMP.Mori.Divisor
