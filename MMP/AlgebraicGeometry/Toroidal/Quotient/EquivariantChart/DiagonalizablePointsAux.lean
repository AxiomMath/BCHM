module

public import Mathlib
public import MMP.Attr

/-!
The number of additive characters of a finite abelian group, used to show that a finite
diagonalizable group is the disjoint union of its points (`DiagonalizablePoints.lean`).
-/

@[expose] public section

namespace MMP.DiagonalizableGroupPoints

open Function



lemma card_addChar_eq {k N : Type*} [Field k] [AddCommGroup N]
    [Finite N] [HasEnoughRootsOfUnity k (AddMonoid.exponent N)] :
    Nat.card (AddChar N k) = Nat.card N := by
  have h : HasEnoughRootsOfUnity k (Monoid.exponent (Multiplicative N)) := by
    simpa [AddMonoid.exponent] using ‹HasEnoughRootsOfUnity k (AddMonoid.exponent N)›
  let E : (Multiplicative N →* k) ≃ (Multiplicative N →* kˣ) :=
    { toFun := MonoidHom.toHomUnits
      invFun := fun f => (Units.coeHom k).comp f
      left_inv := fun f => by ext x; simp
      right_inv := fun f => by ext x; simp }
  calc Nat.card (AddChar N k) = Nat.card (Multiplicative N →* k) :=
        Nat.card_congr AddChar.toMonoidHomEquiv
    _ = Nat.card (Multiplicative N →* kˣ) := Nat.card_congr E
    _ = Nat.card (Multiplicative N) := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity _ _
    _ = Nat.card N := Nat.card_congr Multiplicative.toAdd

end MMP.DiagonalizableGroupPoints
