module

public import Mathlib
public import MMP.Attr

/-!
Derivations vanish along formally unramified maps, used for derivations of a stalk.
Used in `MMP/AlgebraicGeometry/Morphisms/Etale/StalkDerivationUnramified.lean`.
-/

@[expose] public section

namespace MMP.IdealSheafFlatDescent

universe u

open AlgebraicGeometry




theorem derivation_eq_zero_of_formallyUnramified
    {A B N : Type*} [CommRing A] [CommRing B] [Algebra A B] [Algebra.FormallyUnramified A B]
    [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]
    (D : Derivation A B N) : D = 0 := by
  ext b
  rw [← Derivation.liftKaehlerDifferential_comp_D D b]
  simp [Subsingleton.elim (KaehlerDifferential.D A B b) 0]

end MMP.IdealSheafFlatDescent
