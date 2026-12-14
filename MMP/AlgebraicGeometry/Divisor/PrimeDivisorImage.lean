module

public import MMP.AlgebraicGeometry.Divisor.Principal

/-!
# The image of a prime divisor under a closed morphism

The support of a prime divisor `E` on a scheme `Y` is the closure of its generic point `η_E`.
A closed continuous map sends the closure of a set onto the closure of its image, so for a closed
morphism `f : Y ⟶ X` (for instance a proper one) the image `f(E)` is the irreducible closed
subset `closure {f η_E}` of `X`.

## Main results

* `MMP.Mori.PrimeDivisor.image_support_eq_closure`: `f(E) = closure {f η_E}` for a closed
  morphism `f`.
-/

public section

universe u

open AlgebraicGeometry

namespace MMP.Mori.PrimeDivisor

/-- The image of a prime divisor `E` under a closed morphism `f` is the closure of the image of
its generic point. -/
theorem image_support_eq_closure {X Y : Scheme.{u}} (E : PrimeDivisor Y) {f : Y ⟶ X}
    (hf : IsClosedMap f) : f '' E.support = closure {f E.genericPoint} := by
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure,
    ← hf.closure_image_eq_of_continuous f.continuous, Set.image_singleton]

end MMP.Mori.PrimeDivisor
