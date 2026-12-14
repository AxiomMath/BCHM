module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Schemes separated over a separated base

A scheme `X` is separated when its morphism to the terminal scheme is. Since separated morphisms
are stable under composition, a scheme admitting a separated morphism `X ⟶ S` to a separated
scheme `S` is itself separated. As affine schemes are separated, this applies in particular to a
scheme separated over a field, `X ⟶ Spec k`.

## Main results

* `AlgebraicGeometry.Scheme.IsSeparated.of_hom`: if `s : X ⟶ S` is separated and `S` is
  separated, then `X` is separated.
-/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.IsSeparated

/-- A scheme admitting a separated morphism to a separated scheme is separated. -/
theorem of_hom {X S : Scheme.{u}} (s : X ⟶ S) [AlgebraicGeometry.IsSeparated s]
    [S.IsSeparated] : X.IsSeparated :=
  ⟨by
    rw [show Limits.terminal.from X = s ≫ Limits.terminal.from S from
      Limits.terminal.hom_ext _ _]
    infer_instance⟩

end AlgebraicGeometry.Scheme.IsSeparated
