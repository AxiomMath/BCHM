module

public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Etale.StandardEtale

/-!
# Adjoining a root of a separable monic polynomial is étale

Let `R` be a commutative ring and `f ∈ R[X]` a monic polynomial which is separable, i.e. `f` and
its derivative `f'` generate the unit ideal. Then `R[X]/(f)` is an étale `R`-algebra: it is the
standard étale algebra `(R[X]/(f))[1/g]` with `g = 1`. It is also a free `R`-module of rank
`deg f`, hence finite.

The main example is the Kummer polynomial `X ^ d - u` for a unit `u` of `R` and `d` invertible in
`R`: it is monic, and separable since `X · d X^{d-1} = d (X ^ d - u) + d u` with `d u` a unit.
So `R[X]/(X ^ d - u)` is finite étale over `R`.

## Main results

* `Polynomial.Monic.etale_adjoinRoot`: `AdjoinRoot f` is étale over `R` for `f` monic and
  separable.
* `Polynomial.monic_X_pow_sub_C_of_isUnit_natCast`: `X ^ d - C a` is monic when `d` is invertible.
* `AdjoinRoot.etale_X_pow_sub_C`: `R[X]/(X ^ d - u)` is étale over `R` for a unit `u` and `d`
  invertible. Finiteness is `Polynomial.Monic.finite_adjoinRoot` applied to
  `Polynomial.monic_X_pow_sub_C_of_isUnit_natCast`.
-/

public section

open Polynomial

namespace Polynomial

variable {R : Type*}

/-- For a monic separable polynomial `f`, the algebra `R[X]/(f)` is étale over `R`. It is the
standard étale algebra of the pair `(f, 1)`. -/
theorem Monic.etale_adjoinRoot [CommRing R] {f : R[X]} (hf : f.Monic) (hs : f.Separable) :
    Algebra.Etale R (AdjoinRoot f) := by
  obtain ⟨p, q, h⟩ := hs
  let P : StandardEtalePair R := ⟨f, hf, 1, q, p, 0, by rw [pow_zero, ← h]; ring⟩
  have : Submonoid.powers (AdjoinRoot.mk P.f P.g) ≤ IsUnit.submonoid _ := by simp [P]
  exact .of_equiv <| P.equivAwayAdjoinRoot.trans
    ((IsLocalization.atUnits _ _ this).restrictScalars R).symm

/-- If `d` is invertible in `R` then `X ^ d - C a` is monic: either `d ≠ 0`, or `d = 0` and `R`
is the zero ring. -/
theorem monic_X_pow_sub_C_of_isUnit_natCast [Ring R] (a : R) {d : ℕ} (hd : IsUnit (d : R)) :
    (X ^ d - C a).Monic := by
  rcases eq_or_ne d 0 with rfl | h
  · have := subsingleton_of_zero_eq_one (M₀ := R) (by simpa using hd)
    exact Subsingleton.elim _ _
  · exact monic_X_pow_sub_C a h

end Polynomial

/-- **Kummer extensions are étale.** For a unit `u` of `R` and `d` invertible in `R`, the algebra
`R[X]/(X ^ d - u)` is étale over `R`. -/
theorem AdjoinRoot.etale_X_pow_sub_C {R : Type*} [CommRing R] (u : Rˣ) {d : ℕ}
    (hd : IsUnit (d : R)) : Algebra.Etale R (AdjoinRoot (X ^ d - C (u : R))) :=
  (monic_X_pow_sub_C_of_isUnit_natCast _ hd).etale_adjoinRoot (separable_X_pow_sub_C_unit u hd)

end
