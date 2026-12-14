module
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.Valuation

/-!
# The order function of a divisor over a variety

Let `X` be a variety over a field `k` and `E = (Y, φ, E)` a divisor over `X`. Since `φ` is
birational, pulling back rational functions is an isomorphism `φ^* : k(X) → k(Y)` of function
fields. The *order function* `ord_E : k(X) → ℤ ∪ {+∞}` sends a nonzero rational function `g` to
the order of vanishing of `φ^* g` along the prime divisor `E ⊆ Y`, which is the coefficient of `E`
in the principal divisor `div(φ^* g)`, and sends `0` to `+∞`.

## Main definitions

* `Mori.DivisorOver.orderFunction`: the order function `ord_E : k(X) → WithTop ℤ` of a divisor `E`
  over `X`.

## Implementation notes

The order of vanishing along `E` is Mathlib's `AlgebraicGeometry.Scheme.ord` at the generic point
of `E`, a point of coheight one of the locally Noetherian integral scheme `Y`. It is the
coefficient of `E` in the principal divisor of `φ^* g`, equivalently the order along `E` of the
principal Cartier divisor of `φ^* g`, and it is the additive form of the divisorial valuation
`Mori.DivisorOver.valuation` (`Mori.PrimeDivisor.divisorialValuation_eq_exp_neg_ord`).

The order function is defined for every divisor over `X` in the sense of `Mori.DivisorOver`:
neither the smoothness of `X` and `Y` nor the properness of `φ` plays a role. A divisor
`D : Flips.SmoothProperDivisorOver k sX` over a smooth variety has the order function
`D.orderFunction` through its parent structures.

## References

* [R. Lazarsfeld, *Positivity in algebraic geometry II*][Lazarsfeld2004], Chapter 9
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.DivisorOver

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] {sX : X ⟶ Spec (.of k)}

/-- The *order function* `ord_E : k(X) → ℤ ∪ {+∞}` of a divisor `E = (Y, f, E)` over `X`: a
nonzero `g ∈ k(X)` goes to the order of vanishing of `f^* g ∈ k(Y)` along `E`, that is the
coefficient of `E` in the principal divisor `div(f^* g)`, and `0` goes to `⊤`. -/
@[mmp "def_ami_order_function"]
public noncomputable def orderFunction (D : DivisorOver k sX) (g : X.functionField) : WithTop ℤ :=
  haveI := D.isIntegral
  haveI := D.isLocallyNoetherian
  haveI := D.isDominant
  open scoped Classical in
  if g = 0 then ⊤ else (D.Y.ord (functionFieldMap D.f g) D.E.genericPoint : WithTop ℤ)

/-- The order function sends `0` to `⊤`. -/
@[simp]
public theorem orderFunction_zero (D : DivisorOver k sX) : D.orderFunction 0 = ⊤ := by
  simp [orderFunction]

end MMP.Mori.DivisorOver

end
