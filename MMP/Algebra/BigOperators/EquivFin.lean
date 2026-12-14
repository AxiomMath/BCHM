module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.EquivFin

/-!
# Products over `Fin s.card` through `Finset.equivFin`

For a finset `s`, the equivalence `s.equivFin : s ≃ Fin s.card` lists the elements of `s`. A
family indexed by `Fin s.card` obtained by composing a function on `s` with `s.equivFin.symm`
has the same product (or sum) as the function over `s`. This is the reindexing needed to pass
between a finite combination `∑ x ∈ s, f x` and one of the form `∑ i : Fin n, g i`.

## Main results

* `Finset.prod_equivFin_symm`, `Finset.sum_equivFin_symm`:
  `∏ i : Fin s.card, f (s.equivFin.symm i) = ∏ x ∈ s, f x`, and its additive version.
-/

public section

namespace Finset

variable {ι M : Type*} [CommMonoid M]

/-- A product over `Fin s.card`, reindexed through `s.equivFin`, is the product over `s`. -/
@[to_additive
  /-- A sum over `Fin s.card`, reindexed through `s.equivFin`, is the sum over `s`. -/]
theorem prod_equivFin_symm (s : Finset ι) (f : ι → M) :
    ∏ i : Fin s.card, f (s.equivFin.symm i) = ∏ x ∈ s, f x :=
  (Equiv.prod_comp s.equivFin.symm (f ·)).trans (s.prod_coe_sort f)

end Finset
