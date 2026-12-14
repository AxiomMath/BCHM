module

public import Mathlib
public import MMP.Attr

/-!
# The integral closure is a subring

Let `A` be a commutative ring and `B` a commutative `A`-algebra. The elements of `B` that are
integral over `A`, that is, the roots of monic polynomials with coefficients in `A`, form a
subring of `B`, and this subring contains the image of `A`.

## Main results

* `exists_subring_coe_eq_setOf_isIntegral`: there is a subring of `B` whose underlying set is
  exactly the set of elements integral over `A`, and it contains the image of `algebraMap A B`.

## Implementation notes

In Corollary 5.3 of Atiyah and Macdonald's *Introduction to Commutative Algebra*, `A` is a
subring of `B`. Here the statement is made for an arbitrary algebra `A → B`, not necessarily
injective, and "containing `A`" reads as containing the image of `A`. The subring of integral
elements is the underlying subring of `integralClosure A B`.

## References

* [M. F. Atiyah, I. G. Macdonald, *Introduction to Commutative Algebra*], Corollary 5.3
-/

@[expose] public section

namespace MMP

/-- **The integral closure is a subring.** For a commutative `A`-algebra `B`, the elements of `B`
integral over `A` form a subring of `B` containing the image of `A`. -/
@[mmp "lem_tsr_lib_integral_closure"]
public theorem exists_subring_coe_eq_setOf_isIntegral (A B : Type*) [CommRing A] [CommRing B]
    [Algebra A B] :
    ∃ S : Subring B, (S : Set B) = {x | IsIntegral A x} ∧
      Set.range (algebraMap A B) ⊆ (S : Set B) := by
  exact ⟨(integralClosure A B).toSubring, Set.ext fun _ => mem_integralClosure_iff A B,
    by rintro _ ⟨a, rfl⟩; exact isIntegral_algebraMap⟩

end MMP

end
