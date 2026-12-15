module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.MinimalModel.Existence.TheoremsAToF
public import MMP.AlgebraicGeometry.MMP.MinimalModel.Existence.InductionStep

/-!
# Theorems A–F in every dimension

The predicate `BCHM.TheoremsAToF n` holds for every natural number `n`: in every dimension there
exist pl-flips, special finiteness holds, log terminal models exist, non-vanishing holds,
finiteness of models holds, and finite generation holds.

## Main results

* `BCHM.theoremsAToF`: `BCHM.TheoremsAToF n` holds for every natural number `n`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §1
-/

namespace MMP.BCHM

/-- **Theorems A–F hold in every dimension.** For every `n : ℕ`, Theorems A–F of [BCHM] hold in
dimension `n`. -/
@[mmp "thm_bmn_all_dimensions"]
public theorem theoremsAToF (n : ℕ) : TheoremsAToF n := by
  induction n using Nat.strong_induction_on with
  | _ n ih => exact theoremsAToF_of_forall_lt n ih

end MMP.BCHM
