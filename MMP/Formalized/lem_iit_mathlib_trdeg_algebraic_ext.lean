module
public import Mathlib
public import MMP.Attr

/-!
# Transcendence degree is invariant under algebraic extensions

Let `C ⊆ K ⊆ L` be a tower of fields with `L` algebraic over `K`. Then `K` and `L` have
the same transcendence degree over `C`, since `trdeg C K + trdeg K L = trdeg C L` and
`trdeg K L = 0`.

## Main results

* `trdeg_eq_of_isAlgebraic`: if `L` is algebraic over `K`, then
  `Algebra.trdeg C K = Algebra.trdeg C L`.

## Implementation notes

The fields `K` and `L` live in the same universe so that their transcendence degrees over `C`
can be compared directly.
-/

namespace MMP

universe u v

/-- If `C → K → L` is a tower of fields with `L` algebraic over `K`, then `K` and `L` have the
same transcendence degree over `C`. -/
@[mmp "lem_iit_mathlib_trdeg_algebraic_ext"]
public theorem trdeg_eq_of_isAlgebraic (C : Type u) (K L : Type v) [Field C] [Field K]
    [Field L] [Algebra C K] [Algebra C L] [Algebra K L] [IsScalarTower C K L]
    [Algebra.IsAlgebraic K L] :
    Algebra.trdeg C K = Algebra.trdeg C L := by
  rw [← trdeg_add_eq (R := C) (S := K) (A := L), trdeg_eq_zero (R := K) (A := L), add_zero]

end MMP
