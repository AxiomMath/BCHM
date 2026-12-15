module
public import Mathlib
public import MMP.Attr

/-!
# Finitely generated field extensions have finite transcendence degree

Let `L` be a field extension of a field `K`. If `L` is generated as a field over `K` by finitely
many elements, then the transcendence degree of `L` over `K` is finite.

## Main results

* `trdeg_lt_aleph0_of_fg_top`: a finitely generated field extension has finite transcendence
  degree.
-/

@[expose] public section

namespace MMP

/-- If `L` is finitely generated as a field extension of `K`, then `Algebra.trdeg K L < ℵ₀`. -/
@[mmp "lem_iit_mathlib_trdeg_finite"]
public theorem trdeg_lt_aleph0_of_fg_top {K L : Type*} [Field K] [Field L] [Algebra K L]
    (h : (⊤ : IntermediateField K L).FG) : Algebra.trdeg K L < Cardinal.aleph0 := by
  haveI : FinTrdeg K L := ⟨⟨⊤, h, inferInstance⟩⟩
  exact trdeg_lt_aleph0 K L

end MMP
