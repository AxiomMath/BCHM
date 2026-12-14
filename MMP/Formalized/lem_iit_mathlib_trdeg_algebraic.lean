module
public import Mathlib
public import MMP.Attr

/-!
# Equal finite transcendence degree forces algebraicity

For a tower of fields `C ⊆ K ⊆ L`, if `trdeg C L` is finite and `trdeg C K = trdeg C L`, then
`L` is algebraic over `K`. Transcendence degree is additive in towers,
`trdeg C K + trdeg K L = trdeg C L`, so finiteness of `trdeg C L` together with
`trdeg C K = trdeg C L` gives `trdeg K L = 0`.

## Main results

* `isAlgebraic_of_trdeg_eq`: if `trdeg C L < ℵ₀` and `trdeg C K = trdeg C L`, then
  `Algebra.IsAlgebraic K L`.

## Implementation notes

The fields `K` and `L` lie in a common universe, so that `Algebra.trdeg C K` and
`Algebra.trdeg C L` are cardinals in the same universe; the field `C` may lie in any universe.
-/

namespace MMP

universe u v

/-- If `C ⊆ K ⊆ L` is a tower of fields with `trdeg C L` finite and `trdeg C K = trdeg C L`, then
`L` is algebraic over `K`. -/
@[mmp "lem_iit_mathlib_trdeg_algebraic"]
public theorem isAlgebraic_of_trdeg_eq (C : Type u) (K L : Type v) [Field C] [Field K] [Field L]
    [Algebra C K] [Algebra C L] [Algebra K L] [IsScalarTower C K L]
    (hfin : Algebra.trdeg C L < Cardinal.aleph0)
    (heq : Algebra.trdeg C K = Algebra.trdeg C L) :
    Algebra.IsAlgebraic K L := by
  rw [← trdeg_eq_zero_iff]
  have h := trdeg_add_eq C K (A := L)
  rw [heq] at h
  have h3 : Algebra.trdeg K L < Cardinal.aleph0 :=
    lt_of_le_of_lt (h ▸ le_add_self) hfin
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 hfin
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 h3
  rw [hn, hm] at h
  have h4 : n + m = n := by exact_mod_cast h
  have h5 : m = 0 := by omega
  rw [hm, h5]; simp

end MMP
