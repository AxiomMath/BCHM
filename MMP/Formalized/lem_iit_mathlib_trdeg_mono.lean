module
public import Mathlib
public import MMP.Attr

/-!
# Monotonicity of transcendence degree in a tower of fields

For a tower of fields $C \subseteq K \subseteq L$, the transcendence degree of $K$ over $C$ is at
most the transcendence degree of $L$ over $C$.

## Main results

* `trdeg_le_trdeg_of_isScalarTower`: in a tower of fields $C \subseteq K \subseteq L$,
  expressed by `IsScalarTower`, $\operatorname{trdeg}_C K \le \operatorname{trdeg}_C L$.

## Implementation notes

Transcendence degree is measured by `Algebra.trdeg`, which takes cardinal values, so infinite
transcendence degree is included. The fields $K$ and $L$ lie in a common universe, so
$\operatorname{trdeg}_C K$ and $\operatorname{trdeg}_C L$ are cardinals of the same universe and
are compared directly.
-/

public section

universe u v

namespace MMP

/-- **Monotonicity of transcendence degree.** In a tower of fields `C`, `K`, `L`, given by
`IsScalarTower C K L`, the transcendence degree of `K` over `C` is at most that of `L` over `C`. -/
@[mmp "lem_iit_mathlib_trdeg_mono"]
public theorem trdeg_le_trdeg_of_isScalarTower (C : Type u) (K L : Type v) [Field C] [Field K]
    [Field L] [Algebra C K] [Algebra C L] [Algebra K L] [IsScalarTower C K L] :
    Algebra.trdeg C K ≤ Algebra.trdeg C L := by
  exact trdeg_le_of_injective (IsScalarTower.toAlgHom C K L) (algebraMap K L).injective

end MMP
