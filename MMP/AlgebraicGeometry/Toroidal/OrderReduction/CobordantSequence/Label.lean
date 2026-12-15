module
public import Mathlib
public import MMP.Attr

/-!
# Labels

A *label* is a finite nonempty sequence `(μ₁, …, μ_p)` of elements of `ℚ≥0 ∪ {∞}`, where `∞` is
larger than every rational number. The set of labels is totally ordered lexicographically:
`(μ₁, …, μ_p) > (ν₁, …, ν_q)` if either there is `j ≤ min(p, q)` with `μᵢ = νᵢ` for `i < j` and
`μ_j > ν_j`, or `p > q` and `μᵢ = νᵢ` for all `i ≤ q`.

## Main definitions

* `Label`: the totally ordered set of labels.

## Implementation notes

* `ℚ≥0 ∪ {∞}` is `WithTop ℚ≥0`, whose order puts `⊤` above every element of `ℚ≥0`.
* A label is a nonempty list, `{l : List (WithTop ℚ≥0) // l ≠ []}`. The order is the subtype
  order induced by `List.instLinearOrder`, the lexicographic order on lists (`List.lt_iff_lex_lt`),
  in which a proper prefix is smaller than the longer list.

## References

* D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, [arXiv:2003.03659](https://arxiv.org/abs/2003.03659)
-/

@[expose] public section

namespace MMP

/-- The *set of labels*: finite nonempty sequences of elements of `ℚ≥0 ∪ {∞}`, totally ordered
lexicographically (a proper prefix being smaller), with `∞ = ⊤` above every rational number. -/
@[mmp "def_tzn1_al_labels"]
public abbrev Label : Type := {l : List (WithTop ℚ≥0) // l ≠ []}

end MMP

end
