module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Compactness.Compact
public import MMP.Attr

/-!
# Local finite descriptions by inequalities glue on a compact set

Let `X` be a topological space, `P ⊆ X` compact, `Q ⊆ P`, and `ν : ι → X → ℝ` a family of
functions, each nonnegative on `Q`. Suppose every point `x ∈ P` has an open neighbourhood `O`
and a finite set of indices `s` such that every `y ∈ P ∩ O` with `ν i y ≥ 0` for all `i ∈ s` lies
in `Q`. Then there is a finite set of indices `t` with `Q = {y ∈ P | ∀ i ∈ t, 0 ≤ ν i y}`.

## Main results

* `exists_finset_eq_setOf_forall_nonneg_of_isCompact`: given a family of real functions `ν i`
  nonnegative on a subset `Q` of a compact set `P`, if near each point of `P` the set `Q` is cut
  out of `P` by finitely many inequalities `ν i ≥ 0`, then finitely many inequalities `ν i ≥ 0`
  cut `Q` out of all of `P`.

## Implementation notes

`exists_finset_eq_setOf_forall_nonneg_of_isCompact` is stated for an arbitrary topological space
`X` and index type `ι`, with each `ν i` a function on all of `X`; only the values of `ν i` on `P`
matter. For a set `S` of functions `X → ℝ`, take `ι = S` and `ν` the inclusion `S → (X → ℝ)`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*]
-/

namespace MMP.BCHM

/-- If `Q ⊆ P` with `P` compact, every `ν i` is nonnegative on `Q`, and near each point of `P`
the set `Q` is cut out of `P` by finitely many of the inequalities `ν i ≥ 0`, then finitely many
of the inequalities `ν i ≥ 0` cut `Q` out of all of `P`. -/
@[mmp "lem_bcv_poly_local_to_global"]
public theorem exists_finset_eq_setOf_forall_nonneg_of_isCompact {X ι : Type*} [TopologicalSpace X]
    {P Q : Set X} (hP : IsCompact P) (hQP : Q ⊆ P) (ν : ι → X → ℝ)
    (hQ : ∀ i, ∀ y ∈ Q, 0 ≤ ν i y)
    (hloc : ∀ x ∈ P, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ ∃ s : Finset ι,
      ∀ y ∈ P ∩ O, (∀ i ∈ s, 0 ≤ ν i y) → y ∈ Q) :
    ∃ t : Finset ι, Q = {y | y ∈ P ∧ ∀ i ∈ t, 0 ≤ ν i y} := by
  classical
  choose! O hO hxO s hs using hloc
  obtain ⟨b, hbP, hbf, hcov⟩ :=
    hP.elim_finite_subcover_image (b := P) (c := O) (fun x hx => hO x hx)
      (fun x hx => Set.mem_biUnion hx (hxO x hx))
  refine ⟨hbf.toFinset.biUnion s, Set.ext fun y => ⟨fun hy => ⟨hQP hy, fun i _ => hQ i y hy⟩, ?_⟩⟩
  rintro ⟨hyP, hy⟩
  obtain ⟨x, hxb, hyx⟩ := Set.mem_iUnion₂.mp (hcov hyP)
  exact hs x (hbP hxb) y ⟨hyP, hyx⟩ fun i hi =>
    hy i (Finset.mem_biUnion.mpr ⟨x, hbf.mem_toFinset.mpr hxb, hi⟩)

end MMP.BCHM
