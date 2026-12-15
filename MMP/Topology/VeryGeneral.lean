module
public import Mathlib.Topology.JacobsonSpace
public import MMP.Attr

/-!
# Very general sets of closed points

Let `X` be a variety over `ℂ`. A set `S` of closed points of `X` is *very general* if there is a
sequence `Z : ℕ → Set X` of proper closed subsets of `X` with every closed point of `X` outside
`⋃ i, Z i` in `S`. A property `P` of closed points holds *at a very general point* when
`{x | P x}` is very general.

## Main definitions

* `IsVeryGeneral`: a set `S` in a topological space `X` contains every closed point outside a
  countable union of proper closed subsets of `X`.

## Implementation notes

`IsVeryGeneral` only uses the topology of `X`, so it is stated for an arbitrary topological
space; for a scheme `X` it is applied to the underlying space. The set `S` is an arbitrary subset
of `X`: only its closed points matter. A property `P` of points holds at a very general point
exactly when `IsVeryGeneral {x | P x}`.

The empty space has no proper closed subset, so no subset of the empty space is very general; a
variety is nonempty, so the empty space never occurs as a variety.
-/

namespace MMP

/-- A set `S` of points of a topological space `X` is *very general* if there is a sequence
`Z : ℕ → Set X` of proper closed subsets of `X` with every closed point of `X` outside `⋃ i, Z i`
in `S`. A property `P` of closed points holds *at a very general point* when
`IsVeryGeneral {x | P x}`. -/
@[expose, mmp "def_voc_very_general"]
public def IsVeryGeneral {X : Type*} [TopologicalSpace X] (S : Set X) : Prop :=
  ∃ Z : ℕ → Set X, (∀ i, IsClosed (Z i) ∧ Z i ≠ Set.univ) ∧
    closedPoints X \ ⋃ i, Z i ⊆ S

end MMP
