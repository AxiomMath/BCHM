module
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import MMP.Attr
public import MMP.LinearAlgebra.LatticePairing

/-!
# The barycentric set

For a free abelian group $N$ of finite rank $n$ with basis $e_1, \dots, e_n$, the dual group
$M = \mathrm{Hom}(N, \mathbb{Z})$ has the dual basis $e_1^*, \dots, e_n^*$. For
$K \subseteq \{1, \dots, n\}$ write $e_K^* = \sum_{k \in K} e_k^*$. For $0 \le c \le n$, the
*barycentric set* $A_c \subseteq M$ is the set of all sums
$$\sum_{l=1}^{c-1} e_{K_l}^*, \qquad K_1, \dots, K_{c-1} \subseteq \{1, \dots, c\},\ |K_l| = l,$$
so that $A_c = \{0\}$ when $c \le 1$. The subsets $K_l$ are not required to be nested.

## Main definitions

* `barycentricSet e s`: for a family `e : ι → M` in an additive commutative monoid and a finite set
  `s` of $c$ indices, the set of sums $\sum_{l=1}^{c-1} \sum_{k \in K_l} e(k)$ over all families of
  subsets $K_l \subseteq s$ with $|K_l| = l$.

## Implementation notes

The definition is stated for an arbitrary family `e : ι → M` and an arbitrary finite set `s` of
indices playing the role of $\{1, \dots, c\}$; only the vectors `e k` for `k ∈ s` enter. The set
$A_c$ of a lattice basis `b : Module.Basis (Fin n) ℤ N` is
`barycentricSet b.dualBasis {k : Fin n | (k : ℕ) < c}`, the index set being a `Finset`. The tuple
$(K_1, \dots, K_{c-1})$ is encoded as a function `K : ℕ → Finset ι`, of which only the values at
$1 \le l < c$ are constrained and used. For $c = \#s \le 1$ the sum ranges over
`Finset.Ico 1 #s = ∅`, so the set is $\{0\}$.

## References

* [J. Kollár, *Lectures on resolution of singularities*][kollar2007], §3.6
-/

open Finset

@[expose] public section

namespace MMP

variable {ι M : Type*} [AddCommMonoid M]

/-- The *barycentric set* of a family `e : ι → M` and a finite set `s` of `c = #s` indices:
the set of sums $\sum_{l=1}^{c-1} \sum_{k \in K_l} e(k)$ over all families of subsets
$K_l \subseteq s$ with $|K_l| = l$ for $1 \le l \le c - 1$. It is $\{0\}$ when $c \le 1$. For
`e = b.dualBasis`, the dual basis of a lattice basis `b`, and $s = \{1, \dots, c\}$, these are the
sums $\sum_{l=1}^{c-1} e_{K_l}^*$, where $e_K^* = \sum_{k \in K} e_k^*$. -/
@[mmp "def_tsr_res2_barycentric_set"]
public abbrev barycentricSet (e : ι → M) (s : Finset ι) : Set M :=
  {a | ∃ K : ℕ → Finset ι, (∀ l ∈ Ico 1 #s, K l ⊆ s ∧ #(K l) = l) ∧
    a = ∑ l ∈ Ico 1 #s, ∑ k ∈ K l, e k}

end MMP

end
