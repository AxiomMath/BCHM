module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Basic

/-!
# snc pairs

Let $k$ be a field. An *snc pair* $(B, D)$ over $k$ is a smooth $k$-variety $B$ together with a
reduced simple normal crossing divisor $D$ on $B$: a sum of finitely many pairwise distinct prime
divisors of $B$ crossing normally. The prime divisors of $B$ occurring in $D$ are the *components*
of $D$.

## Main definitions

* `IsSNCPair`: $(B, D)$ is an snc pair.

## Implementation notes

No hypothesis is placed on $k$, and $B$ is a $k$-scheme with structure morphism
$B \to \operatorname{Spec} k$. A Weil divisor `D : Divisor B` is a finitely supported
$\mathbb{Z}$-valued function on the prime divisors of $B$, so the components of $D$ are pairwise
distinct and finite in number, forming the finite set `D.support`. Reducedness of $D$ (every
coefficient of $D$ is $0$ or $1$) is part of `Flips.IsSNCDivisor`.

## References

* D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*, arXiv:alg-geom/9707012
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

open MMP.Mori

/-- `(B, D)` is an *snc pair*: `B` is a smooth variety over `k` and `D` is a reduced simple normal
crossing divisor on `B`. The components of `D` are the prime divisors in `D.support`. -/
@[mmp "def_tsr_tor_snc_pair"]
public structure IsSNCPair {k : Type u} [Field k] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    (D : Divisor B) : Prop where
  /-- `B` is a variety over `k`. -/
  isVariety : AlgebraicGeometry.IsVariety k sB
  /-- `B` is smooth over `k`. -/
  isSmoothScheme : IsSmoothScheme sB
  /-- `D` is a (reduced) snc divisor. -/
  isSNCDivisor : MMP.Flips.IsSNCDivisor sB D

end MMP
