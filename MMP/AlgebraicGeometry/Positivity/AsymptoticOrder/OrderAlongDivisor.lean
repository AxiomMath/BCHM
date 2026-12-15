module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyDefs

/-!
# The order of an $ℝ$-Cartier divisor along a divisor over a variety

Let $X$ be a normal variety, $D$ an $ℝ$-Cartier divisor on $X$ and $(Y, f, E)$ a divisor over $X$:
a birational morphism $f : Y → X$ from a normal variety $Y$ together with a prime divisor $E$ of
$Y$. The *order of $D$ along $E$* is the real number $\operatorname{ord}_E(D)$, the coefficient of
$E$ in the pull-back $f^*D$ of $D$ along the dominant morphism $f$. For a prime divisor $Γ$ of
$X$, the order $\operatorname{ord}_Γ(D)$ is the order along the divisor $(X, \mathrm{id}_X, Γ)$
over $X$.

## Main definitions

* `Mori.DivisorOver.ord`: the order $\operatorname{ord}_E(D)$ of an $ℝ$-divisor $D$ on $X$ along a
  divisor $(Y, f, E)$ over $X$.

## Implementation notes

The order is defined for divisors over $X$ in the sense of [KollarMori], `Mori.DivisorOver`, whose
morphism $f$ need not be proper. A divisor over $X$ in the sense of [KollarFlips],
`Flips.ProperDivisorOver`, has the same order through its underlying `Mori.DivisorOver`.

The pull-back is the relation `Flips.IsRCartierPullback`, and $\operatorname{ord}_E(D)$ is the
coefficient of $E$ in a chosen $ℝ$-divisor $G$ on $Y$ with `Flips.IsRCartierPullback f D G`. Since
$f$ is dominant and $Y$ is a variety, an $ℝ$-Cartier divisor has exactly one pull-back, so the
order does not depend on the choice of $G$. If $D$ has no pull-back (for instance, when $D$ is not
$ℝ$-Cartier) the order is $0$ by convention.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.3
* [J. Kollár et al., *Flips and abundance for algebraic threefolds*][KollarFlips], 2.5.1
* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KollarMori]
-/

@[expose] noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.DivisorOver

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsLocallyNoetherian X] [IsNormal X]

open Classical in
/-- The *order* $\operatorname{ord}_E(D)$ of an $ℝ$-divisor $D$ on $X$ along a divisor $(Y, f, E)$
over $X$: the coefficient of the prime divisor $E$ in the pull-back $f^*D$, which exists and is
unique when $D$ is $ℝ$-Cartier. It is $0$ when $D$ has no pull-back along $f$. -/
@[mmp "def_nak_order"]
public def ord (E : DivisorOver k sX) (D : RDivisor X) : ℝ :=
  haveI := E.isLocallyNoetherian
  haveI := E.isNormal
  if h : ∃ G : RDivisor E.Y, MMP.Flips.IsRCartierPullback E.f D G then h.choose.coeff E.E else 0

end MMP.Mori.DivisorOver

end
