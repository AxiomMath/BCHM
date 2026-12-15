module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.DeRham.RationalForms.FormDivisor
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyDefs

/-!
# The crepant boundary of an $\mathbb{R}$-divisor along a birational morphism

Let $f \colon Y \to X$ be a proper birational morphism of normal varieties, $\Delta$ an
$\mathbb{R}$-divisor on $X$ and $\sigma \neq 0$ a rational top form on $X$ such that
$\operatorname{div}_X(\sigma) + \Delta$ is $\mathbb{R}$-Cartier. The *crepant boundary* of $\Delta$
along $f$ is the $\mathbb{R}$-divisor
$\Delta_Y = f^*(\operatorname{div}_X(\sigma) + \Delta) - \operatorname{div}_Y(f^*\sigma)$ on $Y$.
With $K_X = \operatorname{div}_X(\sigma)$ and $K_Y = \operatorname{div}_Y(f^*\sigma)$ one writes
$K_Y + \Delta_Y = f^*(K_X + \Delta)$.

## Main definitions

* `IsCrepantBoundaryWith`: $\Delta_Y$ is the crepant boundary of $\Delta$ along $f$, computed with
  the form $\sigma$.

## Implementation notes

The pull-back of an $\mathbb{R}$-Cartier divisor is the relation `IsRCartierPullback`, so the
crepant boundary is a predicate on $\Delta_Y$: $\operatorname{div}_Y(f^*\sigma) + \Delta_Y$ is a
pull-back of $\operatorname{div}_X(\sigma) + \Delta$. It determines $\Delta_Y$
(`IsRCartierPullback.eq`), and it forces $\operatorname{div}_X(\sigma) + \Delta$ to be
$\mathbb{R}$-Cartier, so the $\mathbb{R}$-Cartier hypothesis is not a separate argument. The
predicate also records that $\sigma$ is a nonzero form of degree $n = \dim X$.

The pull-back $f^*\sigma$ is the image of $\sigma$ under the extension of function fields,
`pullbackRationalPluriForms` applied to $\sigma$ regarded as a rational $1$-canonical form, and
$\operatorname{div}_Y(f^*\sigma)$ is `divisorOfForm` of it. The definition is stated for a
dominant morphism $f$ of normal integral schemes over an arbitrary field $k$, which generalises
the setting of [BCHM], a proper birational morphism of normal varieties over $\mathbb{C}$.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Flips

open MMP.Mori

variable {k : Type u} [Field k] {X Y : Scheme.{u}} (sX : X ⟶ Spec (.of k))
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
  [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
  (f : Y ⟶ X) [IsDominant f] [LocallyOfFiniteType (f ≫ sX)]

/-- Let $f \colon Y \to X$ be a dominant morphism of normal integral schemes over $k$, $\Delta$
an $\mathbb{R}$-divisor on $X$ and $\sigma \neq 0$ a rational $n$-form on $X$, $n = \dim X$. The
$\mathbb{R}$-divisor $\Delta_Y$ on $Y$ is the *crepant boundary* of $\Delta$ along $f$, computed
with $\sigma$, if
$\Delta_Y = f^*(\operatorname{div}_X(\sigma) + \Delta) - \operatorname{div}_Y(f^*\sigma)$, that is,
$\operatorname{div}_Y(f^*\sigma) + \Delta_Y$ is the pull-back (`IsRCartierPullback`) of the
$\mathbb{R}$-Cartier divisor $\operatorname{div}_X(\sigma) + \Delta$. With
$K_X = \operatorname{div}_X(\sigma)$ and $K_Y = \operatorname{div}_Y(f^*\sigma)$ this is
$K_Y + \Delta_Y = f^*(K_X + \Delta)$. -/
@[mmp "def_bpr_crepant_boundary"]
public def IsCrepantBoundaryWith {n : ℕ} (σ : RationalTopForms sX n) (Δ : RDivisor X)
    (ΔY : RDivisor Y) : Prop :=
  topologicalKrullDim X = n ∧ σ ≠ 0 ∧
    IsRCartierPullback f (Divisor.toRDivisor (formDivisor sX σ) + Δ)
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f (σ.toPluriForms sX))) +
        ΔY)

end MMP.Flips

end
