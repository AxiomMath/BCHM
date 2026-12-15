module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.Automorphism
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.CrepantBoundary
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.DivisorPullback

/-!
# The boundary of a fibre power

Let $X$ be a normal integral scheme over a field $k$, $Ω$ a rational form on $X$ with divisor
$\mathrm{div}_X(Ω)$, and $B$ a $ℚ$-divisor on $X$ with $\mathrm{div}_X(Ω) + B$ $ℚ$-Cartier. Let
$p : V ⟶ X$ be a dominant morphism from a normal integral scheme $V$, and let
$B_V = p^*(\mathrm{div}_X(Ω) + B) - \mathrm{div}_V(p^*Ω)$ be the crepant boundary on $V$, where
$p^*$ denotes pull-back along $p$ and $\mathrm{div}_V$ the divisor of a rational form on $V$. Let
$h : V ⟶ T$ be a morphism locally of finite presentation and $V^{(s)} = V ×_T ⋯ ×_T V$ its $s$-th
fibre power. For a $ℚ$-divisor $E$ on $V$ and $i < s$, let $E^{[i]}$ be the $ℚ$-divisor on
$V^{(s)}$ obtained as the closure of the pull-back of the restriction of $E$ to the smooth locus of
$h$ along the $i$-th projection. The boundary of the fibre power is the $ℚ$-divisor
$\sum_{i < s} B_V^{[i]}$ on $V^{(s)}$.

## Main definitions

* `fibrePowerBoundary`: the $ℚ$-divisor $\sum_{i < s} B_V^{[i]}$ on $V^{(s)}$.

## Implementation notes

The definition is stated for any dominant morphism $p : V ⟶ X$ of normal integral schemes. The
morphism $h : V ⟶ T$ is only assumed locally of finite presentation, so that its smooth locus, and
hence the pull-backs $E^{[i]}$, are defined.

## References

* F. Ambro, *Shokurov's boundary property*, J. Differential Geom. 2004 (arXiv:math/0210271), §2
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsIntegral X]
  [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- For a rational form $Ω$ on $X$, a $ℚ$-divisor $B$ on $X$ with $\mathrm{div}_X(Ω) + B$
$ℚ$-Cartier, a dominant morphism $p : V ⟶ X$ of normal integral schemes and a morphism $h : V ⟶ T$
locally of finite presentation, the $ℚ$-divisor $\sum_{i < s} B_V^{[i]}$ on the $s$-th fibre power
$V ×_T ⋯ ×_T V$ of $h$. Here $B_V = p^*(\mathrm{div}_X(Ω) + B) - \mathrm{div}_V(p^*Ω)$ is the
crepant boundary on $V$, with $\mathrm{div}_X$ and $\mathrm{div}_V$ the divisors of rational forms
on $X$ and $V$, and $B_V^{[i]}$ is the closure of the pull-back of the restriction of $B_V$ to
the smooth locus of $h$ along the $i$-th projection. -/
@[mmp "def_msp_power_boundary"]
public noncomputable def fibrePowerBoundary {n : ℕ} (Ω : RationalPluriForms sX n 1)
    (B : QDivisor X) (hB : (Divisor.toQDivisor (divisorOfForm Ω) + B).IsQCartier)
    {V : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    (p : V ⟶ X) [IsDominant p] [LocallyOfFiniteType (p ≫ sX)]
    {T : Scheme.{u}} (h : V ⟶ T) [LocallyOfFinitePresentation h] (s : ℕ) :
    QDivisor (widePullback T (fun _ : Fin s => V) (fun _ => h)) :=
  ∑ i : Fin s, fibrePowerPullback h i (crepantBoundary sX Ω B hB p)

end MMP.Flips

end
