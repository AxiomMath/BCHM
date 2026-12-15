module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.DerivativeIdeal
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Defs

/-!
# The differential saturation of an ideal sheaf

Let $(W, D_W, f)$ be a log smooth $B$-scheme (`IsLogSmoothOver`), $𝒟_{W/B}$ the sheaf of
logarithmic derivations of $W$ relative to $B$, and $ℐ ⊆ 𝒪_W$ an ideal sheaf. For a family $𝓕$ of
local logarithmic derivations and $a ≥ 0$, the derivative ideals $𝓕^{(≤ a)}(ℐ)$
(`logDerivativeIdeal`) form an increasing chain in $a$. The *differential saturation* of $ℐ$ with
respect to $𝓕$ is the union $𝓕^∞(ℐ) = ⋃_{a ≥ 0} 𝓕^{(≤ a)}(ℐ)$, the smallest ideal sheaf containing
every $𝓕^{(≤ a)}(ℐ)$. The saturation with respect to $𝓕 = 𝒟_{W/B}$ is written $𝒟^∞_{W/B}(ℐ)$.

## Main definitions

* `logDifferentialSaturation`: the differential saturation $𝓕^∞(ℐ)$ of an ideal sheaf $ℐ$ with
  respect to a family $𝓕$, which is $𝒟^∞_{W/B}(ℐ)$ when $𝓕$ is omitted.

## Implementation notes

* The union $⋃_{a ≥ 0} 𝓕^{(≤ a)}(ℐ)$ is formalized as the supremum $⨆_a 𝓕^{(≤ a)}(ℐ)$ in the
  complete lattice `AlgebraicGeometry.Scheme.IdealSheafData`. On each affine open $U$, the supremum
  of a directed family $(ℐ_i)$ of ideal sheaves has ideal $⋃_i ℐ_i(U)$, so $⨆_a 𝓕^{(≤ a)}(ℐ)$ is
  the union $⋃_{a ≥ 0} 𝓕^{(≤ a)}(ℐ)$.
* `logDifferentialSaturation` is defined for any morphism $f$ and any ideal sheaf $D_W$, and does
  not assume that $(W, D_W, f)$ is log smooth.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW_relative]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- The *differential saturation* $𝓕^∞(ℐ)$ of an ideal sheaf $ℐ$ on a $B$-scheme $W$ with boundary
ideal $D_W$: the union (supremum) of the increasing chain of derivative ideals $𝓕^{(≤ a)}(ℐ)$,
$a ≥ 0$. When `F` is omitted, $𝓕$ consists of all local logarithmic derivations relative to $f$
along $D_W$, and the saturation is $𝒟^∞_{W/B}(ℐ)$. -/
@[expose, mmp "def_tzn1_or_differential_saturation"]
public noncomputable def logDifferentialSaturation {W B : Scheme.{u}} (f : W ⟶ B)
    (DW : W.IdealSheafData) (I : W.IdealSheafData)
    (F : ∀ W₀ : W.Opens,
      Set ((PresheafOfModulesOfCommRing.unit W₀.toScheme.presheaf).Derivation (W₀.ι ≫ f).c) :=
      fun _ ↦ Set.univ) :
    W.IdealSheafData :=
  ⨆ a : ℕ, logDerivativeIdeal f DW a I F

end MMP
