module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Cohomology.SheafHModules

/-!
# Grothendieck vanishing for modules on a scheme

The cohomology of a module on a quasi-compact quasi-separated scheme vanishes above the
dimension of the scheme: if `X` is a quasi-compact quasi-separated scheme whose underlying space
has Krull dimension at most `n` and `F` is an `𝒪_X`-module, then `Hⁱ(X, F) = 0` for every `i > n`.
Every Noetherian scheme is quasi-compact and quasi-separated.

The underlying space of `X` is spectral, so the abelian sheaf underlying `F` has vanishing
cohomology in degrees above `n`, and the right derived functors of global sections on
`𝒪_X`-modules compute the cohomology of the underlying abelian sheaf.

## Main results

* `isZero_rightDerived_evaluation_top_of_topologicalKrullDim_le`: on a quasi-compact
  quasi-separated scheme of dimension at most `n`, the `i`-th derived global sections of every
  `𝒪_X`-module vanish for `i > n`.

## Implementation notes

A Noetherian scheme is quasi-compact and quasi-separated, so its instances discharge the
hypotheses `CompactSpace X` and `QuasiSeparatedSpace X`. The cohomology `Hⁱ(X, F)` is the
`i`-th right derived functor of evaluation at `⊤` on `X.Modules`, as a module over `Γ(X, 𝒪_X)`.

## References

* [Stacks: Tag 02UZ](https://stacks.math.columbia.edu/tag/02UZ)
-/

open CategoryTheory Opposite AlgebraicGeometry

universe u

namespace MMP.Cohomology

/-- **Grothendieck vanishing**: if `X` is a quasi-compact quasi-separated scheme (for example a
Noetherian one) whose underlying space has dimension at most `n` and `F` is an `𝒪_X`-module, then
`Hⁱ(X, F) = 0` for every `i > n`. -/
@[mmp "lem_wpos_stacks_grothendieck_vanishing"]
public theorem isZero_rightDerived_evaluation_top_of_topologicalKrullDim_le {X : Scheme.{u}}
    [CompactSpace X] [QuasiSeparatedSpace X] (F : X.Modules) {n i : ℕ}
    (hdim : topologicalKrullDim X ≤ n) (hi : n < i) :
    Limits.IsZero (((SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).rightDerived i).obj F) := by
  have : SpectralSpace X := {}
  have h := Stacks.CohomologyVanishing.subsingleton_sheafH_of_topologicalKrullDim_le n X
    inferInstance inferInstance ((SheafOfModules.toSheaf X.ringCatSheaf).obj F) i hdim hi
  rw [subsingleton_sheafH_iff] at h
  exact ModuleCat.isZero_of_subsingleton _

end MMP.Cohomology
