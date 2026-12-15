module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Resolution.ResolutionFunctor.Defs
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Morphisms.ValuativeCentre

/-!
# The resolution given by a resolution functor is projective

Let `𝓑𝓡` be a resolution functor over a field `k`, `X` a disjoint union of varieties over `k`,
and `Π : X_r → X` the composite of the blow-up sequence `𝓑𝓡(X) = (X_i, Z_i)_{i ≤ r}`. Then `Π`
is projective.

## Main results

* `Resolution.ResolutionFunctor.isGrothendieckProjective_toBase`: the composite of `𝓑𝓡(X)` is
  projective.

## Implementation notes

Kollár states this for a variety `X` over `ℂ` with nonempty smooth locus. Since the composite of
any blow-up sequence over a noetherian scheme is projective, the statement here is made over any
field `k`, for every disjoint union of varieties `X` (the domain of `𝓑𝓡`), without any condition
on the smooth locus.

## References

* [J. Kollár, *Lectures on resolution of singularities*, Thm. 3.36]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Resolution.ResolutionFunctor

/-- **The resolution is projective.** Let `𝓑𝓡` be a resolution functor over `k` and `X` a
disjoint union of varieties over `k`. Then the composite `Π : X_r → X` of the blow-up sequence
`𝓑𝓡(X)` is projective. -/
@[mmp "lem_tsr_res2_br_projective"]
public theorem isGrothendieckProjective_toBase {k : Type u} [Field k] (BR : ResolutionFunctor k)
    {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) (hX : IsDisjointUnionOfVarieties sX) :
    IsGrothendieckProjective (BR.toFun sX hX).toBase := by
  haveI : LocallyOfFiniteType sX := hX.1
  haveI : QuasiCompact sX := hX.2.1
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  haveI : AlgebraicGeometry.IsNoetherian X := {}
  exact ClosedBlowupSequence.isProjective_toBase (BR.toFun sX hX)

end MMP.Resolution.ResolutionFunctor
