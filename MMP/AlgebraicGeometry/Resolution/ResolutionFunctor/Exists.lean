module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Resolution.ResolutionFunctor.Defs
public import MMP.AlgebraicGeometry.Resolution.StrongResolution.Functorial

/-!
# Existence of resolution functors

Over a field `k` of characteristic `0` there is a resolution functor (`ResolutionFunctor k`): a
functorial assignment of a blow-up sequence with smooth end and isomorphic over the smooth locus
to every disjoint union of varieties over `k`, compatible with smooth morphisms of constant
relative dimension.

## Main results

* `nonempty_resolutionFunctor`: a resolution functor exists over every field of characteristic
  `0`.

## Implementation notes

The result is stated over every field of characteristic `0` rather than only over `ℂ`; this is
the generality of Kollár's strong resolution functor.

## References

* [J. Kollár, *Lectures on resolution of singularities*, Thm. 3.36]
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Resolution

/-- Over every field of characteristic `0` there is a resolution functor. -/
@[mmp "lem_tsr_res2_resolution_functor_exists"]
public theorem nonempty_resolutionFunctor (k : Type u) [Field k] [CharZero k] :
    Nonempty (ResolutionFunctor k) := by
  obtain ⟨BR, h₁, h₂, -⟩ := exists_strongResolution_blowupSequenceFunctor.{u}
  exact ⟨{
    toFun := fun sX hX ↦ BR sX hX
    isSmoothScheme_toBase_comp := fun sX hX ↦ (h₁ sX hX).1
    isIso_toBase_restrict_smoothLocus := fun sX hX ↦ (h₁ sX hX).2.1
    toFun_eq_reduction_pullback := fun sX hX h d _ hY ↦ (h₂ sX hX h d hY).1
    toFun_eq_pullback := fun sX hX h d _ _ hY ↦ (h₂ sX hX h d hY).2 ‹_› }⟩

end MMP.Resolution
