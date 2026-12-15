module
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.Singularities.PairClasses

/-!
# Log canonical boundaries in a translated affine subspace

Let `X` be a normal variety, `V` a set of `ℝ`-divisors on `X` (in [BCHM], an affine subspace of
the space of Weil `ℝ`-divisors) and `A` an `ℝ`-divisor. Then
`𝓛_A(V) = {Δ = A + B : B ∈ V, B ≥ 0, (X, Δ) is a log canonical log pair}`,
and `𝓛(V) = 𝓛_0(V)`.

## Main definitions

* `BCHM.logCanonicalBoundaries`: the set `𝓛_A(V)`.

## Implementation notes

The translate `A + V` is Mathlib's pointwise `A +ᵥ V` (`Set.vaddSet`). Being a log pair is
`BCHM.IsLogPair` and being log canonical is `Flips.IsLogCanonical`, which is stated for a fixed
canonical divisor `K` of `X` of dimension `n`; these are explicit arguments. The set `𝓛(V)` is
`logCanonicalBoundaries sX n K 0 V`. The hypotheses of [BCHM] on `V` (an affine subspace) and `A`
(effective) only describe the setting, so they are not imposed here.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.7
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Pointwise

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- The set `𝓛_A(V) = {Δ = A + B : B ∈ V, B ≥ 0, (X, Δ) is a log canonical log pair}` of
boundaries on the normal variety `X`, log canonicity being taken with respect to the canonical
divisor `K` of `X` of dimension `n`. The set `𝓛(V)` is `logCanonicalBoundaries sX n K 0 V`. -/
@[mmp "def_bcv_cones_lc"]
public def logCanonicalBoundaries {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    (n : ℕ) (K : Divisor X) (A : RDivisor X) (V : Set (RDivisor X)) : Set (RDivisor X) :=
  {Δ ∈ A +ᵥ {B ∈ V | B.IsEffective} | IsLogPair sX Δ ∧ IsLogCanonical sX n K Δ}

end MMP.BCHM

end
