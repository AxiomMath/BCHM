module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.Smooth.SmoothFlagParameters

/-!
# Regular schemes are Cohen–Macaulay

Let `X` be a locally Noetherian scheme all of whose local rings `𝒪_{X,x}` are regular. Then every
local ring `𝒪_{X,x}` is Cohen–Macaulay. Indeed, a minimal generating list `x₁, …, x_d` of the
maximal ideal of the regular local ring `R = 𝒪_{X,x}` has length `d = dim R` and is a regular
sequence, so `depth R ≥ d = dim R`; the reverse inequality `depth R ≤ dim R` holds for every
Noetherian local ring.

## Main results

* `isCohenMacaulayLocalRing_stalk_of_forall_isRegularLocalRing`: the local rings of a locally
  Noetherian scheme with regular local rings are Cohen–Macaulay.

## Implementation notes

A regular scheme is expressed by the hypothesis that every stalk `X.presheaf.stalk x` is a
regular local ring, together with `IsLocallyNoetherian X`.

## References

* [The Stacks project, Tag 00NQ][stacks-project]
-/

universe u

open AlgebraicGeometry IsLocalRing

namespace MMP

/-- **Regular schemes are Cohen–Macaulay.** If every local ring of a locally Noetherian scheme
`X` is regular, then every local ring `𝒪_{X,x}` is Cohen–Macaulay. -/
@[mmp "lem_wpos_stacks_regular_cm"]
public theorem isCohenMacaulayLocalRing_stalk_of_forall_isRegularLocalRing {X : Scheme.{u}}
    [IsLocallyNoetherian X] (hX : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) (x : X) :
    IsCohenMacaulayLocalRing (X.presheaf.stalk x) := by
  set R := X.presheaf.stalk x
  have := hX x
  obtain ⟨s, hcard, hspan⟩ :=
    (IsNoetherian.noetherian (maximalIdeal R)).exists_span_finset_card_eq_spanFinrank
  have hgen : Ideal.ofList s.toList = maximalIdeal R := by
    rw [← hspan]; simp [Ideal.ofList]
  have hlen : s.toList.length = (maximalIdeal R).spanFinrank := by simp [hcard]
  have hreg := ((IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay
    R).1 _ hgen hlen).1
  have hmem : ∀ a ∈ s.toList, a ∈ maximalIdeal R := fun a ha => hgen ▸ Ideal.subset_span ha
  have hdim : ringKrullDim R = (s.toList.length : WithBot ℕ∞) := by
    rw [hlen]; exact IsRegularLocalRing.spanFinrank_maximalIdeal.symm
  exact le_antisymm depthSup_le_supportDim (((Module.supportDim_self_eq_ringKrullDim R).trans
    hdim).trans_le (mod_cast Module.le_depthSup hmem hreg))

end MMP
