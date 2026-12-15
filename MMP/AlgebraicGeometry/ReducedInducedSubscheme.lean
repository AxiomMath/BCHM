module
public import MMP.Attr
public import StacksFrontier.AlgebraicGeometry.Properties.ReducedClosedSubscheme

/-!
# The reduced induced closed subscheme structure

For a scheme `X` and a closed subset `T ⊆ X`, the ideal sheaf
`AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal T` is the unique ideal sheaf `I` on `X`
whose closed subscheme is reduced and has underlying set `T`. On every affine open `U`, a section
`f ∈ Γ(X, U)` lies in `I(U)` exactly when `f` vanishes at every point of `T`, i.e. when the
non-vanishing locus `D(f)` misses `T`.

## Main results

* `existsUnique_isReduced_subscheme_support_eq`: uniqueness of the reduced closed subscheme with
  a given support, and the description of its ideal sheaf by vanishing.

## Implementation notes

Closed subschemes of `X` are encoded by `X.IdealSheafData`, with closed subscheme `I.subscheme` and
underlying closed set `I.support`. An ideal sheaf datum is determined by its values on affine
opens, so the description of the ideal is stated on affine opens. A section `f` vanishes at `x`
when `x ∉ X.basicOpen f`; since `X.basicOpen f ⊆ U`, this condition is only non-vacuous at the
points of `T ∩ U`.
-/

open AlgebraicGeometry TopologicalSpace

namespace MMP

universe u

/-- On a scheme `X`, for a closed subset `T` there is exactly one ideal sheaf whose closed
subscheme is reduced with support `T`, and its sections over an affine open `U` are exactly the
`f ∈ Γ(X, U)` vanishing at every point of `T`. -/
@[mmp "lem_tsr_lib_reduced_closed_unique"]
public theorem existsUnique_isReduced_subscheme_support_eq {X : Scheme.{u}} (T : Closeds X) :
    (∃! I : X.IdealSheafData, IsReduced I.subscheme ∧ I.support = T) ∧
      ∀ I : X.IdealSheafData, IsReduced I.subscheme → I.support = T →
        ∀ (U : X.affineOpens) (f : Γ(X, U)),
          f ∈ I.ideal U ↔ ∀ x ∈ (T : Set X), x ∉ X.basicOpen f := by
  have key : ∀ I : X.IdealSheafData, IsReduced I.subscheme → I.support = T →
      I = Scheme.IdealSheafData.vanishingIdeal T := fun I _ h =>
    Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme I T h
  have hex : IsReduced (Scheme.IdealSheafData.vanishingIdeal T).subscheme ∧
      (Scheme.IdealSheafData.vanishingIdeal T).support = T :=
    ⟨Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal T,
      SetLike.coe_injective (Scheme.IdealSheafData.coe_support_vanishingIdeal T)⟩
  refine ⟨⟨_, hex, fun I hI => key I hI.1 hI.2⟩, fun I hI hIT U f => ?_⟩
  obtain rfl := key I hI hIT
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal, PrimeSpectrum.mem_vanishingIdeal]
  constructor
  · intro h x hxT hxf
    have hxU : x ∈ U.1 := X.basicOpen_le f hxf
    obtain ⟨p, rfl⟩ : x ∈ Set.range U.2.fromSpec := by rw [U.2.range_fromSpec]; exact hxU
    have hp : p ∈ PrimeSpectrum.basicOpen f := by
      rw [← U.2.fromSpec_preimage_basicOpen]; exact hxf
    exact hp (h p hxT)
  · intro h p hpT
    by_contra hf
    have hp : p ∈ U.2.fromSpec ⁻¹ᵁ X.basicOpen f := by
      rw [U.2.fromSpec_preimage_basicOpen]; exact hf
    exact h _ hpT hp

end MMP
