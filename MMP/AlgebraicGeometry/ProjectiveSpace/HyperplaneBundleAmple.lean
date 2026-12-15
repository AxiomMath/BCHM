module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.VeryAmpleAffineBase

/-!
# The hyperplane bundle of an immersion into projective space is ample

Let `S` be an affine scheme and `ι : X ⟶ ℙ^N_S` a quasi-compact immersion. Then the invertible
sheaf `ι^* 𝒪(1)` on `X` is ample. In particular, for a projective variety `X` over `ℂ` with a
closed immersion `ι : X ⟶ ℙ^N_ℂ`, the hyperplane bundle `ι^* 𝒪_{ℙ^N}(1)` is ample.

## Main results

* `isAmple_pullback_projectiveSpaceTwistingSheaf`: `ι^* 𝒪(1)` is ample.

## Implementation notes

`isAmple_pullback_projectiveSpaceTwistingSheaf` is stated for an arbitrary quasi-compact immersion
into projective space over an affine base, without assuming that the base is `Spec ℂ`, that `X` is
integral, or that the immersion is closed. A closed immersion into `ℙ^N_ℂ` is a quasi-compact
immersion, so the hyperplane bundle of a projective variety over `ℂ` is covered by taking
`S = Spec ℂ`. Projective space and its twisting sheaf are
`AlgebraicGeometry.projectiveSpaceOver` and
`Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf`, and ampleness is
`Stacks.Ample.IsAmple`.

## References

* [Stacks, Tag 01VT](https://stacks.math.columbia.edu/tag/01VT)
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Ample
  Stacks.AmpleProjectiveImmersion

universe u

namespace MMP.Positivity

/-- **The hyperplane bundle is ample.** Let `S` be an affine scheme and `ι : X ⟶ ℙ^N_S` a
quasi-compact immersion (for instance a closed immersion). Then `ι^* 𝒪(1)` is an ample
invertible sheaf on `X`. -/
@[mmp "lem_nak_stacks_hyperplane_ample"]
public theorem isAmple_pullback_projectiveSpaceTwistingSheaf {X S : Scheme.{u}} [IsAffine S]
    (N : ℕ) (ι : X ⟶ projectiveSpaceOver N S) [IsImmersion ι] [QuasiCompact ι] :
    IsAmple X ((Scheme.Modules.pullback ι).obj (projectiveSpaceTwistingSheaf N S)) := by
  set L := (Scheme.Modules.pullback ι).obj (projectiveSpaceTwistingSheaf N S)
  have h5 : ∃ d : ℕ, 1 ≤ d ∧
      HasImmersionTwistOver (ι ≫ projectiveSpaceOver N S ↘ S) (tensorPowModule X L (d : ℤ)) :=
    ⟨1, le_rfl, N, ι, inferInstance, rfl, ⟨tensorPowModuleOneIso X L⟩⟩
  exact ((Stacks.AmpleRelativeFiniteType.tfae_six (ι ≫ projectiveSpaceOver N S ↘ S) L).out
    5 1).1 h5

end MMP.Positivity
