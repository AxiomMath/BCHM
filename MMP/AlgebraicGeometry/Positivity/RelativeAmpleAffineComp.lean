module
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree

/-!
# Relative ampleness under composition with an affine morphism

Let `X` be a normal Noetherian scheme, `π : X ⟶ Ũ` a morphism of schemes, `ν : Ũ ⟶ U` an affine
morphism (for instance a finite morphism) and `L` a Cartier divisor on `X`. If `L` is `π`-ample
then `L` is `(π ≫ ν)`-ample. For an affine open `W ⊆ U` the preimage `ν⁻¹(W)` is affine, and
`(π ≫ ν)⁻¹(W) = π⁻¹(ν⁻¹(W))`, on which `𝒪_X(L)` is ample by hypothesis.

## Main results

* `IsRelativelyAmpleCartier.comp`: a `π`-ample Cartier divisor is `(π ≫ ν)`-ample for an
  affine morphism `ν`.

## Implementation notes

Stacks Lemma 01VG takes `π` proper, `ν` finite and all schemes varieties. The theorem
`IsRelativelyAmpleCartier.comp` assumes only that `ν` is affine, a finite morphism being affine,
since `π`-ampleness of `L` is ampleness of `𝒪_X(L)` on `π⁻¹(V)` for every affine open `V ⊆ Ũ`.
Properness of `π` and the variety hypotheses are dropped.

## References

* [The Stacks project], Tag 01VG (Morphisms, Section 29.38, Lemma 29.38.5)
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-- **Relative ampleness under composition with an affine morphism.** If a Cartier divisor `L` on
`X` is `π`-ample and `ν` is an affine morphism (e.g. a finite morphism), then `L` is
`(π ≫ ν)`-ample. -/
@[mmp "lem_bmn_stacks_ample_finite"]
public theorem IsRelativelyAmpleCartier.comp {X Ũ U : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] {π : X ⟶ Ũ} (ν : Ũ ⟶ U) [IsAffineHom ν] {L : Divisor X}
    (hL : IsRelativelyAmpleCartier π L) : IsRelativelyAmpleCartier (π ≫ ν) L := by
  obtain ⟨hc, h⟩ := hL
  exact ⟨hc, fun U hU => h (ν ⁻¹ᵁ U) (hU.preimage ν)⟩

end MMP.Flips
