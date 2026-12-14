module
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import MMP.Attr

/-!
# Preimages of affine opens under finite morphisms

Let `f : X ⟶ Y` be a finite morphism of schemes and `U ⊆ Y` an affine open subset. Then
`f⁻¹(U)` is an affine open subset of `X`, and `𝒪_X(f⁻¹(U))` is a finitely generated
`𝒪_Y(U)`-module via `f^# : 𝒪_Y(U) → 𝒪_X(f⁻¹(U))`.

## Main results

* `isAffineOpen_preimage_and_finite_app`: for a finite morphism `f` and an affine open `U`, the
  preimage `f ⁻¹ᵁ U` is affine and `f.app U` is a finite ring homomorphism.

## Implementation notes

`isAffineOpen_preimage_and_finite_app` is stated for an arbitrary finite morphism of schemes rather
than of varieties: neither integrality, separatedness nor finite type over a field is needed.
Finite generation of `𝒪_X(f⁻¹(U))` as an `𝒪_Y(U)`-module is expressed as `RingHom.Finite` of the
ring map `f.app U`.

## References

* [The Stacks Project, Lemma 29.44.2, Tag 01WG][stacks-project]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

/-- If `f : X ⟶ Y` is a finite morphism and `U` is an affine open of `Y`, then `f ⁻¹ᵁ U` is an
affine open of `X` and `𝒪_X(f ⁻¹ᵁ U)` is a finitely generated `𝒪_Y(U)`-module, i.e. the ring
map `f.app U : 𝒪_Y(U) ⟶ 𝒪_X(f ⁻¹ᵁ U)` is finite. -/
@[mmp "lem_bmn_stacks_finite_affine"]
public theorem isAffineOpen_preimage_and_finite_app {X Y : Scheme} (f : X ⟶ Y) [IsFinite f]
    {U : Y.Opens} (hU : IsAffineOpen U) :
    IsAffineOpen (f ⁻¹ᵁ U) ∧ (f.app U).hom.Finite :=
  ⟨hU.preimage f, f.finite_app U hU⟩

end MMP.BCHM
