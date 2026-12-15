module
public import MMP.Attr
public import MMP.Analysis.Convex.RationalCone.Defs
public import MMP.Analysis.Convex.RationalCone.DualCone

/-!
# Faces of a cone

Let `N` be a lattice with dual lattice `M = Hom(N, ℤ)`, and let `⟨m, u⟩` denote the ℝ-bilinear
extension of the evaluation pairing `M × N → ℤ` to `ℝ ⊗[ℤ] M` and `ℝ ⊗[ℤ] N`. The dual cone of a
cone `σ ⊆ ℝ ⊗[ℤ] N` is `σ^∨ = {m ∈ ℝ ⊗[ℤ] M : ⟨m, u⟩ ≥ 0 for all u ∈ σ}`, and for `m ∈ ℝ ⊗[ℤ] M`
write `m^⊥ = {u ∈ ℝ ⊗[ℤ] N : ⟨m, u⟩ = 0}`. A *face* of `σ` is a subset of the form `σ ∩ m^⊥` with
`m ∈ σ^∨`; in particular `σ = σ ∩ 0^⊥` is a face of `σ`.

More generally, let `R` be a commutative semiring, `A` an ordered commutative semiring that is an
`R`-algebra, and `p : M →ₗ[R] N →ₗ[R] R` an `R`-bilinear pairing of `R`-modules `M` and `N`.
`PointedCone.IsExposedFaceOf p τ σ` says that the pointed cone `τ` in `A ⊗[R] N` equals `σ ∩ m^⊥`
for some `m` in the dual cone of the pointed cone `σ` in `A ⊗[R] N`, where `⟨m, u⟩` is the
`A`-bilinear extension of `p` to `A ⊗[R] M` and `A ⊗[R] N`.

## Main definitions

* `PointedCone.IsExposedFaceOf`: for a pairing `p : M →ₗ[R] N →ₗ[R] R` and pointed cones `τ σ`
  in `A ⊗[R] N`, the cone `τ` is `σ ∩ m^⊥` for some `m` in the dual cone of `σ`.

## Implementation notes

`PointedCone.IsExposedFaceOf` makes sense for every pointed cone `σ`, so no finiteness or strict
convexity is assumed. The dual cone `σ^∨ ⊆ A ⊗[R] M` is `dualConeBaseChange A p.flip σ`, and `m^⊥`
is the set of `u` with `pairingBaseChange A p.flip u m = 0`, where `pairingBaseChange A p.flip`
sends `(u, m)` to `⟨m, u⟩`. A face is recorded as a pointed cone `τ` whose underlying set is
`σ ∩ m^⊥`.

Mathlib's `_root_.PointedCone.IsFaceOf` is the combinatorial notion of a face as an extreme
subset. For polyhedral cones it agrees with `PointedCone.IsExposedFaceOf`.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §1.2
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §1.2
-/

open TensorProduct

@[expose] public section

namespace MMP

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

/-- The pointed cone `τ ⊆ A ⊗[R] N` is a *face* of the pointed cone `σ ⊆ A ⊗[R] N` with respect to
the pairing `p : M →ₗ[R] N →ₗ[R] R` if `τ = σ ∩ m^⊥` for some `m` in the dual cone
`dualConeBaseChange A p.flip σ`, where `m^⊥` is the set of `u` with
`pairingBaseChange A p.flip u m = 0`. For a lattice `N` with dual lattice `M`, `A = ℝ` and `p` the
evaluation pairing, the faces of a cone `σ ⊆ ℝ ⊗[ℤ] N` are the pointed cones `τ` with
`PointedCone.IsExposedFaceOf p τ σ`. -/
@[mmp "def_tsr_face"]
public def PointedCone.IsExposedFaceOf {A : Type*} [CommSemiring A] [PartialOrder A]
    [IsOrderedRing A] [Algebra R A] (p : M →ₗ[R] N →ₗ[R] R)
    (τ σ : _root_.PointedCone A (A ⊗[R] N)) : Prop :=
  ∃ m ∈ dualConeBaseChange A p.flip (σ : Set (A ⊗[R] N)),
    (τ : Set (A ⊗[R] N)) = (σ : Set (A ⊗[R] N)) ∩ {u | pairingBaseChange A p.flip u m = 0}

end MMP

end
