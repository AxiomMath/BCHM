module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.AffineToricVariety
public import MMP.Analysis.Convex.RationalCone.Defs
public import MMP.RingTheory.MonoidAlgebra.SupportedSubalgebra
public import MMP.Analysis.Convex.RationalCone.ToricMonoid

/-!
# Monoid charts of schemes over an affine toric variety

This file defines monoid charts of a morphism of schemes `ρ : Y → X_σ` to the affine toric variety
`X_σ = Spec ℂ[P_σ]` of a cone `σ` in `N_ℝ = ℝ ⊗ N`, where `N` is a lattice with dual lattice `M`,
`P_σ = σ^∨ ∩ M` is the monoid of lattice points of the dual cone `σ^∨ ⊆ M_ℝ = ℝ ⊗ M`, and
`ℂ[S] ⊆ ℂ[M]` is the subalgebra of the group algebra of `M` spanned by the characters of a
submonoid `S ⊆ M`. A *monoid chart* of `ρ` is a pair `(S, ι)` of a finitely generated submonoid
`S ⊆ M` containing `P_σ` and an open immersion `ι : Spec ℂ[S] → Y` such that `ρ ∘ ι` is the
morphism `Spec ℂ[S] → X_σ` induced by the inclusion `ℂ[P_σ] ⊆ ℂ[S]`.

## Main definitions

* `MonoidChart ρ`: the type of monoid charts `(S, ι)` of a morphism of schemes `ρ : Y → X_σ`.

## Implementation notes

`MonoidChart` is stated in the generality of `affineToricVariety`: for a commutative semiring `R`,
`R`-modules `M` and `N` with a pairing `p : M →ₗ[R] N →ₗ[R] R`, a commutative coefficient ring `k`,
an ordered commutative `R`-algebra `A`, and an arbitrary subset `σ ⊆ A ⊗[R] N`. A monoid chart of
a morphism to the affine toric variety of a cone `σ ⊆ N_ℝ` is the case `k = ℂ`, `A = ℝ`, `R = ℤ`
and `p` the evaluation pairing. No hypothesis on `σ` is needed to form the definition.

A monoid chart carries data (the monoid `S` and the morphism `ι`), so it is a structure rather than
a proposition. Here `X_σ` is `affineToricVariety k A p σ`, `P_σ` is `toricMonoid A p σ`, and `k[S]`
is `supportedSubalgebra k S`, the subalgebra of `k[M] = AddMonoidAlgebra k M` of elements supported
in `S`. The coefficient ring `k` and the character lattice `M` lie in a common universe `u`, so
that `Spec k[S]` and `Y` are schemes in the same universe. The morphism `Spec k[S] → X_σ` is
`Spec.map` of `Subalgebra.inclusion` for the inclusion `k[P_σ] ≤ k[S]`, which follows from
`P_σ ≤ S` by `AddMonoidAlgebra.supported_mono`.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §1.3
-/

open TensorProduct AlgebraicGeometry CategoryTheory

@[expose] public section

namespace MMP

universe u

/-- For a pairing `p : M →ₗ[R] N →ₗ[R] R` of modules over a commutative semiring `R`, a commutative
ring `k`, an ordered commutative `R`-algebra `A` and `σ : Set (A ⊗[R] N)`, a *monoid chart* of a
morphism of schemes `ρ : Y ⟶ affineToricVariety k A p σ` is a finitely generated additive submonoid
`S` of `M` containing `P_σ = toricMonoid A p σ`, together with an open immersion
`ι : Spec k[S] ⟶ Y`, where `k[S] = supportedSubalgebra k S`, such that `ι ≫ ρ` is `Spec.map` of the
inclusion `k[P_σ] ≤ k[S]`. -/
@[mmp "def_tsr_res2_monoid_chart"]
public structure MonoidChart {R N : Type*} {M : Type u} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N] {k : Type u} [CommRing k] {A : Type*}
    [CommSemiring A] [PartialOrder A] [IsOrderedRing A] [Algebra R A]
    {p : M →ₗ[R] N →ₗ[R] R} {σ : Set (A ⊗[R] N)} {Y : Scheme.{u}}
    (ρ : Y ⟶ affineToricVariety k A p σ) where
  /-- The submonoid `S ⊆ M` of the chart. -/
  monoid : AddSubmonoid M
  /-- The submonoid `S` is finitely generated. -/
  fg : monoid.FG
  /-- The submonoid `S` contains `P_σ`. -/
  toricMonoid_le : toricMonoid A p σ ≤ monoid
  /-- The chart morphism `ι : Spec k[S] ⟶ Y`. -/
  ι : Spec (.of (supportedSubalgebra k monoid)) ⟶ Y
  /-- The chart morphism `ι` is an open immersion. -/
  isOpenImmersion : IsOpenImmersion ι
  /-- The composite `ι ≫ ρ` is induced by the inclusion `k[P_σ] ⊆ k[S]`. -/
  ι_comp : ι ≫ ρ = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion
    (fun _ hx => AddMonoidAlgebra.supported_mono (R := k) (S := k) toricMonoid_le hx :
      supportedSubalgebra k (toricMonoid A p σ) ≤ supportedSubalgebra k monoid)).toRingHom)

end MMP

end
