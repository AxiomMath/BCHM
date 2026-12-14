module

public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import MMP.AlgebraicGeometry.Singularities.Basic

/-!
# Lifted dual lattices and nonvanishing of rational top forms

An affine toric variety `X_σ` is built from a lattice `M` in perfect pairing with a lattice `N`.
When `N` lives in `Type` and the variety is wanted in a universe `w`, the natural choice of `M` is
the dual `Hom(N, ℤ)` lifted to `ULift.{w} (Hom(N, ℤ))`, paired with `N` by evaluation. This file
records that pairing and the facts about the lattice `M` the toric constructions need: a module in
perfect pairing with a finite free module is itself finite and free, and a free `ℤ`-module is
torsion-free. It also records that `AddMonoidAlgebra.mapDomain f` respects supports, which is how
the semigroup algebras `k[P_σ]` are transported along isomorphisms of lattices.

Finally, a rational `n`-form `ω` on an integral scheme vanishes exactly when the rational
`1`-canonical form `ω^{⊗1}` does.

## Main definitions

* `Module.uliftDualPairing R M`: the evaluation pairing `ULift.{w} (Dual R M) × M → R`.

## Main results

* `Module.Free.of_isPerfPair`, `Module.Finite.of_isPerfPair`: a module in perfect pairing with a
  finite free module is finite and free.
* `Module.Free.isAddTorsionFree`: a free `ℤ`-module is torsion-free.
* `AddMonoidAlgebra.mapDomain_mem_supported`: `mapDomain f` maps elements supported on `s` to
  elements supported on `t` whenever `f` maps `s` into `t`.
* `MMP.Mori.RationalTopForms.toPluriForms_eq_zero_iff`: `ω^{⊗1} = 0` if and only if `ω = 0`.
-/

@[expose] public section

universe w u

namespace Module

section ULiftDual

variable (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The evaluation pairing `ULift.{w} (Dual R M) × M → R`, that is, `Module.dualPairing`
precomposed with `ULift.moduleEquiv`. It presents a copy of the dual of `M` in an arbitrary
universe `w` as a lattice in perfect pairing with `M`. -/
def uliftDualPairing : ULift.{w} (Dual R M) →ₗ[R] M →ₗ[R] R :=
  dualPairing R M ∘ₗ ULift.moduleEquiv.toLinearMap

variable {R M}

@[simp]
theorem uliftDualPairing_apply (f : ULift.{w} (Dual R M)) (x : M) :
    uliftDualPairing R M f x = f.down x :=
  rfl

instance [IsReflexive R M] : (uliftDualPairing.{w} R M).IsPerfPair :=
  .of_bijective _ ULift.moduleEquiv.bijective

end ULiftDual

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [Free R N] [Module.Finite R N]

/-- A module in perfect pairing with a finite free module is free. -/
theorem Free.of_isPerfPair (p : M →ₗ[R] N →ₗ[R] R) [p.IsPerfPair] : Free R M :=
  .of_equiv p.toPerfPair.symm

/-- A module in perfect pairing with a finite free module is finite. -/
theorem Finite.of_isPerfPair (p : M →ₗ[R] N →ₗ[R] R) [p.IsPerfPair] : Module.Finite R M :=
  .equiv p.toPerfPair.symm

/-- A free `ℤ`-module is torsion-free as an additive group. -/
theorem Free.isAddTorsionFree (G : Type*) [AddCommGroup G] [Free ℤ G] : IsAddTorsionFree G := by
  have := isTorsionFree_int_iff_isAddTorsionFree.1 (inferInstance : IsTorsionFree ℤ G)
  infer_instance

end Module

namespace AddMonoidAlgebra

/-- `mapDomain f` carries an element supported on `s` to one supported on `t` whenever `f` maps
`s` into `t`. -/
theorem mapDomain_mem_supported {R S M M' : Type*} [Semiring R] [Semiring S] [Module R S]
    {f : M → M'} {s : Set M} {t : Set M'} (hf : Set.MapsTo f s t) {x : AddMonoidAlgebra S M}
    (hx : x ∈ supported R S s) : mapDomain f x ∈ supported R S t := by
  classical
  rw [mem_supported] at hx ⊢
  intro t ht
  rw [coeff_mapDomain] at ht
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support (Finset.mem_coe.1 ht))
  exact hf (hx hm)

end AddMonoidAlgebra

namespace MMP.Mori.RationalTopForms

open AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] {sX : X ⟶ Spec (.of k)} {n : ℕ}

/-- A rational `n`-form vanishes exactly when it vanishes as a rational `1`-canonical form. -/
@[simp]
theorem toPluriForms_eq_zero_iff {ω : RationalTopForms sX n} :
    ω.toPluriForms sX = 0 ↔ ω = 0 := by
  letI := functionFieldAlgebra sX
  refine ⟨fun h => ?_, fun h => ?_⟩
  · replace h : PiTensorProduct.tprod X.functionField
        (fun _ : Fin 1 => (ω : ⋀[X.functionField]^n Ω[X.functionField⁄k])) = 0 := h
    have h' := congrArg (PiTensorProduct.subsingletonEquiv (0 : Fin 1)) h
    rwa [PiTensorProduct.subsingletonEquiv_apply_tprod, map_zero] at h'
  · exact (PiTensorProduct.tprod X.functionField).map_coord_zero (0 : Fin 1) h

/-- A nonzero rational top form is nonzero as a rational `1`-canonical form. -/
theorem toPluriForms_ne_zero {ω : RationalTopForms sX n} (hω : ω ≠ 0) :
    ω.toPluriForms sX ≠ 0 :=
  toPluriForms_eq_zero_iff.not.2 hω

end MMP.Mori.RationalTopForms
