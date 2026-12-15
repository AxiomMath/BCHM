module
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import MMP.Attr

/-!
# Lattices, dual lattices and the real pairing

A *lattice* is a free abelian group `N` of finite rank `n`. The *dual lattice* of `N` is
`M = Hom_ℤ(N, ℤ)`, a free abelian group of rank `n` with the dual basis `e₁*, …, eₙ*` of a basis
`e₁, …, eₙ` of `N`; evaluation identifies `N` with `Hom_ℤ(M, ℤ)`. With `N_ℝ = N ⊗_ℤ ℝ` and
`M_ℝ = M ⊗_ℤ ℝ`, the evaluation pairing `M × N → ℤ` extends `ℝ`-bilinearly to a pairing
`⟨m, u⟩ : M_ℝ × N_ℝ → ℝ`, which identifies `M_ℝ` with the dual vector space of `N_ℝ` and `N_ℝ`
with the dual vector space of `M_ℝ`.

## Main definitions

* `pairingBaseChange`: the `A`-bilinear extension `A ⊗[R] M →ₗ[A] A ⊗[R] N →ₗ[A] A` of an
  `R`-bilinear pairing `p : M →ₗ[R] N →ₗ[R] R`, characterised by
  `⟨a ⊗ₜ m, b ⊗ₜ n⟩ = a * b * p m n`.

## Implementation notes

A lattice is a type `N` with `[AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]`. The rank of
`N` is `Module.finrank ℤ N`, the dual lattice of `N` is `Module.Dual ℤ N`, the dual basis of
`b : Module.Basis ι ℤ N` is `b.dualBasis`, and the identification of `N` with
`Module.Dual ℤ (Module.Dual ℤ N)` is `Module.evalEquiv ℤ N`. The real vector space `N_ℝ = N ⊗_ℤ ℝ`
is `ℝ ⊗[ℤ] N`, with the scalars on the left as for `LinearMap.baseChange`.

A lattice `L` with dual lattice `L'` is encoded as a perfect pairing `p : L' →ₗ[ℤ] L →ₗ[ℤ] ℤ`
(`p.IsPerfPair`), so that `N` and `M` play symmetric roles: the lattice `N` with dual lattice `M`
is `p = LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N`, and the lattice `M` with dual
lattice `N` is `Module.Dual.eval ℤ N`, the flip of `LinearMap.id`. With `L_ℝ = ℝ ⊗[ℤ] L` and
`L'_ℝ = ℝ ⊗[ℤ] L'`, the pairing `L'_ℝ × L_ℝ → ℝ` is `pairingBaseChange ℝ p`, which is defined for
any pairing over any commutative semiring. `pairingBaseChange` is an abbreviation for the composite
of `LinearMap.baseChange` with the lift of `Module.Dual.baseChange`, so the simp lemma
`pairingBaseChange_tmul_tmul` computes `pairingBaseChange` on pure tensors.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §1.2
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §1.2
-/

open TensorProduct

@[expose] public section

namespace MMP

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

/-- The `A`-bilinear extension `⟨·, ·⟩ : A ⊗[R] M → A ⊗[R] N → A` of an `R`-bilinear pairing
`p : M →ₗ[R] N →ₗ[R] R`, so that `⟨a ⊗ₜ m, b ⊗ₜ n⟩ = a * b * p m n`. For a lattice `N`, the
dual lattice `M = Module.Dual ℤ N`, the evaluation pairing `p` and `A = ℝ`, the pairing
`pairingBaseChange ℝ p` is the real pairing `M_ℝ × N_ℝ → ℝ`. -/
@[mmp "def_tsr_lattice"]
public noncomputable abbrev pairingBaseChange (A : Type*) [CommSemiring A] [Algebra R A]
    (p : M →ₗ[R] N →ₗ[R] R) : A ⊗[R] M →ₗ[A] A ⊗[R] N →ₗ[A] A :=
  (Module.Dual.baseChange A (V := N)).liftBaseChange A ∘ₗ p.baseChange A

/-- `pairingBaseChange A p` evaluates on pure tensors as `⟨a ⊗ₜ m, b ⊗ₜ n⟩ = a * b * p m n`, where
`p m n` is viewed in `A` via `algebraMap`. -/
@[simp]
theorem pairingBaseChange_tmul_tmul (A : Type*) [CommSemiring A] [Algebra R A]
    (p : M →ₗ[R] N →ₗ[R] R) (a b : A) (m : M) (n : N) :
    pairingBaseChange A p (a ⊗ₜ[R] m) (b ⊗ₜ[R] n) = a * b * algebraMap R A (p m n) := by
  simp [mul_comm, mul_left_comm, Algebra.smul_def, mul_assoc]

end MMP

end
