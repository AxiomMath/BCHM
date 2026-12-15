module
public import MMP.LinearAlgebra.LatticePairing

/-!
# The order function of a finite set of lattice points

Let `N` be a lattice, `M = Module.Dual ℤ N` its dual lattice, `M_ℝ = ℝ ⊗[ℤ] M`, `N_ℝ = ℝ ⊗[ℤ] N`,
and `⟨·, ·⟩ : M_ℝ × N_ℝ → ℝ` the evaluation pairing extended to real scalars. Let `σ ⊆ N_ℝ` be a
convex cone and let `A` be a finite nonempty set of points `a ∈ M` with `⟨a, u⟩ ≥ 0` for all
`u ∈ σ`, i.e. `A ⊆ toricMonoid ℝ LinearMap.id σ`. The *order function* of `A` is the function
`σ → ℝ` sending `u` to `min_{a ∈ A} ⟨a, u⟩`; it is concave and piecewise linear.

## Main definitions

* `orderFunction 𝕜 p A hA`: for a commutative semiring `R`, `R`-modules `M` and `N`, a pairing
  `p : M →ₗ[R] N →ₗ[R] R`, a commutative `R`-algebra `𝕜` with a linear order and a nonempty finite
  set `A : Finset M`, the function `u ↦ min_{a ∈ A} ⟨1 ⊗ₜ a, u⟩` on `𝕜 ⊗[R] N`, where `⟨·, ·⟩`
  is `pairingBaseChange 𝕜 p`.

## Implementation notes

The minimum is Mathlib's `Finset.inf'`, which needs the nonemptiness proof `hA : A.Nonempty`;
the definition is an abbreviation, so the API of `Finset.inf'` (`Finset.inf'_le`,
`Finset.le_inf'_iff`, `Finset.exists_mem_eq_inf'`) applies to it directly.

The function is defined on the whole space `𝕜 ⊗[R] N` rather than on the cone `σ`, and without the
hypothesis on `A`: neither is needed to form the minimum. For `R = ℤ`, `M = Module.Dual ℤ N`,
`p = LinearMap.id` and `𝕜 = ℝ`, the order function of `A` is the restriction of
`orderFunction ℝ LinearMap.id A hA` to `σ`.

## References

* [G. Kempf, F. Knudsen, D. Mumford, B. Saint-Donat, *Toroidal Embeddings I*][KKMS73], §I.2
-/

open TensorProduct

@[expose] public section

namespace MMP

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

/-- Let `R` be a commutative semiring, `M` and `N` be `R`-modules, `p : M →ₗ[R] N →ₗ[R] R` a
pairing and `𝕜` a commutative `R`-algebra with a linear order. For a nonempty finite set
`A : Finset M`, its order function is the function on `𝕜 ⊗[R] N` sending `u` to the minimum over
`a ∈ A` of `pairingBaseChange 𝕜 p (1 ⊗ₜ a) u`. -/
@[mmp "def_tsr_order_function"]
public noncomputable abbrev orderFunction (𝕜 : Type*) [CommSemiring 𝕜] [LinearOrder 𝕜]
    [Algebra R 𝕜] (p : M →ₗ[R] N →ₗ[R] R) (A : Finset M) (hA : A.Nonempty) (u : 𝕜 ⊗[R] N) :
    𝕜 :=
  A.inf' hA fun a => pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[R] a) u

end MMP

end
