module
public import MMP.RingTheory.MonoidAlgebra.OrbitProjection

/-!
# The projection onto a face is a ring homomorphism

Let `σ` be a cone in `A ⊗[R] N`, let `toricMonoid A p σ` be the monoid of lattice points of its
dual cone, and let `F ⊆ σ`. The projection
`orbitProjection k A p σ F : supportedSubalgebra k (toricMonoid A p σ) → k[M]`, which keeps a
character `χ^m` when `⟨m, u⟩ = 0` for all `u ∈ F` and kills it otherwise, sends `1` to `1` and
is multiplicative. On characters this is the statement that for `m` and `m'` in
`toricMonoid A p σ`, the pairing of `m + m'` vanishes on `F` if and only if the pairings of `m`
and of `m'` both do: these pairings are nonnegative on `F ⊆ σ`, so their sum vanishes only if
both do.

## Main results

* `orbitProjection_map_one_and_map_mul`: if `F ⊆ σ`, then `orbitProjection k A p σ F` sends `1`
  to `1` and is multiplicative, so it is a `k`-algebra homomorphism (`AlgHom.ofLinearMap`).

## Implementation notes

The only property of a face used is `F ⊆ σ`, so that is the hypothesis. For a face
`PointedCone.IsExposedFaceOf p F σ` it follows from the set equation `F = σ ∩ m^⊥` via
`Set.inter_subset_left`. The coefficient ring `ℂ` is generalised to any commutative ring `k`,
and `ℝ` to any ordered semiring `A`.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §3.2
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §3.1
-/

open TensorProduct

public section

namespace MMP

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

private lemma single_mem_supportedSubalgebra (k : Type*) [CommRing k] (S : AddSubmonoid M)
    (m : M) (hm : m ∈ S) :
    AddMonoidAlgebra.single m (1 : k) ∈ supportedSubalgebra k S := by
  change _ ∈ AddMonoidAlgebra.supported k k (S : Set M)
  rw [AddMonoidAlgebra.supported_eq_span_single]
  exact Submodule.subset_span ⟨m, hm, rfl⟩

/-- On a character `χ^m` with `m ∈ toricMonoid A p σ`, `orbitProjection k A p σ F` is `χ^m` if
the pairing of `m` vanishes on `F`, and `0` otherwise. -/
private lemma orbitProjection_single (k : Type*) [CommRing k] (A : Type*)
    [CommSemiring A] [PartialOrder A] [IsOrderedRing A] [Algebra R A] (p : M →ₗ[R] N →ₗ[R] R)
    (σ F : Set (A ⊗[R] N)) (m : M) (hm : m ∈ toricMonoid A p σ) :
    orbitProjection k A p σ F ⟨AddMonoidAlgebra.single m (1 : k),
        single_mem_supportedSubalgebra k _ m hm⟩
      = open Classical in if ∀ u ∈ F, pairingBaseChange A p.flip u (1 ⊗ₜ m) = 0 then
          AddMonoidAlgebra.single m (1 : k) else 0 := by
  classical
  rw [orbitProjection, LinearMap.comp_apply]
  have := (AddMonoidAlgebra.basis M k).constr_basis k
    (fun m => open Classical in if ∀ u ∈ F, pairingBaseChange A p.flip u (1 ⊗ₜ m) = 0 then
        AddMonoidAlgebra.of' k M m else 0) m
  rw [AddMonoidAlgebra.basis_apply] at this
  simp only [AlgHom.toLinearMap_apply, Subalgebra.coe_val]
  rw [this]
  simp [AddMonoidAlgebra.of'_apply]

/-- For `F ⊆ σ`, the pairing of `m + m'` vanishes on `F` if and only if the pairings of `m` and
of `m'` both do. -/
public lemma forall_pairingBaseChange_add_eq_zero_iff (A : Type*) [CommSemiring A] [PartialOrder A]
    [IsOrderedRing A] [Algebra R A] (p : M →ₗ[R] N →ₗ[R] R) {σ F : Set (A ⊗[R] N)} (hF : F ⊆ σ)
    {m m' : M} (hm : m ∈ toricMonoid A p σ) (hm' : m' ∈ toricMonoid A p σ) :
    (∀ u ∈ F, pairingBaseChange A p.flip u (1 ⊗ₜ (m + m')) = 0) ↔
      (∀ u ∈ F, pairingBaseChange A p.flip u (1 ⊗ₜ m) = 0) ∧
        (∀ u ∈ F, pairingBaseChange A p.flip u (1 ⊗ₜ m') = 0) := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ u hu => ?_⟩
  · have key : ∀ u ∈ F, pairingBaseChange A p.flip u (1 ⊗ₜ m) = 0 ∧
        pairingBaseChange A p.flip u (1 ⊗ₜ m') = 0 := fun u hu => by
      have h' := h u hu
      rw [TensorProduct.tmul_add, map_add] at h'
      exact (add_eq_zero_iff_of_nonneg (PointedCone.mem_dual.1 hm (hF hu))
        (PointedCone.mem_dual.1 hm' (hF hu))).1 h'
    exact ⟨fun u hu => (key u hu).1, fun u hu => (key u hu).2⟩
  · rw [TensorProduct.tmul_add, map_add, h₁ u hu, h₂ u hu, add_zero]

/-- A linear endomorphism of `k[M]` that is multiplicative on pairs of characters from an additive
submonoid `S` is multiplicative on the span of those characters. -/
public lemma map_mul_of_mem_supported_of_single (k : Type*) [CommRing k] (S : AddSubmonoid M)
    (Ψ : AddMonoidAlgebra k M →ₗ[k] AddMonoidAlgebra k M)
    (hchar : ∀ m ∈ S, ∀ m' ∈ S,
      Ψ (AddMonoidAlgebra.single m (1 : k) * AddMonoidAlgebra.single m' (1 : k)) =
        Ψ (AddMonoidAlgebra.single m (1 : k)) * Ψ (AddMonoidAlgebra.single m' (1 : k)))
    (x y : AddMonoidAlgebra k M) (hx : x ∈ AddMonoidAlgebra.supported k k (S : Set M))
    (hy : y ∈ AddMonoidAlgebra.supported k k (S : Set M)) : Ψ (x * y) = Ψ x * Ψ y := by
  rw [AddMonoidAlgebra.supported_eq_span_single] at hx hy
  induction hx using Submodule.span_induction generalizing y with
  | mem x hx =>
    obtain ⟨m, hm, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨m', hm', rfl⟩ := hy
      exact hchar m hm m' hm'
    | zero => simp
    | add y z _ _ h1 h2 => rw [mul_add, map_add, map_add, mul_add, h1, h2]
    | smul a y _ h => rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, h]
  | zero => simp
  | add x z _ _ h1 h2 =>
    rw [add_mul, map_add, map_add, add_mul, h1 y hy, h2 y hy]
  | smul a x _ h => rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, h y hy]

/-- For `F ⊆ σ`, the projection `orbitProjection k A p σ F` sends `1` to `1` and products to
products. -/
@[mmp "lem_tsr_orbit_projection_hom"]
public theorem orbitProjection_map_one_and_map_mul (k : Type*) [CommRing k] (A : Type*)
    [CommSemiring A] [PartialOrder A] [IsOrderedRing A] [Algebra R A] (p : M →ₗ[R] N →ₗ[R] R)
    {σ F : Set (A ⊗[R] N)} (hF : F ⊆ σ) :
    orbitProjection k A p σ F 1 = 1 ∧
      ∀ x y, orbitProjection k A p σ F (x * y) =
        orbitProjection k A p σ F x * orbitProjection k A p σ F y := by
  classical
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : AddMonoidAlgebra k M →ₗ[k] AddMonoidAlgebra k M,
      ∀ z : supportedSubalgebra k (toricMonoid A p σ), orbitProjection k A p σ F z = Ψ z.1 :=
    ⟨(AddMonoidAlgebra.basis M k).constr k
      (fun m => open Classical in if ∀ u ∈ F, pairingBaseChange A p.flip u (1 ⊗ₜ m) = 0 then
        AddMonoidAlgebra.of' k M m else 0), fun _ => rfl⟩
  have hs : ∀ m (hm : m ∈ toricMonoid A p σ), Ψ (AddMonoidAlgebra.single m (1 : k)) =
      open Classical in if ∀ u ∈ F, pairingBaseChange A p.flip u (1 ⊗ₜ m) = 0 then
          AddMonoidAlgebra.single m (1 : k) else 0 := fun m hm => by
    rw [← hΨ ⟨_, single_mem_supportedSubalgebra k _ m hm⟩]
    exact orbitProjection_single k A p σ F m hm
  have hchar : ∀ m ∈ toricMonoid A p σ, ∀ m' ∈ toricMonoid A p σ,
      Ψ (AddMonoidAlgebra.single m (1 : k) * AddMonoidAlgebra.single m' (1 : k)) =
        Ψ (AddMonoidAlgebra.single m (1 : k)) * Ψ (AddMonoidAlgebra.single m' (1 : k)) := by
    intro m hm m' hm'
    have hadd := forall_pairingBaseChange_add_eq_zero_iff A p hF hm hm'
    rw [AddMonoidAlgebra.single_mul_single, mul_one, hs _ hm, hs _ hm',
      hs _ ((toricMonoid A p σ).add_mem hm hm')]
    by_cases h1 : ∀ u ∈ F, pairingBaseChange A p.flip u (1 ⊗ₜ m) = 0 <;>
    by_cases h2 : ∀ u ∈ F, pairingBaseChange A p.flip u (1 ⊗ₜ m') = 0
    · rw [if_pos h1, if_pos h2, if_pos (hadd.2 ⟨h1, h2⟩),
        AddMonoidAlgebra.single_mul_single, mul_one]
    · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 (hadd.1 h).2), mul_zero]
    · rw [if_neg h1, if_pos h2, if_neg (fun h => h1 (hadd.1 h).1), zero_mul]
    · rw [if_neg h1, if_neg h2, if_neg (fun h => h1 (hadd.1 h).1), zero_mul]
  refine ⟨?_, fun x y => ?_⟩
  · have h1 : (1 : supportedSubalgebra k (toricMonoid A p σ)) =
        ⟨AddMonoidAlgebra.single 0 (1 : k),
          single_mem_supportedSubalgebra k _ 0 (toricMonoid A p σ).zero_mem⟩ :=
      Subtype.ext (by simp [AddMonoidAlgebra.one_def])
    rw [h1, orbitProjection_single k A p σ F 0 (toricMonoid A p σ).zero_mem, if_pos]
    · simp [AddMonoidAlgebra.one_def]
    · intro u _
      simp
  · rw [hΨ, hΨ, hΨ]
    exact map_mul_of_mem_supported_of_single k _ Ψ hchar x.1 y.1 x.2 y.2

end MMP

end
