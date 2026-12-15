module
public import Mathlib
public import MMP.Attr
public import MMP.RingTheory.MonoidAlgebra.SupportedSubalgebra
public import MMP.RingTheory.MonoidAlgebra.OrbitProjection

/-!
# The image of the projection onto a face

Let $N$ be a lattice with dual lattice $M$, let $σ ⊆ N_ℝ$ be a cone with monoid of lattice points
$P_σ = σ^∨ ∩ M$, and let $F$ be a face of $σ$. The projection $π_F : k[P_σ] → k[M]$,
`orbitProjection`, keeps the terms $c_m χ^m$ of an element with $m ∈ F^⊥$ and discards the others.
Its image is the semigroup algebra $k[P_σ ∩ F^⊥]$ of the submonoid $P_σ ∩ F^⊥ ⊆ M$: the image is
spanned by the images $π_F(χ^m)$, $m ∈ P_σ$, which are the characters $χ^m$ with $m ∈ P_σ ∩ F^⊥$,
together with $0$.

## Main results

* `range_orbitProjection`: the range of `orbitProjection k A p σ F` is $k[P_σ ∩ F^⊥]$.

## Implementation notes

The statement holds for arbitrary subsets `σ` and `F` of `A ⊗[R] N`, so no face hypothesis is
assumed. The orthogonal $F^⊥$ of `F` in `A ⊗[R] M` is `(Submodule.span A F).orthogonalBilin B` for
the pairing `B = pairingBaseChange A p.flip`, and its lattice points $F^⊥ ∩ M$ form the preimage of
$F^⊥$ under `m ↦ 1 ⊗ₜ m`, exactly as `toricMonoid` is the preimage of the dual cone. The semigroup
algebra $k[P_σ ∩ F^⊥]$ is `supportedSubalgebra` of $P_σ ∩ F^⊥$, compared with the range as a
`k`-submodule of `AddMonoidAlgebra k M`.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §3.2
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §3.1
-/

open TensorProduct

public section

namespace MMP

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

open Classical in
private theorem orbitProjection_apply' (k : Type*) [CommRing k] (A : Type*) [CommSemiring A]
    [PartialOrder A] [IsOrderedRing A] [Algebra R A] (p : M →ₗ[R] N →ₗ[R] R)
    (σ F : Set (A ⊗[R] N)) (y : supportedSubalgebra k (toricMonoid A p σ)) :
    orbitProjection k A p σ F y = Finsupp.sum (y : AddMonoidAlgebra k M).coeff (fun m c => c •
      (if ∀ u ∈ F, pairingBaseChange A p.flip u (1 ⊗ₜ m) = 0 then
         AddMonoidAlgebra.of' k M m else 0)) := by
  rw [orbitProjection, LinearMap.comp_apply, Module.Basis.constr_apply]
  rfl

private theorem mem_orth {A : Type*} [CommSemiring A] [Algebra R A] (p : M →ₗ[R] N →ₗ[R] R)
    (F : Set (A ⊗[R] N)) (m : M) :
    (1 ⊗ₜ m : A ⊗[R] M) ∈ (Submodule.span A F).orthogonalBilin (pairingBaseChange A p.flip) ↔
      ∀ u ∈ F, pairingBaseChange A p.flip u (1 ⊗ₜ m) = 0 := by
  rw [Submodule.mem_orthogonalBilin_iff]
  constructor
  · intro h u hu; exact h u (Submodule.subset_span hu)
  · intro h u hu
    induction hu using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
    | smul a x _ hx => rw [map_smul, LinearMap.smul_apply, hx, smul_zero]

/-- The range of `orbitProjection k A p σ F`, the projection $π_F : k[P_σ] → k[M]$ onto $F$, is the
semigroup algebra $k[P_σ ∩ F^⊥]$, where $P_σ$ is `toricMonoid A p σ` and $F^⊥ ∩ M$ is the set of
`m : M` such that `1 ⊗ₜ m` is orthogonal to every element of `F`. -/
@[mmp "lem_tsr_orbit_projection_image"]
public theorem range_orbitProjection (k : Type*) [CommRing k] (A : Type*) [CommSemiring A]
    [PartialOrder A] [IsOrderedRing A] [Algebra R A] (p : M →ₗ[R] N →ₗ[R] R)
    (σ F : Set (A ⊗[R] N)) :
    LinearMap.range (orbitProjection k A p σ F) =
      Subalgebra.toSubmodule (supportedSubalgebra k (toricMonoid A p σ ⊓
        ((Submodule.span A F).orthogonalBilin (pairingBaseChange A p.flip)).toAddSubmonoid.comap
          (TensorProduct.mk R A M 1).toAddMonoidHom)) := by
  classical
  have hS : ∀ m : M, m ∈ (toricMonoid A p σ ⊓
        ((Submodule.span A F).orthogonalBilin (pairingBaseChange A p.flip)).toAddSubmonoid.comap
          (TensorProduct.mk R A M 1).toAddMonoidHom) ↔ m ∈ toricMonoid A p σ ∧
        ∀ u ∈ F, pairingBaseChange A p.flip u (1 ⊗ₜ m) = 0 := by
    intro m
    rw [AddSubmonoid.mem_inf, AddSubmonoid.mem_comap]
    exact and_congr Iff.rfl (mem_orth p F m)
  ext x
  rw [LinearMap.mem_range, Subalgebra.mem_toSubmodule]
  constructor
  · rintro ⟨y, rfl⟩
    rw [orbitProjection_apply']
    have hy := y.2
    change _ ∈ AddMonoidAlgebra.supported k k _ at hy
    rw [AddMonoidAlgebra.mem_supported] at hy
    change _ ∈ AddMonoidAlgebra.supported k k _
    refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_
    split_ifs with h
    · rw [AddMonoidAlgebra.mem_supported]
      intro a ha
      have ha' : a ∈ ({m} : Finset M) := Finsupp.support_single_subset (by
        simpa [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.coeff_single] using ha)
      have : a = m := by simpa using ha'
      subst this
      exact (hS a).2 ⟨hy hm, h⟩
    · exact Submodule.zero_mem _
  · intro hx
    change _ ∈ AddMonoidAlgebra.supported k k _ at hx
    rw [AddMonoidAlgebra.mem_supported] at hx
    refine ⟨⟨x, ?_⟩, ?_⟩
    · change _ ∈ AddMonoidAlgebra.supported k k _
      rw [AddMonoidAlgebra.mem_supported]
      intro m hm
      exact ((hS m).1 (hx hm)).1
    · rw [orbitProjection_apply']
      have this : ∀ m ∈ x.coeff.support,
          (if ∀ u ∈ F, pairingBaseChange A p.flip u (1 ⊗ₜ m) = 0 then
            AddMonoidAlgebra.of' k M m else 0) = AddMonoidAlgebra.of' k M m := fun m hm =>
        if_pos ((hS m).1 (hx hm)).2
      show Finsupp.sum x.coeff _ = x
      calc _ = Finsupp.sum x.coeff (fun m c => c • AddMonoidAlgebra.of' k M m) :=
            Finsupp.sum_congr (fun m hm => by rw [this m hm])
        _ = x := by
            ext m
            simp [AddMonoidAlgebra.of'_apply]

end MMP

end
