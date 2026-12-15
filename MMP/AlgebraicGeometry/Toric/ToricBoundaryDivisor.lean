module
public import MMP.Formalized.def_tzn1_affine_toric
public import MMP.Formalized.lem_tzn1_affine_toric_normal
public import MMP.Formalized.lem_tzn1_affine_toric_torus_principal
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# The toric boundary of an affine toric variety is a divisor

Let `Q` be a toric monoid and `k` a field. The toric boundary `∂𝔸_Q` of the affine toric variety
`𝔸_Q = Spec k[Q]` is empty or of pure codimension one in `𝔸_Q`: every irreducible component of
`∂𝔸_Q` has codimension one. For `q₀` the sum of a finite generating set of `Q`, the toric
boundary `∂𝔸_Q` is the zero locus `V(χ^{q₀})` of the monomial `χ^{q₀}`. If `χ^{q₀}` is not a unit,
then `χ^{q₀}` is a nonzero non-unit of the noetherian domain `k[Q]`, so by Krull's principal ideal
theorem every prime ideal of `k[Q]` minimal over `(χ^{q₀})` has height one.

## Main results

* `coheight_eq_one_of_maximal_subset_support_monoidToricBoundary`: every irreducible component of
  the support of `∂𝔸_Q` has codimension one in `𝔸_Q`.

## Implementation notes

The codimension of an irreducible closed subset `Z` of a topological space `X` is its coheight
`Order.coheight Z` in `TopologicalSpace.IrreducibleCloseds X`, ordered by inclusion: the supremum
of the lengths of chains `Z = Z₀ ⊊ Z₁ ⊊ ⋯ ⊊ Zₙ` of irreducible closed subsets. The irreducible
components of a closed subset `S ⊆ X` are the maximal irreducible closed subsets of `X` contained
in `S`. "Empty or of pure codimension one" is formalized as: every irreducible closed subset
maximal among those contained in the support of `monoidToricBoundary k Q` has coheight one. When
the boundary is empty there are no such subsets.

The field `k` is arbitrary, whereas [ATW_relative] takes `k = ℂ`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW_relative]
-/

open AlgebraicGeometry TopologicalSpace

namespace MMP

universe u

/-- If `S` is the zero locus of `χ` in `Spec R`, then the generic point of every maximal
irreducible closed subset of `S` is a prime minimal over `(χ)`. -/
public theorem asIdeal_irreducibleSetEquivPoints_mem_minimalPrimes_of_maximal
    {R : Type u} [CommRing R] (χ : R) (S : Set (Spec (.of R))) (hSc : IsClosed S)
    (hS : ∀ y : Spec (.of R), y ∈ S ↔ χ ∈ y.asIdeal) (Z : IrreducibleCloseds (Spec (.of R)))
    (hZ : Maximal (fun W : IrreducibleCloseds (Spec (.of R)) ↦ (W : Set (Spec (.of R))) ⊆ S) Z) :
    (irreducibleSetEquivPoints Z).asIdeal ∈ (Ideal.span {χ}).minimalPrimes := by
  set z : Spec (.of R) := irreducibleSetEquivPoints Z with hz
  have hZz : Z = (irreducibleSetEquivPoints (α := Spec (.of R))).symm z := by
    simp [hz]
  have hclz : (Z : Set (Spec (.of R))) = closure {z} := by
    rw [hZz]
    rfl
  have hzS : z ∈ S := hZ.1 (hclz ▸ subset_closure (Set.mem_singleton z) : z ∈ (Z : Set _))
  refine ⟨⟨z.isPrime, ?_⟩, fun q ⟨hq, hIq⟩ hqp => ?_⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    exact (hS z).1 hzS
  · let y : Spec (.of R) := (⟨q, hq⟩ : PrimeSpectrum R)
    have hyS : y ∈ S := (hS y).2 (hIq (Ideal.subset_span rfl))
    have hsub : (closure {y} : Set (Spec (.of R))) ⊆ S :=
      closure_minimal (Set.singleton_subset_iff.2 hyS) hSc
    let W : IrreducibleCloseds (Spec (.of R)) :=
      ⟨closure {y}, isIrreducible_singleton.closure, isClosed_closure⟩
    have hzy : y ⤳ z := (PrimeSpectrum.le_iff_specializes y z).1 hqp
    have hZW : Z ≤ W := by
      change (Z : Set (Spec (.of R))) ⊆ (closure {y} : Set (Spec (.of R)))
      rw [hclz]
      exact closure_minimal (Set.singleton_subset_iff.2 (specializes_iff_mem_closure.1 hzy))
        isClosed_closure
    have : y ∈ (Z : Set (Spec (.of R))) := hZ.2 (y := W) hsub hZW (subset_closure rfl)
    rw [hclz] at this
    exact (PrimeSpectrum.le_iff_specializes z y).2 (specializes_iff_mem_closure.2 this)

/-- **The toric boundary is a divisor.** For a toric monoid `Q` and a field `k`, the toric
boundary `∂𝔸_Q` of `𝔸_Q = Spec k[Q]` is empty or of pure codimension one: every irreducible
component `Z` of its support has codimension one, `Order.coheight Z = 1` in the poset of
irreducible closed subsets of `𝔸_Q`. -/
@[mmp "lem_tzn1_affine_toric_boundary"]
public theorem coheight_eq_one_of_maximal_subset_support_monoidToricBoundary
    (k : Type u) [Field k] (Q : Type u) [AddCommMonoid Q] [IsToricAddMonoid Q]
    (Z : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q))))
    (hZ : Maximal (fun W : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q))) ↦
      (W : Set (Spec (.of (AddMonoidAlgebra k Q)))) ⊆ (monoidToricBoundary k Q).support) Z) :
    Order.coheight Z = 1 := by
  classical
  obtain ⟨hD, hN, -⟩ := isDomain_isNoetherianRing_isIntegrallyClosed_addMonoidAlgebra k Q
  obtain ⟨s, hs⟩ := AddMonoid.exists_of_isAddFG Q
  have hg : AddSubmonoid.closure (Set.range (Subtype.val : s → Q)) = ⊤ := by
    rwa [Subtype.range_coe]
  obtain ⟨-, hrange⟩ := isOpenImmersion_and_range_eq_basicOpen_of_closure_range_eq_top k
    (Subtype.val : s → Q) hg
  set χ : AddMonoidAlgebra k Q := AddMonoidAlgebra.of' k Q (∑ i : s, (i : Q)) with hχ
  have hχ0 : χ ≠ 0 := by
    rw [hχ, AddMonoidAlgebra.of'_apply]
    exact AddMonoidAlgebra.single_ne_zero.2 one_ne_zero
  set T := Set.range (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
    (Algebra.GrothendieckAddGroup.of (M := Q))))).base with hT
  have hsupp : ((monoidToricBoundary k Q).support : Set (Spec (.of (AddMonoidAlgebra k Q)))) =
      closure Tᶜ := by
    unfold monoidToricBoundary
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hcl : ∀ y : Spec (.of (AddMonoidAlgebra k Q)), y ∈ closure Tᶜ ↔ χ ∈ y.asIdeal := by
    intro y
    have hopen : IsClosed Tᶜ := by
      rw [hrange]
      exact (PrimeSpectrum.basicOpen χ).isOpen.isClosed_compl
    rw [hopen.closure_eq, Set.mem_compl_iff, hrange]
    exact not_not
  have hmem := asIdeal_irreducibleSetEquivPoints_mem_minimalPrimes_of_maximal χ (closure Tᶜ)
    isClosed_closure hcl Z (by rw [← hsupp]; exact hZ)
  set z : Spec (.of (AddMonoidAlgebra k Q)) := irreducibleSetEquivPoints Z with hz
  have hZz : Z = (irreducibleSetEquivPoints (α := Spec (.of (AddMonoidAlgebra k Q)))).symm z := by
    simp [hz]
  have hle : z.asIdeal.height ≤ 1 :=
    Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hmem
  have hne : z.asIdeal.height ≠ 0 := by
    intro h0
    haveI : z.asIdeal.IsPrime := z.isPrime
    have hχz : χ ∈ z.asIdeal := by
      obtain ⟨⟨-, h⟩, -⟩ := hmem
      rwa [Ideal.span_singleton_le_iff_mem] at h
    rw [Ideal.height_eq_zero_iff, IsDomain.minimalPrimes_eq_singleton_bot] at h0
    have h1 : z.asIdeal = ⊥ := h0
    rw [h1, Ideal.mem_bot] at hχz
    exact hχ0 hχz
  rw [hZz, Order.coheight_orderIso, ← AlgebraicGeometry.idealHeight_eq_coheight]
  exact le_antisymm hle (ENat.one_le_iff_ne_zero.2 hne)

end MMP
