module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.ToricBoundary
public import MMP.Algebra.Monoid.ToricMonoid
public import MMP.AlgebraicGeometry.Toric.BoundaryComponentIdealMonomials
public import MMP.AlgebraicGeometry.Toric.ToricBoundaryDivisor
public import MMP.RingTheory.MonoidAlgebra.ToricNormal
public import MMP.AlgebraicGeometry.Toric.TorusPrincipalOpen

/-!
# The zero locus of a monomial on an affine toric variety

Let `P` be a toric monoid, `k` a field and `x ∈ P`. On `𝔸_P = Spec k[P]` the zero locus
`V(χ^x)` of the monomial `χ^x` is the union of those irreducible components `E` of the toric
boundary `∂𝔸_P` along which `χ^x` vanishes to order at least one, i.e. with `v_E(x) ≥ 1`, where
`v_E` is the valuation of the discrete valuation ring `k[P]_{I_E}`.

## Main results

* `IsToricAddMonoid.zeroLocus_of'_eq_iUnion`: `V(χ^x)` is the union of the components `E` of
  `∂𝔸_P` with `1 ≤ v_E(χ^x)`.

## Implementation notes

An irreducible component of `∂𝔸_P` is an irreducible closed subset `Z` of `𝔸_P` maximal among
those contained in the support of `monoidToricBoundary k P`; its prime ideal
`PrimeSpectrum.vanishingIdeal Z` is recorded as the ideal of a point `p`, so that the localization
is `Localization.AtPrime p.asIdeal`, and `v_E(χ^x)` is `Ring.ord` of the image of `χ^x` there. The
point `p` is the generic point of `Z`, so it is unique. The statement is given over an arbitrary
field `k` rather than over `ℂ` as in [ATW_relative].

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW_relative]
-/

open AlgebraicGeometry TopologicalSpace

namespace MMP.IsToricAddMonoid

universe u

/-- The support of the toric boundary is the closure of the complement of the torus. -/
private lemma coe_support_monoidToricBoundary (k : Type u) [Field k] (P : Type u)
    [AddCommMonoid P] :
    ((monoidToricBoundary k P).support : Set (Spec (.of (AddMonoidAlgebra k P)))) =
      closure (Set.range (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
        (Algebra.GrothendieckAddGroup.of (M := P))))).base)ᶜ := by
  unfold monoidToricBoundary
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rfl

/-- Any prime of `k[P]` containing a monomial lies in the support of the toric boundary. -/
private theorem mem_support_of_of'_mem (k : Type u) [Field k] (P : Type u) [AddCommMonoid P]
    (x : P) (y : Spec (.of (AddMonoidAlgebra k P)))
    (h : AddMonoidAlgebra.of' k P x ∈ y.asIdeal) :
    y ∈ ((monoidToricBoundary k P).support : Set (Spec (.of (AddMonoidAlgebra k P)))) := by
  rw [coe_support_monoidToricBoundary]
  by_contra hy
  have hyT : y ∈ Set.range (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
        (Algebra.GrothendieckAddGroup.of (M := P))))).base := by
    by_contra hT
    exact hy (subset_closure hT)
  obtain ⟨℘, h℘⟩ := hyT
  have hmem := Ideal.mem_comap.1 (h℘ ▸ h)
  have hunit : IsUnit (AddMonoidAlgebra.mapDomainRingHom k
      (Algebra.GrothendieckAddGroup.of (M := P)) (AddMonoidAlgebra.of' k P x)) := by
    refine IsUnit.of_mul_eq_one (AddMonoidAlgebra.of' k _
      (-(Algebra.GrothendieckAddGroup.of (M := P) x))) ?_
    simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.one_def]
    congr 1
    exact add_neg_cancel _
  exact ℘.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hunit)

/-- The toric boundary of `𝔸_P` is the zero locus of a single monomial `χ^{q₀}`. -/
private lemma exists_mem_support_iff (k : Type u) [Field k] (Q : Type u) [AddCommMonoid Q]
    [IsToricAddMonoid Q] :
    ∃ q₀ : Q, ∀ y : Spec (.of (AddMonoidAlgebra k Q)),
      y ∈ ((monoidToricBoundary k Q).support : Set (Spec (.of (AddMonoidAlgebra k Q)))) ↔
        AddMonoidAlgebra.of' k Q q₀ ∈ y.asIdeal := by
  classical
  obtain ⟨s, hs⟩ := AddMonoid.exists_of_isAddFG Q
  have hg : AddSubmonoid.closure (Set.range (Subtype.val : s → Q)) = ⊤ := by
    rwa [Subtype.range_coe]
  obtain ⟨-, hrange⟩ := MMP.isOpenImmersion_and_range_eq_basicOpen_of_closure_range_eq_top k
    (Subtype.val : s → Q) hg
  refine ⟨∑ i : s, (i : Q), fun y => ?_⟩
  set T := Set.range (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
    (Algebra.GrothendieckAddGroup.of (M := Q))))).base with hT
  have hsupp : ((monoidToricBoundary k Q).support : Set (Spec (.of (AddMonoidAlgebra k Q)))) =
      closure Tᶜ := coe_support_monoidToricBoundary k Q
  have hopen : IsClosed Tᶜ := by
    rw [hrange]
    exact (PrimeSpectrum.basicOpen _).isOpen.isClosed_compl
  rw [hsupp, hopen.closure_eq, Set.mem_compl_iff, hrange]
  exact not_not

/-- A prime containing a monomial specializes from a height-at-most-one prime containing it. -/
private lemma exists_height_le_one_of'_mem (k : Type u) [Field k] (P : Type u)
    [AddCommMonoid P] [IsToricAddMonoid P] (x : P) (a : Spec (.of (AddMonoidAlgebra k P)))
    (ha' : AddMonoidAlgebra.of' k P x ∈ a.asIdeal) :
    ∃ y : Spec (.of (AddMonoidAlgebra k P)), AddMonoidAlgebra.of' k P x ∈ y.asIdeal ∧
      y.asIdeal.height ≤ 1 ∧ a ∈ closure ({y} : Set (Spec (.of (AddMonoidAlgebra k P)))) := by
  obtain ⟨hD, hN, -⟩ := isDomain_isNoetherianRing_isIntegrallyClosed_addMonoidAlgebra k P
  haveI := a.isPrime
  obtain ⟨q, hq, hqa⟩ := Ideal.exists_minimalPrimes_le
    (show Ideal.span {AddMonoidAlgebra.of' k P x} ≤ a.asIdeal by
      rwa [Ideal.span_singleton_le_iff_mem])
  have hheight : q.height ≤ 1 :=
    Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hq
  exact ⟨⟨q, hq.1.1⟩, hq.1.2 (Ideal.subset_span rfl), hheight,
    specializes_iff_mem_closure.1 ((PrimeSpectrum.le_iff_specializes ⟨q, hq.1.1⟩ a).1 hqa)⟩

/-- The closure of a point of height at most one in the toric boundary is an irreducible
component of it. -/
private lemma maximal_closure_singleton (k : Type u) [Field k] (P : Type u)
    [AddCommMonoid P] [IsToricAddMonoid P] (q₀ : P)
    (hq₀ : ∀ y : Spec (.of (AddMonoidAlgebra k P)),
      y ∈ ((monoidToricBoundary k P).support : Set (Spec (.of (AddMonoidAlgebra k P)))) ↔
        AddMonoidAlgebra.of' k P q₀ ∈ y.asIdeal)
    (y : Spec (.of (AddMonoidAlgebra k P))) (hheight : y.asIdeal.height ≤ 1)
    (hyS : y ∈ ((monoidToricBoundary k P).support : Set (Spec (.of (AddMonoidAlgebra k P))))) :
    Maximal (fun W : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k P))) ↦
        (W : Set (Spec (.of (AddMonoidAlgebra k P)))) ⊆ (monoidToricBoundary k P).support)
      ⟨closure {y}, isIrreducible_singleton.closure, isClosed_closure⟩ := by
  obtain ⟨hD, hN, -⟩ := isDomain_isNoetherianRing_isIntegrallyClosed_addMonoidAlgebra k P
  have h0' : AddMonoidAlgebra.of' k P q₀ ≠ 0 := by
    rw [AddMonoidAlgebra.of'_apply]
    exact AddMonoidAlgebra.single_ne_zero.2 one_ne_zero
  refine ⟨closure_minimal (Set.singleton_subset_iff.2 hyS)
    (monoidToricBoundary k P).support.isClosed, ?_⟩
  intro W hWS hZW
  obtain ⟨w, hw⟩ := QuasiSober.sober W.isIrreducible W.isClosed
  have hWw : (W : Set (Spec (.of (AddMonoidAlgebra k P)))) = closure {w} := hw.def.symm
  have hwW : w ∈ (W : Set (Spec (.of (AddMonoidAlgebra k P)))) := by
    rw [hWw]; exact subset_closure rfl
  have hyW : y ∈ (W : Set (Spec (.of (AddMonoidAlgebra k P)))) := hZW (subset_closure rfl)
  rw [hWw] at hyW
  have hwy : w.asIdeal ≤ y.asIdeal :=
    (PrimeSpectrum.le_iff_specializes w y).2 (specializes_iff_mem_closure.2 hyW)
  have hwne : w.asIdeal ≠ ⊥ := by
    intro h0
    have := (hq₀ w).1 (hWS hwW)
    rw [h0, Ideal.mem_bot] at this
    exact h0' this
  have hyw : y.asIdeal ≤ w.asIdeal := by
    by_contra hnle
    have hlt : w.asIdeal < y.asIdeal := lt_of_le_of_ne hwy fun h => hnle h.ge
    haveI := w.isPrime
    have h1 : w.asIdeal.height < y.asIdeal.height := Ideal.height_strict_mono_of_isPrime hlt
    have h2 : w.asIdeal.height = 0 := Order.lt_one_iff.1 (lt_of_lt_of_le h1 hheight)
    rw [Ideal.height_eq_zero_iff, IsDomain.minimalPrimes_eq_singleton_bot] at h2
    exact hwne h2
  have hwZ : w ∈ closure ({y} : Set (Spec (.of (AddMonoidAlgebra k P)))) :=
    specializes_iff_mem_closure.1 ((PrimeSpectrum.le_iff_specializes y w).1 hyw)
  show (W : Set (Spec (.of (AddMonoidAlgebra k P)))) ⊆ closure {y}
  rw [hWw]
  exact closure_minimal (Set.singleton_subset_iff.2 hwZ) isClosed_closure

/-- **The zero locus of a monomial.** Let `P` be a toric monoid, `k` a field and `x ∈ P`. Then
the zero locus of `χ^x` in `𝔸_P = Spec k[P]` is the union of the irreducible components `Z` of
the toric boundary `∂𝔸_P` such that, for the prime ideal `p` of `Z`, the valuation of `χ^x` in
the discrete valuation ring `k[P]_p` is at least one. -/
@[mmp "lem_tzn1_qt_model_torific_zero_locus"]
public theorem zeroLocus_of'_eq_iUnion (k : Type u) [Field k] (P : Type u)
    [AddCommMonoid P] [IsToricAddMonoid P] (x : P) :
    (PrimeSpectrum.zeroLocus {AddMonoidAlgebra.of' k P x} :
        Set (Spec (.of (AddMonoidAlgebra k P)))) =
      ⋃ (Z : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k P))))
        (_ : Maximal (fun W : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k P))) ↦
          (W : Set (Spec (.of (AddMonoidAlgebra k P)))) ⊆ (monoidToricBoundary k P).support) Z)
        (p : PrimeSpectrum (AddMonoidAlgebra k P))
        (_ : p.asIdeal = PrimeSpectrum.vanishingIdeal (Z : Set (Spec (.of (AddMonoidAlgebra k P)))))
        (_ : 1 ≤ Ring.ord (Localization.AtPrime p.asIdeal)
          (algebraMap (AddMonoidAlgebra k P) (Localization.AtPrime p.asIdeal)
            (AddMonoidAlgebra.of' k P x))),
        (Z : Set (Spec (.of (AddMonoidAlgebra k P)))) := by
  classical
  obtain ⟨q₀, hq₀⟩ := exists_mem_support_iff k P
  ext a
  constructor
  · intro ha
    have ha' : AddMonoidAlgebra.of' k P x ∈ a.asIdeal := by
      simpa [PrimeSpectrum.mem_zeroLocus] using ha
    obtain ⟨y, hxq, hheight, hay⟩ := exists_height_le_one_of'_mem k P x a ha'
    have hyS : y ∈ ((monoidToricBoundary k P).support :
        Set (Spec (.of (AddMonoidAlgebra k P)))) :=
      mem_support_of_of'_mem k P x y hxq
    let Z : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k P))) :=
      ⟨closure {y}, isIrreducible_singleton.closure, isClosed_closure⟩
    have hZ : Maximal (fun W : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k P))) ↦
        (W : Set (Spec (.of (AddMonoidAlgebra k P)))) ⊆ (monoidToricBoundary k P).support) Z :=
      maximal_closure_singleton k P q₀ hq₀ y hheight hyS
    have hp : y.asIdeal = PrimeSpectrum.vanishingIdeal
        (Z : Set (Spec (.of (AddMonoidAlgebra k P)))) := by
      have := PrimeSpectrum.vanishingIdeal_closure
        ({(⟨y.asIdeal, y.isPrime⟩ : PrimeSpectrum (AddMonoidAlgebra k P))} : Set _)
      rw [PrimeSpectrum.vanishingIdeal_singleton] at this
      exact this.symm
    have hord := (of'_mem_iff_one_le_ord k P Z hZ y hp x).1 hxq
    exact Set.mem_iUnion₂.2 ⟨Z, hZ, Set.mem_iUnion₂.2 ⟨y, hp, Set.mem_iUnion.2 ⟨hord, hay⟩⟩⟩
  · intro h
    obtain ⟨Z, h⟩ := Set.mem_iUnion.1 h
    obtain ⟨hZ, h⟩ := Set.mem_iUnion.1 h
    obtain ⟨p, h⟩ := Set.mem_iUnion.1 h
    obtain ⟨hp, h⟩ := Set.mem_iUnion.1 h
    obtain ⟨hord, haZ⟩ := Set.mem_iUnion.1 h
    have hxp : AddMonoidAlgebra.of' k P x ∈ p.asIdeal :=
      (of'_mem_iff_one_le_ord k P Z hZ p hp x).2 hord
    rw [hp] at hxp
    have := (PrimeSpectrum.mem_vanishingIdeal
      (show Set (PrimeSpectrum (AddMonoidAlgebra k P)) from
        (Z : Set (Spec (.of (AddMonoidAlgebra k P))))) (AddMonoidAlgebra.of' k P x)).1 hxp a haZ
    simpa [PrimeSpectrum.mem_zeroLocus] using this

end MMP.IsToricAddMonoid
