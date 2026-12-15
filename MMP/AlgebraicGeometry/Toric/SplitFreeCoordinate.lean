module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.BoundaryComponents
public import MMP.AlgebraicGeometry.Toric.BoundaryValuations
public import MMP.AlgebraicGeometry.Toric.ToricBoundaryDivisor
public import MMP.AlgebraicGeometry.Toric.BoundaryValuationsAux

/-!
# Splitting off a free coordinate of a toric monoid

Let `Q` be a toric monoid and `k` a field. Write `𝔸_Q = Spec k[Q]`, `χ^q ∈ k[Q]` for the monomial
of `q ∈ Q`, and `∂𝔸_Q ⊆ 𝔸_Q` for the toric boundary. Let `Z` be an irreducible component of
`∂𝔸_Q` with generic point `p`, and `v_Z` the valuation of the discrete valuation ring `k[Q]_p`.
Suppose `f ∈ Q` satisfies `v_Z(χ^f) = 1` and `v_{Z'}(χ^f) = 0` for every other component `Z'`,
and let `G = {q ∈ Q | v_Z(χ^q) = 0}`. The map `G × ℕ → Q`, `(g, n) ↦ g + n • f`, is an
isomorphism of monoids. The isomorphism of schemes `𝔸_Q ≅ 𝔸_G × 𝔸¹` induced by the monoid
isomorphism `G × ℕ ≅ Q`, with coordinate `χ^f` on `𝔸¹`, carries the union of the components of
`∂𝔸_Q` other than `Z` onto `∂𝔸_G × 𝔸¹`.

## Main results

* `IsToricAddMonoid.bijective_add_nsmul_of_ord_eq_one`: the map `G × ℕ → Q`, `(g, n) ↦ g + n • f`,
  is bijective, and the union of the components of `∂𝔸_Q` other than `Z` is the preimage of `∂𝔸_G`
  under `𝔸_Q → 𝔸_G`.

## Implementation notes

A component of `∂𝔸_Q` is an irreducible closed subset `Z` of `𝔸_Q` maximal among those contained
in the support of `monoidToricBoundary k Q`. The prime ideal `PrimeSpectrum.vanishingIdeal Z` is
given as the ideal of a point `p`, and `v_Z(χ^q)` is
`Ring.ord (Localization.AtPrime p.asIdeal) χ^q`.

The submonoid `G` is any submonoid of `Q` whose members are exactly the `q` with `v_Z(χ^q) = 0`.
The first projection of `𝔸_Q ≅ 𝔸_G × 𝔸¹` is the morphism `𝔸_Q → 𝔸_G` given by the inclusion
`G ⊆ Q`, so `∂𝔸_G × 𝔸¹` corresponds to the preimage of `∂𝔸_G` under `𝔸_Q → 𝔸_G`. Accordingly
`IsToricAddMonoid.bijective_add_nsmul_of_ord_eq_one` asserts that the union of the components of
`∂𝔸_Q` other than `Z` equals the preimage of the support of `∂𝔸_G` under `𝔸_Q → 𝔸_G`, without
forming the product `𝔸_G × 𝔸¹`.

Abramovich, Temkin and Włodarczyk work over `k = ℂ`;
`IsToricAddMonoid.bijective_add_nsmul_of_ord_eq_one` is stated over an arbitrary field `k`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW_relative]
-/

open AlgebraicGeometry TopologicalSpace

namespace MMP.IsToricAddMonoid

universe u

section aux

open Helpers_lem_tzn1_qt_toric_valuations in
/-- The toric boundary is the zero locus of the monomial of the sum of a finite generating set. -/
private lemma exists_finset_mem_support_iff' (k : Type u) [Field k] (Q : Type u)
    [AddCommMonoid Q] [IsToricAddMonoid Q] :
    ∃ s : Finset Q, AddSubmonoid.closure (s : Set Q) = ⊤ ∧
      ∀ y : Spec (.of (AddMonoidAlgebra k Q)),
        y ∈ ((monoidToricBoundary k Q).support : Set (Spec (.of (AddMonoidAlgebra k Q)))) ↔
          AddMonoidAlgebra.of' k Q (∑ i ∈ s, i) ∈ y.asIdeal := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : Finset Q, AddSubmonoid.closure (s : Set Q) = ⊤ := by
    obtain ⟨s, hs⟩ := IsAddFG.out (M := Q)
    have key : ∀ x, x ∈ AddSubsemigroup.closure (s : Set Q) →
        x ∈ AddSubmonoid.closure (s : Set Q) := by
      intro x hx
      induction hx using AddSubsemigroup.closure_induction with
      | mem x hx => exact AddSubmonoid.subset_closure hx
      | add x y _ _ hx hy => exact add_mem hx hy
    exact ⟨s, eq_top_iff.2 fun x _ => key x (by rw [hs]; trivial)⟩
  refine ⟨s, hs, fun y => ?_⟩
  have hg : AddSubmonoid.closure (Set.range (Subtype.val : s → Q)) = ⊤ := by
    rw [Subtype.range_coe]; exact hs
  obtain ⟨-, hrange⟩ := isOpenImmersion_and_range_eq_basicOpen_of_closure_range_eq_top k
    (Subtype.val : s → Q) hg
  rw [← Finset.sum_coe_sort s (fun i => i)]
  set T := Set.range (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
    (Algebra.GrothendieckAddGroup.of (M := Q))))).base with hT
  have hsupp : ((monoidToricBoundary k Q).support : Set (Spec (.of (AddMonoidAlgebra k Q)))) =
      closure Tᶜ := by
    unfold monoidToricBoundary
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hopen : IsClosed Tᶜ := by
    rw [hrange]
    exact (PrimeSpectrum.basicOpen _).isOpen.isClosed_compl
  rw [hsupp, hopen.closure_eq, Set.mem_compl_iff, hrange]
  exact not_not

/-- Off the toric boundary, every monomial is a unit: it lies in no prime ideal. -/
private lemma of'_notMem_of_notMem_support' (k : Type u) [Field k] (Q : Type u)
    [AddCommMonoid Q] [IsToricAddMonoid Q] (y : Spec (.of (AddMonoidAlgebra k Q)))
    (hy : y ∉ ((monoidToricBoundary k Q).support : Set (Spec (.of (AddMonoidAlgebra k Q)))))
    (q : Q) : AddMonoidAlgebra.of' k Q q ∉ y.asIdeal := by
  classical
  obtain ⟨s, hs, hsupp⟩ := exists_finset_mem_support_iff' k Q
  have hy0 : AddMonoidAlgebra.of' k Q (∑ i ∈ s, i) ∉ y.asIdeal := fun h => hy ((hsupp y).2 h)
  have hP : y.asIdeal.IsPrime := y.isPrime
  let F : AddSubmonoid Q :=
    { carrier := {q | AddMonoidAlgebra.of' k Q q ∉ y.asIdeal}
      zero_mem' := by
        show AddMonoidAlgebra.of' k Q 0 ∉ y.asIdeal
        have : AddMonoidAlgebra.of' k Q (0 : Q) = 1 := by
          simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.one_def]
        rw [this]; exact hP.ne_top ∘ (Ideal.eq_top_iff_one _).2
      add_mem' := by
        intro p q hp hq h
        rw [Set.mem_setOf_eq, Helpers_lem_tzn1_qt_toric_valuations.of'_add] at *
        rcases hP.mem_or_mem h with h | h
        exacts [hp h, hq h] }
  have hsF : (s : Set Q) ⊆ F := by
    intro g hg hgy
    apply hy0
    rw [← Finset.add_sum_erase s _ (Finset.mem_coe.1 hg),
      Helpers_lem_tzn1_qt_toric_valuations.of'_add]
    exact y.asIdeal.mul_mem_right _ hgy
  have hF : F = ⊤ := by
    rw [eq_top_iff, ← hs]
    exact AddSubmonoid.closure_le.2 hsF
  have : q ∈ F := by rw [hF]; trivial
  exact this

/-- A point of `𝔸_M` lies on the toric boundary iff its ideal contains a monomial. -/
private lemma mem_support_iff_exists (k : Type u) [Field k] (M : Type u) [AddCommMonoid M]
    [IsToricAddMonoid M] (y : Spec (.of (AddMonoidAlgebra k M))) :
    y ∈ ((monoidToricBoundary k M).support : Set (Spec (.of (AddMonoidAlgebra k M)))) ↔
      ∃ q : M, AddMonoidAlgebra.of' k M q ∈ y.asIdeal := by
  constructor
  · intro hy
    obtain ⟨s, -, hsupp⟩ := exists_finset_mem_support_iff' k M
    exact ⟨_, (hsupp y).1 hy⟩
  · rintro ⟨q, hq⟩
    by_contra hy
    exact of'_notMem_of_notMem_support' k M y hy q hq

/-- A height-one prime of `k[Q]` on the toric boundary is the ideal of an irreducible component
of the boundary. -/
private lemma exists_maximal_of_mem_support' (k : Type u) [Field k] (Q : Type u)
    [AddCommMonoid Q] [IsToricAddMonoid Q] (p : Spec (.of (AddMonoidAlgebra k Q)))
    (hp : p ∈ ((monoidToricBoundary k Q).support : Set (Spec (.of (AddMonoidAlgebra k Q)))))
    (h1 : p.asIdeal.height = 1) :
    ∃ Z : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q))),
      Maximal (fun W : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q))) ↦
        (W : Set (Spec (.of (AddMonoidAlgebra k Q)))) ⊆ (monoidToricBoundary k Q).support) Z ∧
      p.asIdeal = PrimeSpectrum.vanishingIdeal (Z : Set (Spec (.of (AddMonoidAlgebra k Q)))) := by
  classical
  obtain ⟨hD, hN, hI⟩ := isDomain_isNoetherianRing_isIntegrallyClosed_addMonoidAlgebra k Q
  refine ⟨⟨closure {p}, isIrreducible_singleton.closure, isClosed_closure⟩, ⟨?_, ?_⟩, ?_⟩
  · show closure {p} ⊆ _
    exact closure_minimal (Set.singleton_subset_iff.2 hp)
      (monoidToricBoundary k Q).support.isClosed
  · intro W hW hZW
    obtain ⟨w, hw⟩ := QuasiSober.sober W.isIrreducible W.isClosed
    have hwW : w ∈ (W : Set (Spec (.of (AddMonoidAlgebra k Q)))) := by
      rw [← hw.def]; exact subset_closure rfl
    have hpW : p ∈ (W : Set (Spec (.of (AddMonoidAlgebra k Q)))) :=
      (hZW : (closure {p} : Set (Spec (.of (AddMonoidAlgebra k Q)))) ⊆ W) (subset_closure rfl)
    have hwp : w ⤳ p := by
      rw [← hw.def] at hpW; exact specializes_iff_mem_closure.2 hpW
    have hle : w.asIdeal ≤ p.asIdeal := (PrimeSpectrum.le_iff_specializes w p).2 hwp
    have hwp_eq : w = p := by
      by_contra hne
      have hlt : w.asIdeal < p.asIdeal := lt_of_le_of_ne hle (fun h => hne (PrimeSpectrum.ext h))
      haveI : w.asIdeal.IsPrime := w.isPrime
      haveI : p.asIdeal.IsPrime := p.isPrime
      have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
      rw [h1] at h2
      have h0 : w.asIdeal.height = 0 := by
        by_contra hne0
        have : 1 ≤ w.asIdeal.height := ENat.one_le_iff_ne_zero.2 hne0
        have h3 : (1 : ℕ∞) + 1 ≤ 1 :=
          le_trans (by gcongr : (1 : ℕ∞) + 1 ≤ w.asIdeal.height + 1) h2
        norm_num at h3
      rw [Ideal.height_eq_zero_iff, IsDomain.minimalPrimes_eq_singleton_bot] at h0
      have h4 : w.asIdeal = ⊥ := h0
      obtain ⟨q, hq⟩ := (mem_support_iff_exists k Q w).1 (hW hwW)
      rw [h4, Ideal.mem_bot] at hq
      exact Helpers_lem_tzn1_qt_toric_valuations.of'_ne_zero _ hq
    show (W : Set (Spec (.of (AddMonoidAlgebra k Q)))) ⊆ closure {p}
    rw [← hw.def, hwp_eq]
  · exact (PrimeSpectrum.vanishingIdeal_singleton (R := AddMonoidAlgebra k Q) p).symm.trans
      (PrimeSpectrum.vanishingIdeal_closure _).symm

/-- The prime ideal of a component of the boundary has height one. -/
private lemma height_eq_one_of_maximal (k : Type u) [Field k] (Q : Type u)
    [AddCommMonoid Q] [IsToricAddMonoid Q]
    (Z : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q))))
    (hZ : Maximal (fun W : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q))) ↦
      (W : Set (Spec (.of (AddMonoidAlgebra k Q)))) ⊆ (monoidToricBoundary k Q).support) Z)
    (p : PrimeSpectrum (AddMonoidAlgebra k Q))
    (hp : p.asIdeal = PrimeSpectrum.vanishingIdeal (Z : Set (Spec (.of (AddMonoidAlgebra k Q))))) :
    p.asIdeal.height = 1 := by
  have hc := coheight_eq_one_of_maximal_subset_support_monoidToricBoundary k Q Z hZ
  obtain ⟨z, hz⟩ : ∃ z : Spec (.of (AddMonoidAlgebra k Q)),
      Z = (irreducibleSetEquivPoints (α := Spec (.of (AddMonoidAlgebra k Q)))).symm z :=
    ⟨irreducibleSetEquivPoints Z, by simp⟩
  have hclz : (Z : Set (Spec (.of (AddMonoidAlgebra k Q)))) = closure {z} := by
    rw [hz]; rfl
  rw [hz, Order.coheight_orderIso, ← AlgebraicGeometry.idealHeight_eq_coheight] at hc
  have : p.asIdeal = z.asIdeal := by
    rw [hp, hclz]
    exact (PrimeSpectrum.vanishingIdeal_closure _).trans
      (PrimeSpectrum.vanishingIdeal_singleton (R := AddMonoidAlgebra k Q) z)
  rw [this]
  exact hc

/-- The prime ideal of an irreducible closed subset is that of its generic point. -/
private lemma exists_generic (k : Type u) [Field k] (Q : Type u) [AddCommMonoid Q]
    (Z : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q)))) :
    ∃ z : PrimeSpectrum (AddMonoidAlgebra k Q), closure {z} = (Z : Set (Spec (.of (AddMonoidAlgebra k Q)))) ∧
      z.asIdeal = PrimeSpectrum.vanishingIdeal (Z : Set (Spec (.of (AddMonoidAlgebra k Q)))) := by
  obtain ⟨z, hz⟩ := QuasiSober.sober Z.isIrreducible Z.isClosed
  refine ⟨z, hz.def, ?_⟩
  rw [← hz.def]
  exact ((PrimeSpectrum.vanishingIdeal_closure _).trans
    (PrimeSpectrum.vanishingIdeal_singleton (R := AddMonoidAlgebra k Q) z)).symm

/-- In the localization at a prime, the order of an element of the ring vanishes iff the element
is outside the prime. -/
private lemma ord_algebraMap_eq_zero_iff {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime]
    (r : R) :
    Ring.ord (Localization.AtPrime P) (algebraMap R (Localization.AtPrime P) r) = 0 ↔ r ∉ P := by
  constructor
  · intro h
    have hu : IsUnit (algebraMap R (Localization.AtPrime P) r) := by
      by_contra hn
      unfold Ring.ord at h
      rw [Module.length_eq_zero_iff] at h
      haveI := h
      exact hn (by
        rw [← Ideal.span_singleton_eq_top]
        exact (Ideal.Quotient.subsingleton_iff).1 inferInstance)
    exact (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime P) P r).1 hu
  · intro h
    exact Ring.ord_of_isUnit ((IsLocalization.AtPrime.isUnit_to_map_iff _ P r).2 h)

private lemma of'_nsmul {k : Type u} [Field k] {Q : Type u} [AddCommMonoid Q] (n : ℕ) (a : Q) :
    AddMonoidAlgebra.of' k Q (n • a) = AddMonoidAlgebra.of' k Q a ^ n := by
  induction n with
  | zero =>
    simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.one_def]
  | succ n ih =>
    rw [succ_nsmul, Helpers_lem_tzn1_qt_toric_valuations.of'_add, ih, pow_succ]

private lemma ord_of'_nsmul {k : Type u} [Field k] {Q : Type u} [AddCommMonoid Q]
    [IsDomain (AddMonoidAlgebra k Q)]
    (P : Ideal (AddMonoidAlgebra k Q)) [P.IsPrime] (n : ℕ) (a : Q) :
    Ring.ord (Localization.AtPrime P) (algebraMap _ (Localization.AtPrime P)
      (AddMonoidAlgebra.of' k Q (n • a))) =
      n * Ring.ord (Localization.AtPrime P) (algebraMap _ (Localization.AtPrime P)
        (AddMonoidAlgebra.of' k Q a)) := by
  have hne : algebraMap (AddMonoidAlgebra k Q) (Localization.AtPrime P)
      (AddMonoidAlgebra.of' k Q a) ≠ 0 :=
    (map_ne_zero_iff _ (IsLocalization.injective (Localization.AtPrime P)
      P.primeCompl_le_nonZeroDivisors)).2 (Helpers_lem_tzn1_qt_toric_valuations.of'_ne_zero a)
  rw [of'_nsmul, map_pow, Ring.ord_pow (mem_nonZeroDivisors_of_ne_zero hne), nsmul_eq_mul]

end aux

/-- **Splitting off a free coordinate.** Let `Q` be a toric monoid, `k` a field, `Z` an
irreducible component of the toric boundary `∂𝔸_Q` with prime ideal `p`, and `f ∈ Q` with
`v_Z(χ^f) = 1` and `v_{Z'}(χ^f) = 0` for every other component `Z'`. Let `G` be the submonoid of
the `q ∈ Q` with `v_Z(χ^q) = 0`. Then `G × ℕ → Q`, `(g, n) ↦ g + n • f`, is bijective, and the
union of the components of `∂𝔸_Q` other than `Z` is the preimage of `∂𝔸_G` under the morphism
`𝔸_Q → 𝔸_G` induced by `G ⊆ Q`, i.e. it is `∂𝔸_G × 𝔸¹` under `𝔸_Q ≅ 𝔸_G × 𝔸¹`. -/
@[mmp "lem_tzn1_qt_monoid_split"]
public theorem bijective_add_nsmul_of_ord_eq_one (k : Type u) [Field k] (Q : Type u)
    [AddCommMonoid Q] [IsToricAddMonoid Q]
    (Z : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q))))
    (hZ : Maximal (fun W : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q))) ↦
      (W : Set (Spec (.of (AddMonoidAlgebra k Q)))) ⊆ (monoidToricBoundary k Q).support) Z)
    (p : PrimeSpectrum (AddMonoidAlgebra k Q))
    (hp : p.asIdeal = PrimeSpectrum.vanishingIdeal (Z : Set (Spec (.of (AddMonoidAlgebra k Q)))))
    (f : Q)
    (hfZ : Ring.ord (Localization.AtPrime p.asIdeal)
      (algebraMap (AddMonoidAlgebra k Q) (Localization.AtPrime p.asIdeal)
        (AddMonoidAlgebra.of' k Q f)) = 1)
    (hf : ∀ Z' : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q))),
      Maximal (fun W : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q))) ↦
        (W : Set (Spec (.of (AddMonoidAlgebra k Q)))) ⊆ (monoidToricBoundary k Q).support) Z' →
      Z' ≠ Z →
      ∀ p' : PrimeSpectrum (AddMonoidAlgebra k Q),
        p'.asIdeal = PrimeSpectrum.vanishingIdeal
          (Z' : Set (Spec (.of (AddMonoidAlgebra k Q)))) →
        Ring.ord (Localization.AtPrime p'.asIdeal)
          (algebraMap (AddMonoidAlgebra k Q) (Localization.AtPrime p'.asIdeal)
            (AddMonoidAlgebra.of' k Q f)) = 0)
    (G : AddSubmonoid Q)
    (hG : ∀ q : Q, q ∈ G ↔ Ring.ord (Localization.AtPrime p.asIdeal)
      (algebraMap (AddMonoidAlgebra k Q) (Localization.AtPrime p.asIdeal)
        (AddMonoidAlgebra.of' k Q q)) = 0) :
    Function.Bijective (fun x : G × ℕ ↦ (x.1 : Q) + x.2 • f) ∧
      (⋃ (Z' : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q))))
          (_ : Maximal (fun W : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q))) ↦
            (W : Set (Spec (.of (AddMonoidAlgebra k Q)))) ⊆ (monoidToricBoundary k Q).support) Z')
          (_ : Z' ≠ Z), (Z' : Set (Spec (.of (AddMonoidAlgebra k Q))))) =
        (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k G.subtype))).base ⁻¹'
          ((monoidToricBoundary k G).support : Set (Spec (.of (AddMonoidAlgebra k G)))) := by
  classical
  obtain ⟨hD, hN, hI⟩ := isDomain_isNoetherianRing_isIntegrallyClosed_addMonoidAlgebra k Q
  haveI := hD
  haveI := hN
  haveI := hI
  haveI : p.asIdeal.IsPrime := p.isPrime
  have hp1 : p.asIdeal.height = 1 := height_eq_one_of_maximal k Q Z hZ p hp
  haveI : IsDiscreteValuationRing (Localization.AtPrime p.asIdeal) :=
    MMP.IsLocalization.AtPrime.isDiscreteValuationRing_of_isNoetherianRing_of_height_eq_one
      p.asIdeal hp1 _
  obtain ⟨v, hv⟩ : ∃ v : Q → ℕ∞, ∀ q, v q = Ring.ord (Localization.AtPrime p.asIdeal)
      (algebraMap (AddMonoidAlgebra k Q) (Localization.AtPrime p.asIdeal)
        (AddMonoidAlgebra.of' k Q q)) := ⟨_, fun _ => rfl⟩
  have hv_add : ∀ a b : Q, v (a + b) = v a + v b := by
    intro a b
    have hne : algebraMap (AddMonoidAlgebra k Q) (Localization.AtPrime p.asIdeal)
        (AddMonoidAlgebra.of' k Q b) ≠ 0 :=
      (map_ne_zero_iff _ (IsLocalization.injective (Localization.AtPrime p.asIdeal)
        p.asIdeal.primeCompl_le_nonZeroDivisors)).2
          (Helpers_lem_tzn1_qt_toric_valuations.of'_ne_zero b)
    rw [hv, hv, hv, Helpers_lem_tzn1_qt_toric_valuations.of'_add, map_mul,
      Ring.ord_mul _ (mem_nonZeroDivisors_of_ne_zero hne)]
  have hv_nsmul : ∀ (n : ℕ) (a : Q), v (n • a) = n * v a := by
    intro n a
    rw [hv, hv]
    exact ord_of'_nsmul p.asIdeal n a
  have hv_ne_top : ∀ q : Q, v q ≠ ⊤ := by
    intro q
    have hne : algebraMap (AddMonoidAlgebra k Q) (Localization.AtPrime p.asIdeal)
        (AddMonoidAlgebra.of' k Q q) ≠ 0 :=
      (map_ne_zero_iff _ (IsLocalization.injective (Localization.AtPrime p.asIdeal)
        p.asIdeal.primeCompl_le_nonZeroDivisors)).2
          (Helpers_lem_tzn1_qt_toric_valuations.of'_ne_zero q)
    rw [hv]
    exact Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero hne)
  have hvf : v f = 1 := by rw [hv]; exact hfZ
  have hGv : ∀ q : Q, q ∈ G ↔ AddMonoidAlgebra.of' k Q q ∉ p.asIdeal := fun q =>
    (hG q).trans (ord_algebraMap_eq_zero_iff p.asIdeal _)
  have hvG : ∀ g : G, v g = 0 := fun g => by rw [hv]; exact (hG g).1 g.2
  have hvx : ∀ x : G × ℕ, v ((x.1 : Q) + x.2 • f) = x.2 := by
    intro x
    rw [hv_add, hv_nsmul, hvf, hvG, zero_add, mul_one]
  have hsurj : ∀ q : Q, ∃ g : G, ∃ n : ℕ, (g : Q) + n • f = q := by
    intro q
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (hv_ne_top q)
    have hmem : Algebra.GrothendieckAddGroup.of q - Algebra.GrothendieckAddGroup.of (n • f) ∈
        Set.range (Algebra.GrothendieckAddGroup.of (M := Q)) := by
      rw [sub_mem_range_of_iff_forall_ord_le k Q q (n • f)]
      intro Z' hZ' p' hp'
      by_cases hZZ : Z' = Z
      · subst hZZ
        have hpp : p' = p := PrimeSpectrum.ext (hp'.trans hp.symm)
        subst hpp
        rw [← hv, ← hv, hv_nsmul, hvf, ← hn]
        simp
      · have h0 := hf Z' hZ' hZZ p' hp'
        haveI : p'.asIdeal.IsPrime := p'.isPrime
        rw [ord_of'_nsmul, h0]
        simp
    obtain ⟨c, hc⟩ := hmem
    have hq : c + n • f = q := by
      apply Algebra.GrothendieckAddGroup.of_injective (M := Q)
      rw [map_add, hc]
      abel
    have hcn : v c + n = n := by
      have := hv_add c (n • f)
      rw [hq, hv_nsmul, hvf, mul_one, ← hn] at this
      exact this.symm
    have hc0 : v c = 0 := by
      have hcne : v c ≠ ⊤ := fun h => by
        rw [h, top_add] at hcn
        exact ENat.coe_ne_top n hcn.symm
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hcne
      rw [← hm] at hcn ⊢
      have : m + n = n := by exact_mod_cast hcn
      have : m = 0 := by omega
      simp [this]
    refine ⟨⟨c, (hG c).2 (by rw [← hv]; exact hc0)⟩, n, hq⟩
  have hbij : Function.Bijective (fun x : G × ℕ ↦ (x.1 : Q) + x.2 • f) := by
    constructor
    · intro x y h
      have h1 : (x.2 : ℕ∞) = y.2 := by
        rw [← hvx x, ← hvx y]
        exact congrArg v h
      have hn : x.2 = y.2 := by exact_mod_cast h1
      have h2 : (x.1 : Q) = y.1 := by
        simp only at h
        rw [hn] at h
        exact add_right_cancel h
      exact Prod.ext (Subtype.ext h2) hn
    · intro q
      obtain ⟨g, n, hgn⟩ := hsurj q
      exact ⟨(g, n), hgn⟩
  refine ⟨hbij, ?_⟩
  obtain ⟨G', hG'tor, φ, hφ1, hφ0, -, hIG'⟩ :=
    exists_isToricAddMonoid_of_maximal_subset_support_monoidToricBoundary k Q Z hZ
  have hGG : G = G' := by
    ext q
    rw [hGv q]
    constructor
    · intro hq
      by_contra hq'
      apply hq
      rw [hp, hIG']
      exact Ideal.subset_span ⟨q, hq', rfl⟩
    · intro hq hmem
      rw [hp, hIG'] at hmem
      have h0 : φ (AddMonoidAlgebra.of' k Q q) = 0 := by
        have : Ideal.span (AddMonoidAlgebra.of' k Q '' (G' : Set Q)ᶜ) ≤
            RingHom.ker (φ : AddMonoidAlgebra k Q →+* AddMonoidAlgebra k G') := by
          rw [Ideal.span_le]
          rintro _ ⟨q', hq', rfl⟩
          exact hφ0 q' hq'
        exact this hmem
      rw [hφ1 ⟨q, hq⟩] at h0
      exact Helpers_lem_tzn1_qt_toric_valuations.of'_ne_zero _ h0
  subst hGG
  haveI : IsToricAddMonoid G := hG'tor
  have hpre : ∀ y : Spec (.of (AddMonoidAlgebra k Q)),
      y ∈ (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k G.subtype))).base ⁻¹'
          ((monoidToricBoundary k G).support : Set (Spec (.of (AddMonoidAlgebra k G)))) ↔
        ∃ g : G, AddMonoidAlgebra.of' k Q (g : Q) ∈ y.asIdeal := by
    intro y
    rw [Set.mem_preimage, mem_support_iff_exists]
    refine exists_congr fun g => ?_
    show AddMonoidAlgebra.of' k G g ∈ Ideal.comap _ y.asIdeal ↔ _
    rw [Ideal.mem_comap]
    simp [AddMonoidAlgebra.of'_apply]
  ext y
  rw [hpre y, Set.mem_iUnion]
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨Z', hZ', hne, hy⟩
    obtain ⟨z, hzcl, hzv⟩ := exists_generic k Q Z'
    haveI : z.asIdeal.IsPrime := z.isPrime
    have hf0 := hf Z' hZ' hne z hzv
    have hfz : AddMonoidAlgebra.of' k Q f ∉ z.asIdeal := (ord_algebraMap_eq_zero_iff _ _).1 hf0
    have hzZ' : (z : Spec (.of (AddMonoidAlgebra k Q))) ∈
        (Z' : Set (Spec (.of (AddMonoidAlgebra k Q)))) := by
      rw [← hzcl]; exact subset_closure rfl
    obtain ⟨q, hq⟩ := (mem_support_iff_exists k Q z).1 (hZ'.1 hzZ')
    obtain ⟨g, n, rfl⟩ := hsurj q
    rw [Helpers_lem_tzn1_qt_toric_valuations.of'_add, of'_nsmul] at hq
    have hgz : AddMonoidAlgebra.of' k Q (g : Q) ∈ z.asIdeal := by
      rcases z.isPrime.mem_or_mem hq with h | h
      · exact h
      · exact absurd (z.isPrime.mem_of_pow_mem _ h) hfz
    refine ⟨g, ?_⟩
    have hzy : z.asIdeal ≤ y.asIdeal := by
      rw [← hzcl] at hy
      exact (PrimeSpectrum.le_iff_specializes z y).2 (specializes_iff_mem_closure.2 hy)
    exact hzy hgz
  · rintro ⟨g, hg⟩
    haveI : y.asIdeal.IsPrime := y.isPrime
    obtain ⟨z0, hz0, hzy⟩ := Ideal.exists_minimalPrimes_le
      (I := Ideal.span {AddMonoidAlgebra.of' k Q (g : Q)}) (J := y.asIdeal)
      (by rwa [Ideal.span_singleton_le_iff_mem])
    haveI hz0p : z0.IsPrime := hz0.1.1
    have hgz : AddMonoidAlgebra.of' k Q (g : Q) ∈ z0 := hz0.1.2 (Ideal.subset_span rfl)
    have hle : z0.height ≤ 1 :=
      Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hz0
    have hne : z0.height ≠ 0 := by
      intro h0
      rw [Ideal.height_eq_zero_iff, IsDomain.minimalPrimes_eq_singleton_bot] at h0
      have h1 : z0 = ⊥ := h0
      rw [h1, Ideal.mem_bot] at hgz
      exact Helpers_lem_tzn1_qt_toric_valuations.of'_ne_zero _ hgz
    have h1 : z0.height = 1 := le_antisymm hle (ENat.one_le_iff_ne_zero.2 hne)
    let z : PrimeSpectrum (AddMonoidAlgebra k Q) := ⟨z0, hz0p⟩
    have hzB : (z : Spec (.of (AddMonoidAlgebra k Q))) ∈
        ((monoidToricBoundary k Q).support : Set (Spec (.of (AddMonoidAlgebra k Q)))) :=
      (mem_support_iff_exists k Q z).2 ⟨g, hgz⟩
    obtain ⟨Z', hmax, hvan⟩ := exists_maximal_of_mem_support' k Q z hzB h1
    refine ⟨Z', hmax, ?_, ?_⟩
    · intro hZZ
      rw [hZZ] at hvan
      exact (hGv g).1 g.2 (by rw [hp, ← hvan]; exact hgz)
    · have hcl : (Z' : Set (Spec (.of (AddMonoidAlgebra k Q)))) =
          PrimeSpectrum.zeroLocus (PrimeSpectrum.vanishingIdeal
            (Z' : Set (Spec (.of (AddMonoidAlgebra k Q)))) : Set (AddMonoidAlgebra k Q)) :=
        ((PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure _).trans Z'.isClosed.closure_eq).symm
      have hle' : PrimeSpectrum.vanishingIdeal
          (Z' : Set (Spec (.of (AddMonoidAlgebra k Q)))) ≤ y.asIdeal := hvan ▸ hzy
      rw [hcl]
      exact hle'

end MMP.IsToricAddMonoid
