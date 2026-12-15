module
public import MMP.AlgebraicGeometry.Toric.ToricBoundary
public import MMP.RingTheory.DiscreteValuationRing.LocalizationHeightOne
public import MMP.RingTheory.DiscreteValuationRing.NormalHeightOneLocalizationsInf
public import MMP.RingTheory.MonoidAlgebra.ToricNormal
public import MMP.AlgebraicGeometry.Toric.TorusPrincipalOpen

/-!
# Boundary valuations of toric monoids

Let `Q` be a toric monoid, that is, a finitely generated, cancellative, torsion-free and saturated
commutative monoid, with groupification `Qᵍᵖ`. Let `k` be a field, let `k[Q]` be the monoid
algebra of `Q` over `k`, with monomials `χ^x` for `x ∈ Q`, and let `𝔸_Q = Spec k[Q]` be the
affine toric variety of `Q`. The torus `Spec k[Qᵍᵖ]` maps to `𝔸_Q`, and the toric boundary
`∂𝔸_Q ⊆ 𝔸_Q` is the closure of the complement of its image. Each irreducible component `E` of
`∂𝔸_Q` corresponds to a height-one prime ideal `I_E ⊆ k[Q]`, and the localization `k[Q]_{I_E}` is
a discrete valuation ring with normalized valuation `v_E`. The map `x ↦ v_E(χ^x)` on `Q` extends
to a homomorphism `Qᵍᵖ → ℤ`, sending `a - b` to `v_E(χ^a) - v_E(χ^b)` for `a b ∈ Q`. This file
proves that `Q` is the subset of `Qᵍᵖ` on which all these homomorphisms are nonnegative.

## Main results

* `IsToricAddMonoid.sub_mem_range_of_iff_forall_ord_le`: an element `a - b` of `Qᵍᵖ` lies in `Q`
  if and only if `v_E(χ^b) ≤ v_E(χ^a)` for every irreducible component `E` of `∂𝔸_Q`.

## Implementation notes

Every element of `Qᵍᵖ = Algebra.GrothendieckAddGroup Q` is a difference `of a - of b` with
`a b ∈ Q`, so nonnegativity of the extended homomorphism at `of a - of b` is stated as
`v_E(χ^b) ≤ v_E(χ^a)`, which avoids building that homomorphism on `Qᵍᵖ`. The valuation of an
element of the discrete valuation ring `k[Q]_{I_E}` is `Ring.ord`, the length of its quotient by
the element; on a discrete valuation ring this is the normalized valuation.

An irreducible component of `∂𝔸_Q` is an irreducible closed subset `Z` of `𝔸_Q` maximal among
those contained in the support of `monoidToricBoundary k Q`; its prime ideal is
`PrimeSpectrum.vanishingIdeal Z`, recorded as the ideal of a point `p` of `𝔸_Q` so that the
localization is `Localization.AtPrime p.asIdeal`. [ATW_relative] works over `ℂ`;
`sub_mem_range_of_iff_forall_ord_le` holds over an arbitrary field `k`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW_relative]
-/

open AlgebraicGeometry TopologicalSpace

namespace MMP.IsToricAddMonoid

universe u

private lemma of'_add {k : Type u} [Field k] {Q : Type u} [AddCommMonoid Q] (p q : Q) :
    AddMonoidAlgebra.of' k Q (p + q) = AddMonoidAlgebra.of' k Q p * AddMonoidAlgebra.of' k Q q := by
  simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single]

private lemma of'_ne_zero {k : Type u} [Field k] {Q : Type u} [AddCommMonoid Q] (q : Q) :
    AddMonoidAlgebra.of' k Q q ≠ 0 := by
  rw [AddMonoidAlgebra.of'_apply]
  exact AddMonoidAlgebra.single_ne_zero.2 one_ne_zero

/-- The toric boundary is the zero locus of the monomial of the sum of a finite generating set. -/
private lemma exists_finset_mem_support_iff (k : Type u) [Field k] (Q : Type u)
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
private lemma of'_notMem_of_notMem_support (k : Type u) [Field k] (Q : Type u)
    [AddCommMonoid Q] [IsToricAddMonoid Q] (y : Spec (.of (AddMonoidAlgebra k Q)))
    (hy : y ∉ ((monoidToricBoundary k Q).support : Set (Spec (.of (AddMonoidAlgebra k Q)))))
    (q : Q) : AddMonoidAlgebra.of' k Q q ∉ y.asIdeal := by
  classical
  obtain ⟨s, hs, hsupp⟩ := exists_finset_mem_support_iff k Q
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
        rw [Set.mem_setOf_eq, of'_add] at *
        rcases hP.mem_or_mem h with h | h
        exacts [hp h, hq h] }
  have hsF : (s : Set Q) ⊆ F := by
    intro g hg hgy
    apply hy0
    rw [← Finset.add_sum_erase s _ (Finset.mem_coe.1 hg), of'_add]
    exact y.asIdeal.mul_mem_right _ hgy
  have hF : F = ⊤ := by
    rw [eq_top_iff, ← hs]
    exact AddSubmonoid.closure_le.2 hsF
  have : q ∈ F := by rw [hF]; trivial
  exact this

/-- A height-one prime of `k[Q]` on the toric boundary is the ideal of an irreducible component
of the boundary. -/
private lemma exists_maximal_of_mem_support (k : Type u) [Field k] (Q : Type u)
    [AddCommMonoid Q] [IsToricAddMonoid Q] (p : Spec (.of (AddMonoidAlgebra k Q)))
    (hp : p ∈ ((monoidToricBoundary k Q).support : Set (Spec (.of (AddMonoidAlgebra k Q)))))
    (h1 : p.asIdeal.height = 1) :
    ∃ Z : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q))),
      Maximal (fun W : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q))) ↦
        (W : Set (Spec (.of (AddMonoidAlgebra k Q)))) ⊆ (monoidToricBoundary k Q).support) Z ∧
      p.asIdeal = PrimeSpectrum.vanishingIdeal (Z : Set (Spec (.of (AddMonoidAlgebra k Q)))) := by
  classical
  obtain ⟨hD, hN, hI⟩ := isDomain_isNoetherianRing_isIntegrallyClosed_addMonoidAlgebra k Q
  obtain ⟨s, hs, hsupp⟩ := exists_finset_mem_support_iff k Q
  refine ⟨⟨closure {p}, isIrreducible_singleton.closure, isClosed_closure⟩, ⟨?_, ?_⟩, ?_⟩
  · change closure {p} ⊆ _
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
      have h5 : AddMonoidAlgebra.of' k Q (∑ i ∈ s, i) ∈ w.asIdeal := (hsupp w).1 (hW hwW)
      rw [h4, Ideal.mem_bot] at h5
      exact of'_ne_zero _ h5
    change (W : Set (Spec (.of (AddMonoidAlgebra k Q)))) ⊆ closure {p}
    rw [← hw.def, hwp_eq]
  · exact (PrimeSpectrum.vanishingIdeal_singleton (R := AddMonoidAlgebra k Q) p).symm.trans
      (PrimeSpectrum.vanishingIdeal_closure _).symm

/-- If a monomial `χ^a` is a multiple of `χ^b` in `k[Q]`, then `a = c + b` for some `c`. -/
public lemma exists_add_eq_of_mul_of'_eq {k : Type u} [Field k] {Q : Type u} [AddCommMonoid Q]
    [IsCancelAdd Q]
    (a b : Q) (r0 : AddMonoidAlgebra k Q)
    (hr0' : r0 * AddMonoidAlgebra.of' k Q b = AddMonoidAlgebra.of' k Q a) : ∃ c, a = c + b := by
  classical
  have hr00 : r0 ≠ 0 := by
    rintro rfl
    exact of'_ne_zero a (by rw [← hr0', zero_mul])
  obtain ⟨c, hc⟩ := Finsupp.support_nonempty_iff.2 (show r0.coeff ≠ 0 from
    fun h0 => hr00 (AddMonoidAlgebra.ext h0))
  have h3 := congrArg (fun z => AddMonoidAlgebra.coeff z (c + b)) hr0'
  simp only [AddMonoidAlgebra.of'_apply] at h3
  rw [AddMonoidAlgebra.coeff_mul_single_add] at h3
  have hcoef : r0.coeff c ≠ 0 := Finsupp.mem_support_iff.1 hc
  refine ⟨c, ?_⟩
  by_contra hne
  apply hcoef
  rw [mul_one] at h3
  rw [h3, AddMonoidAlgebra.coeff_single]
  simp [Finsupp.single_apply, Ne.symm hne, hne]

/-- If `χ^a / χ^b` lies in the localization of `k[Q]` at every height-one prime, then `χ^b`
divides `χ^a` in `k[Q]`. -/
public lemma exists_mul_of'_eq_of_forall_height_one (k : Type u) [Field k] (Q : Type u)
    [AddCommMonoid Q] [IsToricAddMonoid Q] (a b : Q)
    (key : ∀ p : PrimeSpectrum (AddMonoidAlgebra k Q), p.asIdeal.height = 1 →
      ∃ r s : AddMonoidAlgebra k Q, s ∉ p.asIdeal ∧
        s * AddMonoidAlgebra.of' k Q a = r * AddMonoidAlgebra.of' k Q b) :
    ∃ r0 : AddMonoidAlgebra k Q, r0 * AddMonoidAlgebra.of' k Q b = AddMonoidAlgebra.of' k Q a := by
  classical
  obtain ⟨hD, hN, hI⟩ := isDomain_isNoetherianRing_isIntegrallyClosed_addMonoidAlgebra k Q
  let K := FractionRing (AddMonoidAlgebra k Q)
  have hKinj : Function.Injective (algebraMap (AddMonoidAlgebra k Q) K) :=
    IsFractionRing.injective _ _
  have hb0 : algebraMap (AddMonoidAlgebra k Q) K (AddMonoidAlgebra.of' k Q b) ≠ 0 :=
    (map_ne_zero_iff _ hKinj).2 (of'_ne_zero b)
  have hf : algebraMap (AddMonoidAlgebra k Q) K (AddMonoidAlgebra.of' k Q a) /
      algebraMap (AddMonoidAlgebra k Q) K (AddMonoidAlgebra.of' k Q b) ∈
      (⨅ 𝔮 : PrimeSpectrum (AddMonoidAlgebra k Q), ⨅ _ : 𝔮.asIdeal.height = 1,
        Localization.subalgebra.ofField K _ 𝔮.asIdeal.primeCompl_le_nonZeroDivisors) := by
    simp only [Algebra.mem_iInf]
    intro p hp1
    obtain ⟨r, s, hs, hrs⟩ := key p hp1
    refine ⟨r, s, hs, ?_⟩
    have hs0 : algebraMap (AddMonoidAlgebra k Q) K s ≠ 0 :=
      (map_ne_zero_iff _ hKinj).2 (fun h0 => hs (h0 ▸ p.asIdeal.zero_mem))
    have h2 := congrArg (algebraMap (AddMonoidAlgebra k Q) K) hrs
    simp only [map_mul] at h2
    rw [div_eq_iff hb0]
    calc _ = (algebraMap (AddMonoidAlgebra k Q) K s)⁻¹ * (algebraMap (AddMonoidAlgebra k Q) K s *
          algebraMap (AddMonoidAlgebra k Q) K (AddMonoidAlgebra.of' k Q a)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
      _ = _ := by rw [h2]; ring
  rw [MMP.IsIntegrallyClosed.iInf_localization_height_eq_one_eq_bot K, Algebra.mem_bot] at hf
  obtain ⟨r0, hr0⟩ := hf
  refine ⟨r0, hKinj ?_⟩
  rw [map_mul, hr0, div_mul_cancel₀ _ hb0]

/-- If the valuation inequality holds at the prime of every boundary component, then for every
height-one prime `p` there are `r` and `s ∉ p` with `s * χ^a = r * χ^b`. -/
public lemma exists_mul_eq_of_ord_le_of_height_eq_one (k : Type u) [Field k] (Q : Type u)
    [AddCommMonoid Q] [IsToricAddMonoid Q] (a b : Q)
    (h : ∀ Z : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q))),
      Maximal (fun W : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q))) ↦
        (W : Set (Spec (.of (AddMonoidAlgebra k Q)))) ⊆ (monoidToricBoundary k Q).support) Z →
      ∀ p : PrimeSpectrum (AddMonoidAlgebra k Q),
        p.asIdeal = PrimeSpectrum.vanishingIdeal (Z : Set (Spec (.of (AddMonoidAlgebra k Q)))) →
        Ring.ord (Localization.AtPrime p.asIdeal)
            (algebraMap (AddMonoidAlgebra k Q) (Localization.AtPrime p.asIdeal)
              (AddMonoidAlgebra.of' k Q b)) ≤
          Ring.ord (Localization.AtPrime p.asIdeal)
            (algebraMap (AddMonoidAlgebra k Q) (Localization.AtPrime p.asIdeal)
              (AddMonoidAlgebra.of' k Q a)))
    (p : PrimeSpectrum (AddMonoidAlgebra k Q)) (hp1 : p.asIdeal.height = 1) :
    ∃ r s : AddMonoidAlgebra k Q, s ∉ p.asIdeal ∧
      s * AddMonoidAlgebra.of' k Q a = r * AddMonoidAlgebra.of' k Q b := by
  classical
  obtain ⟨hD, hN, hI⟩ := isDomain_isNoetherianRing_isIntegrallyClosed_addMonoidAlgebra k Q
  by_cases hps : (p : Spec (.of (AddMonoidAlgebra k Q))) ∈
      ((monoidToricBoundary k Q).support : Set (Spec (.of (AddMonoidAlgebra k Q))))
  · obtain ⟨Z, hZ, hpZ⟩ := exists_maximal_of_mem_support k Q p hps hp1
    have hle := h Z hZ p hpZ
    haveI : p.asIdeal.IsPrime := p.isPrime
    haveI : IsDiscreteValuationRing (Localization.AtPrime p.asIdeal) :=
      MMP.IsLocalization.AtPrime.isDiscreteValuationRing_of_isNoetherianRing_of_height_eq_one
        p.asIdeal hp1 _
    rw [Ring.ord_eq_addVal, Ring.ord_eq_addVal,
      IsDiscreteValuationRing.addVal_le_iff_dvd] at hle
    obtain ⟨x, hx⟩ := hle
    obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl x
    refine ⟨r, s, s.2, ?_⟩
    apply IsLocalization.injective (Localization.AtPrime p.asIdeal)
      p.asIdeal.primeCompl_le_nonZeroDivisors
    have hspec := IsLocalization.mk'_spec (Localization.AtPrime p.asIdeal) r s
    simp only [map_mul]
    rw [hx, ← hrs, ← hspec]
    ring
  · exact ⟨AddMonoidAlgebra.of' k Q a, AddMonoidAlgebra.of' k Q b,
      of'_notMem_of_notMem_support k Q p hps b, mul_comm _ _⟩

/-- **Toric valuations.** Let `Q` be a toric monoid and `k` a field. For `a b ∈ Q`, the element
`a - b` of `Qᵍᵖ` lies in `Q` if and only if, for every irreducible component `Z` of the toric
boundary `∂𝔸_Q` with prime ideal `p`, the valuation of `χ^b` in the discrete valuation ring
`k[Q]_p` is at most that of `χ^a`, i.e. `v_Z(a - b) ≥ 0`. -/
@[mmp "lem_tzn1_qt_toric_valuations"]
public theorem sub_mem_range_of_iff_forall_ord_le (k : Type u) [Field k] (Q : Type u)
    [AddCommMonoid Q] [IsToricAddMonoid Q] (a b : Q) :
    Algebra.GrothendieckAddGroup.of a - Algebra.GrothendieckAddGroup.of b ∈
        Set.range (Algebra.GrothendieckAddGroup.of (M := Q)) ↔
      ∀ Z : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q))),
        Maximal (fun W : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q))) ↦
          (W : Set (Spec (.of (AddMonoidAlgebra k Q)))) ⊆ (monoidToricBoundary k Q).support) Z →
        ∀ p : PrimeSpectrum (AddMonoidAlgebra k Q),
          p.asIdeal = PrimeSpectrum.vanishingIdeal (Z : Set (Spec (.of (AddMonoidAlgebra k Q)))) →
          Ring.ord (Localization.AtPrime p.asIdeal)
              (algebraMap (AddMonoidAlgebra k Q) (Localization.AtPrime p.asIdeal)
                (AddMonoidAlgebra.of' k Q b)) ≤
            Ring.ord (Localization.AtPrime p.asIdeal)
              (algebraMap (AddMonoidAlgebra k Q) (Localization.AtPrime p.asIdeal)
                (AddMonoidAlgebra.of' k Q a)) := by
  classical
  have hinj : Function.Injective (Algebra.GrothendieckAddGroup.of (M := Q)) :=
    Algebra.GrothendieckAddGroup.of_injective
  constructor
  · rintro ⟨c, hc⟩ Z _ p _
    have habc : a = c + b := hinj (by rw [map_add, hc]; abel)
    exact Ring.ord_le_ord_of_dvd
      ⟨algebraMap _ _ (AddMonoidAlgebra.of' k Q c), by rw [habc, of'_add, map_mul, mul_comm]⟩
  · intro h
    obtain ⟨r0, hr0⟩ := exists_mul_of'_eq_of_forall_height_one k Q a b
      (exists_mul_eq_of_ord_le_of_height_eq_one k Q a b h)
    obtain ⟨c, hab⟩ := exists_add_eq_of_mul_of'_eq a b r0 hr0
    refine ⟨c, ?_⟩
    rw [hab, map_add]
    abel

end MMP.IsToricAddMonoid
