module
public import MMP.AlgebraicGeometry.Toric.BoundaryValuations
public import MMP.AlgebraicGeometry.Toric.ToricBoundaryDivisor
public import MMP.AlgebraicGeometry.Toric.SplitFreeCoordinateAux
public import MMP.AlgebraicGeometry.Toric.BoundaryComponentsAux

/-!
# Splitting off several free coordinates of a toric monoid

Let `P` be a toric monoid, `k` a field, and `E_i` (`i ∈ ι`) pairwise distinct irreducible
components of the toric boundary `∂𝔸_P ⊆ 𝔸_P = Spec k[P]`, with prime ideals `I_{E_i}` and
valuations `v_{E_i}` of the discrete valuation rings `k[P]_{I_{E_i}}`. Let `f_i ∈ P` satisfy
`v_{E_i}(χ^{f_j}) = δ_{ij}` and `v_E(χ^{f_j}) = 0` for every other component `E`, and let
`G = {q ∈ P | v_{E_i}(χ^q) = 0 for all i}`. Then `G` is a toric monoid,
`G × ℕ^(ι) → P`, `(g, n) ↦ g + ∑ᵢ nᵢ • fᵢ`, is an isomorphism of monoids, and the induced
isomorphism `𝔸_P ≅ 𝔸_G × 𝔸^ι` carries the union of the components of `∂𝔸_P` other than the
`E_i` onto `∂𝔸_G × 𝔸^ι`.

## Main results

* `IsToricAddMonoid.bijective_add_sum_nsmul_of_ord_eq_one`: `G` is toric, the splitting
  `P ≅ G × ℕ^(ι)`, and the description of the components of `∂𝔸_P` other than the `E_i`
  through `∂𝔸_G`.

## Implementation notes

Components of `∂𝔸_P` and their valuations are encoded as in
`IsToricAddMonoid.sub_mem_range_of_iff_forall_ord_le`. A component is an irreducible closed subset
`Z` of `𝔸_P` maximal among those contained in the support of `monoidToricBoundary k P`; its prime
ideal is `PrimeSpectrum.vanishingIdeal Z`, recorded as the ideal of a point `p`, and `v_Z(χ^q)` is
`Ring.ord (Localization.AtPrime p.asIdeal) χ^q`.

The components are indexed by an arbitrary type `ι` rather than by `{1, …, c}` as in
[AT_torification]. Their pairwise distinctness is not a hypothesis: it follows from
`v_{E_i}(χ^{f_i}) = 1` and `v_{E_i}(χ^{f_j}) = 0` for `i ≠ j`, so `ι` is finite, there being
finitely many components. The monoid `ℕ^(ι)` is `ι →₀ ℕ`, the exponent monoid of `𝔸^ι`. The
submonoid `G` is any submonoid of `P` whose members are exactly the `q` with `v_{E_i}(χ^q) = 0` for
all `i`. The map `G × ℕ^(ι) → P` is additive by construction, so it is an isomorphism of monoids
exactly when it is bijective. The first projection of the isomorphism `𝔸_P ≅ 𝔸_G × 𝔸^ι` is the
morphism `𝔸_P → 𝔸_G` induced by the inclusion `G ⊆ P`, and `∂𝔸_G × 𝔸^ι` is the preimage of `∂𝔸_G`
under it; so the last assertion is stated as the equality of the union of the other components with
the preimage of the support of `∂𝔸_G`. [AT_torification] works over `ℂ`; the statement is given
over any field.

## References

* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*,
  arXiv:1407.2629][AT_torification]
-/

open AlgebraicGeometry TopologicalSpace

namespace MMP.IsToricAddMonoid

universe u

section aux

open Helpers_lem_tzn1_qt_toric_valuations Helpers_lem_tzn1_qt_monoid_split
  Helpers_lem_tzn1_qt_boundary_components

/-- The toric boundary is the zero locus of the monomial of the sum of a finite generating set. -/
private lemma exists_finset_mem_support_iff' (k : Type u) [Field k] (Q : Type u)
    [AddCommMonoid Q] [IsToricAddMonoid Q] :
    ∃ s : Finset Q, AddSubmonoid.closure (s : Set Q) = ⊤ ∧
      ∀ y : Spec (.of (AddMonoidAlgebra k Q)),
        y ∈ ((monoidToricBoundary k Q).support : Set (Spec (.of (AddMonoidAlgebra k Q)))) ↔
          AddMonoidAlgebra.of' k Q (∑ i ∈ s, i) ∈ y.asIdeal := by
  classical
  obtain ⟨s, hs⟩ := AddMonoid.exists_of_isAddFG Q
  refine ⟨s, hs, fun y => ?_⟩
  have hg : AddSubmonoid.closure (Set.range (Subtype.val : s → Q)) = ⊤ := by
    rw [Subtype.range_coe, hs]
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

/-- In a domain, a prime ideal strictly below a height-one prime is zero. -/
private lemma eq_bot_of_lt_of_height_eq_one {R : Type*} [CommRing R] [IsDomain R] {J P : Ideal R}
    [J.IsPrime] [P.IsPrime] (hlt : J < P) (hP : P.height = 1) : J = ⊥ := by
  have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  rw [hP] at h2
  have h0 : J.height = 0 := by
    by_contra hne0
    have : 1 ≤ J.height := ENat.one_le_iff_ne_zero.2 hne0
    have h3 : (1 : ℕ∞) + 1 ≤ 1 :=
      le_trans (by gcongr : (1 : ℕ∞) + 1 ≤ J.height + 1) h2
    norm_num at h3
  rw [Ideal.height_eq_zero_iff, IsDomain.minimalPrimes_eq_singleton_bot] at h0
  exact h0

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
      have h4 := eq_bot_of_lt_of_height_eq_one hlt h1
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

/-- A face of a toric monoid is a toric monoid. -/
private lemma isToricAddMonoid_of_addSaturated {Q : Type*} [AddCommMonoid Q] [IsToricAddMonoid Q]
    (F : AddSubmonoid Q) (hF : F.AddSaturated) : IsToricAddMonoid F := by
  haveI : IsAddFG F := isAddFG_of_addSaturated F hF
  haveI : HasUniqueDiv F :=
    ⟨fun n hn a b h => Subtype.ext (HasUniqueDiv.nsmul_right_injective hn (congrArg Subtype.val h))⟩
  haveI : IsCancelAdd F := inferInstance
  haveI : IsAffineAddMonoid F := {}
  refine ⟨fun {n} x hn hx => ?_⟩
  obtain ⟨f, hf⟩ := hx
  let ψ : Algebra.GrothendieckAddGroup F →+ Algebra.GrothendieckAddGroup Q :=
    Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := Q)).comp F.subtype)
  have hψ : ∀ m : F, ψ (Algebra.GrothendieckAddGroup.of m) =
      Algebra.GrothendieckAddGroup.of (m : Q) := fun m => lift_of'_aux _ m
  have hψinj : Function.Injective ψ :=
    lift_injective_aux _ (Algebra.GrothendieckAddGroup.of_injective.comp Subtype.val_injective)
  have h1 : n • ψ x = Algebra.GrothendieckAddGroup.of (f : Q) := by
    rw [← map_nsmul, ← hf, hψ]
  obtain ⟨c, hc⟩ := IsToricAddMonoid.mem_range_of_nsmul_mem_range (ψ x) hn ⟨f, h1.symm⟩
  have h2 : n • c = (f : Q) := by
    apply Algebra.GrothendieckAddGroup.of_injective (M := Q)
    rw [map_nsmul, hc, h1]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hcF : c ∈ F := (hF (show m • c + c ∈ F by rw [← succ_nsmul, h2]; exact f.2)).2
  refine ⟨⟨c, hcF⟩, hψinj ?_⟩
  rw [hψ, hc]

/-- The valuation of the monomials at a height-one prime of `k[Q]`, as a monoid homomorphism. -/
private lemma exists_addMonoidHom_ord (k : Type u) [Field k] (Q : Type u)
    [AddCommMonoid Q] [IsToricAddMonoid Q] (p : PrimeSpectrum (AddMonoidAlgebra k Q))
    (hp1 : p.asIdeal.height = 1) :
    ∃ v : Q →+ ℕ∞, ∀ q, v q = Ring.ord (Localization.AtPrime p.asIdeal)
      (algebraMap (AddMonoidAlgebra k Q) (Localization.AtPrime p.asIdeal)
        (AddMonoidAlgebra.of' k Q q)) := by
  classical
  obtain ⟨hD, hN, hI⟩ := isDomain_isNoetherianRing_isIntegrallyClosed_addMonoidAlgebra k Q
  haveI := hD
  haveI := hN
  haveI := hI
  haveI : p.asIdeal.IsPrime := p.isPrime
  haveI : IsDiscreteValuationRing (Localization.AtPrime p.asIdeal) :=
    MMP.IsLocalization.AtPrime.isDiscreteValuationRing_of_isNoetherianRing_of_height_eq_one
      p.asIdeal hp1 _
  have hne : ∀ b : Q, algebraMap (AddMonoidAlgebra k Q) (Localization.AtPrime p.asIdeal)
      (AddMonoidAlgebra.of' k Q b) ≠ 0 := fun b =>
    (map_ne_zero_iff _ (IsLocalization.injective (Localization.AtPrime p.asIdeal)
      p.asIdeal.primeCompl_le_nonZeroDivisors)).2
        (Helpers_lem_tzn1_qt_toric_valuations.of'_ne_zero b)
  refine ⟨{ toFun := fun q => Ring.ord (Localization.AtPrime p.asIdeal)
              (algebraMap (AddMonoidAlgebra k Q) (Localization.AtPrime p.asIdeal)
                (AddMonoidAlgebra.of' k Q q)),
            map_zero' := ?_,
            map_add' := ?_ }, fun _ => rfl⟩
  · have : AddMonoidAlgebra.of' k Q (0 : Q) = 1 := by
      simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.one_def]
    show Ring.ord (Localization.AtPrime p.asIdeal)
      (algebraMap (AddMonoidAlgebra k Q) (Localization.AtPrime p.asIdeal)
        (AddMonoidAlgebra.of' k Q (0 : Q))) = 0
    rw [this, map_one]
    exact Ring.ord_of_isUnit isUnit_one
  · intro a b
    show Ring.ord (Localization.AtPrime p.asIdeal)
      (algebraMap (AddMonoidAlgebra k Q) (Localization.AtPrime p.asIdeal)
        (AddMonoidAlgebra.of' k Q (a + b))) = _
    rw [Helpers_lem_tzn1_qt_toric_valuations.of'_add, map_mul,
      Ring.ord_mul _ (mem_nonZeroDivisors_of_ne_zero (hne b))]

/-- Only finitely many height-one primes of a Noetherian domain that are pairwise distinct
contain a given nonzero element. -/
private lemma finite_setOf_of'_mem (k : Type u) [Field k] (Q : Type u)
    [AddCommMonoid Q] [IsToricAddMonoid Q] {ι : Type*}
    (p : ι → PrimeSpectrum (AddMonoidAlgebra k Q)) (hp1 : ∀ i, (p i).asIdeal.height = 1)
    (hinj : Function.Injective fun i => (p i).asIdeal) (q : Q) :
    {i | AddMonoidAlgebra.of' k Q q ∈ (p i).asIdeal}.Finite := by
  obtain ⟨hD, hN, hI⟩ := isDomain_isNoetherianRing_isIntegrallyClosed_addMonoidAlgebra k Q
  haveI := hD
  haveI := hN
  refine Set.Finite.of_injOn (f := fun i => (p i).asIdeal)
    (t := (Ideal.span {AddMonoidAlgebra.of' k Q q}).minimalPrimes) ?_ (hinj.injOn)
    (Ideal.finite_minimalPrimes_of_isNoetherianRing (AddMonoidAlgebra k Q) _)
  intro i hi
  haveI : (p i).asIdeal.IsPrime := (p i).isPrime
  refine ⟨⟨inferInstance, by rwa [Ideal.span_singleton_le_iff_mem]⟩, ?_⟩
  rintro J ⟨hJ, hqJ⟩ hle
  haveI := hJ
  by_contra hnot
  have hlt : J < (p i).asIdeal := lt_of_le_of_ne hle (fun h => hnot h.ge)
  have hJq : AddMonoidAlgebra.of' k Q q ∈ J := hqJ (Ideal.subset_span rfl)
  have h4 := eq_bot_of_lt_of_height_eq_one hlt (hp1 i)
  rw [h4, Ideal.mem_bot] at hJq
  exact Helpers_lem_tzn1_qt_toric_valuations.of'_ne_zero _ hJq

private lemma ENat_eq_zero_of_add_coe_eq {a : ℕ∞} {n : ℕ} (h : a + n = n) : a = 0 := by
  induction a using ENat.recTopCoe with
  | top => simp at h
  | coe a =>
    have : a + n = n := by exact_mod_cast h
    have : a = 0 := by omega
    simp [this]

/-- A prime ideal containing a monomial lies on a component of the toric boundary whose ideal
contains that monomial. -/
private lemma exists_maximal_of_of'_mem (k : Type u) [Field k] (P : Type u)
    [AddCommMonoid P] [IsToricAddMonoid P] (y : Spec (.of (AddMonoidAlgebra k P))) (g : P)
    (hg : AddMonoidAlgebra.of' k P g ∈ y.asIdeal) :
    ∃ Z' : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k P))),
      Maximal (fun W : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k P))) ↦
        (W : Set (Spec (.of (AddMonoidAlgebra k P)))) ⊆ (monoidToricBoundary k P).support) Z' ∧
      AddMonoidAlgebra.of' k P g ∈
        PrimeSpectrum.vanishingIdeal (Z' : Set (Spec (.of (AddMonoidAlgebra k P)))) ∧
      y ∈ (Z' : Set (Spec (.of (AddMonoidAlgebra k P)))) := by
  classical
  obtain ⟨hD, hN, hI⟩ := isDomain_isNoetherianRing_isIntegrallyClosed_addMonoidAlgebra k P
  haveI := hD
  haveI := hN
  haveI := hI
  haveI : y.asIdeal.IsPrime := y.isPrime
  obtain ⟨z0, hz0, hzy⟩ := Ideal.exists_minimalPrimes_le
    (I := Ideal.span {AddMonoidAlgebra.of' k P g}) (J := y.asIdeal)
    (by rwa [Ideal.span_singleton_le_iff_mem])
  haveI hz0p : z0.IsPrime := hz0.1.1
  have hgz : AddMonoidAlgebra.of' k P g ∈ z0 := hz0.1.2 (Ideal.subset_span rfl)
  have hle : z0.height ≤ 1 :=
    Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hz0
  have hne : z0.height ≠ 0 := by
    intro h0
    rw [Ideal.height_eq_zero_iff, IsDomain.minimalPrimes_eq_singleton_bot] at h0
    have h1 : z0 = ⊥ := h0
    rw [h1, Ideal.mem_bot] at hgz
    exact Helpers_lem_tzn1_qt_toric_valuations.of'_ne_zero _ hgz
  have h1 : z0.height = 1 := le_antisymm hle (ENat.one_le_iff_ne_zero.2 hne)
  let z : PrimeSpectrum (AddMonoidAlgebra k P) := ⟨z0, hz0p⟩
  have hzB : (z : Spec (.of (AddMonoidAlgebra k P))) ∈
      ((monoidToricBoundary k P).support : Set (Spec (.of (AddMonoidAlgebra k P)))) :=
    (mem_support_iff_exists k P z).2 ⟨g, hgz⟩
  obtain ⟨Z', hmax, hvan⟩ := exists_maximal_of_mem_support' k P z hzB h1
  refine ⟨Z', hmax, by rw [← hvan]; exact hgz, ?_⟩
  have hcl : (Z' : Set (Spec (.of (AddMonoidAlgebra k P)))) =
      PrimeSpectrum.zeroLocus (PrimeSpectrum.vanishingIdeal
        (Z' : Set (Spec (.of (AddMonoidAlgebra k P)))) : Set (AddMonoidAlgebra k P)) :=
    ((PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure _).trans Z'.isClosed.closure_eq).symm
  have hle' : PrimeSpectrum.vanishingIdeal
      (Z' : Set (Spec (.of (AddMonoidAlgebra k P)))) ≤ y.asIdeal := hvan ▸ hzy
  rw [hcl]
  exact hle'

/-- Every element of `P` is a sum of an element of `G` and a combination of the `f i`, where `G`
and the `f i` are cut out by the valuations along components of the toric boundary. -/
private lemma exists_add_sum_nsmul_eq (k : Type u) [Field k] (P : Type u)
    [AddCommMonoid P] [IsToricAddMonoid P] {ι : Type*}
    (E : ι → IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k P))))
    (p : ι → PrimeSpectrum (AddMonoidAlgebra k P))
    (hp : ∀ i, (p i).asIdeal =
      PrimeSpectrum.vanishingIdeal (E i : Set (Spec (.of (AddMonoidAlgebra k P)))))
    (hp1 : ∀ i, (p i).asIdeal.height = 1) (f : ι → P)
    (hf : ∀ Z' : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k P))),
      Maximal (fun W : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k P))) ↦
        (W : Set (Spec (.of (AddMonoidAlgebra k P)))) ⊆ (monoidToricBoundary k P).support) Z' →
      (∀ i, Z' ≠ E i) →
      ∀ p' : PrimeSpectrum (AddMonoidAlgebra k P),
        p'.asIdeal = PrimeSpectrum.vanishingIdeal
          (Z' : Set (Spec (.of (AddMonoidAlgebra k P)))) →
        ∀ j, Ring.ord (Localization.AtPrime p'.asIdeal)
          (algebraMap (AddMonoidAlgebra k P) (Localization.AtPrime p'.asIdeal)
            (AddMonoidAlgebra.of' k P (f j))) = 0)
    (G : AddSubmonoid P)
    (hG : ∀ q : P, q ∈ G ↔ ∀ i, Ring.ord (Localization.AtPrime (p i).asIdeal)
      (algebraMap (AddMonoidAlgebra k P) (Localization.AtPrime (p i).asIdeal)
        (AddMonoidAlgebra.of' k P q)) = 0)
    (v : ι → P →+ ℕ∞)
    (hv : ∀ i q, v i q = Ring.ord (Localization.AtPrime (p i).asIdeal)
      (algebraMap (AddMonoidAlgebra k P) (Localization.AtPrime (p i).asIdeal)
        (AddMonoidAlgebra.of' k P q)))
    (hfin : ∀ q : P, {i | AddMonoidAlgebra.of' k P q ∈ (p i).asIdeal}.Finite)
    (hsum : ∀ (i) (n : ι →₀ ℕ), v i (n.sum fun j m => m • f j) = n i)
    (hsum0 : ∀ (w : P →+ ℕ∞), (∀ j, w (f j) = 0) → ∀ n : ι →₀ ℕ,
      w (n.sum fun j m => m • f j) = 0)
    (q : P) :
    ∃ g : G, ∃ n : ι →₀ ℕ, (g : P) + n.sum (fun j m => m • f j) = q := by
  classical
  obtain ⟨hD, hN, hI⟩ := isDomain_isNoetherianRing_isIntegrallyClosed_addMonoidAlgebra k P
  haveI := hD
  haveI := hN
  haveI := hI
  haveI hpp : ∀ i, (p i).asIdeal.IsPrime := fun i => (p i).isPrime
  have hq_top : ∀ i, v i q ≠ ⊤ := by
    intro i
    have hne : algebraMap (AddMonoidAlgebra k P) (Localization.AtPrime (p i).asIdeal)
        (AddMonoidAlgebra.of' k P q) ≠ 0 :=
      (map_ne_zero_iff _ (IsLocalization.injective (Localization.AtPrime (p i).asIdeal)
        (p i).asIdeal.primeCompl_le_nonZeroDivisors)).2
          (Helpers_lem_tzn1_qt_toric_valuations.of'_ne_zero q)
    haveI : IsDiscreteValuationRing (Localization.AtPrime (p i).asIdeal) :=
      MMP.IsLocalization.AtPrime.isDiscreteValuationRing_of_isNoetherianRing_of_height_eq_one
        (p i).asIdeal (hp1 i) _
    rw [hv]
    exact Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero hne)
  let n : ι →₀ ℕ := Finsupp.onFinset (hfin q).toFinset (fun i => (v i q).toNat) (by
    intro i hi
    rw [Set.Finite.mem_toFinset]
    show AddMonoidAlgebra.of' k P q ∈ (p i).asIdeal
    by_contra hnm
    apply hi
    have h0 := (Helpers_lem_tzn1_qt_monoid_split.ord_algebraMap_eq_zero_iff (p i).asIdeal _).2
      hnm
    rw [← hv] at h0
    simp [h0])
  have hn : ∀ i, ((n i : ℕ) : ℕ∞) = v i q := fun i => ENat.coe_toNat (hq_top i)
  have hmem : Algebra.GrothendieckAddGroup.of q -
      Algebra.GrothendieckAddGroup.of (n.sum fun j m => m • f j) ∈
      Set.range (Algebra.GrothendieckAddGroup.of (M := P)) := by
    rw [sub_mem_range_of_iff_forall_ord_le k P q _]
    intro Z' hZ' p' hp'
    obtain ⟨w, hw⟩ := exists_addMonoidHom_ord k P p' (height_eq_one_of_maximal k P Z' hZ' p' hp')
    rw [← hw, ← hw]
    by_cases h : ∃ i, Z' = E i
    · obtain ⟨i, rfl⟩ := h
      have hpi : p' = p i := PrimeSpectrum.ext (hp'.trans (hp i).symm)
      subst hpi
      have hwv : ∀ x, w x = v i x := fun x => (hw x).trans (hv i x).symm
      rw [hwv, hwv, hsum, hn]
    · have h' : ∀ i, Z' ≠ E i := fun i hi => h ⟨i, hi⟩
      rw [hsum0 w (fun j => by rw [hw]; exact hf Z' hZ' h' p' hp' j)]
      exact bot_le
  obtain ⟨c, hc⟩ := hmem
  have hq : c + n.sum (fun j m => m • f j) = q := by
    apply Algebra.GrothendieckAddGroup.of_injective (M := P)
    rw [map_add, hc]
    abel
  have hc0 : ∀ i, v i c = 0 := by
    intro i
    have h1 := congrArg (v i) hq
    rw [map_add, hsum, ← hn i] at h1
    exact ENat_eq_zero_of_add_coe_eq h1
  exact ⟨⟨c, (hG c).2 fun i => by rw [← hv i c]; exact hc0 i⟩, n, hq⟩

end aux

/-- **Splitting off several free coordinates.** Let `P` be a toric monoid, `k` a field, `E i`
(`i ∈ ι`) irreducible components of the toric boundary `∂𝔸_P` with prime ideals `p i` (necessarily
pairwise distinct), and `f i ∈ P` with `v_{E i}(χ^{f i}) = 1`, `v_{E i}(χ^{f j}) = 0` for `i ≠ j`,
and `v_Z(χ^{f j}) = 0` for every other component `Z`. Let `G` be the submonoid of the `q ∈ P` with
`v_{E i}(χ^q) = 0` for all `i`. Then `G` is a toric monoid, `G × ℕ^(ι) → P`,
`(g, n) ↦ g + ∑ᵢ nᵢ • fᵢ`, is bijective, and the union of the components of `∂𝔸_P` other than the
`E i` is the preimage of `∂𝔸_G` under the morphism `𝔸_P → 𝔸_G` induced by `G ⊆ P`, i.e. it is
`∂𝔸_G × 𝔸^ι` under `𝔸_P ≅ 𝔸_G × 𝔸^ι`. -/
@[mmp "lem_tzn1_qt_model_torific_iterated_split"]
public theorem bijective_add_sum_nsmul_of_ord_eq_one (k : Type u) [Field k] (P : Type u)
    [AddCommMonoid P] [IsToricAddMonoid P] {ι : Type*}
    (E : ι → IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k P))))
    (hE : ∀ i, Maximal (fun W : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k P))) ↦
      (W : Set (Spec (.of (AddMonoidAlgebra k P)))) ⊆ (monoidToricBoundary k P).support) (E i))
    (p : ι → PrimeSpectrum (AddMonoidAlgebra k P))
    (hp : ∀ i, (p i).asIdeal =
      PrimeSpectrum.vanishingIdeal (E i : Set (Spec (.of (AddMonoidAlgebra k P)))))
    (f : ι → P)
    (hfE : ∀ i, Ring.ord (Localization.AtPrime (p i).asIdeal)
      (algebraMap (AddMonoidAlgebra k P) (Localization.AtPrime (p i).asIdeal)
        (AddMonoidAlgebra.of' k P (f i))) = 1)
    (hfE' : ∀ i j, i ≠ j → Ring.ord (Localization.AtPrime (p i).asIdeal)
      (algebraMap (AddMonoidAlgebra k P) (Localization.AtPrime (p i).asIdeal)
        (AddMonoidAlgebra.of' k P (f j))) = 0)
    (hf : ∀ Z' : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k P))),
      Maximal (fun W : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k P))) ↦
        (W : Set (Spec (.of (AddMonoidAlgebra k P)))) ⊆ (monoidToricBoundary k P).support) Z' →
      (∀ i, Z' ≠ E i) →
      ∀ p' : PrimeSpectrum (AddMonoidAlgebra k P),
        p'.asIdeal = PrimeSpectrum.vanishingIdeal
          (Z' : Set (Spec (.of (AddMonoidAlgebra k P)))) →
        ∀ j, Ring.ord (Localization.AtPrime p'.asIdeal)
          (algebraMap (AddMonoidAlgebra k P) (Localization.AtPrime p'.asIdeal)
            (AddMonoidAlgebra.of' k P (f j))) = 0)
    (G : AddSubmonoid P)
    (hG : ∀ q : P, q ∈ G ↔ ∀ i, Ring.ord (Localization.AtPrime (p i).asIdeal)
      (algebraMap (AddMonoidAlgebra k P) (Localization.AtPrime (p i).asIdeal)
        (AddMonoidAlgebra.of' k P q)) = 0) :
    IsToricAddMonoid G ∧
      Function.Bijective (fun x : G × (ι →₀ ℕ) ↦ (x.1 : P) + x.2.sum fun i n ↦ n • f i) ∧
      (⋃ (Z' : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k P))))
          (_ : Maximal (fun W : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k P))) ↦
            (W : Set (Spec (.of (AddMonoidAlgebra k P)))) ⊆ (monoidToricBoundary k P).support) Z')
          (_ : ∀ i, Z' ≠ E i), (Z' : Set (Spec (.of (AddMonoidAlgebra k P))))) =
        (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k G.subtype))).base ⁻¹'
          ((monoidToricBoundary k G).support : Set (Spec (.of (AddMonoidAlgebra k G)))) := by
  classical
  obtain ⟨hD, hN, hI⟩ := isDomain_isNoetherianRing_isIntegrallyClosed_addMonoidAlgebra k P
  haveI := hD
  haveI := hN
  haveI := hI
  haveI hpp : ∀ i, (p i).asIdeal.IsPrime := fun i => (p i).isPrime
  have hp1 : ∀ i, (p i).asIdeal.height = 1 := fun i =>
    height_eq_one_of_maximal k P (E i) (hE i) (p i) (hp i)
  choose v hv using fun i => exists_addMonoidHom_ord k P (p i) (hp1 i)
  have hGv : ∀ q : P, q ∈ G ↔ ∀ i, AddMonoidAlgebra.of' k P q ∉ (p i).asIdeal := fun q =>
    (hG q).trans (forall_congr' fun i =>
      Helpers_lem_tzn1_qt_monoid_split.ord_algebraMap_eq_zero_iff (p i).asIdeal _)
  have hvG : ∀ (g : G) i, v i g = 0 := fun g i => by rw [hv]; exact (hG g).1 g.2 i
  have hvf : ∀ i j, v i (f j) = if i = j then 1 else 0 := by
    intro i j
    by_cases h : i = j
    · subst h
      rw [if_pos rfl, hv]
      exact hfE i
    · rw [if_neg h, hv]
      exact hfE' i j h
  have hsum : ∀ (i) (n : ι →₀ ℕ), v i (n.sum fun j m => m • f j) = n i := by
    intro i n
    simp only [Finsupp.sum, map_sum, map_nsmul, hvf, nsmul_eq_mul]
    simp
    intro h
    simp [h]
  have hsum0 : ∀ (w : P →+ ℕ∞), (∀ j, w (f j) = 0) → ∀ n : ι →₀ ℕ,
      w (n.sum fun j m => m • f j) = 0 := by
    intro w hw n
    simp [Finsupp.sum, map_sum, map_nsmul, hw]
  have hpinj : Function.Injective fun i => (p i).asIdeal := by
    intro i j hij
    by_contra hne
    have h1 : p i = p j := PrimeSpectrum.ext hij
    have key : ∀ a b : PrimeSpectrum (AddMonoidAlgebra k P), a = b → ∀ x : P,
        Ring.ord (Localization.AtPrime a.asIdeal) (algebraMap (AddMonoidAlgebra k P)
          (Localization.AtPrime a.asIdeal) (AddMonoidAlgebra.of' k P x)) =
        Ring.ord (Localization.AtPrime b.asIdeal) (algebraMap (AddMonoidAlgebra k P)
          (Localization.AtPrime b.asIdeal) (AddMonoidAlgebra.of' k P x)) := by
      rintro a b rfl x; rfl
    have h2 := key _ _ h1 (f j)
    rw [hfE' i j hne, hfE j] at h2
    exact zero_ne_one h2
  have hfin := finite_setOf_of'_mem k P p hp1 hpinj
  have hsurj := exists_add_sum_nsmul_eq k P E p hp hp1 f hf G hG v hv hfin hsum hsum0
  have hvx : ∀ (x : G × (ι →₀ ℕ)) i,
      v i ((x.1 : P) + x.2.sum fun j m => m • f j) = x.2 i := by
    intro x i
    rw [map_add, hvG, hsum, zero_add]
  have hbij : Function.Bijective (fun x : G × (ι →₀ ℕ) ↦
      (x.1 : P) + x.2.sum fun i n ↦ n • f i) := by
    refine ⟨fun x y h => ?_, fun q => ?_⟩
    · have h1 : x.2 = y.2 := by
        ext i
        have := congrArg (v i) h
        simp only [hvx] at this
        exact_mod_cast this
      have h2 : (x.1 : P) = y.1 := by
        simp only at h
        rw [h1] at h
        exact add_right_cancel h
      exact Prod.ext (Subtype.ext h2) h1
    · obtain ⟨g, n, hgn⟩ := hsurj q
      exact ⟨(g, n), hgn⟩
  have hsat : G.AddSaturated := by
    intro x y hxy
    have h : ∀ i, v i x = 0 ∧ v i y = 0 := fun i => by
      have := (hG _).1 hxy i
      rw [← hv, map_add] at this
      exact add_eq_zero.1 this
    exact ⟨(hG x).2 fun i => by rw [← hv i x]; exact (h i).1,
      (hG y).2 fun i => by rw [← hv i y]; exact (h i).2⟩
  haveI : IsToricAddMonoid G := isToricAddMonoid_of_addSaturated G hsat
  refine ⟨inferInstance, hbij, ?_⟩
  have hpre : ∀ y : Spec (.of (AddMonoidAlgebra k P)),
      y ∈ (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k G.subtype))).base ⁻¹'
          ((monoidToricBoundary k G).support : Set (Spec (.of (AddMonoidAlgebra k G)))) ↔
        ∃ g : G, AddMonoidAlgebra.of' k P (g : P) ∈ y.asIdeal := by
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
    obtain ⟨z, hzcl, hzv⟩ := Helpers_lem_tzn1_qt_monoid_split.exists_generic k P Z'
    haveI : z.asIdeal.IsPrime := z.isPrime
    obtain ⟨w, hw⟩ := exists_addMonoidHom_ord k P z (height_eq_one_of_maximal k P Z' hZ' z hzv)
    have hzZ' : (z : Spec (.of (AddMonoidAlgebra k P))) ∈
        (Z' : Set (Spec (.of (AddMonoidAlgebra k P)))) := by
      rw [← hzcl]; exact subset_closure rfl
    obtain ⟨q, hq⟩ := (mem_support_iff_exists k P z).1 (hZ'.1 hzZ')
    obtain ⟨g, n, rfl⟩ := hsurj q
    rw [Helpers_lem_tzn1_qt_toric_valuations.of'_add] at hq
    have hm : AddMonoidAlgebra.of' k P (n.sum fun j m => m • f j) ∉ z.asIdeal :=
      (Helpers_lem_tzn1_qt_monoid_split.ord_algebraMap_eq_zero_iff _ _).1 (by
        rw [← hw]
        exact hsum0 w (fun j => by rw [hw]; exact hf Z' hZ' hne z hzv j) n)
    have hgz : AddMonoidAlgebra.of' k P (g : P) ∈ z.asIdeal :=
      (z.isPrime.mem_or_mem hq).resolve_right hm
    refine ⟨g, ?_⟩
    have hzy : z.asIdeal ≤ y.asIdeal := by
      rw [← hzcl] at hy
      exact (PrimeSpectrum.le_iff_specializes z y).2 (specializes_iff_mem_closure.2 hy)
    exact hzy hgz
  · rintro ⟨g, hg⟩
    obtain ⟨Z', hmax, hvan, hy⟩ := exists_maximal_of_of'_mem k P y (g : P) hg
    refine ⟨Z', hmax, fun i hZZ => ?_, hy⟩
    rw [hZZ] at hvan
    exact (hGv g).1 g.2 i (by rw [hp i]; exact hvan)

end MMP.IsToricAddMonoid
