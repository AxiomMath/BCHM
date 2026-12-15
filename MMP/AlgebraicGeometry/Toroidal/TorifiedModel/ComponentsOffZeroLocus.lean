module
public import MMP.AlgebraicGeometry.Toroidal.TorifiedModel.BiregularBoundaryComponents
public import MMP.AlgebraicGeometry.Toric.MonomialZeroLocus
public import MMP.AlgebraicGeometry.Toric.BoundaryComponents

/-!
# The components off the zero locus of the localized boundary monomial

Let `Q` be a toric monoid, `P = Q ⊕ ℕ^ι` with `ι` finite and basis `e_i` of `ℕ^ι`, and for `i ∈ ι`
let `a_i : Pᵍᵖ → ℤ` be the homomorphism with `a_i(q + ∑ n_l e_l) = n_i`. Let `q₀` be the sum of a
finite generating set of `Q`, let `P' ⊇ P` be a toric monoid with `P'ᵍᵖ = Pᵍᵖ`, and let `π ∈ P'`
be such that the morphism `ρ : 𝔸_{P'} → 𝔸_P` induced by `k[P] ⊆ k[P']` restricts to an open
immersion on `D(χ^π)`. Let `K` be the set of `i` with `a_i(π) = 0` for which some irreducible
component `E` of `∂𝔸_{P'}` has `v_E = a_i` on `Pᵍᵖ`. Then this component `E_i` is unique, the
`E_i` (`i ∈ K`) are pairwise distinct, and `V(χ^{q₀ + π})` is the union of the irreducible
components of `∂𝔸_{P'}` other than the `E_i`, `i ∈ K`.

## Main results

* `IsToricAddMonoid.unique_and_zeroLocus_of'_add_eq_iUnion_of_isOpenImmersion`: uniqueness and
  pairwise distinctness of the components `E_i`, and the description of `V(χ^{q₀ + π})`.

## Implementation notes

The setting is encoded as follows: `P = Q ⊕ ℕ^ι` is `Q × (ι →₀ ℕ)`, the inclusion `P ⊆ P'` is an
injective monoid homomorphism `f`, `Pᵍᵖ = P'ᵍᵖ` is the surjectivity of the induced map of
Grothendieck groups, and `ρ|_{D(χ^π)}` is the composite of the inclusion of the basic open set of
`χ^π` with `Spec.map` of `AddMonoidAlgebra.mapDomainRingHom k f`. A component of `∂𝔸_{P'}` is an
irreducible closed set maximal among those contained in the support of
`monoidToricBoundary k P'`, its valuation is `Ring.ord` on the localization at the point whose
ideal is the vanishing ideal of the component, and `v_E = a_i` on `Pᵍᵖ` is stated on the generators
`P`: `v_E(χ^{f x}) = x.2 i` for all `x ∈ P`.

Since `P'` is cancellative and `P'ᵍᵖ = Pᵍᵖ`, there are `x, y ∈ P` with `f y = f x + π`, and then
`a_i(π) = y.2 i - x.2 i`; so `a_i(π) = 0` is stated as `y.2 i = x.2 i` whenever `f y = f x + π`.
As `E_i` is the unique component with `v_{E_i} = a_i`, a component `Z` is one of the `E_i`,
`i ∈ K`, exactly when `a_i(π) = 0` and `v_Z = a_i` for some `i`; the union is indexed by the
components for which there is no such `i`. Uniqueness and distinctness are stated for all
`i ∈ ι`, not only for `i ∈ K`. Abramovich and Temkin work over `ℂ`; the statement is given over
any field.

## References

* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*]
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace MMP.IsToricAddMonoid

universe u

open Helpers_lem_tzn1_qt_toric_valuations Helpers_lem_tzn1_qt_monoid_split

/-- The order of a monomial in the localization at a prime is additive. -/
private lemma ord_of'_add {k : Type u} [Field k] {P' : Type u} [AddCommMonoid P']
    [IsDomain (AddMonoidAlgebra k P')] (P : Ideal (AddMonoidAlgebra k P')) [P.IsPrime]
    (a b : P') :
    Ring.ord (Localization.AtPrime P) (algebraMap _ (Localization.AtPrime P)
      (AddMonoidAlgebra.of' k P' (a + b))) =
      Ring.ord (Localization.AtPrime P) (algebraMap _ (Localization.AtPrime P)
        (AddMonoidAlgebra.of' k P' a)) +
      Ring.ord (Localization.AtPrime P) (algebraMap _ (Localization.AtPrime P)
        (AddMonoidAlgebra.of' k P' b)) := by
  have hne : algebraMap (AddMonoidAlgebra k P') (Localization.AtPrime P)
      (AddMonoidAlgebra.of' k P' b) ≠ 0 :=
    (map_ne_zero_iff _ (IsLocalization.injective (Localization.AtPrime P)
      P.primeCompl_le_nonZeroDivisors)).2 (of'_ne_zero b)
  rw [of'_add, map_mul, Ring.ord_mul _ (mem_nonZeroDivisors_of_ne_zero hne)]

private lemma lift_comp_of_of {P P' : Type*} [AddCommMonoid P] [AddCommMonoid P']
    [IsCancelAdd P'] (f : P →+ P') (m : P) :
    Algebra.GrothendieckAddGroup.lift ((Algebra.GrothendieckAddGroup.of (M := P')).comp f)
      (Algebra.GrothendieckAddGroup.of m) = Algebra.GrothendieckAddGroup.of (f m) := by
  have h := Equiv.symm_apply_apply (Algebra.GrothendieckAddGroup.lift (M := P)
    (G := Algebra.GrothendieckAddGroup P')) ((Algebra.GrothendieckAddGroup.of (M := P')).comp f)
  rw [Algebra.GrothendieckAddGroup.lift_symm_apply] at h
  simpa only [AddMonoidHom.comp_apply] using congrArg (fun g : P →+ _ => g m) h

private lemma exists_add_eq_of_surjective' {P P' : Type u} [AddCommMonoid P] [AddCommMonoid P']
    [IsToricAddMonoid P'] (f : P →+ P')
    (hgp : Function.Surjective
      (Algebra.GrothendieckAddGroup.lift ((Algebra.GrothendieckAddGroup.of (M := P')).comp f)))
    (q : P') : ∃ a₁ a₂ : P, q + f a₂ = f a₁ := by
  obtain ⟨x, hx⟩ := hgp (Algebra.GrothendieckAddGroup.of q)
  induction x using AddLocalization.induction_on with
  | _ y =>
    obtain ⟨a, s⟩ := y
    refine ⟨a, s, ?_⟩
    have h1 : (AddLocalization.mk a s : Algebra.GrothendieckAddGroup P) =
        Algebra.GrothendieckAddGroup.of a - Algebra.GrothendieckAddGroup.of (s : P) := by
      have e1 : (Algebra.GrothendieckAddGroup.of a : Algebra.GrothendieckAddGroup P) =
          AddLocalization.mk a 0 := rfl
      have e2 : (Algebra.GrothendieckAddGroup.of (s : P) : Algebra.GrothendieckAddGroup P) =
          AddLocalization.mk (s : P) 0 := rfl
      rw [e1, e2, Algebra.GrothendieckAddGroup.mk_sub_mk]
      simp
    rw [h1, map_sub, lift_comp_of_of, lift_comp_of_of] at hx
    apply Algebra.GrothendieckAddGroup.of_injective
    rw [map_add, ← hx]
    abel

/-- The valuations of two primes agreeing on the image of `f` as `x ↦ x.2 i` agree on `P'`. -/
private lemma ord_eq_of_forall_ord_eq {k : Type u} [Field k] {Q ι P' : Type u} [AddCommMonoid Q]
    [AddCommMonoid P'] [IsToricAddMonoid P'] [IsDomain (AddMonoidAlgebra k P')]
    (f : Q × (ι →₀ ℕ) →+ P')
    (hgp : Function.Surjective
      (Algebra.GrothendieckAddGroup.lift ((Algebra.GrothendieckAddGroup.of (M := P')).comp f)))
    (i : ι) (p p' : Ideal (AddMonoidAlgebra k P')) [p.IsPrime] [p'.IsPrime]
    (h : ∀ x : Q × (ι →₀ ℕ), Ring.ord (Localization.AtPrime p)
          (algebraMap (AddMonoidAlgebra k P') (Localization.AtPrime p)
            (AddMonoidAlgebra.of' k P' (f x))) = (x.2 i : ℕ∞))
    (h' : ∀ x : Q × (ι →₀ ℕ), Ring.ord (Localization.AtPrime p')
          (algebraMap (AddMonoidAlgebra k P') (Localization.AtPrime p')
            (AddMonoidAlgebra.of' k P' (f x))) = (x.2 i : ℕ∞))
    (z : P') :
    Ring.ord (Localization.AtPrime p) (algebraMap _ (Localization.AtPrime p)
      (AddMonoidAlgebra.of' k P' z)) =
    Ring.ord (Localization.AtPrime p') (algebraMap _ (Localization.AtPrime p')
      (AddMonoidAlgebra.of' k P' z)) := by
  obtain ⟨a₁, a₂, hz⟩ := exists_add_eq_of_surjective' f hgp z
  have e1 := h a₁
  have e2 := h a₂
  have e1' := h' a₁
  have e2' := h' a₂
  rw [← hz, ord_of'_add, e2] at e1
  rw [← hz, ord_of'_add, e2'] at e1'
  exact (WithTop.add_right_inj (WithTop.coe_ne_top (a := a₂.2 i))).1 (e1.trans e1'.symm)

/-- Components with the same monomials in their ideals coincide. -/
private lemma eq_of_forall_of'_mem_iff (k : Type u) [Field k] (P' : Type u) [AddCommMonoid P']
    [IsToricAddMonoid P']
    (E E' : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k P'))))
    (hE : Maximal (fun W : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k P'))) ↦
          (W : Set (Spec (.of (AddMonoidAlgebra k P')))) ⊆ (monoidToricBoundary k P').support) E)
    (hE' : Maximal (fun W : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k P'))) ↦
          (W : Set (Spec (.of (AddMonoidAlgebra k P')))) ⊆ (monoidToricBoundary k P').support) E')
    (h : ∀ z : P', AddMonoidAlgebra.of' k P' z ∈
        PrimeSpectrum.vanishingIdeal (E : Set (Spec (.of (AddMonoidAlgebra k P')))) ↔
      AddMonoidAlgebra.of' k P' z ∈
        PrimeSpectrum.vanishingIdeal (E' : Set (Spec (.of (AddMonoidAlgebra k P'))))) :
    E = E' := by
  have hle : ∀ (E E' : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k P'))))
      (hE : Maximal (fun W : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k P'))) ↦
          (W : Set (Spec (.of (AddMonoidAlgebra k P')))) ⊆
            (monoidToricBoundary k P').support) E),
      (∀ z : P', AddMonoidAlgebra.of' k P' z ∈
        PrimeSpectrum.vanishingIdeal (E : Set (Spec (.of (AddMonoidAlgebra k P')))) →
      AddMonoidAlgebra.of' k P' z ∈
        PrimeSpectrum.vanishingIdeal (E' : Set (Spec (.of (AddMonoidAlgebra k P'))))) →
      PrimeSpectrum.vanishingIdeal (E : Set (Spec (.of (AddMonoidAlgebra k P')))) ≤
        PrimeSpectrum.vanishingIdeal (E' : Set (Spec (.of (AddMonoidAlgebra k P')))) := by
    intro E E' hE hh
    obtain ⟨G, -, -, -, -, -, hI⟩ :=
      exists_isToricAddMonoid_of_maximal_subset_support_monoidToricBoundary k P' E hE
    rw [hI]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨q, hq, rfl⟩
    exact hh _ (by rw [hI]; exact Ideal.subset_span ⟨q, hq, rfl⟩)
  have heq : PrimeSpectrum.vanishingIdeal (E : Set (Spec (.of (AddMonoidAlgebra k P')))) =
      PrimeSpectrum.vanishingIdeal (E' : Set (Spec (.of (AddMonoidAlgebra k P')))) :=
    le_antisymm (hle E E' hE fun z => (h z).1) (hle E' E hE' fun z => (h z).2)
  have hcl : ∀ F : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k P'))),
      (F : Set (Spec (.of (AddMonoidAlgebra k P')))) = PrimeSpectrum.zeroLocus
        ((PrimeSpectrum.vanishingIdeal (F : Set (Spec (.of (AddMonoidAlgebra k P'))))
          : Ideal (AddMonoidAlgebra k P')) : Set (AddMonoidAlgebra k P')) := by
    intro F
    have h1 : PrimeSpectrum.zeroLocus
        ((PrimeSpectrum.vanishingIdeal (F : Set (Spec (.of (AddMonoidAlgebra k P'))))
          : Ideal (AddMonoidAlgebra k P')) : Set (AddMonoidAlgebra k P')) =
        closure (F : Set (Spec (.of (AddMonoidAlgebra k P')))) :=
      PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure _
    rw [h1, F.isClosed.closure_eq]
  apply IrreducibleCloseds.ext
  rw [hcl E, hcl E', heq]

/-- The order of `χ^{q₀ + π}` along a component `Z` is at least `1` iff no `i` with `a_i(π) = 0`
has `v_Z = a_i` on `P`. -/
public theorem one_le_ord_of'_add_iff (k : Type u) [Field k]
    (Q : Type u) [AddCommMonoid Q] [IsToricAddMonoid Q] (ι : Type u) [Finite ι]
    {P' : Type u} [AddCommMonoid P'] [IsToricAddMonoid P']
    (f : Q × (ι →₀ ℕ) →+ P') (hf : Function.Injective f)
    (hgp : Function.Surjective
      (Algebra.GrothendieckAddGroup.lift ((Algebra.GrothendieckAddGroup.of (M := P')).comp f)))
    (s : Finset Q) (hs : AddSubmonoid.closure (s : Set Q) = ⊤) (π : P')
    (hπ : IsOpenImmersion
      (Scheme.Opens.ι (X := Spec (.of (AddMonoidAlgebra k P')))
          (PrimeSpectrum.basicOpen (AddMonoidAlgebra.of' k P' π)) ≫
        Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k f))))
    (Z : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k P'))))
    (hZ : Maximal (fun W : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k P'))) ↦
      (W : Set (Spec (.of (AddMonoidAlgebra k P')))) ⊆ (monoidToricBoundary k P').support) Z)
    (p : PrimeSpectrum (AddMonoidAlgebra k P'))
    (hp : p.asIdeal = PrimeSpectrum.vanishingIdeal
      (Z : Set (Spec (.of (AddMonoidAlgebra k P'))))) :
    1 ≤ Ring.ord (Localization.AtPrime p.asIdeal)
      (algebraMap (AddMonoidAlgebra k P') (Localization.AtPrime p.asIdeal)
        (AddMonoidAlgebra.of' k P' (f ((∑ q ∈ s, q), 0) + π))) ↔
    ¬ ∃ i : ι,
      (∀ x y : Q × (ι →₀ ℕ), f y = f x + π → y.2 i = x.2 i) ∧
      ∃ p : PrimeSpectrum (AddMonoidAlgebra k P'),
        p.asIdeal = PrimeSpectrum.vanishingIdeal
          (Z : Set (Spec (.of (AddMonoidAlgebra k P')))) ∧
        ∀ x : Q × (ι →₀ ℕ), Ring.ord (Localization.AtPrime p.asIdeal)
          (algebraMap (AddMonoidAlgebra k P') (Localization.AtPrime p.asIdeal)
            (AddMonoidAlgebra.of' k P' (f x))) = (x.2 i : ℕ∞) := by
  classical
  obtain ⟨hD, -, -⟩ := isDomain_isNoetherianRing_isIntegrallyClosed_addMonoidAlgebra k P'
  haveI := hD
  haveI := p.isPrime
  rw [ord_of'_add]
  constructor
  · rintro h1 ⟨i, hA, p', hp', hv⟩
    obtain rfl : p' = p := PrimeSpectrum.ext (hp'.trans hp.symm)
    obtain ⟨a₁, a₂, hz⟩ := exists_add_eq_of_surjective' f hgp π
    have hz' : f a₁ = π + f a₂ := hz.symm
    have e : a₁.2 i = a₂.2 i := hA a₂ a₁ (by rw [hz', add_comm])
    have h2 := hv a₁
    have h3 := hv a₂
    rw [hz', ord_of'_add, h3, e] at h2
    have hπ0 : Ring.ord (Localization.AtPrime p'.asIdeal)
        (algebraMap (AddMonoidAlgebra k P') (Localization.AtPrime p'.asIdeal)
          (AddMonoidAlgebra.of' k P' π)) = 0 :=
      (WithTop.add_right_inj (WithTop.coe_ne_top (a := a₂.2 i))).1 (h2.trans (zero_add _).symm)
    have h5 := hv ((∑ q ∈ s, q), 0)
    rw [hπ0, add_zero, h5] at h1
    simp at h1
  · intro hno
    by_contra h1
    rw [not_le, ENat.lt_one_iff_eq_zero] at h1
    obtain ⟨hA0, hB0⟩ := add_eq_zero.1 h1
    rcases one_le_ord_or_exists_forall_ord_eq_of_isOpenImmersion k Q ι f hf hgp s hs π hπ
      Z hZ p hp hB0 with h | ⟨i, hi⟩
    · rw [hA0] at h
      exact absurd h (by simp)
    · refine hno ⟨i, fun x y hxy => ?_, p, hp, hi⟩
      have h2 := hi y
      rw [hxy, ord_of'_add, hB0, add_zero, hi x] at h2
      exact_mod_cast h2.symm

/-- **The components off the zero locus of `χ^{q₀ + π}`.** Let `f : Q × (ι →₀ ℕ) →+ P'` be an
injective homomorphism of toric monoids inducing a surjection of Grothendieck groups, let `s`
generate `Q` with sum `q₀`, and let `π ∈ P'` be such that the morphism
`Spec k[P'] → Spec k[Q × (ι →₀ ℕ)]` induced by `f` is an open immersion on the basic open set of
`χ^π`. Then:
1. for each `i ∈ ι` there is at most one irreducible component `E` of `∂𝔸_{P'}` with
   `v_E(χ^{f x}) = x.2 i` for all `x ∈ P`;
2. no component has this property for two different indices `i ≠ j`;
3. the zero locus of `χ^{f (q₀, 0) + π}` is the union of the components `Z` of `∂𝔸_{P'}` for which
   there is no `i` with `a_i(π) = 0` and `v_Z = a_i` on `P`. -/
@[mmp "lem_tzn1_qt_model_torific_components"]
public theorem unique_and_zeroLocus_of'_add_eq_iUnion_of_isOpenImmersion (k : Type u) [Field k]
    (Q : Type u) [AddCommMonoid Q] [IsToricAddMonoid Q] (ι : Type u) [Finite ι]
    {P' : Type u} [AddCommMonoid P'] [IsToricAddMonoid P']
    (f : Q × (ι →₀ ℕ) →+ P') (hf : Function.Injective f)
    (hgp : Function.Surjective
      (Algebra.GrothendieckAddGroup.lift ((Algebra.GrothendieckAddGroup.of (M := P')).comp f)))
    (s : Finset Q) (hs : AddSubmonoid.closure (s : Set Q) = ⊤) (π : P')
    (hπ : IsOpenImmersion
      (Scheme.Opens.ι (X := Spec (.of (AddMonoidAlgebra k P')))
          (PrimeSpectrum.basicOpen (AddMonoidAlgebra.of' k P' π)) ≫
        Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k f)))) :
    (∀ (i : ι) (E E' : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k P'))))
        (_ : Maximal (fun W : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k P'))) ↦
          (W : Set (Spec (.of (AddMonoidAlgebra k P')))) ⊆ (monoidToricBoundary k P').support) E)
        (_ : Maximal (fun W : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k P'))) ↦
          (W : Set (Spec (.of (AddMonoidAlgebra k P')))) ⊆ (monoidToricBoundary k P').support) E')
        (p p' : PrimeSpectrum (AddMonoidAlgebra k P'))
        (_ : p.asIdeal = PrimeSpectrum.vanishingIdeal (E : Set (Spec (.of (AddMonoidAlgebra k P')))))
        (_ : p'.asIdeal =
          PrimeSpectrum.vanishingIdeal (E' : Set (Spec (.of (AddMonoidAlgebra k P')))))
        (_ : ∀ x : Q × (ι →₀ ℕ), Ring.ord (Localization.AtPrime p.asIdeal)
          (algebraMap (AddMonoidAlgebra k P') (Localization.AtPrime p.asIdeal)
            (AddMonoidAlgebra.of' k P' (f x))) = (x.2 i : ℕ∞))
        (_ : ∀ x : Q × (ι →₀ ℕ), Ring.ord (Localization.AtPrime p'.asIdeal)
          (algebraMap (AddMonoidAlgebra k P') (Localization.AtPrime p'.asIdeal)
            (AddMonoidAlgebra.of' k P' (f x))) = (x.2 i : ℕ∞)),
        E = E') ∧
    (∀ (i j : ι) (E : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k P'))))
        (_ : Maximal (fun W : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k P'))) ↦
          (W : Set (Spec (.of (AddMonoidAlgebra k P')))) ⊆ (monoidToricBoundary k P').support) E)
        (p : PrimeSpectrum (AddMonoidAlgebra k P'))
        (_ : p.asIdeal = PrimeSpectrum.vanishingIdeal (E : Set (Spec (.of (AddMonoidAlgebra k P')))))
        (_ : ∀ x : Q × (ι →₀ ℕ), Ring.ord (Localization.AtPrime p.asIdeal)
          (algebraMap (AddMonoidAlgebra k P') (Localization.AtPrime p.asIdeal)
            (AddMonoidAlgebra.of' k P' (f x))) = (x.2 i : ℕ∞))
        (_ : ∀ x : Q × (ι →₀ ℕ), Ring.ord (Localization.AtPrime p.asIdeal)
          (algebraMap (AddMonoidAlgebra k P') (Localization.AtPrime p.asIdeal)
            (AddMonoidAlgebra.of' k P' (f x))) = (x.2 j : ℕ∞)),
        i = j) ∧
    (PrimeSpectrum.zeroLocus {AddMonoidAlgebra.of' k P' (f ((∑ q ∈ s, q), 0) + π)} :
        Set (Spec (.of (AddMonoidAlgebra k P')))) =
      ⋃ (Z : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k P'))))
        (_ : Maximal (fun W : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k P'))) ↦
          (W : Set (Spec (.of (AddMonoidAlgebra k P')))) ⊆ (monoidToricBoundary k P').support) Z)
        (_ : ¬ ∃ i : ι,
          (∀ x y : Q × (ι →₀ ℕ), f y = f x + π → y.2 i = x.2 i) ∧
          ∃ p : PrimeSpectrum (AddMonoidAlgebra k P'),
            p.asIdeal = PrimeSpectrum.vanishingIdeal (Z : Set (Spec (.of (AddMonoidAlgebra k P')))) ∧
            ∀ x : Q × (ι →₀ ℕ), Ring.ord (Localization.AtPrime p.asIdeal)
              (algebraMap (AddMonoidAlgebra k P') (Localization.AtPrime p.asIdeal)
                (AddMonoidAlgebra.of' k P' (f x))) = (x.2 i : ℕ∞)),
        (Z : Set (Spec (.of (AddMonoidAlgebra k P')))) := by
  classical
  obtain ⟨hD, -, -⟩ := isDomain_isNoetherianRing_isIntegrallyClosed_addMonoidAlgebra k P'
  haveI := hD
  refine ⟨?_, ?_, ?_⟩
  · intro i E E' hE hE' p p' hp hp' h h'
    haveI := p.isPrime
    haveI := p'.isPrime
    refine eq_of_forall_of'_mem_iff k P' E E' hE hE' fun z => ?_
    rw [← hp, ← hp', of'_mem_iff_one_le_ord k P' E hE p hp z,
      of'_mem_iff_one_le_ord k P' E' hE' p' hp' z,
      ord_eq_of_forall_ord_eq f hgp i p.asIdeal p'.asIdeal h h' z]
  · intro i j E hE p hp hi hj
    by_contra hij
    have h1 := hi ((0 : Q), Finsupp.single i 1)
    have h2 := hj ((0 : Q), Finsupp.single i 1)
    rw [h1] at h2
    simp [Finsupp.single_apply, hij] at h2
  · rw [zeroLocus_of'_eq_iUnion k P' _]
    ext a
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨Z, hZ, p, hp, hord, haZ⟩
      exact ⟨Z, hZ, (one_le_ord_of'_add_iff k Q ι f hf hgp s hs π hπ Z hZ p hp).1 hord, haZ⟩
    · rintro ⟨Z, hZ, hno, haZ⟩
      obtain ⟨p, -, hp⟩ := exists_generic k P' Z
      exact ⟨Z, hZ, p, hp, (one_le_ord_of'_add_iff k Q ι f hf hgp s hs π hπ Z hZ p hp).2 hno, haZ⟩

end MMP.IsToricAddMonoid
