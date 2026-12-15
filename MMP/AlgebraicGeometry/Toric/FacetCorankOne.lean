module
public import MMP.AlgebraicGeometry.Toric.BoundaryValuations
public import MMP.AlgebraicGeometry.Toric.BoundaryComponentIdealMonomials
public import MMP.AlgebraicGeometry.Toric.BoundaryComponents

/-!
# Facets of a toric monoid have corank one

Let `Q` be a toric monoid, `k` a field and `E` an irreducible component of the toric boundary
`∂𝔸_Q ⊆ 𝔸_Q = Spec k[Q]`, with prime ideal `I_E`. The localization `k[Q]_{I_E}` is a discrete
valuation ring, and its valuation of monomials gives a homomorphism `v_E : Qᵍᵖ → ℤ`. If
`w : Qᵍᵖ → ℚ` is a homomorphism which is nonnegative on `Q` and vanishes on every `q ∈ Q` with
`v_E(q) = 0`, then `w = t • v_E` for some rational `t ≥ 0`. Geometrically: the face
`G = {q ∈ Q | v_E(q) = 0}` of `Q` spans a hyperplane of `Qᵍᵖ ⊗ ℚ`.

## Main results

* `IsToricAddMonoid.exists_nonneg_eq_mul_ord_of_ord_eq_zero`: a homomorphism `w : Qᵍᵖ → ℚ`,
  nonnegative on `Q` and vanishing where `v_E` does, is a nonnegative rational multiple of `v_E`.

## Implementation notes

As in `IsToricAddMonoid.sub_mem_range_of_iff_forall_ord_le`, an irreducible component of `∂𝔸_Q` is
an irreducible closed subset `Z` of `𝔸_Q` maximal among those contained in the support of
`monoidToricBoundary k Q`, its prime ideal is recorded as the ideal of a point `p` of `𝔸_Q`, and
the valuation `v_E(χ^q)` is `Ring.ord` of `χ^q` in `Localization.AtPrime p.asIdeal`. This order is
finite since `χ^q` is nonzero in a discrete valuation ring, so it is read as a natural number
through `ENat.toNat`. A homomorphism on `Qᵍᵖ` is determined by its values on `Q`, so the equality
`w = t • v_E` is stated on the elements `Algebra.GrothendieckAddGroup.of q`, `q ∈ Q`. In
[ATW_relative] the base field is `ℂ`; here it is an arbitrary field.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW_relative]
-/

open AlgebraicGeometry TopologicalSpace

namespace MMP.IsToricAddMonoid

universe u

private lemma of'_add_aux {k : Type u} [Field k] {Q : Type u} [AddCommMonoid Q] (p q : Q) :
    AddMonoidAlgebra.of' k Q (p + q) = AddMonoidAlgebra.of' k Q p * AddMonoidAlgebra.of' k Q q := by
  simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single]

private lemma of'_ne_zero_aux {k : Type u} [Field k] {Q : Type u} [AddCommMonoid Q] (q : Q) :
    AddMonoidAlgebra.of' k Q q ≠ 0 := by
  rw [AddMonoidAlgebra.of'_apply]
  exact AddMonoidAlgebra.single_ne_zero.2 one_ne_zero

/-- The toric boundary of `𝔸_Q` is the zero locus of a single monomial `χ^{q₀}`. -/
private lemma exists_mem_support_iff_aux (k : Type u) [Field k] (Q : Type u) [AddCommMonoid Q]
    [IsToricAddMonoid Q] :
    ∃ q₀ : Q, ∀ y : Spec (.of (AddMonoidAlgebra k Q)),
      y ∈ ((monoidToricBoundary k Q).support : Set (Spec (.of (AddMonoidAlgebra k Q)))) ↔
        AddMonoidAlgebra.of' k Q q₀ ∈ y.asIdeal := by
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
  have hg : AddSubmonoid.closure (Set.range (Subtype.val : s → Q)) = ⊤ := by
    rw [Subtype.range_coe]; exact hs
  obtain ⟨-, hrange⟩ := isOpenImmersion_and_range_eq_basicOpen_of_closure_range_eq_top k
    (Subtype.val : s → Q) hg
  refine ⟨∑ i : s, (i : Q), fun y => ?_⟩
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

/-- The irreducible components of the toric boundary are minimal primes over `χ^{q₀}`. -/
private lemma mem_minimalPrimes_aux (k : Type u) [Field k] (Q : Type u) [AddCommMonoid Q]
    [IsToricAddMonoid Q] (q₀ : Q)
    (hq₀ : ∀ y : Spec (.of (AddMonoidAlgebra k Q)),
      y ∈ ((monoidToricBoundary k Q).support : Set (Spec (.of (AddMonoidAlgebra k Q)))) ↔
        AddMonoidAlgebra.of' k Q q₀ ∈ y.asIdeal)
    (Z : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q))))
    (hZ : Maximal (fun W : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q))) ↦
      (W : Set (Spec (.of (AddMonoidAlgebra k Q)))) ⊆ (monoidToricBoundary k Q).support) Z)
    (p : PrimeSpectrum (AddMonoidAlgebra k Q))
    (hp : p.asIdeal = PrimeSpectrum.vanishingIdeal (Z : Set (Spec (.of (AddMonoidAlgebra k Q))))) :
    p.asIdeal ∈ (Ideal.span {AddMonoidAlgebra.of' k Q q₀}).minimalPrimes := by
  have hZmem : ∀ w : PrimeSpectrum (AddMonoidAlgebra k Q),
      w ∈ (Z : Set (Spec (.of (AddMonoidAlgebra k Q)))) ↔ p.asIdeal ≤ w.asIdeal := by
    intro w
    have h1 := PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure (R := AddMonoidAlgebra k Q)
      (Z : Set (Spec (.of (AddMonoidAlgebra k Q))))
    have h2 : closure (Z : Set (Spec (.of (AddMonoidAlgebra k Q)))) = Z := Z.isClosed.closure_eq
    have h3 : w ∈ PrimeSpectrum.zeroLocus (PrimeSpectrum.vanishingIdeal
        (Z : Set (Spec (.of (AddMonoidAlgebra k Q)))) : Set (AddMonoidAlgebra k Q)) ↔
        w ∈ (Z : Set (Spec (.of (AddMonoidAlgebra k Q)))) := by
      rw [h1]; exact Iff.of_eq (congrArg (w ∈ ·) h2)
    rw [← h3, PrimeSpectrum.mem_zeroLocus, hp]
    exact Iff.rfl
  have hpZ : p ∈ (Z : Set (Spec (.of (AddMonoidAlgebra k Q)))) := (hZmem p).2 le_rfl
  refine ⟨⟨p.isPrime, ?_⟩, fun q ⟨hq, hIq⟩ hqp => ?_⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    exact (hq₀ p).1 (hZ.1 hpZ)
  · let y : Spec (.of (AddMonoidAlgebra k Q)) := (⟨q, hq⟩ : PrimeSpectrum (AddMonoidAlgebra k Q))
    have hyS : y ∈ ((monoidToricBoundary k Q).support : Set (Spec (.of (AddMonoidAlgebra k Q)))) :=
      (hq₀ y).2 (hIq (Ideal.subset_span rfl))
    have hsub : (closure {y} : Set (Spec (.of (AddMonoidAlgebra k Q)))) ⊆
        ((monoidToricBoundary k Q).support : Set _) :=
      closure_minimal (Set.singleton_subset_iff.2 hyS)
        (monoidToricBoundary k Q).support.isClosed
    let W : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q))) :=
      ⟨closure {y}, isIrreducible_singleton.closure, isClosed_closure⟩
    have hZW : Z ≤ W := by
      show (Z : Set (Spec (.of (AddMonoidAlgebra k Q)))) ⊆ closure {y}
      intro w hw
      exact specializes_iff_mem_closure.1
        ((PrimeSpectrum.le_iff_specializes y w).1 (hqp.trans ((hZmem w).1 hw)))
    have hWZ : W ≤ Z := hZ.2 (y := W) hsub hZW
    have hyZ : y ∈ (Z : Set (Spec (.of (AddMonoidAlgebra k Q)))) := hWZ (subset_closure rfl)
    exact (hZmem y).1 hyZ

/-- The order of vanishing of the monomial `χ^q` at the prime `P`. -/
private noncomputable abbrev ordAt (k : Type u) [Field k] (Q : Type u) [AddCommMonoid Q]
    (P : Ideal (AddMonoidAlgebra k Q)) [P.IsPrime] (q : Q) : ℕ∞ :=
  Ring.ord (Localization.AtPrime P)
    (algebraMap (AddMonoidAlgebra k Q) (Localization.AtPrime P) (AddMonoidAlgebra.of' k Q q))

private lemma map_of'_mem_nonZeroDivisors (k : Type u) [Field k] (Q : Type u) [AddCommMonoid Q]
    [IsToricAddMonoid Q] (P : Ideal (AddMonoidAlgebra k Q)) [P.IsPrime] (q : Q) :
    algebraMap (AddMonoidAlgebra k Q) (Localization.AtPrime P) (AddMonoidAlgebra.of' k Q q) ∈
      nonZeroDivisors (Localization.AtPrime P) := by
  obtain ⟨hD, -, -⟩ := isDomain_isNoetherianRing_isIntegrallyClosed_addMonoidAlgebra k Q
  exact mem_nonZeroDivisors_of_ne_zero
    ((map_ne_zero_iff _ (IsLocalization.injective (Localization.AtPrime P)
      P.primeCompl_le_nonZeroDivisors)).2 (of'_ne_zero_aux q))

private lemma ordAt_add (k : Type u) [Field k] (Q : Type u) [AddCommMonoid Q] [IsToricAddMonoid Q]
    (P : Ideal (AddMonoidAlgebra k Q)) [P.IsPrime] (a b : Q) :
    ordAt k Q P (a + b) = ordAt k Q P a + ordAt k Q P b := by
  simp only [ordAt]
  rw [of'_add_aux, map_mul, Ring.ord_mul _ (map_of'_mem_nonZeroDivisors k Q P b)]

private lemma ordAt_add_nsmul (k : Type u) [Field k] (Q : Type u) [AddCommMonoid Q]
    [IsToricAddMonoid Q] (P : Ideal (AddMonoidAlgebra k Q)) [P.IsPrime] (a g : Q) (n : ℕ) :
    ordAt k Q P (a + n • g) = ordAt k Q P a + n • ordAt k Q P g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, ← add_assoc, ordAt_add, ih, succ_nsmul]
    exact add_assoc _ _ _

private lemma ordAt_ne_top (k : Type u) [Field k] (Q : Type u) [AddCommMonoid Q]
    [IsToricAddMonoid Q] (P : Ideal (AddMonoidAlgebra k Q)) [P.IsPrime] (hP : P.height ≤ 1)
    (q : Q) : ordAt k Q P q ≠ ⊤ := by
  obtain ⟨hD, hN, -⟩ := isDomain_isNoetherianRing_isIntegrallyClosed_addMonoidAlgebra k Q
  haveI : Ring.KrullDimLE 1 (Localization.AtPrime P) := by
    rw [Ring.krullDimLE_iff, IsLocalization.AtPrime.ringKrullDim_eq_height P
      (Localization.AtPrime P)]
    exact_mod_cast hP
  exact Ring.ord_ne_top (map_of'_mem_nonZeroDivisors k Q P q)

/-- A homomorphism `w : Qᵍᵖ →+ ℚ`, nonnegative on `Q`, which factors through an additive map
`v : Q → ℕ` with `v (n • q) = n * v q` and vanishes where `v` does, is a nonnegative multiple
of `v`. -/
public theorem exists_nonneg_eq_mul_of_forall_eq {Q : Type u} [AddCommMonoid Q] (v : Q → ℕ)
    (w : Algebra.GrothendieckAddGroup Q →+ ℚ)
    (hw : ∀ q : Q, 0 ≤ w (Algebra.GrothendieckAddGroup.of q))
    (hw0 : ∀ q : Q, v q = 0 → w (Algebra.GrothendieckAddGroup.of q) = 0)
    (hvnsmul : ∀ (n : ℕ) (q : Q), v (n • q) = n * v q)
    (key : ∀ a b : Q, v a = v b →
      w (Algebra.GrothendieckAddGroup.of a) = w (Algebra.GrothendieckAddGroup.of b)) :
    ∃ t : ℚ, 0 ≤ t ∧ ∀ q : Q, w (Algebra.GrothendieckAddGroup.of q) = t * (v q : ℚ) := by
  by_cases hall : ∀ q, v q = 0
  · exact ⟨0, le_rfl, fun q => by rw [hw0 q (hall q)]; simp⟩
  · obtain ⟨q₁, hq₁⟩ := not_forall.1 hall
    have hq₁' : ((v q₁ : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hq₁
    refine ⟨w (Algebra.GrothendieckAddGroup.of q₁) / (v q₁ : ℚ),
      div_nonneg (hw q₁) (Nat.cast_nonneg _), fun q => ?_⟩
    have h := key (v q₁ • q) (v q • q₁) (by rw [hvnsmul, hvnsmul]; ring)
    simp only [map_nsmul, nsmul_eq_mul] at h
    rw [div_mul_eq_mul_div, eq_div_iff hq₁']
    linarith

/-- If `v` vanishes outside the prime `p` of a boundary component, then every other boundary
component has a prime containing a monomial on which `v` vanishes. -/
public theorem exists_eq_zero_mem_prime_of_ne (k : Type u) [Field k] (Q : Type u)
    [AddCommMonoid Q] [IsToricAddMonoid Q] (v : Q → ℕ) (q₀ : Q)
    (hq₀ : ∀ y : Spec (.of (AddMonoidAlgebra k Q)),
      y ∈ ((monoidToricBoundary k Q).support : Set (Spec (.of (AddMonoidAlgebra k Q)))) ↔
        AddMonoidAlgebra.of' k Q q₀ ∈ y.asIdeal)
    (Z : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q))))
    (hZ : Maximal (fun W : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q))) ↦
      (W : Set (Spec (.of (AddMonoidAlgebra k Q)))) ⊆ (monoidToricBoundary k Q).support) Z)
    (p : PrimeSpectrum (AddMonoidAlgebra k Q))
    (hp : p.asIdeal = PrimeSpectrum.vanishingIdeal (Z : Set (Spec (.of (AddMonoidAlgebra k Q)))))
    (hmemp : ∀ q : Q, AddMonoidAlgebra.of' k Q q ∉ p.asIdeal → v q = 0)
    (Z' : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q))))
    (hZ' : Maximal (fun W : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q))) ↦
      (W : Set (Spec (.of (AddMonoidAlgebra k Q)))) ⊆ (monoidToricBoundary k Q).support) Z')
    (p' : PrimeSpectrum (AddMonoidAlgebra k Q))
    (hp' : p'.asIdeal = PrimeSpectrum.vanishingIdeal (Z' : Set (Spec (.of (AddMonoidAlgebra k Q)))))
    (hne : p'.asIdeal ≠ p.asIdeal) :
    ∃ g : Q, v g = 0 ∧ AddMonoidAlgebra.of' k Q g ∈ p'.asIdeal := by
  by_contra hcon
  obtain ⟨G, -, φ, -, -, -, hI⟩ :=
    exists_isToricAddMonoid_of_maximal_subset_support_monoidToricBoundary k Q Z' hZ'
  have hpmin := mem_minimalPrimes_aux k Q q₀ hq₀ Z hZ p hp
  have hmin' := mem_minimalPrimes_aux k Q q₀ hq₀ Z' hZ' p' hp'
  have hle : p'.asIdeal ≤ p.asIdeal := by
    rw [hp', hI, Ideal.span_le]
    rintro _ ⟨q, hq, rfl⟩
    by_contra h
    exact hcon ⟨q, hmemp q h, by rw [hp', hI]; exact Ideal.subset_span ⟨q, hq, rfl⟩⟩
  exact hne (le_antisymm hle (hpmin.2 hmin'.1 hle))

/-- If `v` is additive, and each prime of a finite family contains a monomial on which `v`
vanishes, then a single such monomial lies in all of them. -/
public theorem exists_eq_zero_mem_forall_primes (k : Type u) [Field k] (Q : Type u)
    [AddCommMonoid Q] (v : Q → ℕ) (hvadd : ∀ a b, v (a + b) = v a + v b) (hv0 : v 0 = 0)
    (F : Finset (PrimeSpectrum (AddMonoidAlgebra k Q))) :
    (∀ p' ∈ F, ∃ g : Q, v g = 0 ∧ AddMonoidAlgebra.of' k Q g ∈ p'.asIdeal) →
      ∃ g : Q, v g = 0 ∧ ∀ p' ∈ F, AddMonoidAlgebra.of' k Q g ∈ p'.asIdeal := by
  classical
  induction F using Finset.induction_on with
  | empty => intro _; exact ⟨0, hv0, by simp⟩
  | insert p' F hnot ih =>
    intro hF
    obtain ⟨g, hg0, hg⟩ := ih (fun x hx => hF x (Finset.mem_insert_of_mem hx))
    obtain ⟨g', hg'0, hg'⟩ := hF p' (Finset.mem_insert_self _ _)
    refine ⟨g + g', by rw [hvadd, hg0, hg'0], fun x hx => ?_⟩
    rw [of'_add_aux]
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Ideal.mul_mem_left _ _ hg'
    · exact Ideal.mul_mem_right _ _ (hg x hx)

/-- The primes of the irreducible components of the toric boundary other than `p` form a finite
set. -/
public theorem finite_setOf_prime_of_maximal_ne (k : Type u) [Field k] (Q : Type u)
    [AddCommMonoid Q] [IsToricAddMonoid Q] (q₀ : Q)
    (hq₀ : ∀ y : Spec (.of (AddMonoidAlgebra k Q)),
      y ∈ ((monoidToricBoundary k Q).support : Set (Spec (.of (AddMonoidAlgebra k Q)))) ↔
        AddMonoidAlgebra.of' k Q q₀ ∈ y.asIdeal)
    (p : PrimeSpectrum (AddMonoidAlgebra k Q)) :
    {p' : PrimeSpectrum (AddMonoidAlgebra k Q) | p'.asIdeal ≠ p.asIdeal ∧
      ∃ Z' : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q))),
      Maximal (fun W : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q))) ↦
        (W : Set (Spec (.of (AddMonoidAlgebra k Q)))) ⊆ (monoidToricBoundary k Q).support) Z' ∧
      p'.asIdeal = PrimeSpectrum.vanishingIdeal
        (Z' : Set (Spec (.of (AddMonoidAlgebra k Q))))}.Finite := by
  obtain ⟨-, hN, -⟩ := isDomain_isNoetherianRing_isIntegrallyClosed_addMonoidAlgebra k Q
  have hSfin : (Ideal.span {AddMonoidAlgebra.of' k Q q₀}).minimalPrimes.Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing _ _
  refine (hSfin.preimage (f := fun p' : PrimeSpectrum (AddMonoidAlgebra k Q) => p'.asIdeal)
    (fun a _ b _ h => PrimeSpectrum.ext h)).subset ?_
  rintro p' ⟨-, Z', hZ', hp'⟩
  exact mem_minimalPrimes_aux k Q q₀ hq₀ Z' hZ' p' hp'

/-- If `a + N • g = c + b` with `v g = 0` and `v a = v b`, then `w` agrees on `a` and `b`,
whenever `w` vanishes where the additive map `v` does. -/
public theorem eq_of_add_nsmul_eq_add {Q : Type u} [AddCommMonoid Q] (v : Q → ℕ)
    (w : Algebra.GrothendieckAddGroup Q →+ ℚ)
    (hvadd : ∀ a b, v (a + b) = v a + v b) (hvnsmul : ∀ (n : ℕ) (q : Q), v (n • q) = n * v q)
    (hw0 : ∀ q : Q, v q = 0 → w (Algebra.GrothendieckAddGroup.of q) = 0)
    {a b c g : Q} {N : ℕ} (hab : v a = v b) (hg0 : v g = 0) (habc : a + N • g = c + b) :
    w (Algebra.GrothendieckAddGroup.of a) = w (Algebra.GrothendieckAddGroup.of b) := by
  have hcv : v c = 0 := by
    have := congrArg v habc
    rw [hvadd, hvnsmul, hvadd, hg0] at this
    omega
  have hwab := congrArg (fun x => w (Algebra.GrothendieckAddGroup.of x)) habc
  simp only [map_add, map_nsmul, hw0 g hg0, hw0 c hcv] at hwab
  simpa using hwab

private lemma exists_add_nsmul_eq_add_aux (k : Type u) [Field k] (Q : Type u) [AddCommMonoid Q]
    [IsToricAddMonoid Q] (v : Q → ℕ) (q₀ : Q)
    (hq₀ : ∀ y : Spec (.of (AddMonoidAlgebra k Q)),
      y ∈ ((monoidToricBoundary k Q).support : Set (Spec (.of (AddMonoidAlgebra k Q)))) ↔
        AddMonoidAlgebra.of' k Q q₀ ∈ y.asIdeal)
    (Z : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q))))
    (hZ : Maximal (fun W : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q))) ↦
      (W : Set (Spec (.of (AddMonoidAlgebra k Q)))) ⊆ (monoidToricBoundary k Q).support) Z)
    (p : PrimeSpectrum (AddMonoidAlgebra k Q))
    (hp : p.asIdeal = PrimeSpectrum.vanishingIdeal (Z : Set (Spec (.of (AddMonoidAlgebra k Q)))))
    (hheight : ∀ P ∈ (Ideal.span {AddMonoidAlgebra.of' k Q q₀}).minimalPrimes, P.height ≤ 1)
    (hvord : ∀ q, ordAt k Q p.asIdeal q = (v q : ℕ∞))
    (hvadd : ∀ a b, v (a + b) = v a + v b) (hv0 : v 0 = 0)
    (hmemp : ∀ q : Q, AddMonoidAlgebra.of' k Q q ∉ p.asIdeal → v q = 0) (a b : Q)
    (hab : v a = v b) : ∃ (g : Q) (N : ℕ) (c : Q), v g = 0 ∧ a + N • g = c + b := by
  have hTfin := finite_setOf_prime_of_maximal_ne k Q q₀ hq₀ p
  obtain ⟨g, hg0, hgF⟩ := exists_eq_zero_mem_forall_primes k Q v hvadd hv0 hTfin.toFinset
    fun p' hp' => by
      obtain ⟨hne, Z', hZ', hp''⟩ := hTfin.mem_toFinset.1 hp'
      exact exists_eq_zero_mem_prime_of_ne k Q v q₀ hq₀ Z hZ p hp hmemp Z' hZ' p' hp'' hne
  set N : ℕ := ∑ p' ∈ hTfin.toFinset, (ordAt k Q p'.asIdeal b).toNat
  have hbound : ∀ p' ∈ hTfin.toFinset, ordAt k Q p'.asIdeal b ≤ N := by
    intro p' hp'
    obtain ⟨-, Z', hZ', hpZ'⟩ := hTfin.mem_toFinset.1 hp'
    calc ordAt k Q p'.asIdeal b = ((ordAt k Q p'.asIdeal b).toNat : ℕ∞) :=
          (ENat.coe_toNat (ordAt_ne_top k Q p'.asIdeal
            (hheight _ (mem_minimalPrimes_aux k Q q₀ hq₀ Z' hZ' p' hpZ')) b)).symm
      _ ≤ (N : ℕ∞) := by
        exact_mod_cast Finset.single_le_sum
          (f := fun p' : PrimeSpectrum (AddMonoidAlgebra k Q) =>
            (ordAt k Q p'.asIdeal b).toNat) (fun _ _ => Nat.zero_le _) hp'
  have hmem := (sub_mem_range_of_iff_forall_ord_le k Q (a + N • g) b).2 (by
    intro Z' hZ' p' hp'
    show ordAt k Q p'.asIdeal b ≤ ordAt k Q p'.asIdeal (a + N • g)
    by_cases hpp : p'.asIdeal = p.asIdeal
    · obtain rfl : p' = p := PrimeSpectrum.ext hpp
      rw [ordAt_add_nsmul, hvord g, hvord a, hvord b, hg0, hab]
      simp
    · have hPT := hTfin.mem_toFinset.2 ⟨hpp, Z', hZ', hp'⟩
      rw [ordAt_add_nsmul]
      calc ordAt k Q p'.asIdeal b ≤ (N : ℕ∞) := hbound p' hPT
        _ = N • (1 : ℕ∞) := by simp
        _ ≤ N • ordAt k Q p'.asIdeal g := nsmul_le_nsmul_right
          ((of'_mem_iff_one_le_ord k Q Z' hZ' p' hp' g).1 (hgF p' hPT)) N
        _ ≤ ordAt k Q p'.asIdeal a + N • ordAt k Q p'.asIdeal g := le_add_self)
  obtain ⟨c, hc⟩ := hmem
  refine ⟨g, N, c, hg0, ?_⟩
  apply Algebra.GrothendieckAddGroup.of_injective (M := Q)
  rw [map_add (Algebra.GrothendieckAddGroup.of (M := Q)) c b, hc]
  abel

/-- **Facets have corank one.** Let `Q` be a toric monoid, `k` a field, `Z` an irreducible
component of the toric boundary `∂𝔸_Q ⊆ Spec k[Q]` with prime ideal `p`, and `v_Z(q)` the valuation
of `χ^q` in the discrete valuation ring `k[Q]_p`. If `w : Qᵍᵖ →+ ℚ` is nonnegative on `Q` and
vanishes on every `q ∈ Q` with `v_Z(q) = 0`, then there is a rational `t ≥ 0` with
`w(q) = t * v_Z(q)` for all `q ∈ Q`, i.e. `w = t • v_Z`. -/
@[mmp "lem_tzn1_qt_facet_rank"]
public theorem exists_nonneg_eq_mul_ord_of_ord_eq_zero (k : Type u) [Field k] (Q : Type u)
    [AddCommMonoid Q] [IsToricAddMonoid Q]
    (Z : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q))))
    (hZ : Maximal (fun W : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q))) ↦
      (W : Set (Spec (.of (AddMonoidAlgebra k Q)))) ⊆ (monoidToricBoundary k Q).support) Z)
    (p : PrimeSpectrum (AddMonoidAlgebra k Q))
    (hp : p.asIdeal = PrimeSpectrum.vanishingIdeal (Z : Set (Spec (.of (AddMonoidAlgebra k Q)))))
    (w : Algebra.GrothendieckAddGroup Q →+ ℚ)
    (hw : ∀ q : Q, 0 ≤ w (Algebra.GrothendieckAddGroup.of q))
    (hw0 : ∀ q : Q, Ring.ord (Localization.AtPrime p.asIdeal)
        (algebraMap (AddMonoidAlgebra k Q) (Localization.AtPrime p.asIdeal)
          (AddMonoidAlgebra.of' k Q q)) = 0 → w (Algebra.GrothendieckAddGroup.of q) = 0) :
    ∃ t : ℚ, 0 ≤ t ∧ ∀ q : Q, w (Algebra.GrothendieckAddGroup.of q) =
      t * (Ring.ord (Localization.AtPrime p.asIdeal)
        (algebraMap (AddMonoidAlgebra k Q) (Localization.AtPrime p.asIdeal)
          (AddMonoidAlgebra.of' k Q q))).toNat := by
  classical
  obtain ⟨hD, hN, -⟩ := isDomain_isNoetherianRing_isIntegrallyClosed_addMonoidAlgebra k Q
  obtain ⟨q₀, hq₀⟩ := exists_mem_support_iff_aux k Q
  haveI : p.asIdeal.IsPrime := p.isPrime
  have hheight : ∀ P ∈ (Ideal.span {AddMonoidAlgebra.of' k Q q₀}).minimalPrimes, P.height ≤ 1 :=
    fun P hP => Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ P hP
  have hpmin := mem_minimalPrimes_aux k Q q₀ hq₀ Z hZ p hp
  set v : Q → ℕ := fun q => (ordAt k Q p.asIdeal q).toNat with hv
  have hvord : ∀ q, ordAt k Q p.asIdeal q = (v q : ℕ∞) := fun q =>
    (ENat.coe_toNat (ordAt_ne_top k Q _ (hheight _ hpmin) q)).symm
  have hvadd : ∀ a b, v (a + b) = v a + v b := by
    intro a b
    have := ordAt_add k Q p.asIdeal a b
    rw [hvord, hvord, hvord] at this
    exact_mod_cast this
  have hv0 : v 0 = 0 := by
    have := hvadd 0 0
    rw [add_zero] at this
    omega
  have hvnsmul : ∀ (n : ℕ) (q : Q), v (n • q) = n * v q := by
    intro n q
    induction n with
    | zero => simp [hv0]
    | succ n ih => rw [succ_nsmul, hvadd, ih]; ring
  have hw0' : ∀ q : Q, v q = 0 → w (Algebra.GrothendieckAddGroup.of q) = 0 := by
    intro q h
    refine hw0 q ?_
    have := hvord q
    rw [h, Nat.cast_zero] at this
    exact this
  have hmemp' : ∀ q : Q, AddMonoidAlgebra.of' k Q q ∉ p.asIdeal → v q = 0 := by
    intro q h
    by_contra h0
    apply h
    refine (of'_mem_iff_one_le_ord k Q Z hZ p hp q).2 ?_
    have : (1 : ℕ∞) ≤ (v q : ℕ∞) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
    rw [← hvord] at this
    exact this
  have key : ∀ a b : Q, v a = v b →
      w (Algebra.GrothendieckAddGroup.of a) = w (Algebra.GrothendieckAddGroup.of b) :=
    fun a b hab => by
      obtain ⟨g, N, c, hg0, habc⟩ := exists_add_nsmul_eq_add_aux k Q v q₀ hq₀ Z hZ p hp hheight
        hvord hvadd hv0 hmemp' a b hab
      exact eq_of_add_nsmul_eq_add v w hvadd hvnsmul hw0' hab hg0 habc
  exact exists_nonneg_eq_mul_of_forall_eq v w hw hw0' hvnsmul key

end MMP.IsToricAddMonoid
