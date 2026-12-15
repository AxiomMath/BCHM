module
public import Mathlib
public import MMP.Attr
public import MMP.Formalized.def_tzn1_qt_face_ideal
public import MMP.Formalized.def_tzn1_qt_face_of_point

/-!
# The orbit closure of a point of an affine toric variety

Let `Q` be an affine monoid, `𝔸_Q = Spec k[Q]` over an algebraically closed field `k`, with torus
`T_Q = Spec k[Qᵍᵖ]` acting by `χ^q(t · b) = χ^q(t) χ^q(b)`. For a closed point `a ∈ 𝔸_Q` with
face `F_a` (`faceOfPoint`) the closure of the orbit `T_Q · a` is `V(I_{F_a})` (`faceIdeal`): the
orbit map `o : T_Q → 𝔸_Q`, `t ↦ t · a`, has `o^* χ^q = χ^q(a) χ^q`, whose kernel is `I_{F_a}`.
Hence every closed `T_Q`-stable subset of `𝔸_Q` containing `a` contains `V(I_{F_a})`.

## Main results

* `zeroLocus_faceIdeal_subset_of_isClosed`: a closed subset `E ⊆ Spec k[Q]` containing the closed
  point `a` and stable under `T_Q` contains `V(I_{F_a})`.

## Implementation notes

* [ATW_relative] works over `ℂ` with `Q` a toric monoid. Here `k` is any algebraically closed field
  and `Q` any affine monoid (`IsAffineAddMonoid`: finitely generated, cancellative, with torsion
  free group completion); saturation is not needed.
* A `k`-point of `T_Q` is a homomorphism `Qᵍᵖ → kˣ`, the same as an additive character
  `t : AddChar Q kˣ`, as `kˣ` is a group. A closed point `b` of `𝔸_Q` is the kernel of a
  `k`-algebra homomorphism `b : k[Q] →ₐ[k] k` (Nullstellensatz), with `χ^q(b) = b (χ^q)`. The
  point `t · b` is then the kernel of the homomorphism `c` with `c (χ^q) = t(q) b (χ^q)`.
* Stability of `E` under `T_Q` is required only for the closed points of `E` and the `k`-points
  of `T_Q`. For a closed subset of the Jacobson scheme `𝔸_Q` this is equivalent to stability
  under the action morphism `T_Q × 𝔸_Q → 𝔸_Q` used in [ATW_relative].
* The monomial `χ^q` is `AddMonoidAlgebra.of' k Q q`, and `V(I)` is `PrimeSpectrum.zeroLocus`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW_relative]
-/

open AlgebraicGeometry

namespace MMP

private lemma exists_algHom_ker_eq {k A : Type*} [Field k] [IsAlgClosed k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (m : Ideal A) [hm : m.IsMaximal] :
    ∃ α : A →ₐ[k] k, RingHom.ker α = m := by
  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  haveI : Module.Finite k (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  haveI : Algebra.IsIntegral k (A ⧸ m) := Algebra.IsIntegral.of_finite k _
  have hb := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := A ⧸ m)
  let e : k ≃ₐ[k] (A ⧸ m) := AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ m)) hb
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m), ?_⟩
  ext x
  simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]

private lemma exists_unit_pow_ne_one (k : Type*) [Field k] [IsAlgClosed k] {m : ℕ} (hm : m ≠ 0) :
    ∃ l : kˣ, l ^ m ≠ 1 := by
  classical
  by_contra h
  push Not at h
  have hP : (Polynomial.X ^ m - Polynomial.C 1 : Polynomial k) ≠ 0 :=
    Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hm) 1
  have hsub : (Set.univ : Set k) ⊆
      ((Polynomial.X ^ m - Polynomial.C 1 : Polynomial k).roots.toFinset : Set k) ∪ {0} := by
    intro x _
    by_cases hx : x = 0
    · simp [hx]
    · left
      have := h (Units.mk0 x hx)
      have h2 : x ^ m = 1 := by simpa using congrArg Units.val this
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP]
      simp [h2]
  exact Set.infinite_univ (((Finset.finite_toSet _).union (Set.finite_singleton _)).subset hsub)

private lemma exists_addChar_ne {k : Type*} [Field k] [IsAlgClosed k] {G : Type*} [AddCommGroup G]
    [AddGroup.FG G] [HasUniqueDiv G] {g : G} (hg : g ≠ 0) :
    ∃ t : AddChar G kˣ, t g ≠ 1 := by
  classical
  haveI : Module.Finite ℤ G := inferInstance
  haveI : Module.IsTorsionFree ℤ G :=
    ⟨fun r hr => zsmul_right_injective hr.ne_zero⟩
  haveI : Module.Free ℤ G := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ G
  obtain ⟨i, hi⟩ : ∃ i, b.repr g i ≠ 0 := by
    by_contra h
    push Not at h
    apply hg
    apply b.repr.injective
    ext j
    simp [h j]
  obtain ⟨l, hl⟩ := exists_unit_pow_ne_one k (Int.natAbs_ne_zero.mpr hi)
  refine ⟨{ toFun := fun x => l ^ (b.repr x i)
            map_zero_eq_one' := by simp
            map_add_eq_mul' := by intro x y; simp [zpow_add] }, ?_⟩
  intro h
  apply hl
  change l ^ (b.repr g i) = 1 at h
  rcases Int.natAbs_eq (b.repr g i) with h1 | h1
  · rw [h1] at h; simpa using h
  · rw [h1] at h; simpa [zpow_neg] using h

private lemma exists_addChar_ne_of_ne {k : Type*} [Field k] [IsAlgClosed k] {Q : Type*}
    [AddCommMonoid Q] [IsAffineAddMonoid Q] {p q : Q} (h : p ≠ q) :
    ∃ t : AddChar Q kˣ, t p ≠ t q := by
  have hne : Algebra.GrothendieckAddGroup.of p - Algebra.GrothendieckAddGroup.of q ≠ 0 := by
    intro h0
    exact h (Algebra.GrothendieckAddGroup.of_injective (sub_eq_zero.mp h0))
  obtain ⟨t, ht⟩ := exists_addChar_ne (k := k) hne
  refine ⟨t.compAddMonoidHom Algebra.GrothendieckAddGroup.of, fun h' => ht ?_⟩
  rw [AddChar.map_sub_eq_div]
  have : t (Algebra.GrothendieckAddGroup.of p) = t (Algebra.GrothendieckAddGroup.of q) := h'
  rw [this, div_self']

private lemma eq_zero_of_sum_addChar_eq_zero {k : Type*} [Field k] [IsAlgClosed k] {Q : Type*}
    [AddCommMonoid Q] [IsAffineAddMonoid Q] (s : Finset Q) (c : Q → k)
    (h : ∀ t : AddChar Q kˣ, ∑ q ∈ s, c q * ((t q : kˣ) : k) = 0) : ∀ q ∈ s, c q = 0 := by
  classical
  let ev : Q → (AddChar Q kˣ →* k) := fun q =>
    { toFun := fun t => ((t q : kˣ) : k)
      map_one' := by simp
      map_mul' := by intro t u; simp [AddChar.mul_apply] }
  have hli : LinearIndependent k (fun q => ⇑(ev q)) := by
    have := linearIndependent_monoidHom (AddChar Q kˣ) k
    refine this.comp ev ?_
    intro p q hpq
    by_contra hne
    obtain ⟨t, ht⟩ := exists_addChar_ne_of_ne (k := k) hne
    apply ht
    have := congrArg (fun f : AddChar Q kˣ →* k => f t) hpq
    exact Units.ext this
  rw [linearIndependent_iff'] at hli
  apply hli s c _
  funext t
  rw [Finset.sum_apply]
  exact h t

/-- **The orbit closure of a point.** Let `a` be a closed point of `𝔸_Q = Spec k[Q]` and `E` a
closed subset containing `a` which is stable under the torus: whenever `b` is a `k`-point of `E`
and `t` a `k`-point of the torus, the point `t · b` with `χ^q(t · b) = t(q) χ^q(b)` lies in `E`.
Then `E` contains `V(I_{F_a})`. -/
@[mmp "lem_tzn1_qt_orbit_closure"]
public theorem zeroLocus_faceIdeal_subset_of_isClosed {k : Type*} [Field k] [IsAlgClosed k]
    {Q : Type*} [AddCommMonoid Q] [IsAffineAddMonoid Q]
    (a : Spec (.of (AddMonoidAlgebra k Q))) (ha : a.asIdeal.IsMaximal)
    (E : Set (PrimeSpectrum (AddMonoidAlgebra k Q))) (hE : IsClosed E) (haE : a ∈ E)
    (hstab : ∀ (t : AddChar Q kˣ) (b c : AddMonoidAlgebra k Q →ₐ[k] k),
      (∀ q, c (AddMonoidAlgebra.of' k Q q) = t q * b (AddMonoidAlgebra.of' k Q q)) →
      (⟨RingHom.ker b, RingHom.ker_isPrime b⟩ : PrimeSpectrum (AddMonoidAlgebra k Q)) ∈ E →
      (⟨RingHom.ker c, RingHom.ker_isPrime c⟩ : PrimeSpectrum (AddMonoidAlgebra k Q)) ∈ E) :
    PrimeSpectrum.zeroLocus (faceIdeal k Q a : Set (AddMonoidAlgebra k Q)) ⊆ E := by
  classical
  haveI := ha
  obtain ⟨α, hα⟩ := exists_algHom_ker_eq (k := k) a.asIdeal
  have haα : (⟨RingHom.ker α, RingHom.ker_isPrime α⟩ : PrimeSpectrum (AddMonoidAlgebra k Q)) ∈ E := by
    have : (⟨RingHom.ker α, RingHom.ker_isPrime α⟩ : PrimeSpectrum (AddMonoidAlgebra k Q)) = a :=
      PrimeSpectrum.ext hα
    rw [this]; exact haE
  let cmap : AddChar Q kˣ → Multiplicative Q →* k := fun t =>
    { toFun := fun x => ((t x.toAdd : kˣ) : k) * α (AddMonoidAlgebra.of' k Q x.toAdd)
      map_one' := by simp [AddMonoidAlgebra.of', ← AddMonoidAlgebra.one_def]
      map_mul' := by
        intro x y
        have : AddMonoidAlgebra.of' k Q (x * y).toAdd =
            AddMonoidAlgebra.of' k Q x.toAdd * AddMonoidAlgebra.of' k Q y.toAdd := by
          simp [AddMonoidAlgebra.of', AddMonoidAlgebra.single_mul_single]
        simp only [toAdd_mul, AddChar.map_add_eq_mul, Units.val_mul, map_mul] at this ⊢
        rw [this, map_mul]; ring }
  let c : AddChar Q kˣ → (AddMonoidAlgebra k Q →ₐ[k] k) := fun t =>
    AddMonoidAlgebra.lift k k Q (cmap t)
  have hc : ∀ t q, c t (AddMonoidAlgebra.of' k Q q) = t q * α (AddMonoidAlgebra.of' k Q q) := by
    intro t q
    simp [c, cmap, AddMonoidAlgebra.lift_of']
  have hle : PrimeSpectrum.vanishingIdeal E ≤ faceIdeal k Q a := by
    intro f hf
    have hker : ∀ t, c t f = 0 := by
      intro t
      have hmem := (PrimeSpectrum.mem_vanishingIdeal E f).mp hf _ (hstab t α (c t) (hc t) haα)
      simpa [RingHom.mem_ker] using hmem
    have hexp : f = ∑ q ∈ f.coeff.support, f.coeff q • AddMonoidAlgebra.of' k Q q := by
      conv_lhs => rw [← AddMonoidAlgebra.sum_single f]
      unfold Finsupp.sum
      refine Finset.sum_congr rfl fun q _ => ?_
      simp [AddMonoidAlgebra.of']
    have hsum : ∀ t : AddChar Q kˣ,
        ∑ q ∈ f.coeff.support, (f.coeff q * α (AddMonoidAlgebra.of' k Q q)) *
          ((t q : kˣ) : k) = 0 := by
      intro t
      have h1 : c t f = ∑ q ∈ f.coeff.support, (f.coeff q * α (AddMonoidAlgebra.of' k Q q)) *
          ((t q : kˣ) : k) := by
        calc c t f = c t (∑ q ∈ f.coeff.support, f.coeff q • AddMonoidAlgebra.of' k Q q) :=
              congrArg (c t) hexp
          _ = _ := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [map_smul, hc, smul_eq_mul]; ring
      rw [← h1]; exact hker t
    have hzero := eq_zero_of_sum_addChar_eq_zero f.coeff.support _ hsum
    rw [hexp]
    refine Submodule.sum_mem _ fun q hq => ?_
    have hfq : f.coeff q * α (AddMonoidAlgebra.of' k Q q) = 0 := hzero q hq
    have hq0 : α (AddMonoidAlgebra.of' k Q q) = 0 := by
      rcases mul_eq_zero.mp hfq with h | h
      · exact absurd h (Finsupp.mem_support_iff.mp hq)
      · exact h
    have hmem : AddMonoidAlgebra.of' k Q q ∈ a.asIdeal := by
      rw [← hα]; exact hq0
    have hof : AddMonoidAlgebra.of' k Q q ∈ faceIdeal k Q a :=
      (Submodule.subset_span ⟨q, fun hq' => hq' hmem, rfl⟩ :
        AddMonoidAlgebra.of' k Q q ∈ Submodule.span k
          (AddMonoidAlgebra.of' k Q '' (faceOfPoint k Q a : Set Q)ᶜ))
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ hof
  have hEeq : E = PrimeSpectrum.zeroLocus (PrimeSpectrum.vanishingIdeal E : Set _) := by
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hE.closure_eq]
  rw [hEeq]
  exact PrimeSpectrum.zeroLocus_anti_mono_ideal hle

end MMP
