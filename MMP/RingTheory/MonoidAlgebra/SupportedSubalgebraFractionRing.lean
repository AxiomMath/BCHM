module
public import MMP.RingTheory.MonoidAlgebra.SupportedSubalgebra

/-!
# The fraction field of a semigroup algebra

Let `S` be an additive submonoid of an abelian group `M` such that every element of `M` is a
difference of two elements of `S`, and let `R` be a commutative ring. Then the ring of fractions
`FractionRing (AddMonoidAlgebra R M)` of the group algebra is also a ring of fractions of its
subalgebra `supportedSubalgebra R S` spanned by the monomials `AddMonoidAlgebra.single s 1` with
`s ∈ S`: each monomial `AddMonoidAlgebra.single m 1` is the quotient of
`AddMonoidAlgebra.single s 1` by `AddMonoidAlgebra.single s' 1` for some `s, s' ∈ S`.

## Main results

* `isFractionRing_supportedSubalgebra`: if every element of `M` is a difference of two elements
  of `S`, then `FractionRing (AddMonoidAlgebra R M)` is a ring of fractions of
  `supportedSubalgebra R S`.

## Implementation notes

The coefficient ring `R` is an arbitrary commutative ring and `M` an arbitrary abelian group.
`FractionRing (AddMonoidAlgebra R M)` is the localization of `AddMonoidAlgebra R M` at its
non-zero-divisors, which is the fraction field when `AddMonoidAlgebra R M` is a domain. Its
algebra structure over `supportedSubalgebra R S` is the restriction of the one over
`AddMonoidAlgebra R M`. Any finite subset of `M` is moved into `S` by a translation by an element
of `S`, which gives both the surjectivity of the localization and the fact that non-zero-divisors
of `supportedSubalgebra R S` stay non-zero-divisors in `AddMonoidAlgebra R M`.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §1.1
-/

@[expose] public section

namespace MMP

private lemma single_mem_supportedSubalgebra {R M : Type*} [CommRing R] [AddCommGroup M]
    {S : _root_.AddSubmonoid M} {s : M} (hs : s ∈ S) (c : R) :
    AddMonoidAlgebra.single s c ∈ supportedSubalgebra R S := by
  have h : AddMonoidAlgebra.single s c ∈ AddMonoidAlgebra.supported R R (S : Set M) := by
    rw [AddMonoidAlgebra.supported_eq_span_single]
    have : AddMonoidAlgebra.single s c = c • AddMonoidAlgebra.single s (1 : R) := by
      rw [AddMonoidAlgebra.smul_single]; simp
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hs, rfl⟩)
  exact h

private lemma exists_single_mul_mem_supportedSubalgebra {R M : Type*} [CommRing R]
    [AddCommGroup M] {S : _root_.AddSubmonoid M}
    (hSM : ∀ m : M, ∃ s ∈ S, ∃ s' ∈ S, m = s - s') (g : AddMonoidAlgebra R M) :
    ∃ t ∈ S, AddMonoidAlgebra.single t (1 : R) * g ∈ supportedSubalgebra R S := by
  induction g using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, S.zero_mem, by simpa using (supportedSubalgebra R S).zero_mem⟩
  | add x y hx hy =>
    obtain ⟨t₁, ht₁, h₁⟩ := hx
    obtain ⟨t₂, ht₂, h₂⟩ := hy
    refine ⟨t₁ + t₂, S.add_mem ht₁ ht₂, ?_⟩
    have e : AddMonoidAlgebra.single (t₁ + t₂) (1 : R) * (x + y) =
        AddMonoidAlgebra.single t₂ 1 * (AddMonoidAlgebra.single t₁ 1 * x) +
        AddMonoidAlgebra.single t₁ 1 * (AddMonoidAlgebra.single t₂ 1 * y) := by
      rw [← mul_assoc, ← mul_assoc, AddMonoidAlgebra.single_mul_single,
        AddMonoidAlgebra.single_mul_single, add_comm t₂ t₁, mul_add, one_mul]
    rw [e]
    exact add_mem
      (mul_mem (single_mem_supportedSubalgebra ht₂ 1) h₁)
      (mul_mem (single_mem_supportedSubalgebra ht₁ 1) h₂)
  | single m r =>
    obtain ⟨s, hs, s', hs', rfl⟩ := hSM m
    refine ⟨s', hs', ?_⟩
    rw [AddMonoidAlgebra.single_mul_single]
    have : s' + (s - s') = s := by abel
    rw [this]
    exact single_mem_supportedSubalgebra hs _

private lemma single_mul_mem_of_add {R M : Type*} [CommRing R] [AddCommGroup M]
    {S : _root_.AddSubmonoid M} {t₁ t₂ : M} (ht₂ : t₂ ∈ S) {g : AddMonoidAlgebra R M}
    (h : AddMonoidAlgebra.single t₁ (1 : R) * g ∈ supportedSubalgebra R S) :
    AddMonoidAlgebra.single (t₁ + t₂) (1 : R) * g ∈ supportedSubalgebra R S := by
  have e : AddMonoidAlgebra.single (t₁ + t₂) (1 : R) * g =
      AddMonoidAlgebra.single t₂ 1 * (AddMonoidAlgebra.single t₁ 1 * g) := by
    rw [← mul_assoc, AddMonoidAlgebra.single_mul_single, add_comm t₂ t₁, one_mul]
  rw [e]
  exact mul_mem (single_mem_supportedSubalgebra ht₂ 1) h

private lemma single_mul_eq_zero {R M : Type*} [CommRing R] [AddCommGroup M] (t : M)
    (g : AddMonoidAlgebra R M) (h : AddMonoidAlgebra.single t (1 : R) * g = 0) : g = 0 := by
  have := congrArg (AddMonoidAlgebra.single (-t) (1 : R) * ·) h
  have h1 : (AddMonoidAlgebra.single (0 : M) (1 : R)) = 1 := AddMonoidAlgebra.one_def.symm
  simpa [← mul_assoc, AddMonoidAlgebra.single_mul_single, h1] using this

/-- If `S` is an additive submonoid of an abelian group `M` such that every element of `M` is a
difference of two elements of `S`, then `FractionRing (AddMonoidAlgebra R M)` is a ring of
fractions of `supportedSubalgebra R S`. -/
@[mmp "lem_tsr_saturation_algebra_fraction_field"]
public theorem isFractionRing_supportedSubalgebra {R M : Type*} [CommRing R] [AddCommGroup M]
    {S : _root_.AddSubmonoid M} (hSM : ∀ m : M, ∃ s ∈ S, ∃ s' ∈ S, m = s - s') :
    IsFractionRing (supportedSubalgebra R S) (FractionRing (AddMonoidAlgebra R M)) := by
  have hmap : ∀ x : supportedSubalgebra R S,
      algebraMap (supportedSubalgebra R S) (FractionRing (AddMonoidAlgebra R M)) x =
        algebraMap (AddMonoidAlgebra R M) (FractionRing (AddMonoidAlgebra R M)) x.1 :=
    fun _ => rfl
  have hnzd : ∀ y : supportedSubalgebra R S, y ∈ nonZeroDivisors (supportedSubalgebra R S) →
      y.1 ∈ nonZeroDivisors (AddMonoidAlgebra R M) := by
    intro y hy
    rw [mem_nonZeroDivisors_iff_right] at hy ⊢
    intro g hg
    obtain ⟨t, ht, hmem⟩ := exists_single_mul_mem_supportedSubalgebra hSM g
    have h0 : (⟨_, hmem⟩ : supportedSubalgebra R S) * y = 0 := by
      apply Subtype.ext
      change (AddMonoidAlgebra.single t (1 : R) * g) * y.1 = 0
      rw [mul_assoc, hg, mul_zero]
    have := hy _ h0
    exact single_mul_eq_zero t g (congrArg Subtype.val this)
  refine
    { map_units := ?_
      surj := ?_
      exists_of_eq := ?_ }
  · rintro ⟨y, hy⟩
    rw [hmap]
    exact IsLocalization.map_units (FractionRing (AddMonoidAlgebra R M))
      (⟨y.1, hnzd y hy⟩ : nonZeroDivisors (AddMonoidAlgebra R M))
  · intro z
    obtain ⟨⟨b, d⟩, h⟩ := IsLocalization.surj (nonZeroDivisors (AddMonoidAlgebra R M)) z
    obtain ⟨t₁, ht₁, hb⟩ := exists_single_mul_mem_supportedSubalgebra hSM b
    obtain ⟨t₂, ht₂, hd⟩ := exists_single_mul_mem_supportedSubalgebra hSM (d : AddMonoidAlgebra R M)
    have hb' := single_mul_mem_of_add ht₂ hb
    have hd' := single_mul_mem_of_add ht₁ hd
    rw [add_comm t₂ t₁] at hd'
    have hdnzd : (⟨_, hd'⟩ : supportedSubalgebra R S) ∈
        nonZeroDivisors (supportedSubalgebra R S) := by
      rw [mem_nonZeroDivisors_iff_right]
      intro x hx
      have hx' : x.1 *
          (AddMonoidAlgebra.single (t₁ + t₂) (1 : R) * (d : AddMonoidAlgebra R M)) = 0 :=
        congrArg Subtype.val hx
      rw [← mul_assoc] at hx'
      have := mem_nonZeroDivisors_iff_right.1 d.2 _ hx'
      apply Subtype.ext
      exact single_mul_eq_zero (t₁ + t₂) _ ((mul_comm _ _).trans this)
    refine ⟨(⟨_, hb'⟩, ⟨_, hdnzd⟩), ?_⟩
    rw [hmap, hmap]
    change z * algebraMap (AddMonoidAlgebra R M) (FractionRing (AddMonoidAlgebra R M))
        (AddMonoidAlgebra.single (t₁ + t₂) (1 : R) * (d : AddMonoidAlgebra R M)) =
      algebraMap (AddMonoidAlgebra R M) (FractionRing (AddMonoidAlgebra R M))
        (AddMonoidAlgebra.single (t₁ + t₂) (1 : R) * b)
    rw [map_mul, map_mul, mul_left_comm, h]
  · intro x y h
    rw [hmap, hmap] at h
    have := IsFractionRing.injective (AddMonoidAlgebra R M)
      (FractionRing (AddMonoidAlgebra R M)) h
    exact ⟨1, by rw [Subtype.ext this]⟩

end MMP

end
