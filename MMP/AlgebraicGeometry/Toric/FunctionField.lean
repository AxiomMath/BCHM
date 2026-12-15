module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.AffineToricVariety
public import MMP.RingTheory.MonoidAlgebra.SupportedSubalgebra
public import MMP.Analysis.Convex.RationalCone.ToricMonoidGenerates

/-!
# The function field of an affine toric variety

Let $N$ be a lattice with dual lattice $M$ and let $\sigma \subseteq N_{\mathbb{R}}$ be a strictly
convex rational polyhedral cone. The semigroup algebra $\mathbb{C}[P_\sigma]$ of
$P_\sigma = \sigma^\vee \cap M$ is a subring of $\mathbb{C}[M]$, hence of the fraction field
$\mathbb{C}(M)$, and its fraction field taken inside $\mathbb{C}(M)$ is all of $\mathbb{C}(M)$.
Indeed $P_\sigma$ generates $M$ as a group, so every character $\chi^m$ is a quotient
$\chi^a / \chi^b$ with $a, b \in P_\sigma$, and every element of $\mathbb{C}[M]$ becomes an
element of $\mathbb{C}[P_\sigma]$ after multiplication by a suitable character $\chi^c$ with
$c \in P_\sigma$. Thus the affine toric variety
$X_\sigma = \operatorname{Spec} \mathbb{C}[P_\sigma]$ has function field $\mathbb{C}(M)$.

## Main results

* `PointedCone.IsRationalPolyhedral.isFractionRing_supportedSubalgebra_toricMonoid`: for a
  salient rational polyhedral cone $\sigma$, any fraction field `K` of `AddMonoidAlgebra k M` is
  a fraction field of the subalgebra `supportedSubalgebra k (toricMonoid 𝕜 p σ)`.

## Implementation notes

The statement that the fraction field of $\mathbb{C}[P_\sigma]$ inside $\mathbb{C}(M)$ is
$\mathbb{C}(M)$ is formalized as `IsFractionRing (supportedSubalgebra k P) K`, where `K` is
any fraction field of `AddMonoidAlgebra k M` and the subalgebra acts on `K` through its inclusion
into `AddMonoidAlgebra k M`; for `K = FractionRing (AddMonoidAlgebra ℂ M)` this is
$\mathbb{C}(M)$. The coefficient ring `k` is an arbitrary commutative ring: since a character
$\chi^c$ is a unit of $k[M]$, an element of $k[P_\sigma]$ is a non-zero-divisor of $k[P_\sigma]$
exactly when it is one of $k[M]$, so no domain hypothesis is needed. The lattice duality is a
perfect pairing `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ` with `N` free of finite rank, and the reals are replaced
by a linearly ordered field `𝕜`, so that `σ` is a salient rational polyhedral cone in
`𝕜 ⊗[ℤ] N`. Strict convexity of $\sigma$ is necessary: if $\sigma$ contains a line
$\Bbbk u$, then $P_\sigma$ lies in a proper subgroup of $M$.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §1.2
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §1.3
-/

open TensorProduct

public section

namespace MMP

section Generating

variable {M : Type*} [AddCommGroup M] (k : Type*) [CommRing k] (P : AddSubmonoid M)

private lemma single_mem_supportedSubalgebra (m : M) (hm : m ∈ P) (r : k) :
    AddMonoidAlgebra.single m r ∈ supportedSubalgebra k P := by
  classical
  have key : ((AddMonoidAlgebra.single m r).coeff.support : Set M) ⊆ P := by
    intro x hx
    have := Finsupp.support_single_subset (a := m) (b := r)
    have hx' : x ∈ ({m} : Finset M) := this hx
    simp only [Finset.mem_singleton] at hx'
    subst hx'
    exact hm
  simpa [AddMonoidAlgebra.mem_supported] using key

private lemma single_mul_mem_supportedSubalgebra {c d : M} (hd : d ∈ P)
    {f : AddMonoidAlgebra k M}
    (h : AddMonoidAlgebra.single c (1 : k) * f ∈ supportedSubalgebra k P) :
    AddMonoidAlgebra.single (c + d) (1 : k) * f ∈ supportedSubalgebra k P := by
  have h1 : AddMonoidAlgebra.single (c + d) (1 : k) * f =
      AddMonoidAlgebra.single d (1 : k) * (AddMonoidAlgebra.single c (1 : k) * f) := by
    rw [← mul_assoc, AddMonoidAlgebra.single_mul_single, add_comm d c, one_mul]
  rw [h1]
  exact (supportedSubalgebra k P).mul_mem (single_mem_supportedSubalgebra k P d hd 1) h

private lemma exists_single_mul_mem (hP : ∀ m : M, ∃ a ∈ P, ∃ b ∈ P, a - b = m)
    (f : AddMonoidAlgebra k M) :
    ∃ c ∈ P, AddMonoidAlgebra.single c (1 : k) * f ∈ supportedSubalgebra k P := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, P.zero_mem, by simp⟩
  | add x y hx hy =>
    obtain ⟨c, hc, hxc⟩ := hx
    obtain ⟨d, hd, hyd⟩ := hy
    refine ⟨c + d, P.add_mem hc hd, ?_⟩
    rw [mul_add]
    exact add_mem (single_mul_mem_supportedSubalgebra k P hd hxc)
      (by rw [add_comm c d]; exact single_mul_mem_supportedSubalgebra k P hc hyd)
  | single m r =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hP m
    refine ⟨b, hb, ?_⟩
    rw [AddMonoidAlgebra.single_mul_single, one_mul, sub_eq_add_neg, add_comm, add_assoc,
      neg_add_cancel, add_zero]
    exact single_mem_supportedSubalgebra k P a ha r

private lemma exists_single_mul_mem₂ (hP : ∀ m : M, ∃ a ∈ P, ∃ b ∈ P, a - b = m)
    (f g : AddMonoidAlgebra k M) :
    ∃ c ∈ P, AddMonoidAlgebra.single c (1 : k) * f ∈ supportedSubalgebra k P ∧
      AddMonoidAlgebra.single c (1 : k) * g ∈ supportedSubalgebra k P := by
  obtain ⟨c, hc, hf⟩ := exists_single_mul_mem k P hP f
  obtain ⟨d, hd, hg⟩ := exists_single_mul_mem k P hP g
  refine ⟨c + d, P.add_mem hc hd, single_mul_mem_supportedSubalgebra k P hd hf, ?_⟩
  rw [add_comm]
  exact single_mul_mem_supportedSubalgebra k P hc hg

private lemma eq_zero_of_single_mul_eq_zero {c : M} {a : AddMonoidAlgebra k M}
    (h : AddMonoidAlgebra.single c (1 : k) * a = 0) : a = 0 := by
  have : AddMonoidAlgebra.single (-c) (1 : k) * (AddMonoidAlgebra.single c (1 : k) * a) = a := by
    rw [← mul_assoc, AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul,
      ← AddMonoidAlgebra.one_def, one_mul]
  rw [← this, h, mul_zero]

private lemma coe_mem_nonZeroDivisors_of_mem (hP : ∀ m : M, ∃ a ∈ P, ∃ b ∈ P, a - b = m)
    (y : supportedSubalgebra k P) (hy : y ∈ nonZeroDivisors (supportedSubalgebra k P)) :
    (y : AddMonoidAlgebra k M) ∈ nonZeroDivisors (AddMonoidAlgebra k M) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro a ha
  obtain ⟨c, hc, hca⟩ := exists_single_mul_mem k P hP a
  have h0 : (⟨_, hca⟩ : supportedSubalgebra k P) * y = 0 := by
    apply Subtype.ext
    show (AddMonoidAlgebra.single c (1 : k) * a) * (y : AddMonoidAlgebra k M) = 0
    rw [mul_assoc, ha, mul_zero]
  have := (mem_nonZeroDivisors_iff_right.1 hy) _ h0
  exact eq_zero_of_single_mul_eq_zero k (congrArg Subtype.val this)

private lemma mem_nonZeroDivisors_of_coe_mem (y : supportedSubalgebra k P)
    (hy : (y : AddMonoidAlgebra k M) ∈ nonZeroDivisors (AddMonoidAlgebra k M)) :
    y ∈ nonZeroDivisors (supportedSubalgebra k P) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro s hs
  exact Subtype.ext ((mem_nonZeroDivisors_iff_right.1 hy) _ (congrArg Subtype.val hs))

private lemma single_mul_mem_nonZeroDivisors (c : M) {y : AddMonoidAlgebra k M}
    (hy : y ∈ nonZeroDivisors (AddMonoidAlgebra k M)) :
    AddMonoidAlgebra.single c (1 : k) * y ∈ nonZeroDivisors (AddMonoidAlgebra k M) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro a ha
  have h1 : (a * AddMonoidAlgebra.single c (1 : k)) * y = 0 := by rwa [mul_assoc]
  have h2 := (mem_nonZeroDivisors_iff_right.1 hy) _ h1
  exact eq_zero_of_single_mul_eq_zero k (c := c) (by rw [mul_comm]; exact h2)

/-- If `P` generates `M` as a group, then any fraction field `K` of `k[M]` is a fraction field of
the subalgebra `k[P]`. -/
private theorem isFractionRing_supportedSubalgebra_of_generates (K : Type*) [CommRing K]
    [Algebra (AddMonoidAlgebra k M) K] [IsFractionRing (AddMonoidAlgebra k M) K]
    (hP : ∀ m : M, ∃ a ∈ P, ∃ b ∈ P, a - b = m) :
    IsFractionRing (supportedSubalgebra k P) K := by
  have halg : ∀ s : supportedSubalgebra k P, algebraMap (supportedSubalgebra k P) K s =
      algebraMap (AddMonoidAlgebra k M) K (s : AddMonoidAlgebra k M) := fun s => rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y, hy⟩
    rw [halg]
    exact IsLocalization.map_units K (⟨y, coe_mem_nonZeroDivisors_of_mem k P hP y hy⟩ :
      nonZeroDivisors (AddMonoidAlgebra k M))
  · intro z
    obtain ⟨⟨x, y⟩, h⟩ := IsLocalization.surj (nonZeroDivisors (AddMonoidAlgebra k M)) z
    obtain ⟨c, hc, hx, hy⟩ := exists_single_mul_mem₂ k P hP x y
    refine ⟨(⟨_, hx⟩, ⟨⟨_, hy⟩, mem_nonZeroDivisors_of_coe_mem k P _
      (single_mul_mem_nonZeroDivisors k c y.2)⟩), ?_⟩
    simp only [halg]
    rw [map_mul, map_mul, mul_left_comm, h]
  · intro x1 x2 h
    rw [halg, halg] at h
    obtain ⟨⟨c, hc⟩, hc'⟩ :=
      IsLocalization.exists_of_eq (M := nonZeroDivisors (AddMonoidAlgebra k M)) h
    obtain ⟨d, hd, hdc⟩ := exists_single_mul_mem k P hP c
    refine ⟨⟨⟨_, hdc⟩, mem_nonZeroDivisors_of_coe_mem k P _
      (single_mul_mem_nonZeroDivisors k d hc)⟩, ?_⟩
    apply Subtype.ext
    show (AddMonoidAlgebra.single d (1 : k) * c) * (x1 : AddMonoidAlgebra k M) =
      (AddMonoidAlgebra.single d (1 : k) * c) * x2
    rw [mul_assoc, hc', ← mul_assoc]

end Generating

/-- For a strictly convex rational polyhedral cone $\sigma \subseteq N_{\mathbb{R}}$, the fraction
field of the semigroup algebra $k[P_\sigma] \subseteq k[M]$ of $P_\sigma = \sigma^\vee \cap M$,
taken inside a fraction field $K$ of $k[M]$, is $K$: that is, $K$ is a fraction field of
$k[P_\sigma]$. -/
@[mmp "lem_tsr_toric_variety_function_field"]
public theorem PointedCone.IsRationalPolyhedral.isFractionRing_supportedSubalgebra_toricMonoid
    {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup M]
    [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ)
    [p.IsPerfPair] {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    (k : Type*) [CommRing k] (K : Type*) [CommRing K] [Algebra (AddMonoidAlgebra k M) K]
    [IsFractionRing (AddMonoidAlgebra k M) K] :
    IsFractionRing (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) K :=
  isFractionRing_supportedSubalgebra_of_generates k _ K
    (exists_mem_toricMonoid_sub_eq p hσ hσs)

end MMP

end
