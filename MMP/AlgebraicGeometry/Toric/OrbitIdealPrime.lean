module
public import MMP.AlgebraicGeometry.Toric.OrbitIdeal
public import Mathlib.Algebra.Group.UniqueProds.VectorSpace
public import Mathlib.RingTheory.Ideal.BigOperators

/-!
# Orbit ideals are prime

Let `N` be a lattice with dual lattice `M`, let `σ ⊆ N_ℝ` be a cone with monoid of lattice points
`P_σ = σ^∨ ∩ M`, and let `F` be a face of `σ`. The orbit ideal `𝔭_{σ,F} ⊆ ℂ[P_σ]`, spanned by
the characters `χ^m` with `m ∈ P_σ \ F^⊥`, is a prime ideal. Indeed, since `F ⊆ σ`, the pairing
`⟨m, u⟩` is nonnegative for `m ∈ P_σ` and `u ∈ F`, so `P_σ ∩ F^⊥` is a face of the monoid `P_σ`:
`m + m' ∈ F^⊥` with `m, m' ∈ P_σ` forces `m, m' ∈ F^⊥`. Hence the projection
`ℂ[P_σ] → ℂ[P_σ ∩ F^⊥]` killing the characters outside `F^⊥` is a ring homomorphism with kernel
`𝔭_{σ,F}`, and its target is a domain as a subring of the Laurent polynomial ring `ℂ[M]`.

## Main results

* `isPrime_orbitIdeal`: for `F ⊆ σ`, the orbit ideal `orbitIdeal k A p σ F` is prime, whenever
  the coefficient ring `k` is a domain and `M` is a torsion-free abelian group.

## Implementation notes

The result is stated for arbitrary subsets `F ⊆ σ` of `A ⊗[R] N`; a face `F` of `σ`
(`PointedCone.IsExposedFaceOf p F σ`) is contained in `σ`. The coefficient field `ℂ` is replaced
by any domain `k`, the real numbers by any ordered semiring `A`, and the lattice `M` by any
torsion-free abelian group.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §3.2
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §3.1
-/

open TensorProduct

@[expose] public section

namespace MMP

variable {R M N : Type*} [CommSemiring R] [AddCommGroup M] [IsAddTorsionFree M] [Module R M]
  [AddCommMonoid N] [Module R N]

section Helpers

open AddMonoidAlgebra
open scoped Classical

/-- A torsion-free abelian group has unique sums: it embeds in its rationalisation. -/
private lemma uniqueSums_of_isAddTorsionFree' (G : Type*) [AddCommGroup G] [IsAddTorsionFree G] :
    UniqueSums G := by
  have hloc : IsLocalizedModule (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ G 1) :=
    IsLocalization.tensorProduct_isLocalizedModule (nonZeroDivisors ℤ) ℚ
  have hinj : Function.Injective (TensorProduct.mk ℤ ℚ G 1) := by
    rw [IsLocalizedModule.injective_iff_isRegular (nonZeroDivisors ℤ)]
    intro c x y h
    have hc : (c : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero c
    have h : (c : ℤ) • x = (c : ℤ) • y := h
    obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg (c : ℤ)
    · rw [hn] at h hc
      have hn : n ≠ 0 := by rintro rfl; simp at hc
      rw [natCast_zsmul, natCast_zsmul] at h
      exact IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) h
    · rw [hn] at h hc
      have hn : n ≠ 0 := by rintro rfl; simp at hc
      rw [neg_smul, neg_smul, neg_inj, natCast_zsmul, natCast_zsmul] at h
      exact IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) h
  exact UniqueSums.of_injective_addHom (⟨TensorProduct.mk ℤ ℚ G 1, map_add _⟩ : G →ₙ+ ℚ ⊗[ℤ] G)
    hinj inferInstance

/-- The part of `f` supported on the points satisfying `p`. -/
private noncomputable def filt {k G : Type*} [Semiring k] (p : G → Prop)
    (f : AddMonoidAlgebra k G) : AddMonoidAlgebra k G :=
  haveI := Classical.decPred p
  ofCoeff (f.coeff.filter p)

private lemma coeff_filt {k G : Type*} [Semiring k] (p : G → Prop) (f : AddMonoidAlgebra k G)
    (m : G) : (filt p f).coeff m = if p m then f.coeff m else 0 := by
  classical
  by_cases h : p m <;> simp [filt, h, Finsupp.filter_apply]

private lemma mem_support_filt {k G : Type*} [Semiring k] (p : G → Prop) (f : AddMonoidAlgebra k G)
    {m : G} : m ∈ (filt p f).coeff.support ↔ m ∈ f.coeff.support ∧ p m := by
  rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, coeff_filt]
  by_cases h : p m <;> simp [h]

private lemma filt_add {k G : Type*} [Semiring k] (p : G → Prop) (f g : AddMonoidAlgebra k G) :
    filt p (f + g) = filt p f + filt p g := by
  apply AddMonoidAlgebra.ext
  ext m
  simp only [coeff_add, Finsupp.add_apply, coeff_filt]
  split_ifs <;> simp

private lemma filt_add_filt_not {k G : Type*} [Semiring k] (p : G → Prop)
    (f : AddMonoidAlgebra k G) : filt p f + filt (fun m => ¬ p m) f = f := by
  apply AddMonoidAlgebra.ext
  ext m
  simp only [coeff_add, Finsupp.add_apply, coeff_filt]
  split_ifs <;> simp

private lemma filt_eq_self {k G : Type*} [Semiring k] (p : G → Prop) (f : AddMonoidAlgebra k G)
    (h : ∀ m ∈ f.coeff.support, p m) : filt p f = f := by
  apply AddMonoidAlgebra.ext
  ext m
  rw [coeff_filt]
  by_cases hm : p m
  · simp [hm]
  · have : m ∉ f.coeff.support := fun h' => hm (h m h')
    simp [hm, Finsupp.notMem_support_iff.1 this]

private lemma filt_eq_zero {k G : Type*} [Semiring k] (p : G → Prop) (f : AddMonoidAlgebra k G)
    (h : ∀ m ∈ f.coeff.support, ¬ p m) : filt p f = 0 := by
  apply AddMonoidAlgebra.ext
  ext m
  rw [coeff_filt]
  by_cases hm : p m
  · have : m ∉ f.coeff.support := fun h' => h m h' hm
    simp [hm, Finsupp.notMem_support_iff.1 this]
  · simp [hm]

private lemma exists_add_of_mem_support_mul' {k G : Type*} [Semiring k] [AddCommMonoid G]
    (x y : AddMonoidAlgebra k G) {m : G} (hm : m ∈ (x * y).coeff.support) :
    ∃ a ∈ x.coeff.support, ∃ b ∈ y.coeff.support, a + b = m := by
  classical
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_coeff_mul_subset x y hm)
  exact ⟨a, ha, b, hb, rfl⟩

variable {k G : Type*} [CommRing k] [AddCommGroup G] (P Z : AddSubmonoid G)

private lemma filt_mul_eq_zero (hZ : ∀ a ∈ P, ∀ b ∈ P, a + b ∈ Z → a ∈ Z)
    (x y : AddMonoidAlgebra k G) (hx : ∀ m ∈ x.coeff.support, m ∈ P)
    (hy : ∀ m ∈ y.coeff.support, m ∈ P ∧ m ∉ Z) : filt (· ∈ Z) (x * y) = 0 := by
  apply filt_eq_zero
  intro m hm hmZ
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_add_of_mem_support_mul' x y hm
  have : b ∈ Z := hZ b (hy b hb).1 a (hx a ha) (by rwa [add_comm])
  exact (hy b hb).2 this

private lemma filt_mul (hZ : ∀ a ∈ P, ∀ b ∈ P, a + b ∈ Z → a ∈ Z)
    (f g : AddMonoidAlgebra k G) (hf : ∀ m ∈ f.coeff.support, m ∈ P)
    (hg : ∀ m ∈ g.coeff.support, m ∈ P) :
    filt (· ∈ Z) (f * g) = filt (· ∈ Z) f * filt (· ∈ Z) g := by
  have hfl : ∀ m ∈ (filt (· ∈ Z) f).coeff.support, m ∈ P := fun m hm =>
    hf m ((mem_support_filt _ _).1 hm).1
  have hfh : ∀ m ∈ (filt (fun m => ¬ m ∈ Z) f).coeff.support, m ∈ P ∧ m ∉ Z := fun m hm =>
    ⟨hf m ((mem_support_filt _ _).1 hm).1, ((mem_support_filt _ _).1 hm).2⟩
  have hgh : ∀ m ∈ (filt (fun m => ¬ m ∈ Z) g).coeff.support, m ∈ P ∧ m ∉ Z := fun m hm =>
    ⟨hg m ((mem_support_filt _ _).1 hm).1, ((mem_support_filt _ _).1 hm).2⟩
  have hsplit : f * g = filt (· ∈ Z) f * filt (· ∈ Z) g + filt (· ∈ Z) f *
      filt (fun m => ¬ m ∈ Z) g + filt (fun m => ¬ m ∈ Z) f * g := by
    have h1 : f * g = filt (· ∈ Z) f * g + filt (fun m => ¬ m ∈ Z) f * g := by
      rw [← add_mul, filt_add_filt_not]
    have h2 : filt (· ∈ Z) f * g = filt (· ∈ Z) f * filt (· ∈ Z) g +
        filt (· ∈ Z) f * filt (fun m => ¬ m ∈ Z) g := by
      rw [← mul_add, filt_add_filt_not]
    rw [h1, h2]
  rw [hsplit, filt_add, filt_add]
  have h1 : filt (· ∈ Z) (filt (· ∈ Z) f * filt (· ∈ Z) g) =
      filt (· ∈ Z) f * filt (· ∈ Z) g := by
    refine filt_eq_self _ _ fun m hm => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := exists_add_of_mem_support_mul' _ _ hm
    exact Z.add_mem ((mem_support_filt _ _).1 ha).2 ((mem_support_filt _ _).1 hb).2
  rw [h1, filt_mul_eq_zero P Z hZ _ _ hfl hgh, mul_comm (filt (fun m => ¬ m ∈ Z) f) g,
    filt_mul_eq_zero P Z hZ _ _ hg hfh]
  simp

private lemma supp_mem (x : supportedSubalgebra k P) :
    ∀ m ∈ (x : AddMonoidAlgebra k G).coeff.support, m ∈ P := fun m hm =>
  AddMonoidAlgebra.mem_supported.1 x.2 hm

private lemma single_mem_supported {m : G} (hm : m ∈ P) (c : k) :
    (single m c : AddMonoidAlgebra k G) ∈ supportedSubalgebra k P := by
  refine AddMonoidAlgebra.mem_supported.2 ?_
  intro a ha
  rw [coeff_single] at ha
  have := Finsupp.support_single_subset ha
  simp only [Finset.mem_singleton] at this
  subst this
  exact hm

/-- The projection `k[P] → k[G]` killing the characters outside the face `Z`. -/
private noncomputable def projHom (hZ : ∀ a ∈ P, ∀ b ∈ P, a + b ∈ Z → a ∈ Z) :
    supportedSubalgebra k P →+* AddMonoidAlgebra k G where
  toFun x := filt (· ∈ Z) (x : AddMonoidAlgebra k G)
  map_one' := by
    apply filt_eq_self
    intro m hm
    have h0 : m = 0 := by simpa using support_coeff_one_subset hm
    subst h0
    exact Z.zero_mem
  map_mul' x y := by
    show filt (· ∈ Z) ((x * y : supportedSubalgebra k P) : AddMonoidAlgebra k G) = _
    rw [Subalgebra.coe_mul]
    exact filt_mul P Z hZ (x : AddMonoidAlgebra k G) (y : AddMonoidAlgebra k G) (supp_mem P x)
      (supp_mem P y)
  map_zero' := by
    show filt (· ∈ Z) ((0 : supportedSubalgebra k P) : AddMonoidAlgebra k G) = 0
    rw [Subalgebra.coe_zero]
    apply filt_eq_zero
    intro m hm
    simp at hm
  map_add' x y := filt_add _ _ _

private lemma projHom_apply (hZ : ∀ a ∈ P, ∀ b ∈ P, a + b ∈ Z → a ∈ Z)
    (x : supportedSubalgebra k P) :
    projHom P Z hZ x = filt (· ∈ Z) (x : AddMonoidAlgebra k G) := rfl

private theorem isPrime_span_aux [IsDomain k] [IsAddTorsionFree G]
    (hZ : ∀ a ∈ P, ∀ b ∈ P, a + b ∈ Z → a ∈ Z) :
    (Ideal.span (((↑) : supportedSubalgebra k P → AddMonoidAlgebra k G) ⁻¹'
      (of' k G '' {m | m ∈ P ∧ m ∉ Z}))).IsPrime := by
  haveI := uniqueSums_of_isAddTorsionFree' G
  haveI : NoZeroDivisors (AddMonoidAlgebra k G) := inferInstance
  haveI : IsDomain (AddMonoidAlgebra k G) := NoZeroDivisors.to_isDomain _
  have key : Ideal.span (((↑) : supportedSubalgebra k P → AddMonoidAlgebra k G) ⁻¹'
      (of' k G '' {m | m ∈ P ∧ m ∉ Z})) = RingHom.ker (projHom P Z hZ) := by
    apply le_antisymm
    · refine Ideal.span_le.2 ?_
      rintro x ⟨m, ⟨hmP, hmZ⟩, hx⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      rw [projHom_apply, ← hx]
      apply filt_eq_zero
      intro m' hm'
      rw [of'_apply, coeff_single] at hm'
      have := Finsupp.support_single_subset hm'
      simp only [Finset.mem_singleton] at this
      subst this
      exact hmZ
    · intro x hx
      rw [RingHom.mem_ker] at hx
      rw [projHom_apply] at hx
      have hx0 : ∀ m ∈ (x : AddMonoidAlgebra k G).coeff.support, m ∉ Z := by
        intro m hm hmZ
        have h := congrArg (fun f : AddMonoidAlgebra k G => f.coeff m) hx
        simp only [coeff_filt, if_pos hmZ, coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h
        exact Finsupp.mem_support_iff.1 hm h
      have hsum : x = ∑ m ∈ (x : AddMonoidAlgebra k G).coeff.support.attach,
          (⟨single m.1 ((x : AddMonoidAlgebra k G).coeff m.1),
            single_mem_supported P (supp_mem P x m.1 m.2) _⟩ : supportedSubalgebra k P) := by
        apply Subtype.ext
        rw [AddSubmonoidClass.coe_finset_sum]
        simp only
        rw [Finset.sum_attach (s := (x : AddMonoidAlgebra k G).coeff.support)
          (f := fun m => (single m ((x : AddMonoidAlgebra k G).coeff m) :
            AddMonoidAlgebra k G))]
        have := sum_single (x : AddMonoidAlgebra k G)
        rw [Finsupp.sum] at this
        exact this.symm
      rw [hsum]
      refine Ideal.sum_mem _ (fun m _ => ?_)
      have hmP := supp_mem P x m.1 m.2
      have hgen : (⟨single m.1 1, single_mem_supported P hmP 1⟩ : supportedSubalgebra k P) ∈
          Ideal.span (((↑) : supportedSubalgebra k P → AddMonoidAlgebra k G) ⁻¹'
            (of' k G '' {m | m ∈ P ∧ m ∉ Z})) := by
        apply Ideal.subset_span
        refine ⟨m.1, ⟨hmP, hx0 m.1 m.2⟩, ?_⟩
        simp [of'_apply]
      have : (⟨single m.1 ((x : AddMonoidAlgebra k G).coeff m.1),
            single_mem_supported P hmP _⟩ : supportedSubalgebra k P) =
          algebraMap k (supportedSubalgebra k P) ((x : AddMonoidAlgebra k G).coeff m.1) *
            ⟨single m.1 1, single_mem_supported P hmP 1⟩ := by
        apply Subtype.ext
        simp [single_mul_single]
      rw [this]
      exact Ideal.mul_mem_left _ _ hgen
  rw [key]
  exact RingHom.ker_isPrime _

end Helpers

/-- For subsets `F ⊆ σ` of `A ⊗[R] N`, the orbit ideal `𝔭_{σ,F} = orbitIdeal k A p σ F` of `k[P_σ]`
is prime, when the coefficient ring `k` is a domain and `M` is a torsion-free abelian group. -/
@[mmp "lem_tsr_toric_orbit_ideal_prime"]
public theorem isPrime_orbitIdeal (k : Type*) [CommRing k] [IsDomain k] (A : Type*)
    [CommSemiring A] [PartialOrder A] [IsOrderedRing A] [Algebra R A] (p : M →ₗ[R] N →ₗ[R] R)
    {σ F : Set (A ⊗[R] N)} (hF : F ⊆ σ) : (orbitIdeal k A p σ F).IsPrime := by
  let Z : AddSubmonoid M :=
    { carrier := {m | ∀ u ∈ F, pairingBaseChange A p.flip u (1 ⊗ₜ m) = 0}
      zero_mem' := by intro u hu; simp
      add_mem' := by
        intro a b ha hb u hu
        have h1 : pairingBaseChange A p.flip u (1 ⊗ₜ[R] a) = 0 := ha u hu
        have h2 : pairingBaseChange A p.flip u (1 ⊗ₜ[R] b) = 0 := hb u hu
        rw [TensorProduct.tmul_add, map_add, h1, h2, add_zero] }
  have hmem : ∀ a ∈ toricMonoid A p σ, ∀ u ∈ σ, 0 ≤ pairingBaseChange A p.flip u (1 ⊗ₜ[R] a) :=
    fun a ha => (Iff.rfl : a ∈ toricMonoid A p σ ↔ ∀ u ∈ σ,
      0 ≤ pairingBaseChange A p.flip u (1 ⊗ₜ[R] a)).1 ha
  have hZ : ∀ a ∈ toricMonoid A p σ, ∀ b ∈ toricMonoid A p σ, a + b ∈ Z → a ∈ Z := by
    intro a ha b hb hab u hu
    have ha' : 0 ≤ pairingBaseChange A p.flip u (1 ⊗ₜ[R] a) := hmem a ha u (hF hu)
    have hb' : 0 ≤ pairingBaseChange A p.flip u (1 ⊗ₜ[R] b) := hmem b hb u (hF hu)
    have h := hab u hu
    rw [TensorProduct.tmul_add, map_add] at h
    exact le_antisymm (h ▸ le_add_of_nonneg_right hb') ha'
  have hprime := isPrime_span_aux (k := k) (toricMonoid A p σ) Z hZ
  have hset : {m | m ∈ toricMonoid A p σ ∧ ∃ u ∈ F, pairingBaseChange A p.flip u (1 ⊗ₜ m) ≠ 0} =
      {m | m ∈ toricMonoid A p σ ∧ m ∉ Z} := by
    ext m
    simp [Z]
  unfold orbitIdeal
  rw [hset]
  exact hprime

end MMP

end
