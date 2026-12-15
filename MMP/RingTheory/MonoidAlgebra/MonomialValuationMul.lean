module
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Group.UniqueProds.VectorSpace
public import Mathlib.Algebra.MonoidAlgebra.Degree
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.RingTheory.Localization.BaseChange
public import MMP.Attr
public import MMP.RingTheory.MonoidAlgebra.MonomialValuation

/-!
# Multiplicativity of the monomial valuation on the group algebra

Let `N` be a lattice with dual lattice `M` and let `u ∈ N`. On the group algebra `ℂ[M]` the
monomial valuation `v_u(f) = min {⟨m, u⟩ | c_m ≠ 0}` turns products into sums:
`v_u(f g) = v_u(f) + v_u(g)`. The lowest-order parts of `f` and `g` multiply to the lowest-order
part of `f g`, which is nonzero because `ℂ[M]` is a domain.

## Main results

* `infDegree_pairing_mul`: for a pairing `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ` and `u : N`, the function
  `AddMonoidAlgebra.infDegree (fun m => (p m u : WithTop ℤ))` is multiplicative-to-additive on
  `R[M]`.

## Implementation notes

The valuation `v_u` on `R[M]` is `AddMonoidAlgebra.infDegree` for the degree function
`m ↦ (p m u : WithTop ℤ)`, as in `monomialValuation`. The value at `0` is `⊤`, so the identity
also holds when `f = 0` or `g = 0`, and no hypothesis `f, g ≠ 0` is needed. The coefficient
ring is any semiring without zero divisors and `M` any torsion-free abelian group, which is what
makes `R[M]` free of zero divisors; [CLS11] treats the case `R = ℂ` with `M` a lattice.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §4.1
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §3.3
-/

@[expose] public section

namespace MMP

open scoped TensorProduct

/-- A torsion-free abelian group has unique sums: it embeds in its rationalisation. -/
private lemma uniqueSums_of_isAddTorsionFree (M : Type*) [AddCommGroup M] [IsAddTorsionFree M] :
    UniqueSums M := by
  have hloc : IsLocalizedModule (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ M 1) :=
    IsLocalization.tensorProduct_isLocalizedModule (nonZeroDivisors ℤ) ℚ
  have hinj : Function.Injective (TensorProduct.mk ℤ ℚ M 1) := by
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
  exact UniqueSums.of_injective_addHom (⟨TensorProduct.mk ℤ ℚ M 1, map_add _⟩ : M →ₙ+ ℚ ⊗[ℤ] M)
    hinj inferInstance

private lemma exists_add_of_mem_support_mul {R M : Type*} [Semiring R] [Add M]
    (F G : AddMonoidAlgebra R M) {m : M} (hm : m ∈ (F * G).coeff.support) :
    ∃ m₁ ∈ F.coeff.support, ∃ m₂ ∈ G.coeff.support, m₁ + m₂ = m := by
  classical
  rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mul] at hm
  unfold Finsupp.sum at hm
  obtain ⟨m₁, h₁, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  obtain ⟨m₂, h₂, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  refine ⟨m₁, h₁, m₂, h₂, ?_⟩
  by_contra h
  simp [h] at hm

private lemma le_of_mem_support_mul {R M : Type*} [Semiring R] [Add M] (d : M → ℤ)
    (hd : ∀ x y, d (x + y) = d x + d y) (F G : AddMonoidAlgebra R M) (A B : ℤ)
    (hF : ∀ m ∈ F.coeff.support, A ≤ d m) (hG : ∀ m ∈ G.coeff.support, B ≤ d m) :
    ∀ m ∈ (F * G).coeff.support, A + B ≤ d m := by
  intro m hm
  obtain ⟨m₁, h₁, m₂, h₂, rfl⟩ := exists_add_of_mem_support_mul F G hm
  rw [hd]
  exact add_le_add (hF _ h₁) (hG _ h₂)

private lemma exists_add_lowest_part {R M : Type*} [Semiring R] (d : M → ℤ)
    (F : AddMonoidAlgebra R M) {a : ℤ} {i : M} (hi : i ∈ F.coeff.support) (hia : d i = a)
    (hF : ∀ m ∈ F.coeff.support, a ≤ d m) :
    ∃ l h : AddMonoidAlgebra R M, F = l + h ∧ l ≠ 0 ∧ (∀ m ∈ l.coeff.support, d m = a) ∧
      ∀ m ∈ h.coeff.support, a + 1 ≤ d m := by
  classical
  let l : AddMonoidAlgebra R M := AddMonoidAlgebra.ofCoeff (F.coeff.filter (fun m => d m = a))
  let h : AddMonoidAlgebra R M := AddMonoidAlgebra.ofCoeff (F.coeff.filter (fun m => ¬ d m = a))
  have hsplit : F = l + h := by
    apply AddMonoidAlgebra.ext
    simp only [l, h, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_ofCoeff]
    exact (Finsupp.filter_pos_add_filter_neg F.coeff _).symm
  have hl : ∀ m ∈ l.coeff.support, d m = a := by
    intro m hm
    simp only [l, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.support_filter, Finset.mem_filter] at hm
    exact hm.2
  have hh : ∀ m ∈ h.coeff.support, a + 1 ≤ d m := by
    intro m hm
    simp only [h, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.support_filter, Finset.mem_filter] at hm
    have := hF m hm.1
    have := hm.2
    omega
  have hl0 : l ≠ 0 := by
    intro h0
    have : i ∈ l.coeff.support := by
      simp only [l, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.support_filter, Finset.mem_filter]
      exact ⟨hi, hia⟩
    rw [h0] at this
    simp at this
  exact ⟨l, h, hsplit, hl0, hl, hh⟩

private lemma exists_mem_support_mul_of_split {R M : Type*} [Semiring R] [Add M]
    [NoZeroDivisors (AddMonoidAlgebra R M)] (d : M → ℤ) (hd : ∀ x y, d (x + y) = d x + d y)
    {f g fl fh gl gh : AddMonoidAlgebra R M} {a b : ℤ}
    (hfsplit : f = fl + fh) (hgsplit : g = gl + gh) (hfl0 : fl ≠ 0) (hgl0 : gl ≠ 0)
    (hfl : ∀ m ∈ fl.coeff.support, d m = a) (hgl : ∀ m ∈ gl.coeff.support, d m = b)
    (hfh : ∀ m ∈ fh.coeff.support, a + 1 ≤ d m) (hgb : ∀ m ∈ g.coeff.support, b ≤ d m)
    (hgh : ∀ m ∈ gh.coeff.support, b + 1 ≤ d m) :
    ∃ m ∈ (f * g).coeff.support, d m = a + b := by
  have hprod : fl * gl ≠ 0 := mul_ne_zero hfl0 hgl0
  have hne : (fl * gl).coeff ≠ 0 := fun h => hprod (AddMonoidAlgebra.ext (by simpa using h))
  obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hdm : d m = a + b := by
    obtain ⟨m₁, h₁, m₂, h₂, rfl⟩ := exists_add_of_mem_support_mul fl gl hm
    rw [hd, hfl _ h₁, hgl _ h₂]
  have hfg : f * g = fl * gl + (fl * gh + fh * g) := by
    calc f * g = (fl + fh) * g := by rw [← hfsplit]
      _ = fl * (gl + gh) + fh * g := by rw [add_mul, ← hgsplit]
      _ = _ := by rw [mul_add, add_assoc]
  have h1 : m ∉ (fl * gh).coeff.support := fun h => by
    have := le_of_mem_support_mul d hd fl gh a (b + 1) (fun x hx => (hfl x hx).ge) hgh m h
    omega
  have h2 : m ∉ (fh * g).coeff.support := fun h => by
    have := le_of_mem_support_mul d hd fh g (a + 1) b hfh hgb m h
    omega
  have hcoeff : (f * g).coeff m ≠ 0 := by
    rw [hfg, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add]
    simp only [Finsupp.coe_add, Pi.add_apply]
    rw [Finsupp.notMem_support_iff.mp h1, Finsupp.notMem_support_iff.mp h2, add_zero, add_zero]
    exact Finsupp.mem_support_iff.mp hm
  exact ⟨m, Finsupp.mem_support_iff.mpr hcoeff, hdm⟩

private lemma infDegree_mul_of_additive {R M : Type*} [Semiring R] [NoZeroDivisors R]
    [AddCommGroup M] [IsAddTorsionFree M] (d : M → ℤ) (hd : ∀ x y, d (x + y) = d x + d y)
    (f g : AddMonoidAlgebra R M) :
    (f * g).infDegree (fun m => ((d m : ℤ) : WithTop ℤ)) =
      f.infDegree (fun m => ((d m : ℤ) : WithTop ℤ)) +
        g.infDegree (fun m => ((d m : ℤ) : WithTop ℤ)) := by
  classical
  haveI := uniqueSums_of_isAddTorsionFree M
  haveI : NoZeroDivisors (AddMonoidAlgebra R M) := AddMonoidAlgebra.instNoZeroDivisorsOfUniqueSums
  by_cases hf : f = 0
  · subst hf
    simp [AddMonoidAlgebra.infDegree]
  by_cases hg : g = 0
  · subst hg
    simp [AddMonoidAlgebra.infDegree]
  have hfne : f.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h => hf (AddMonoidAlgebra.ext (by simpa using h))
  have hgne : g.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h => hg (AddMonoidAlgebra.ext (by simpa using h))
  obtain ⟨i, hi, hi'⟩ := Finset.exists_mem_eq_inf f.coeff.support hfne
    (fun m => ((d m : ℤ) : WithTop ℤ))
  obtain ⟨j, hj, hj'⟩ := Finset.exists_mem_eq_inf g.coeff.support hgne
    (fun m => ((d m : ℤ) : WithTop ℤ))
  have hfa : ∀ m ∈ f.coeff.support, d i ≤ d m := fun m hm => by
    have := Finset.inf_le (f := fun m => ((d m : ℤ) : WithTop ℤ)) hm
    rw [hi'] at this
    exact_mod_cast this
  have hgb : ∀ m ∈ g.coeff.support, d j ≤ d m := fun m hm => by
    have := Finset.inf_le (f := fun m => ((d m : ℤ) : WithTop ℤ)) hm
    rw [hj'] at this
    exact_mod_cast this
  have hfi : f.infDegree (fun m => ((d m : ℤ) : WithTop ℤ)) = ((d i : ℤ) : WithTop ℤ) := hi'
  have hgj : g.infDegree (fun m => ((d m : ℤ) : WithTop ℤ)) = ((d j : ℤ) : WithTop ℤ) := hj'
  rw [hfi, hgj, ← WithTop.coe_add]
  obtain ⟨fl, fh, hfsplit, hfl0, hfl, hfh⟩ := exists_add_lowest_part d f hi rfl hfa
  obtain ⟨gl, gh, hgsplit, hgl0, hgl, hgh⟩ := exists_add_lowest_part d g hj rfl hgb
  obtain ⟨m, hmem, hdm⟩ :=
    exists_mem_support_mul_of_split d hd hfsplit hgsplit hfl0 hgl0 hfl hgl hfh hgb hgh
  apply le_antisymm
  · have := Finset.inf_le (f := fun m => ((d m : ℤ) : WithTop ℤ)) hmem
    rw [hdm] at this
    exact this
  · exact Finset.le_inf fun x hx => by
      exact_mod_cast le_of_mem_support_mul d hd f g (d i) (d j) hfa hgb x hx

/-- The monomial valuation `v_u` on the group algebra `R[M]`, i.e. the minimum of `p m u` over
the support, sends products to sums: `v_u(f g) = v_u(f) + v_u(g)`. -/
@[mmp "lem_tsr_monomial_valuation_multiplicative"]
public theorem infDegree_pairing_mul {R M N : Type*} [Semiring R] [NoZeroDivisors R]
    [AddCommGroup M] [IsAddTorsionFree M] [AddCommGroup N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (u : N)
    (f g : AddMonoidAlgebra R M) :
    (f * g).infDegree (fun m => ((p m u : ℤ) : WithTop ℤ)) =
      f.infDegree (fun m => ((p m u : ℤ) : WithTop ℤ)) +
        g.infDegree (fun m => ((p m u : ℤ) : WithTop ℤ)) :=
  infDegree_mul_of_additive (fun m => p m u) (fun x y => by simp) f g

end MMP

end
