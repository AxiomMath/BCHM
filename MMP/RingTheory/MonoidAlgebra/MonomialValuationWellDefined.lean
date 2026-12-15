module
public import Mathlib
public import MMP.Attr
public import MMP.Formalized.def_tsr_monomial_valuation
public import MMP.Formalized.lem_tsr_monomial_valuation_multiplicative

/-!
# Monomial valuations are well defined

Let `R` be a commutative ring, let `M` and `N` be abelian groups with a pairing
`p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ`, and let `u : N`. Write $R[M]$ for the group algebra
`AddMonoidAlgebra R M`. For $f \in R[M]$ set
$v_u(f) = \min \{p(m, u) \mid m \in \operatorname{supp} f\}$. If $f / g = f' / g'$ in a fraction
field of $R[M]$, with $g, g' \neq 0$, then $v_u(f) - v_u(g) = v_u(f') - v_u(g')$. Hence the
monomial valuation `monomialValuation`, defined by $v_u(f / g) = v_u(f) - v_u(g)$, does not depend
on the chosen fraction.

## Main results

* `infDegree_sub_infDegree_eq_of_div_eq`: the difference $v_u(f) - v_u(g)$ depends only on the
  fraction $f / g$.

## Implementation notes

On $R[M]$ the function $v_u$ is `AddMonoidAlgebra.infDegree` for the degree function
`fun m ↦ (p m u : WithTop ℤ)`, as in `monomialValuation`. The fraction field is any field `K` with
`IsFractionRing (AddMonoidAlgebra R M) K`; its existence forces $R[M]$ to be a domain, which is all
the proof uses, so no further hypothesis on `R` or `M` is imposed. The numerators $f$, $f'$ may be
zero: then both are zero and both sides equal `⊤`.

## References

* D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*, American Mathematical Society, 2011,
  §3.3, §4.1
* W. Fulton, *Introduction to Toric Varieties*, Princeton University Press, 1993, §3.3
-/

public section

namespace MMP

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]

/-- If `R[M]` has no zero divisors and `R` is nontrivial, then `M` is torsion-free. -/
private lemma isAddTorsionFree_of_noZeroDivisors (R M : Type*) [CommRing R] [Nontrivial R]
    [AddCommGroup M] [NoZeroDivisors (AddMonoidAlgebra R M)] : IsAddTorsionFree M := by
  refine ⟨fun n hn a b _ hab => ?_⟩
  by_contra hne
  have hx : a - b ≠ 0 := sub_ne_zero.mpr hne
  have hnx : n • (a - b) = 0 := by simp [smul_sub, hab]
  have hfin : IsOfFinAddOrder (a - b) :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, Nat.pos_of_ne_zero hn, hnx⟩
  have hk : 0 < addOrderOf (a - b) := hfin.addOrderOf_pos
  have hkx : addOrderOf (a - b) • (a - b) = 0 := addOrderOf_nsmul_eq_zero _
  set x := a - b
  set k := addOrderOf x
  have hpow : ∀ i : ℕ,
      (AddMonoidAlgebra.single x (1 : R)) ^ i = AddMonoidAlgebra.single (i • x) 1 := by
    intro i; rw [AddMonoidAlgebra.single_pow]; simp
  have key : (1 - AddMonoidAlgebra.single x (1 : R)) *
      ∑ i ∈ Finset.range k, (AddMonoidAlgebra.single x (1 : R)) ^ i = 0 := by
    rw [mul_neg_geom_sum, hpow, hkx]
    simp [AddMonoidAlgebra.one_def]
  rcases mul_eq_zero.mp key with h | h
  · have := congrArg (fun F : AddMonoidAlgebra R M => F.coeff 0) h
    simp [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_single_apply,
      AddMonoidAlgebra.one_def, hx.symm] at this
  · have := congrArg (fun F : AddMonoidAlgebra R M => F.coeff 0) h
    simp only [hpow, AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply] at this
    rw [Finset.sum_eq_single 0] at this
    · simp [AddMonoidAlgebra.coeff_single_apply] at this
    · intro i hi hi0
      have : i • x ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf hi0 (Finset.mem_range.mp hi)
      simp [AddMonoidAlgebra.coeff_single_apply, this.symm]
    · intro h0; exact absurd (Finset.mem_range.mpr hk) h0

/-- The difference `v_u(f) - v_u(g)` of monomial valuations on `R[M]` depends only on the fraction
`f / g` in a fraction field `K` of `R[M]`: if `f / g = f' / g'` with `g, g' ≠ 0`, then
`v_u(f) - v_u(g) = v_u(f') - v_u(g')`, where `v_u` is `AddMonoidAlgebra.infDegree` for the degree
`m ↦ p m u`. -/
@[mmp "lem_tsr_monomial_valuation_well_defined"]
public theorem infDegree_sub_infDegree_eq_of_div_eq (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (u : N) {K : Type*}
    [Field K] [Algebra (AddMonoidAlgebra R M) K] [IsFractionRing (AddMonoidAlgebra R M) K]
    {f g f' g' : AddMonoidAlgebra R M} (hg : g ≠ 0) (hg' : g' ≠ 0)
    (h : algebraMap _ K f / algebraMap _ K g = algebraMap _ K f' / algebraMap _ K g') :
    f.infDegree (fun m => ((p m u : ℤ) : WithTop ℤ)) -
        g.infDegree (fun m => ((p m u : ℤ) : WithTop ℤ)) =
      f'.infDegree (fun m => ((p m u : ℤ) : WithTop ℤ)) -
        g'.infDegree (fun m => ((p m u : ℤ) : WithTop ℤ)) := by
  have hinj : Function.Injective (algebraMap (AddMonoidAlgebra R M) K) :=
    IsFractionRing.injective _ K
  have hRinj : Function.Injective
      ((algebraMap (AddMonoidAlgebra R M) K).comp (AddMonoidAlgebra.singleZeroRingHom (R := R)
        (M := M))) := by
    refine hinj.comp ?_
    intro a b hab
    have := congrArg (fun F : AddMonoidAlgebra R M => F.coeff 0) hab
    simpa [AddMonoidAlgebra.coeff_single_apply] using this
  haveI : IsDomain R := Function.Injective.isDomain _ hRinj
  haveI : IsDomain (AddMonoidAlgebra R M) := Function.Injective.isDomain _ hinj
  haveI : IsAddTorsionFree M := isAddTorsionFree_of_noZeroDivisors R M
  have hgK : algebraMap (AddMonoidAlgebra R M) K g ≠ 0 := by
    simpa using (map_ne_zero_iff _ hinj).mpr hg
  have hg'K : algebraMap (AddMonoidAlgebra R M) K g' ≠ 0 := by
    simpa using (map_ne_zero_iff _ hinj).mpr hg'
  rw [div_eq_div_iff hgK hg'K] at h
  have hmul : f * g' = f' * g := by
    apply hinj
    simpa [map_mul] using h
  have hv := congrArg
    (fun F : AddMonoidAlgebra R M => F.infDegree (fun m => ((p m u : ℤ) : WithTop ℤ))) hmul
  simp only [infDegree_pairing_mul] at hv
  have hfin : ∀ {a : AddMonoidAlgebra R M}, a ≠ 0 →
      a.infDegree (fun m => ((p m u : ℤ) : WithTop ℤ)) ≠ ⊤ := by
    intro a ha htop
    unfold AddMonoidAlgebra.infDegree at htop
    rw [Finset.inf_eq_top_iff] at htop
    obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.mpr
      (fun h0 => ha (AddMonoidAlgebra.ext (h0.trans (by simp))))
    exact WithTop.coe_ne_top (htop m hm)
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (hfin hg)
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp (hfin hg')
  rw [← ha, ← hb] at hv ⊢
  generalize f.infDegree (fun m => ((p m u : ℤ) : WithTop ℤ)) = x at hv ⊢
  generalize f'.infDegree (fun m => ((p m u : ℤ) : WithTop ℤ)) = y at hv ⊢
  induction x using WithTop.recTopCoe with
  | top =>
    induction y using WithTop.recTopCoe with
    | top => simp
    | coe y =>
      rw [top_add, ← WithTop.coe_add] at hv
      exact absurd hv WithTop.top_ne_coe
  | coe x =>
    induction y using WithTop.recTopCoe with
    | top => exact absurd hv (by simp)
    | coe y =>
      norm_cast at hv ⊢
      omega

end MMP

end
