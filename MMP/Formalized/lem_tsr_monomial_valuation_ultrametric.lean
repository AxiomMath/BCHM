module
public import Mathlib
public import MMP.Attr
public import MMP.Formalized.def_tsr_monomial_valuation
public import MMP.Formalized.lem_tsr_monomial_valuation_multiplicative

/-!
# The monomial valuation satisfies the ultrametric inequality

Let `N` be a lattice with dual lattice `M`, let `u ∈ N`, and let `v_u` be the monomial valuation
on the field of rational functions `ℂ(M)`. For `φ, ψ ∈ ℂ(M)` one has
`v_u(φ + ψ) ≥ min (v_u(φ), v_u(ψ))`.

## Main results

* `min_le_monomialValuation_add`: the ultrametric inequality for `monomialValuation`.

## Implementation notes

The hypotheses `φ, ψ ≠ 0` and `φ + ψ ≠ 0` of [CLS11] are dropped: the valuation of `0` is `⊤`, so
the inequality is trivial when `φ = 0`, `ψ = 0` or `φ + ψ = 0`.

The coefficient field `ℂ` is generalised to a commutative ring `R` without zero divisors and the
lattice `M` to a torsion-free abelian group, which is what makes `R[M]` a domain and the valuation
independent of the chosen fraction representation. The lattice `N` and the duality are encoded by
a pairing `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ`, as in `monomialValuation`.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §3.3, §4.1
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §3.3
-/

public section

namespace MMP

variable (R : Type*) {M N : Type*} [CommRing R] [NoZeroDivisors R] [AddCommGroup M]
  [IsAddTorsionFree M] [AddCommGroup N]

/-- In `WithTop ℤ`, if `a + c + d = b + w` and `min (x + d) (y + c) ≤ w`, then
`min (x - c) (y - d) ≤ a - b`. -/
private lemma withTop_aux (x y a w : WithTop ℤ) (b c d : ℤ)
    (h : a + (c : WithTop ℤ) + (d : WithTop ℤ) = (b : WithTop ℤ) + w)
    (hw : min (x + (d : WithTop ℤ)) (y + (c : WithTop ℤ)) ≤ w) :
    min (x - (c : WithTop ℤ)) (y - (d : WithTop ℤ)) ≤ a - (b : WithTop ℤ) := by
  induction a using WithTop.recTopCoe with
  | top => simp
  | coe a =>
    induction w using WithTop.recTopCoe with
    | top =>
      exfalso
      rw [add_top, ← WithTop.coe_add, ← WithTop.coe_add] at h
      exact WithTop.coe_ne_top h
    | coe w =>
      norm_cast at h
      induction x using WithTop.recTopCoe with
      | top =>
        induction y using WithTop.recTopCoe with
        | top =>
          simp at hw
        | coe y =>
          rw [top_add, min_eq_right le_top] at hw
          rw [WithTop.LinearOrderedAddCommGroup.top_sub, min_eq_right le_top]
          have h2 : y - d ≤ a - b := by norm_cast at hw; omega
          exact_mod_cast h2
      | coe x =>
        induction y using WithTop.recTopCoe with
        | top =>
          rw [top_add, min_eq_left le_top] at hw
          rw [WithTop.LinearOrderedAddCommGroup.top_sub, min_eq_left le_top]
          have h2 : x - c ≤ a - b := by norm_cast at hw; omega
          exact_mod_cast h2
        | coe y =>
          norm_cast at hw ⊢
          omega

/-- The monomial valuation `v_u` satisfies the ultrametric inequality
`min (v_u φ) (v_u ψ) ≤ v_u (φ + ψ)`. -/
@[mmp "lem_tsr_monomial_valuation_ultrametric"]
public theorem min_le_monomialValuation_add (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (u : N) {K : Type*}
    [CommRing K] [Algebra (AddMonoidAlgebra R M) K] [IsFractionRing (AddMonoidAlgebra R M) K]
    (φ ψ : K) :
    min (monomialValuation R p u φ) (monomialValuation R p u ψ) ≤
      monomialValuation R p u (φ + ψ) := by
  classical
  have hinj : Function.Injective (algebraMap (AddMonoidAlgebra R M) K) :=
    IsFractionRing.injective _ K
  by_cases hs : Subsingleton (AddMonoidAlgebra R M)
  · have htop : ∀ f : AddMonoidAlgebra R M,
        f.infDegree (fun m => ((p m u : ℤ) : WithTop ℤ)) = ⊤ := by
      intro f
      obtain rfl : f = 0 := Subsingleton.elim _ _
      simp [AddMonoidAlgebra.infDegree]
    unfold monomialValuation
    simp [htop]
  rw [not_subsingleton_iff_nontrivial] at hs
  have hfin : ∀ {a : AddMonoidAlgebra R M}, a ≠ 0 →
      a.infDegree (fun m => ((p m u : ℤ) : WithTop ℤ)) ≠ ⊤ := by
    intro a ha htop
    unfold AddMonoidAlgebra.infDegree at htop
    rw [Finset.inf_eq_top_iff] at htop
    obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.mpr
      (fun h0 => ha (AddMonoidAlgebra.ext (h0.trans (by simp))))
    exact WithTop.coe_ne_top (htop m hm)
  have ha := IsLocalization.sec_spec (nonZeroDivisors (AddMonoidAlgebra R M)) φ
  have hb := IsLocalization.sec_spec (nonZeroDivisors (AddMonoidAlgebra R M)) ψ
  have hc := IsLocalization.sec_spec (nonZeroDivisors (AddMonoidAlgebra R M)) (φ + ψ)
  unfold monomialValuation
  generalize IsLocalization.sec (nonZeroDivisors (AddMonoidAlgebra R M)) φ = a at ha ⊢
  generalize IsLocalization.sec (nonZeroDivisors (AddMonoidAlgebra R M)) ψ = b at hb ⊢
  generalize IsLocalization.sec (nonZeroDivisors (AddMonoidAlgebra R M)) (φ + ψ) = c at hc ⊢
  obtain ⟨f1, g1, hg1⟩ := a
  obtain ⟨f2, g2, hg2⟩ := b
  obtain ⟨f3, g3, hg3⟩ := c
  simp only at ha hb hc ⊢
  have key : f3 * g1 * g2 = g3 * (f1 * g2 + f2 * g1) := by
    apply hinj
    simp only [map_mul, map_add]
    rw [← hc, ← ha, ← hb]
    ring
  have hv := congrArg
    (fun F : AddMonoidAlgebra R M => F.infDegree (fun m => ((p m u : ℤ) : WithTop ℤ))) key
  simp only [infDegree_pairing_mul] at hv
  have hS := AddMonoidAlgebra.le_infDegree_add (fun m => ((p m u : ℤ) : WithTop ℤ))
    (f1 * g2) (f2 * g1)
  simp only [infDegree_pairing_mul] at hS
  obtain ⟨c1, hc1⟩ := WithTop.ne_top_iff_exists.mp (hfin (nonZeroDivisors.coe_ne_zero ⟨g1, hg1⟩))
  obtain ⟨c2, hc2⟩ := WithTop.ne_top_iff_exists.mp (hfin (nonZeroDivisors.coe_ne_zero ⟨g2, hg2⟩))
  obtain ⟨c3, hc3⟩ := WithTop.ne_top_iff_exists.mp (hfin (nonZeroDivisors.coe_ne_zero ⟨g3, hg3⟩))
  simp only at hc1 hc2 hc3
  simp only [← hc1, ← hc2, ← hc3] at hv hS ⊢
  exact withTop_aux _ _ _ _ _ _ _ hv hS

end MMP

end
