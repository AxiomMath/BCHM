module
public import MMP.Formalized.lem_tsr_monomial_valuation_multiplicative

/-!
# Monomial valuations are homomorphisms

Let `R` be a domain, `M` a torsion-free abelian group, `N` an abelian group,
`p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ` a pairing and `u : N`, and let `K` be the fraction field of the group
algebra `R[M] = AddMonoidAlgebra R M`, a domain. The monomial valuation
`v_u = monomialValuation R p u : K → WithTop ℤ` restricts to a group homomorphism `Kˣ → ℤ`: it
takes finite values on nonzero elements of `K`, and `v_u(φψ) = v_u(φ) + v_u(ψ)`.

## Main results

* `monomialValuation_ne_top_and_mul`: `monomialValuation R p u` is finite on nonzero elements of
  `K` and sends products to sums.

## Implementation notes

`monomialValuation R p u` takes values in `WithTop ℤ` and is defined on all of the fraction field
`K` of `R[M]`, with value `⊤` at `0`. The statement that its restriction to `Kˣ` is a group
homomorphism to `ℤ` is split into two parts: the value at a nonzero `φ` is not `⊤`, and
`v_u(φψ) = v_u(φ) + v_u(ψ)` for all `φ, ψ ∈ K`. The product rule also holds when a factor is `0`,
both sides then being `⊤`. Together the two parts give `v_u(1) = 0` and say exactly that `v_u`
restricts to a homomorphism `Kˣ → ℤ`.

The coefficient ring is any domain `R` and `M` any torsion-free abelian group, so that `R[M]` is a
domain; the classical case is `R = ℂ`, with `M` and `N` dual lattices.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §3.3, §4.1
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §3.3
-/

public section

namespace MMP

private lemma withTop_sub_eq_of_add_eq {a b c d : WithTop ℤ} (hb : b ≠ ⊤) (hd : d ≠ ⊤)
    (h : a + d = c + b) : a - b = c - d := by
  obtain ⟨b, rfl⟩ := WithTop.ne_top_iff_exists.mp hb
  obtain ⟨d, rfl⟩ := WithTop.ne_top_iff_exists.mp hd
  induction a using WithTop.recTopCoe with
  | top =>
    induction c using WithTop.recTopCoe with
    | top => simp
    | coe c =>
      exact absurd (by exact_mod_cast h.symm : ((c + b : ℤ) : WithTop ℤ) = ⊤)
        WithTop.coe_ne_top
  | coe a =>
    induction c using WithTop.recTopCoe with
    | top => simp at h
    | coe c =>
      norm_cast at h ⊢
      omega

private lemma withTop_sub_add_sub {x y : WithTop ℤ} {c d : ℤ} :
    (x - (c : WithTop ℤ)) + (y - (d : WithTop ℤ)) = (x + y) - ((c + d : ℤ) : WithTop ℤ) := by
  induction x using WithTop.recTopCoe with
  | top => simp
  | coe a =>
    induction y using WithTop.recTopCoe with
    | top => simp
    | coe b =>
      norm_cast
      omega

variable (R : Type*) {M N : Type*} [CommRing R] [IsDomain R] [AddCommGroup M]
  [IsAddTorsionFree M] [AddCommGroup N]

private lemma infDegree_pairing_ne_top {a : AddMonoidAlgebra R M} (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ)
    (u : N) (ha : a ≠ 0) : a.infDegree (fun m => ((p m u : ℤ) : WithTop ℤ)) ≠ ⊤ := by
  intro htop
  unfold AddMonoidAlgebra.infDegree at htop
  rw [Finset.inf_eq_top_iff] at htop
  obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.mpr
    (fun h0 => ha (AddMonoidAlgebra.ext (h0.trans (by simp))))
  exact WithTop.coe_ne_top (htop m hm)

private lemma infDegree_den_ne_top (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (u : N) {K : Type*} [CommRing K]
    [Algebra (AddMonoidAlgebra R M) K] [IsFractionRing (AddMonoidAlgebra R M) K] (φ : K) :
    ((IsLocalization.sec (nonZeroDivisors (AddMonoidAlgebra R M)) φ).2 :
      AddMonoidAlgebra R M).infDegree (fun m => ((p m u : ℤ) : WithTop ℤ)) ≠ ⊤ :=
  infDegree_pairing_ne_top R p u (nonZeroDivisors.coe_ne_zero _)

private lemma withTop_eq_top_of_sub_coe_eq_top {x : WithTop ℤ} {c : ℤ}
    (h : x - (c : WithTop ℤ) = ⊤) : x = ⊤ := by
  induction x using WithTop.recTopCoe with
  | top => rfl
  | coe a => simp at h

/-- The monomial valuation is finite on nonzero elements of the fraction field. -/
public theorem monomialValuation_ne_top (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (u : N) {K : Type*}
    [CommRing K] [Algebra (AddMonoidAlgebra R M) K] [IsFractionRing (AddMonoidAlgebra R M) K]
    {φ : K} (hφ : φ ≠ 0) : monomialValuation R p u φ ≠ ⊤ := by
  intro htop
  unfold monomialValuation at htop
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp (infDegree_den_ne_top R p u φ)
  rw [← hc] at htop
  have h0 : (IsLocalization.sec (nonZeroDivisors (AddMonoidAlgebra R M)) φ).1 = 0 := by
    by_contra hne
    exact infDegree_pairing_ne_top R p u hne (withTop_eq_top_of_sub_coe_eq_top htop)
  apply hφ
  rw [← IsLocalization.mk'_sec (M := nonZeroDivisors (AddMonoidAlgebra R M)) K φ, h0]
  simp

/-- The monomial valuation sends products in the fraction field to sums. -/
public theorem monomialValuation_mul (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (u : N) {K : Type*}
    [CommRing K] [Algebra (AddMonoidAlgebra R M) K] [IsFractionRing (AddMonoidAlgebra R M) K]
    (φ ψ : K) : monomialValuation R p u (φ * ψ) =
      monomialValuation R p u φ + monomialValuation R p u ψ := by
  have e1 := IsLocalization.sec_spec (nonZeroDivisors (AddMonoidAlgebra R M)) φ
  have e2 := IsLocalization.sec_spec (nonZeroDivisors (AddMonoidAlgebra R M)) ψ
  have e3 := IsLocalization.sec_spec (nonZeroDivisors (AddMonoidAlgebra R M)) (φ * ψ)
  have h3 := infDegree_den_ne_top R p u (φ * ψ)
  unfold monomialValuation
  generalize IsLocalization.sec (nonZeroDivisors (AddMonoidAlgebra R M)) φ = sφ at *
  generalize IsLocalization.sec (nonZeroDivisors (AddMonoidAlgebra R M)) ψ = sψ at *
  generalize IsLocalization.sec (nonZeroDivisors (AddMonoidAlgebra R M)) (φ * ψ) = sφψ at *
  obtain ⟨f, g⟩ := sφ
  obtain ⟨f', g'⟩ := sψ
  obtain ⟨a, b⟩ := sφψ
  simp only at *
  have hmul : a * (g * g') = (f * f') * b := by
    apply IsFractionRing.injective (AddMonoidAlgebra R M) K
    simp only [map_mul]
    rw [← e3, ← e1, ← e2]
    ring
  have hg : (g : AddMonoidAlgebra R M) ≠ 0 := nonZeroDivisors.coe_ne_zero _
  have hg' : (g' : AddMonoidAlgebra R M) ≠ 0 := nonZeroDivisors.coe_ne_zero _
  have hv := congrArg (fun F : AddMonoidAlgebra R M =>
    F.infDegree (fun m => ((p m u : ℤ) : WithTop ℤ))) hmul
  simp only [infDegree_pairing_mul] at hv
  have hgg : (g : AddMonoidAlgebra R M).infDegree (fun m => ((p m u : ℤ) : WithTop ℤ)) +
      (g' : AddMonoidAlgebra R M).infDegree (fun m => ((p m u : ℤ) : WithTop ℤ)) ≠ ⊤ :=
    WithTop.add_ne_top.mpr
      ⟨infDegree_pairing_ne_top R p u hg, infDegree_pairing_ne_top R p u hg'⟩
  rw [withTop_sub_eq_of_add_eq h3 hgg hv]
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp (infDegree_pairing_ne_top R p u hg)
  obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp (infDegree_pairing_ne_top R p u hg')
  rw [← hc, ← hd, withTop_sub_add_sub, WithTop.coe_add]

/-- On the fraction field `K` of `AddMonoidAlgebra R M`, the monomial valuation
`monomialValuation R p u` is finite on nonzero elements and sends products to sums, so it
restricts to a group homomorphism `Kˣ → ℤ`. -/
@[mmp "lem_tsr_monomial_valuation_is_valuation"]
public theorem monomialValuation_ne_top_and_mul (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (u : N) {K : Type*}
    [CommRing K] [Algebra (AddMonoidAlgebra R M) K] [IsFractionRing (AddMonoidAlgebra R M) K] :
    (∀ φ : K, φ ≠ 0 → monomialValuation R p u φ ≠ ⊤) ∧
      ∀ φ ψ : K, monomialValuation R p u (φ * ψ) =
        monomialValuation R p u φ + monomialValuation R p u ψ :=
  ⟨fun _ hφ => monomialValuation_ne_top R p u hφ, monomialValuation_mul R p u⟩

end MMP

end
