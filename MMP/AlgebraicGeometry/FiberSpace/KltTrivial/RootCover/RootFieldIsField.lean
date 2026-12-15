module
public import MMP.AlgebraicGeometry.Divisor.DivisorialSheaf
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.RootCover.NormalizedData

/-!
# The root field of a klt-trivial fibration is a field

Let `f : X ⟶ Y` be a morphism from a normal integral scheme and let `(b, φ)` be normalized for `f`
(`Flips.IsNormalizedData`) with `b ≥ 1`. Write `K = k(X)` for the function field and `a ∈ K` for
the image of `φ`. If `K` contains all `b`-th roots of unity, then the algebra `L = K[t]/(t^b - a)`
of the root field datum (`Flips.rootFieldAction`) is a field.

For the proof, let `α` be a root of `t^b - a` in an algebraic closure and `d = [K(α) : K]`. The
conjugates of `α` are `g α` with `g` a `b`-th root of unity, so the constant term of the minimal
polynomial of `α` shows `α^d ∈ K`; then `α^e ∈ K` for `e = gcd(d, b)`, whence `d ∣ b` and
`a = δ^(b/d)` with `δ = α^d`. If `d < b`, then `(d/b) div(φ) + div(δ⁻¹) = 0` is vertical,
contradicting normalization. Hence `d = b` and `t^b - a` is irreducible.

## Main results

* `Flips.IsNormalizedData.isField_adjoinRoot`: `K[t]/(t^b - a)` is a field.

## Implementation notes

In [Ambro2004] the base field is `ℂ`, so that `ℂ(X)` contains the group `μ_b` of all `b`-th roots
of unity; here this is the hypothesis that `t^b - 1` splits over `k(X)`, which holds whenever `X`
is a scheme over an algebraically closed field. Only the normalization condition on `(f, b, φ)` is
assumed; no klt-trivial fibration structure is needed. The exponent `b` must be positive: for
`b = 0` the algebra `K[t]/(1 - a)` is never a field. The conclusion is stated as `IsField`; it is
equivalent to irreducibility of `t^b - a` by `AdjoinRoot.isField_iff_irreducible`, which gives
Mathlib's `Field` instance `AdjoinRoot.instField`.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

open Polynomial in
private theorem mem_range_of_pow_eq_one {K L : Type*} [Field K] [Field L] [Algebra K L] {b : ℕ}
    (hsplit : (Polynomial.X ^ b - 1 : K[X]).Splits) (hb : 0 < b) {x : L} (hx : x ^ b = 1) :
    x ∈ (algebraMap K L).range := by
  refine hsplit.mem_range_of_isRoot (by simpa using X_pow_sub_C_ne_zero hb (1 : K)) ?_
  simp [hx]

private theorem exists_prod_eq_mul_pow {K L : Type*} [Field K] [Field L] [Algebra K L] (α : L)
    (s : Multiset L) (hs : ∀ β ∈ s, ∃ c : K, c ≠ 0 ∧ β = algebraMap K L c * α) :
    ∃ c : K, c ≠ 0 ∧ s.prod = algebraMap K L c * α ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | cons β s ih =>
    obtain ⟨c, hc, hcs⟩ := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
    obtain ⟨c', hc', hβ⟩ := hs β (Multiset.mem_cons_self _ _)
    refine ⟨c' * c, mul_ne_zero hc' hc, ?_⟩
    rw [Multiset.prod_cons, hcs, hβ, Multiset.card_cons, map_mul]; ring

open Polynomial in
/-- If `X ^ b - 1` splits over a field `K` and `X ^ b - a` is reducible for a nonzero `a`, then
`a` is the `n`-th power of a nonzero element for some `n` with `b = d * n` and `0 < d < b`. -/
private theorem exists_pow_eq_of_not_irreducible {K : Type*} [Field K] {b : ℕ} (hb : 0 < b)
    (hsplit : (Polynomial.X ^ b - 1 : K[X]).Splits) {a : K} (ha : a ≠ 0)
    (h : ¬ Irreducible (Polynomial.X ^ b - C a)) :
    ∃ d n : ℕ, 0 < d ∧ d < b ∧ d * n = b ∧ ∃ δ : K, δ ≠ 0 ∧ δ ^ n = a := by
  classical
  let L := AlgebraicClosure K
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K L a) hb
  have haL : algebraMap K L a ≠ 0 := (_root_.map_ne_zero _).2 ha
  have hα0 : α ≠ 0 := by
    intro h0; apply haL; rw [← hα, h0, zero_pow hb.ne']
  have hint : IsIntegral K α := (Algebra.IsAlgebraic.isAlgebraic α).isIntegral
  have hfd : minpoly K α ∣ Polynomial.X ^ b - C a :=
    minpoly.dvd K α (by simp [hα])
  have hd : 0 < (minpoly K α).natDegree := minpoly.natDegree_pos hint
  set d := (minpoly K α).natDegree with hdd
  have hgm : ((minpoly K α).map (algebraMap K L)).Monic := (minpoly.monic hint).map _
  have hgs : ((minpoly K α).map (algebraMap K L)).Splits := IsAlgClosed.splits _
  have hroots : ∀ β ∈ ((minpoly K α).map (algebraMap K L)).roots,
      ∃ c : K, c ≠ 0 ∧ β = algebraMap K L c * α := by
    intro β hβ
    rw [mem_roots'] at hβ
    obtain ⟨q, hq⟩ := Polynomial.map_dvd (algebraMap K L) hfd
    have h1 : ((Polynomial.X ^ b - C a : K[X]).map (algebraMap K L)).eval β = 0 := by
      rw [hq, eval_mul, hβ.2.eq_zero, zero_mul]
    have h2 : β ^ b = algebraMap K L a := by
      simpa [sub_eq_zero] using h1
    have hβ0 : β ≠ 0 := by
      intro h0; apply haL; rw [← h2, h0, zero_pow hb.ne']
    have h3 : (β / α) ^ b = 1 := by
      rw [div_pow, h2, hα, div_self haL]
    obtain ⟨c, hc⟩ := mem_range_of_pow_eq_one hsplit hb h3
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at hc
      exact div_ne_zero hβ0 hα0 hc.symm
    refine ⟨c, hc0, ?_⟩
    rw [hc, div_mul_cancel₀ _ hα0]
  have hcard : Multiset.card ((minpoly K α).map (algebraMap K L)).roots = d := by
    rw [← hgs.natDegree_eq_card_roots, natDegree_map]
  have hcoeff := hgs.coeff_zero_eq_prod_roots_of_monic hgm
  obtain ⟨c, hc, hprod⟩ := exists_prod_eq_mul_pow α _ hroots
  rw [hcard] at hprod
  rw [hprod, natDegree_map, coeff_map] at hcoeff
  have hc' : algebraMap K L c ≠ 0 := (_root_.map_ne_zero _).2 hc
  have hsq : ((-1 : L) ^ d) * (-1) ^ d = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  have hαd : ∃ u : K, algebraMap K L u = α ^ d := by
    refine ⟨(-1) ^ d * c⁻¹ * (minpoly K α).coeff 0, ?_⟩
    simp only [map_mul, map_pow, map_neg, map_one, map_inv₀, hcoeff]
    calc _ = ((-1 : L) ^ d * (-1) ^ d) * ((algebraMap K L c)⁻¹ * algebraMap K L c) * α ^ d := by
          ring
      _ = _ := by rw [hsq, inv_mul_cancel₀ hc']; ring
  obtain ⟨u, hu⟩ := hαd
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [map_zero] at hu
    exact pow_ne_zero d hα0 hu.symm
  have he : ∃ w : K, algebraMap K L w = α ^ (Nat.gcd d b) := by
    have hbez : ((Nat.gcd d b : ℕ) : ℤ) = d * Nat.gcdA d b + b * Nat.gcdB d b :=
      Nat.gcd_eq_gcd_ab d b
    refine ⟨u ^ Nat.gcdA d b * a ^ Nat.gcdB d b, ?_⟩
    simp only [map_mul, map_zpow₀, hu, ← hα]
    rw [← zpow_natCast α (Nat.gcd d b), hbez, zpow_add₀ hα0, zpow_mul, zpow_mul, zpow_natCast,
      zpow_natCast]
  obtain ⟨w, hw⟩ := he
  have he0 : 0 < Nat.gcd d b := Nat.gcd_pos_of_pos_left _ hd
  have hroot : minpoly K α ∣ Polynomial.X ^ (Nat.gcd d b) - C w :=
    minpoly.dvd K α (by simp [hw])
  have hle : d ≤ Nat.gcd d b := by
    have := Polynomial.natDegree_le_of_dvd hroot (X_pow_sub_C_ne_zero he0 w)
    rwa [natDegree_X_pow_sub_C] at this
  have hde : d = Nat.gcd d b :=
    le_antisymm hle (Nat.le_of_dvd hd (Nat.gcd_dvd_left d b))
  have hdb : d ∣ b := by
    have := Nat.gcd_dvd_right d b
    rwa [← hde] at this
  obtain ⟨n, hn⟩ := hdb
  have hdlt : d < b := by
    rcases (Nat.le_of_dvd hb ⟨n, hn⟩).lt_or_eq with h' | h'
    · exact h'
    · exfalso; apply h
      have : Polynomial.X ^ b - C a = minpoly K α :=
        eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (monic_X_pow_sub_C a hb.ne') hfd
          (by rw [natDegree_X_pow_sub_C]; exact h'.symm.le)
      rw [this]
      exact minpoly.irreducible hint
  refine ⟨d, n, hd, hdlt, hn.symm, u, hu0, ?_⟩
  apply (algebraMap K L).injective
  rw [map_pow, hu, ← pow_mul, ← hn, hα]

/-- Let `(b, φ)` be normalized for `f : X ⟶ Y` with `b ≥ 1`, and suppose that the function field
`K = k(X)` contains all `b`-th roots of unity. Then the root field `K[t]/(t^b - φ)` is a field. -/
@[mmp "lem_msp_root_field_is_field"]
public theorem IsNormalizedData.isField_adjoinRoot {X Y : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] {f : X ⟶ Y} {b : ℕ}
    {φ : (RationalFunctions X)ˣ} (hφ : IsNormalizedData f b φ) (hb : 0 < b)
    (hsplit : (Polynomial.X ^ b - 1 : Polynomial X.functionField).Splits) :
    IsField (AdjoinRoot (Polynomial.X ^ b -
      Polynomial.C (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)))) := by
  rw [AdjoinRoot.isField_iff_irreducible]
  by_contra hred
  have ha : rationalFunctionsEquivFunctionField X (φ : RationalFunctions X) ≠ 0 :=
    (φ.isUnit.map (rationalFunctionsEquivFunctionField X)).ne_zero
  obtain ⟨d, n, hd, hdb, hdn, δ, hδ, hδa⟩ := exists_pow_eq_of_not_irreducible hb hsplit ha hred
  let ψ : (RationalFunctions X)ˣ :=
    Units.map (rationalFunctionsEquivFunctionField X).symm.toMonoidHom (Units.mk0 δ hδ)
  have hψ : rationalFunctionsEquivFunctionField X (ψ : RationalFunctions X) = δ := by
    simp [ψ]
  have hφψ : φ = ψ ^ n := by
    apply Units.ext
    apply (rationalFunctionsEquivFunctionField X).injective
    rw [Units.val_pow_eq_pow_val, map_pow, hψ, hδa]
  refine hφ d hd hdb ψ⁻¹ ?_
  have hz : ((d : ℚ) / b) • Divisor.toQDivisor (principalDivisor φ) +
      Divisor.toQDivisor (principalDivisor ψ⁻¹) = 0 := by
    ext Q
    have hbq : (d : ℚ) * n = b := by exact_mod_cast hdn
    have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    have hn0 : (n : ℚ) ≠ 0 := by
      rintro h0
      rw [h0, mul_zero] at hbq
      exact hb0 hbq.symm
    have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul,
      Divisor.coeff_toQDivisor, coeff_principalDivisor, hφψ, PrimeDivisor.ord_pow,
      PrimeDivisor.ord_inv, DivisorWithCoeffs.coeff_zero]
    simp only [smul_eq_mul, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_neg]
    rw [← hbq]
    field_simp
    ring
  rw [hz]
  intro Q hQ
  simp at hQ

end MMP.Flips
