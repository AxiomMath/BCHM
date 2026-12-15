module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.Defs

/-!
# Cartier multiples of the birational transform of a log canonical divisor

Let `X` be a smooth projective variety of dimension `n + 1` over a field `k` with canonical divisor
`K`, `S` a prime divisor on `X`, `B` an `ℝ`-divisor and `A₀` a `ℚ`-divisor on `X`, and let `D` be a
plt datum for `(X, S, B, A₀)` in the sense of `BCHM.NonvanishingPltDatum`, whose ample `ℚ`-divisor
`A = D.A` is `A' / a` with `A' = D.A'` and `a = D.a`. Let `ψ : X ⤏ Z` be a rational map to a normal
variety `Z` with canonical divisor `K_Z`, write `ψ_*` for the birational transform of divisors
along `ψ`, and let `B''` be an `ℝ`-divisor on `X` and `c` a natural number such that for every
integer `s ≥ 1` for which `s (K_Z + ψ_*(S + A + B''))` is integral, the divisor
`c s (K_Z + ψ_*(S + A + B''))` is Cartier. If `m ≥ 1` is divisible by `a c` and `(m / c) B''` is
integral, then `m (K_Z + ψ_*(S + A + B''))` is a Cartier divisor.

## Main results

* `BCHM.NonvanishingPltDatum.exists_isCartier_eq_smul_transformDivisor`: the divisor
  `m (K_Z + ψ_*(S + A + B''))` is integral and Cartier.

## Implementation notes

The divisor `K_Z + ψ_*(S + A + B'')` is written `ψ_*(K + S + A + B'')`, the birational transform
`Mori.RationalMap.transformDivisor` of `K + S + A + B''`. Integrality of
`s (K_Z + ψ_*(S + A + B''))` is expressed as the existence of a Weil divisor `E` with
`E = s • ψ_*(K + S + A + B'')` as `ℝ`-divisors, and the Cartier property of
`m (K_Z + ψ_*(S + A + B''))` as the existence of a Cartier Weil divisor equal to
`m • ψ_*(K + S + A + B'')`. Integrality of `(m / c) B''` is integrality of each of its
coefficients.

In [BCHM, §5], `ψ` is a birational contraction, `B''` is a real linear combination of prime
components of `B`, and `c ≥ 1` and `m ≥ 1`. In `exists_isCartier_eq_smul_transformDivisor`, `ψ` is
any rational map to a normal locally Noetherian scheme `Z`, `B''` is any `ℝ`-divisor, and the only
positivity hypothesis is `0 < m`, since `a c ∣ m` and `0 < m` force `c ≠ 0`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5 (the purely log terminal case of non-vanishing), proof of Lemma 5.2
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.NonvanishingPltDatum

open MMP.Mori

private theorem transformDivisor_mapCoeffsAddMonoidHom_aux {X' Y' : Scheme.{u}} {R S : Type*}
    [AddCommGroup R] [AddCommGroup S] (f : R →+ S) (φ : X'.RationalMap Y')
    (D : DivisorWithCoeffs R X') :
    RationalMap.transformDivisor φ (DivisorWithCoeffs.mapCoeffsAddMonoidHom f D) =
      DivisorWithCoeffs.mapCoeffsAddMonoidHom f (RationalMap.transformDivisor φ D) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D D' h h' => simp only [map_add, h, h']
  | single P r =>
    have h1 : ∀ (Z : Scheme.{u}) (Q : Mori.PrimeDivisor Z),
        DivisorWithCoeffs.mapCoeffsAddMonoidHom f (Finsupp.single Q r) =
          Finsupp.single Q (f r) := fun Z Q => by
      rw [DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
      exact Finsupp.mapRange_single
    rw [h1, RationalMap.transformDivisor_single, RationalMap.transformDivisor_single]
    rcases RationalMap.transformPrimeDivisor φ P with _ | Q
    · exact (map_zero (DivisorWithCoeffs.mapCoeffsAddMonoidHom f)).symm
    · exact (h1 Y' Q).symm

private theorem transformDivisor_toRDivisor_aux {X' Y' : Scheme.{u}} (φ : X'.RationalMap Y')
    (D : Divisor X') :
    RationalMap.transformDivisor φ (Divisor.toRDivisor D) =
      Divisor.toRDivisor (RationalMap.transformDivisor φ D) :=
  transformDivisor_mapCoeffsAddMonoidHom_aux _ φ D

/-- Let `D` be a plt datum for `(X, S, B, A₀)` on a smooth projective variety `X` of dimension
`n + 1` with canonical divisor `K`, with ample `ℚ`-divisor `A = A' / a` given by `D.A`, `D.A'` and
`D.a`, and let `ψ : X ⤏ Z` be a rational map to a normal variety `Z`, `B''` an `ℝ`-divisor on `X`
and `c ∈ ℕ` such that `c E` is Cartier for every `s ≥ 1` and every Weil divisor `E` equal to
`s • ψ_*(K + S + A + B'')`, where `ψ_*` is the birational transform of divisors along `ψ`. If
`m ≥ 1` is divisible by `a c` and `(m / c) B''` is integral, then `m • ψ_*(K + S + A + B'')` is a
Cartier divisor. -/
@[mmp "lem_bnv_plt_section_cartier"]
public theorem exists_isCartier_eq_smul_transformDivisor {k : Type u} [Field k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsSmoothVariety k sX] [IsLocallyNoetherian X]
    [CompactSpace X] [IsNormal X] {n : ℕ} {K : Divisor X} {S : Mori.PrimeDivisor X}
    {B : RDivisor X} {A₀ : QDivisor X} (D : NonvanishingPltDatum sX n K S B A₀)
    {Z : Scheme.{u}} [IsLocallyNoetherian Z] [IsNormal Z] (ψ : X.RationalMap Z)
    (B'' : RDivisor X) {c : ℕ}
    (hc : ∀ s : ℕ, 0 < s → ∀ E : Divisor Z,
      Divisor.toRDivisor E = (s : ℝ) • Mori.RationalMap.transformDivisor ψ
          (Divisor.toRDivisor K + Finsupp.single S 1 + D.A.toRDivisor + B'') →
        ((c : ℤ) • E).IsCartier)
    {m : ℕ} (hm : 0 < m) (hacm : D.a * c ∣ m)
    (hB'' : ∀ P, ∃ z : ℤ, ((m / c : ℕ) : ℝ) * B''.coeff P = z) :
    ∃ E : Divisor Z, Divisor.toRDivisor E = (m : ℝ) • Mori.RationalMap.transformDivisor ψ
        (Divisor.toRDivisor K + Finsupp.single S 1 + D.A.toRDivisor + B'') ∧ E.IsCartier := by
  classical
  obtain ⟨t, ht⟩ := hacm
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h; simp at ht; omega
    · exact h
  have hmc : m / c = D.a * t := by
    rw [ht, show D.a * c * t = c * (D.a * t) by ring]
    exact Nat.mul_div_cancel_left _ hc0
  have hcs : c * (D.a * t) = m := by rw [ht]; ring
  have hs : 0 < D.a * t := by
    rcases Nat.eq_zero_or_pos (D.a * t) with h | h
    · rw [h] at hcs; omega
    · exact h
  have ha0 : (D.a : ℝ) ≠ 0 := by
    have : 0 < D.a := by have := D.two_le_a; omega
    exact_mod_cast this.ne'
  choose z hz using hB''
  rw [hmc] at hz
  let Bz : Divisor X := Finsupp.onFinset B''.support (fun P => z P) (by
    intro P hP
    rw [Finsupp.mem_support_iff]
    intro h0
    apply hP
    have := hz P
    have h0' : B''.coeff P = 0 := h0
    rw [h0', mul_zero] at this
    exact_mod_cast this.symm)
  let W : Divisor X := ((D.a * t : ℕ) : ℤ) • K + ((D.a * t : ℕ) : ℤ) • Finsupp.single S 1
    + (t : ℤ) • D.A' + Bz
  have hW : Divisor.toRDivisor W = ((D.a * t : ℕ) : ℝ) • (Divisor.toRDivisor K
      + Finsupp.single S 1 + D.A.toRDivisor + B'') := by
    ext P
    have hA : (D.A.coeff P : ℝ) = (D.a : ℝ)⁻¹ * (D.A'.coeff P : ℝ) := by
      rw [D.A_eq]
      simp [DivisorWithCoeffs.coeff, Rat.cast_mul]
      left; rfl
    have hBz : (Bz.coeff P : ℝ) = ((D.a * t : ℕ) : ℝ) * B''.coeff P := by
      rw [hz P]; rfl
    simp only [map_add, DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor,
      QDivisor.coeff_toRDivisor, W]
    simp only [DivisorWithCoeffs.coeff, Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul,
      Finsupp.single_apply] at hA hBz ⊢
    have e1 : (Divisor.toRDivisor K) P = (K P : ℝ) := rfl
    have e2 : (QDivisor.toRDivisor D.A) P = ((D.A P : ℚ) : ℝ) := rfl
    rw [e1, e2]
    simp only [Int.cast_add, Int.cast_mul, hBz, hA, Int.cast_natCast]
    split_ifs <;> push_cast <;> field_simp <;> ring
  have hE0 : Divisor.toRDivisor (RationalMap.transformDivisor ψ W) =
      ((D.a * t : ℕ) : ℝ) • RationalMap.transformDivisor ψ
        (Divisor.toRDivisor K + Finsupp.single S 1 + D.A.toRDivisor + B'') := by
    rw [← transformDivisor_toRDivisor_aux, hW]
    exact (RationalMap.transformDivisorₗ ℝ ψ).map_smul _ _
  have hCart := hc (D.a * t) hs _ hE0
  refine ⟨(c : ℤ) • RationalMap.transformDivisor ψ W, ?_, hCart⟩
  rw [map_zsmul, hE0, ← hcs, ← Int.cast_smul_eq_zsmul ℝ, smul_smul]
  push_cast
  rfl

end MMP.BCHM.NonvanishingPltDatum
