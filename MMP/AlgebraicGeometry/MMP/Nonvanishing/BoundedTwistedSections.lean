module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NegativePart
public import MMP.AlgebraicGeometry.Intersection.NumericalEquivalenceOver
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NegativePartExistsUnique
public import MMP.AlgebraicGeometry.Divisor.LinearSystem
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.BigTwistLinearGrowth
public import MMP.AlgebraicGeometry.Positivity.Big.AmpleBig

/-!
# Pseudo-effective divisors with bounded twisted sections

Let `X` be a smooth projective variety over `ℂ`, let `D` be a pseudo-effective `ℝ`-divisor on `X`
and let `N_σ(D)` be the negative part of the σ-decomposition of `D` ([Nakayama2004], III.1). If
`A ≥ 0` is an ample `ℚ`-divisor on `X` such that, for every integer `k ≥ 1` with `kA` integral, the
function `m ↦ h⁰(X, 𝒪_X(⌊mkD⌋ + kA))` is bounded, then `D` is numerically equivalent to `N_σ(D)`.

## Main results

* `Mori.RDivisor.IsSigmaNegativePart.isWeilNumericallyEquivalentOver_of_bddAbove_h0`: a
  pseudo-effective `ℝ`-divisor `D` on a smooth projective variety, all of whose section spaces
  twisted by multiples of an ample `ℚ`-divisor are bounded, is numerically equivalent to the
  negative part `N_σ(D)` of its σ-decomposition.

## Implementation notes

Varieties are over `ℂ`, so `X` lives in `Scheme.{0}`, with structure morphism `sX : X ⟶ Spec ℂ`;
smoothness is `AlgebraicGeometry.IsSmoothVariety ℂ sX`. That `N = N_σ(D)` is expressed by
`Mori.RDivisor.IsSigmaNegativePart`, which includes the pseudo-effectivity of `D` and hence the
projectivity of `X`; the instances `IsLocallyNoetherian X`, `CompactSpace X` and `IsNormal X`
follow from smoothness and are assumed because `Mori.RDivisor.IsSigmaNegativePart` is stated under
them. An ample `ℚ`-divisor `A` is a `Mori.QDivisor` whose underlying `ℝ`-divisor is ample in the
sense of `Flips.IsRelativelyAmple` over `Spec ℂ`. That `kA` is integral is recorded by a divisor
`L` with `L = kA` as `ℚ`-divisors, `h⁰(X, 𝒪_X(·))` is `Mori.Divisor.h0`, and boundedness of
`m ↦ h⁰(X, 𝒪_X(⌊mkD⌋ + L))` on `ℕ` is `BddAbove` of its range. Numerical equivalence `D ≡ N` is
`Flips.IsWeilNumericallyEquivalentOver` over `Spec ℂ` along `sX`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of log
  general type*][BCHM]
* [N. Nakayama, *Zariski-decomposition and abundance*][Nakayama2004], III.1
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RDivisor

open MMP.Flips

/-- Every `ℚ`-divisor has a positive integral multiple with integral coefficients. -/
private theorem exists_pos_smul_mem_range_toQDivisor_aux {Y : Scheme.{0}} (B : QDivisor Y) :
    ∃ m : ℕ, 0 < m ∧ ∃ B' : Divisor Y, Divisor.toQDivisor B' = ((m : ℤ) • B) := by
  refine ⟨∏ E ∈ B.support, (B E).den, Finset.prod_pos fun E _ => (B E).den_pos, ?_⟩
  refine (QDivisor.mem_range_toQDivisor_iff (((∏ E ∈ B.support, (B E).den : ℕ) : ℤ) • B)).mpr
    fun E => ?_
  by_cases hE : E ∈ B.support
  · obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem (fun E => (B E).den) hE
    refine ⟨t * (B E).num, ?_⟩
    change (((∏ E ∈ B.support, (B E).den : ℕ) : ℤ) • B) E = _
    rw [Finsupp.smul_apply, ht, zsmul_eq_mul]
    push_cast
    rw [mul_comm ((B E).den : ℚ), mul_assoc, Rat.den_mul_eq_num]
  · refine ⟨0, ?_⟩
    change (((∏ E ∈ B.support, (B E).den : ℕ) : ℤ) • B) E = _
    rw [Finsupp.smul_apply, Finsupp.notMem_support_iff.mp hE, smul_zero, Int.cast_zero]

/-- Monotonicity of `h⁰` in the divisor, for Cartier divisors on a proper variety. -/
private theorem h0_mono_aux {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsProper sX]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [IsIntegral X]
    {V W : Divisor X} (hW : W.IsCartier) (hle : V ≤ W) :
    V.h0 ℂ sX ≤ W.h0 ℂ sX := by
  have h1 : (1 : (rationalFunctionsPresheaf X).obj (Opposite.op ⊤)) ∈
      (0 : Divisor X).divisorialSubmodule ⊤ := Divisor.IsDivisorialSection.one le_rfl _
  have hle' : V + (0 : Divisor X) ≤ W := by simpa using hle
  refine Divisor.h0_le_of_add_le (S := 0) (k := ℂ) (sX := sX) hW hle' ⟨1, h1⟩ ?_
  intro h
  have h2 : (1 : (rationalFunctionsPresheaf X).obj (Opposite.op ⊤)) = 0 :=
    congrArg Subtype.val h
  have h3 := congrArg
    (rationalFunctionsEquivFunctionField X ∘ rationalFunctionsPresheafTopEquiv X) h2
  simp at h3

/-- Let `X` be a smooth projective variety over `ℂ` with structure morphism `sX`, `D` a
pseudo-effective `ℝ`-divisor on `X` with negative part `N = N_σ(D)`, and `A ≥ 0` an ample
`ℚ`-divisor on `X`. If for every integer `k ≥ 1` and every divisor `L = kA` the function
`m ↦ h⁰(X, 𝒪_X(⌊mkD⌋ + L))` is bounded, then `D ≡ N`. -/
@[mmp "lem_bnv_bounded_numerical"]
public theorem IsSigmaNegativePart.isWeilNumericallyEquivalentOver_of_bddAbove_h0
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X]
    [CompactSpace X] [IsNormal X] {D N : RDivisor X} (hN : D.IsSigmaNegativePart sX N)
    {A : QDivisor X} (hA0 : 0 ≤ A) (hA : Flips.IsRelativelyAmple sX (QDivisor.toRDivisor A))
    (hbdd : ∀ k : ℕ, 1 ≤ k → ∀ L : Divisor X, Divisor.toQDivisor L = (k : ℚ) • A →
      BddAbove (Set.range fun m : ℕ =>
        Divisor.h0 ℂ sX (DivisorWithCoeffs.roundDown (((m : ℝ) * k) • D) + L))) :
    IsWeilNumericallyEquivalentOver ℂ sX sX D N := by
  classical
  by_contra hDN
  haveI hXi : IsIntegral X := (inferInstance : AlgebraicGeometry.IsVariety ℂ sX).toIsIntegral
  haveI : IsProper sX := AlgebraicGeometry.IsProjective.isProper hN.isPseudoEffectiveOver.1
  have hcart : ∀ E : Divisor X, E.IsCartier :=
    (Divisor.cartier_weil_dictionary_of_isSmoothVariety ℂ sX).1
  have hbig := isBigOver_of_isRelativelyAmple sX hN.isPseudoEffectiveOver.1 hA
  obtain ⟨k₀, hk₀, β, hβ, m₀, hm₀, hgrow⟩ :=
    hN.exists_mul_lt_h0_roundDown_add_roundDown hbig hDN
  obtain ⟨c, hc, L₀, hL₀⟩ := exists_pos_smul_mem_range_toQDivisor_aux A
  have hLA : Divisor.toQDivisor (k₀ • L₀) = ((k₀ * c : ℕ) : ℚ) • A := by
    rw [map_nsmul, hL₀]
    ext P
    simp [mul_assoc]
  have hk1 : 1 ≤ k₀ * c := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hk₀.ne' hc.ne')
  obtain ⟨M, hM⟩ := hbdd (k₀ * c) hk1 (k₀ • L₀) hLA
  obtain ⟨n, hn⟩ := exists_nat_gt ((M : ℝ) / β)
  set m : ℕ := max m₀ n with hm
  have hmk : m₀ ≤ m * (k₀ * c) :=
    (le_max_left m₀ n).trans (Nat.le_mul_of_pos_right m hk1)
  have h1 := hgrow (m * (k₀ * c)) hmk
  have hle : DivisorWithCoeffs.roundDown (((m * (k₀ * c) : ℕ) : ℝ) • D) +
      DivisorWithCoeffs.roundDown ((k₀ : ℝ) • QDivisor.toRDivisor A) ≤
      DivisorWithCoeffs.roundDown (((m : ℝ) * ((k₀ * c : ℕ) : ℝ)) • D) + k₀ • L₀ := by
    have hcast : (((m * (k₀ * c) : ℕ) : ℝ)) = (m : ℝ) * ((k₀ * c : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]
    refine add_le_add le_rfl ?_
    rw [Finsupp.le_def]
    intro P
    have hP : (((k₀ • L₀).coeff P : ℤ) : ℚ) = ((k₀ * c : ℕ) : ℚ) * A.coeff P := by
      have := congrArg (fun F : QDivisor X => F.coeff P) hLA
      rw [← nsmul_eq_mul]
      exact this
    have hAP : (0 : ℚ) ≤ A.coeff P := hA0 P
    have hLP : ((k₀ : ℚ)) * A.coeff P ≤ (((k₀ • L₀).coeff P : ℤ) : ℚ) := by
      rw [hP]
      have : (k₀ : ℚ) ≤ ((k₀ * c : ℕ) : ℚ) := by exact_mod_cast Nat.le_mul_of_pos_right k₀ hc
      nlinarith
    have hLR : ((k₀ : ℝ)) * (A.coeff P : ℝ) ≤ (((k₀ • L₀).coeff P : ℤ) : ℝ) := by exact_mod_cast hLP
    have hco : (((k₀ : ℝ) • QDivisor.toRDivisor A).coeff P) = (k₀ : ℝ) * (A.coeff P : ℝ) := by
      simp
    have hfl : (DivisorWithCoeffs.roundDown ((k₀ : ℝ) • QDivisor.toRDivisor A)) P =
        ⌊((k₀ : ℝ) • QDivisor.toRDivisor A).coeff P⌋ :=
      DivisorWithCoeffs.coeff_roundDown _ P
    rw [hfl, hco]
    have h4 : ((⌊(k₀ : ℝ) * (A.coeff P : ℝ)⌋ : ℤ) : ℝ) ≤ (((k₀ • L₀) P : ℤ) : ℝ) :=
      (Int.floor_le _).trans hLR
    exact_mod_cast h4
  have h3 := h0_mono_aux (sX := sX) (hcart _) hle
  have hMm : Divisor.h0 ℂ sX (DivisorWithCoeffs.roundDown (((m : ℝ) * ((k₀ * c : ℕ) : ℝ)) • D) +
      k₀ • L₀) ≤ M := hM ⟨m, rfl⟩
  have h5 : (β : ℝ) * ((m * (k₀ * c) : ℕ) : ℝ) < M := by
    refine lt_of_lt_of_le h1 ?_
    exact_mod_cast h3.trans hMm
  have hβ' : (0 : ℝ) < β := by exact_mod_cast hβ
  have hnm : (n : ℝ) ≤ m := by exact_mod_cast le_max_right m₀ n
  have hm1 : (m : ℝ) ≤ ((m * (k₀ * c) : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_right m hk1
  have h6 : (M : ℝ) < n * β := by
    rwa [div_lt_iff₀ hβ'] at hn
  nlinarith

end MMP.Mori.RDivisor
