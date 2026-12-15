module
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalence
public import MMP.AlgebraicGeometry.Divisor.HighMultiplicityAtPoint

/-!
# An `ℝ`-divisor of high multiplicity in the class of `mD + A`

Let `X` be a smooth variety of dimension `n` over an algebraically closed field `𝕜`, `D` an
`ℝ`-divisor, `A ≥ 0` a `ℚ`-divisor, `k ≥ 1` an integer such that `kA = L` is integral, `m ≥ 0` an
integer with `h⁰(X, 𝒪_X(⌊mkD⌋ + L)) > binom(kn + n, n)` and `x ∈ X` a closed point. Then some
`ℝ`-divisor `H ≥ 0` with `H ∼_ℝ mD + A` has `mult_x H > n`.

By `Divisor.exists_nonneg_linearlyEquivalent_le_multiplicityAt`, there is an integral divisor
`M ≥ 0` with `M ∼ ⌊mkD⌋ + L` and `mult_x M ≥ kn + 1`, since
`h⁰(X, 𝒪_X(⌊mkD⌋ + L)) > binom(kn + n, n)`. With `{mkD} = mkD - ⌊mkD⌋` the fractional part,
`H = (1/k) (M + {mkD})` is an effective `ℝ`-divisor with `H ∼_ℝ mD + A`, because
`H - (mD + A) = (1/k) (M - ⌊mkD⌋ - L)` is a real multiple of a principal divisor, and
`mult_x H ≥ (1/k) mult_x M > n`.

## Main results

* `exists_nonneg_rLinearlyEquivalent_lt_multiplicityAt`: if `h⁰` of `⌊mkD⌋ + L` exceeds
  `binom(kn + n, n)`, then some `ℝ`-divisor `H ≥ 0` with `H ∼_ℝ mD + A` has `mult_x H > n` at a
  given closed point `x`.

## Implementation notes

Here `𝕜` is any algebraically closed field, `X` any smooth variety and `n, m ≥ 0`, whereas [BCHM]
assumes `𝕜 = ℂ`, `X` projective, `n ≥ 1` and `m ≥ 1`. Projectivity is not needed: the lower bound
on `h⁰`, which is a `Module.finrank`, forces the space of sections of `𝒪_X(⌊mkD⌋ + L)` to be
finite-dimensional. The integral divisor `kA` is an explicit `L : Divisor X` with
`Divisor.toQDivisor L = k • A`. The dimension of `X` is its topological Krull dimension.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry MMP.Mori

universe u

namespace MMP.BCHM

/-- The multiplicity at a point is homogeneous for real scalars. -/
private theorem multiplicityAt_smul_real {X : Scheme.{u}} (c : ℝ) (G : RDivisor X) (x : X) :
    (c • G).multiplicityAt x = c * G.multiplicityAt x := by
  unfold DivisorWithCoeffs.multiplicityAt
  rw [Finsupp.sum_smul_index' (fun _ => smul_zero _), Finsupp.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  simp [smul_eq_mul, nsmul_eq_mul]
  ring

/-- The multiplicity of an integral divisor regarded as an `ℝ`-divisor. -/
private theorem multiplicityAt_toRDivisor' {X : Scheme.{u}} (M : Divisor X) (x : X) :
    (Divisor.toRDivisor M).multiplicityAt x = ((M.multiplicityAt x : ℤ) : ℝ) := by
  unfold DivisorWithCoeffs.multiplicityAt Divisor.toRDivisor
  change (Finsupp.sum (Finsupp.mapRange (Int.castAddHom ℝ) (map_zero _) M)
    fun P d ↦ (P.multiplicityAt x).toNat • d) = _
  rw [Finsupp.sum_mapRange_index (fun _ => smul_zero _)]
  rw [Finsupp.sum, Finsupp.sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  simp

/-- The multiplicity of an effective `ℝ`-divisor is nonnegative. -/
private theorem multiplicityAt_nonneg_real {X : Scheme.{u}} {G : RDivisor X} (hG : G.IsEffective)
    (x : X) : 0 ≤ G.multiplicityAt x := by
  unfold DivisorWithCoeffs.multiplicityAt
  exact Finset.sum_nonneg fun P _ => nsmul_nonneg (hG P) _

/-- **A divisor of high multiplicity.** Let `X` be a smooth variety of dimension `n` over an
algebraically closed field `𝕜`, `D` an `ℝ`-divisor, `A ≥ 0` a `ℚ`-divisor, `k ≥ 1` an integer
with `kA = L` integral, `m` a natural number with `h⁰(X, 𝒪_X(⌊mkD⌋ + L)) > binom(kn + n, n)` and
`x` a closed point. Then there is an `ℝ`-divisor `H ≥ 0` with `H ∼_ℝ mD + A` and
`mult_x H > n`. -/
@[mmp "lem_bnv_unbounded_divisor"]
public theorem exists_nonneg_rLinearlyEquivalent_lt_multiplicityAt {𝕜 : Type u} [Field 𝕜]
    [IsAlgClosed 𝕜] {X : Scheme.{u}} (sX : X ⟶ Spec (.of 𝕜)) [IsSmoothVariety 𝕜 sX]
    [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] {n : ℕ}
    (hn : topologicalKrullDim X = n) {x : X} (hx : IsClosed ({x} : Set X)) (D : RDivisor X)
    (A : QDivisor X) (hA : 0 ≤ A) {k : ℕ} (hk : 0 < k) (L : Divisor X)
    (hL : Divisor.toQDivisor L = (k : ℚ) • A) (m : ℕ)
    (hh0 : (k * n + n).choose n <
      Divisor.h0 𝕜 sX (DivisorWithCoeffs.roundDown (((m : ℝ) * k) • D) + L)) :
    ∃ H : RDivisor X, 0 ≤ H ∧
      H.RLinearlyEquivalent ((m : ℝ) • D + QDivisor.toRDivisor A) ∧
      (n : ℝ) < H.multiplicityAt x := by
  classical
  obtain ⟨M, hM0, ⟨φ, hφ⟩, hMx⟩ := Divisor.exists_nonneg_linearlyEquivalent_le_multiplicityAt
    sX hn hx (DivisorWithCoeffs.roundDown (((m : ℝ) * k) • D) + L) (k * n) hh0
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hFeff := DivisorWithCoeffs.isEffective_fract (((m : ℝ) * k) • D)
  have hsplit := DivisorWithCoeffs.roundDown_add_fract (((m : ℝ) * k) • D)
  refine ⟨(1 / (k : ℝ)) • (Divisor.toRDivisor M + DivisorWithCoeffs.fract (((m : ℝ) * k) • D)),
    ?_, ⟨1, fun _ => 1 / (k : ℝ), fun _ => φ, ?_⟩, ?_⟩
  · refine DivisorWithCoeffs.isEffective_iff_nonneg.1 fun E => ?_
    have h1 : (0 : ℤ) ≤ M.coeff E := DivisorWithCoeffs.isEffective_iff_nonneg.2 hM0 E
    have h2 := hFeff E
    simp only [DivisorWithCoeffs.coeff] at h1 h2 ⊢
    simp only [Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul]
    have h3 : (0 : ℝ) ≤ (Divisor.toRDivisor M) E := by
      change (0 : ℝ) ≤ ((M E : ℤ) : ℝ)
      exact_mod_cast h1
    positivity
  · have hLR : Divisor.toRDivisor L = (k : ℝ) • QDivisor.toRDivisor A := by
      rw [← QDivisor.toRDivisor_toQDivisor, hL]
      ext E
      simp
    ext E
    have e1 := congrArg (fun G : RDivisor X => G E) hsplit
    have e2 := congrArg (fun G : RDivisor X => G E) hLR
    have e3 := congrArg (fun G : Divisor X => G E) hφ
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.coe_sub, Pi.sub_apply,
      smul_eq_mul] at e1 e2 e3 ⊢
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
    set N := DivisorWithCoeffs.roundDown (((m : ℝ) * k) • D) with hN
    set F := DivisorWithCoeffs.fract (((m : ℝ) * k) • D) with hF
    have e1' : ((N E : ℤ) : ℝ) + F E = m * k * D E := e1
    have e2' : ((L E : ℤ) : ℝ) = k * ((A E : ℚ) : ℝ) := e2
    have e3' : (((Mori.principalDivisor φ) E : ℤ) : ℝ) = (M E : ℝ) - N E - L E := by
      rw [← e3]; push_cast; ring
    change (1 / (k : ℝ)) * (((M E : ℤ) : ℝ) + F E) - ((m : ℝ) * D E + ((A E : ℚ) : ℝ)) =
      (1 / (k : ℝ)) * (((Mori.principalDivisor φ) E : ℤ) : ℝ)
    rw [e3']
    have hF' : F E = m * k * D E - N E := by linarith
    rw [hF']
    have : ((A E : ℚ) : ℝ) = ((L E : ℤ) : ℝ) / k := by
      rw [e2']; field_simp
    rw [this]
    field_simp
    ring
  · have hM : (Divisor.toRDivisor M).multiplicityAt x = ((M.multiplicityAt x : ℤ) : ℝ) :=
      multiplicityAt_toRDivisor' M x
    rw [multiplicityAt_smul_real, DivisorWithCoeffs.multiplicityAt_add, hM]
    have h1 : ((k * n : ℕ) : ℝ) + 1 ≤ ((M.multiplicityAt x : ℤ) : ℝ) := by
      exact_mod_cast hMx
    have h2 := multiplicityAt_nonneg_real hFeff x
    push_cast at h1
    rw [one_div, lt_inv_mul_iff₀ hkR]
    linarith

end MMP.BCHM
