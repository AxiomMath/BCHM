module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrder
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Intersection.HyperplaneDegree
public import MMP.AlgebraicGeometry.Intersection.HyperplaneDegreeLinearEquivalence
public import MMP.AlgebraicGeometry.Intersection.HyperplaneDegreePrimePositive
public import MMP.AlgebraicGeometry.Positivity.AmpleHyperplaneDivisor
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.BigFinite
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.RepresentativeBound
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrderLimit

/-!
# The numerical order along a prime divisor is finite

Let `X` be a smooth projective variety over `ℂ`, `D` a pseudo-effective `ℝ`-divisor on `X` and
`Γ` a prime divisor of `X`. Then Nakayama's numerical order `σ_Γ(D)` (`DivisorOver.sigma`) is
finite.

The proof bounds the asymptotic orders `o_Γ(D + ε H)`, `ε ∈ (0, 1]`, for an ample hyperplane
divisor `H`, uniformly by `(deg_H D + |deg_H H|) / deg_H Γ`: a representative
`D' ∈ |D + ε H|_ℚ` dominates `o_Γ(D + ε H) · Γ`, the degree with respect to `H` is positive on
prime divisors and invariant under linear equivalence. Since `σ_Γ(D)` is the limit of
`o_Γ(D + ε H)` as `ε → 0⁺`, it satisfies the same bound.

## Main results

* `DivisorOver.sigma_ofPrimeDivisor_lt_top`: `σ_Γ(D) < ⊤` for a pseudo-effective `D` and a prime
  divisor `Γ`.

## Implementation notes

The numerical order takes values in `ℝ≥0∞`, so finiteness is `< ⊤`. For a prime divisor `Γ`,
`σ_Γ(D)` is the numerical order along the divisor `(X, 𝟙_X, Γ)` over `X`,
`DivisorOver.ofPrimeDivisor ℂ hX Γ`, which needs the normal variety structure `hX`.
Pseudo-effectivity is `RDivisor.IsPseudoEffectiveOver` along the structure morphism
`sX : X ⟶ Spec ℂ`; it contains the projectivity of `sX`, which is therefore not a separate
hypothesis. Smoothness is `AlgebraicGeometry.IsSmoothVariety ℂ sX`.

## References

* N. Nakayama, *Zariski-decomposition and abundance*, III.1
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.DivisorOver

/-- The degree of an `ℝ`-divisor is `∑ᵢ dᵢ · deg(Dᵢ)`. -/
private theorem hyperplaneDegree_eq_sum {k : Type} [Field k] {X : Scheme.{0}}
    (sX : X ⟶ Spec (.of k)) [IsSmoothVariety k sX] [IsProper sX] [IsLocallyNoetherian X]
    [IsNormal X] (n : ℕ) (hn : topologicalKrullDim X ≤ n) (H : Divisor X) (E : RDivisor X) :
    RDivisor.hyperplaneDegree sX n hn H E =
      ∑ P ∈ E.support, E P * RDivisor.hyperplaneDegree sX n hn H (Finsupp.single P 1) := by
  conv_lhs => rw [← Finsupp.sum_single E]
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [show Finsupp.single P (E P) = E P • Finsupp.single P (1 : ℝ) by simp, map_smul,
    smul_eq_mul]

/-- If every prime divisor has positive degree, then an effective divisor has degree at least
`E Γ · deg Γ`. -/
private theorem hyperplaneDegree_ge {k : Type} [Field k] {X : Scheme.{0}}
    (sX : X ⟶ Spec (.of k)) [IsSmoothVariety k sX] [IsProper sX] [IsLocallyNoetherian X]
    [IsNormal X] (n : ℕ) (hn : topologicalKrullDim X ≤ n) (H : Divisor X)
    (hpos : ∀ P : PrimeDivisor X, 0 < RDivisor.hyperplaneDegree sX n hn H (Finsupp.single P 1))
    (Γ : PrimeDivisor X) {E : RDivisor X} (hE : 0 ≤ E) :
    E Γ * RDivisor.hyperplaneDegree sX n hn H (Finsupp.single Γ 1) ≤
      RDivisor.hyperplaneDegree sX n hn H E := by
  classical
  have hE' : ∀ P, 0 ≤ E P := fun P => by simpa using hE P
  rw [hyperplaneDegree_eq_sum sX n hn H E]
  by_cases hΓ : Γ ∈ E.support
  · exact Finset.single_le_sum
      (f := fun P => E P * RDivisor.hyperplaneDegree sX n hn H (Finsupp.single P 1))
      (fun P _ => mul_nonneg (hE' P) (hpos P).le) hΓ
  · have h0 : E Γ = 0 := by simpa using hΓ
    rw [h0, zero_mul]
    exact Finset.sum_nonneg fun P _ => mul_nonneg (hE' P) (hpos P).le

/-- **The numerical order along a prime divisor is finite.** Let `X` be a smooth projective
variety over `ℂ` with structure morphism `sX`, `D` a pseudo-effective `ℝ`-divisor on `X` and `Γ`
a prime divisor of `X`. Then `σ_Γ(D) < +∞`. -/
@[mmp "lem_nak_sigma_finite"]
public theorem sigma_ofPrimeDivisor_lt_top {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    (hX : IsNormalVariety ℂ sX) {D : RDivisor X} (hD : D.IsPseudoEffectiveOver sX)
    (Γ : PrimeDivisor X) :
    (ofPrimeDivisor ℂ hX Γ).sigma D < ⊤ := by
  classical
  haveI hproj : IsProper sX := hD.1.isProper
  obtain ⟨N, ι, H, -, -, hHamp, -⟩ :=
    Flips.exists_isRelativelyAmpleCartier_divisorialSheaf_iso_pullback_twistOne sX hD.1
  have hA : Flips.IsRelativelyAmple sX (Divisor.toRDivisor H) :=
    ⟨1, fun _ => 1, fun _ => H, le_rfl, fun _ => one_pos, fun _ => hHamp, by simp⟩
  have hbig : ∀ ε : ℝ, 0 < ε → (D + ε • Divisor.toRDivisor H).IsBigOver sX :=
    fun ε hε => hD.2 _ hA ε hε
  obtain ⟨-, -, a, b, ha, -⟩ := hbig 1 one_pos
  have hpos : ∀ P : PrimeDivisor X,
      0 < RDivisor.hyperplaneDegree sX a ha.le H (Finsupp.single P 1) :=
    fun P => RDivisor.hyperplaneDegree_single_pos sX a ha hHamp P
  have hbound : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (ofPrimeDivisor ℂ hX Γ).asymptoticOrder (D + ε • Divisor.toRDivisor H) ≤
        ENNReal.ofReal ((RDivisor.hyperplaneDegree sX a ha.le H D +
          |RDivisor.hyperplaneDegree sX a ha.le H (Divisor.toRDivisor H)|) /
          RDivisor.hyperplaneDegree sX a ha.le H (Finsupp.single Γ 1)) := by
    intro ε hε hε1
    have hfin := asymptoticOrder_lt_top_of_isBigOver (ofPrimeDivisor ℂ hX Γ) (hbig ε hε)
    obtain ⟨D', hlt⟩ := iInf_lt_iff.mp hfin
    obtain ⟨hD', -⟩ := iInf_lt_iff.mp hlt
    refine (asymptoticOrder_ofPrimeDivisor_le_coeff hX Γ hD').trans
      (ENNReal.ofReal_le_ofReal ?_)
    obtain ⟨hnn, k, q, φ, hq⟩ := hD'
    have hrl : D'.RLinearlyEquivalent (D + ε • Divisor.toRDivisor H) :=
      ⟨k, fun i => (q i : ℝ), φ, hq⟩
    have h2 := RDivisor.RLinearlyEquivalent.hyperplaneDegree_eq sX a ha.le H hrl
    rw [map_add, map_smul, smul_eq_mul] at h2
    have h3 := hyperplaneDegree_ge sX a ha.le H hpos Γ hnn
    rw [le_div_iff₀ (hpos Γ)]
    have h4 := le_abs_self (RDivisor.hyperplaneDegree sX a ha.le H (Divisor.toRDivisor H))
    have h5 := abs_nonneg (RDivisor.hyperplaneDegree sX a ha.le H (Divisor.toRDivisor H))
    have h6 : ε * RDivisor.hyperplaneDegree sX a ha.le H (Divisor.toRDivisor H) ≤
        |RDivisor.hyperplaneDegree sX a ha.le H (Divisor.toRDivisor H)| := by
      nlinarith [mul_nonneg hε.le (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 hε1) h5]
    have h7 : D' Γ = D'.coeff Γ := rfl
    rw [← h7]
    linarith
  have hlim := tendsto_asymptoticOrder_add_smul hD.1 (ofPrimeDivisor ℂ hX Γ) D hA
  have hle : (ofPrimeDivisor ℂ hX Γ).sigma D ≤
      ENNReal.ofReal ((RDivisor.hyperplaneDegree sX a ha.le H D +
          |RDivisor.hyperplaneDegree sX a ha.le H (Divisor.toRDivisor H)|) /
          RDivisor.hyperplaneDegree sX a ha.le H (Finsupp.single Γ 1)) :=
    le_of_tendsto hlim (by
      filter_upwards [Ioc_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with ε hε
      using hbound ε hε.1 hε.2)
  exact hle.trans_lt ENNReal.ofReal_lt_top

end MMP.Mori.DivisorOver
