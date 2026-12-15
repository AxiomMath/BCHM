module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrder
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.Topology.VeryGeneral
public import MMP.AlgebraicGeometry.Positivity.BaseLocus.StableBaseLocus
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RealOver
public import MMP.AlgebraicGeometry.Divisor.LinearEquivalence.QLinearEquivalence
public import MMP.AlgebraicGeometry.Positivity.Big.KodairaLemma
public import MMP.AlgebraicGeometry.Positivity.AmpleHyperplaneDivisor
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrderOffBaseLocus
public import MMP.AlgebraicGeometry.Divisor.LinearEquivalence.RLinearEquivalenceOverPoint

/-!
# The numerical order vanishes at a very general point

Let `X` be a smooth projective variety over `ℂ` and `D` a pseudo-effective `ℝ`-divisor on `X`.
At a very general closed point `x ∈ X`, Nakayama's numerical order `σ_E(D)` vanishes for every
divisor `E` over `X` whose center contains `x`.

For an ample `ℝ`-divisor `A`, each `D + (1/m) A` is big, so its stable base locus
`𝐁(D + (1/m) A)` is a proper closed subset of `X`. A closed point `x` outside all of these
countably many sets has the property: if `x ∈ Center_X(E)` then `Center_X(E) ⊄ 𝐁(D + (1/m) A)`
for every `m ≥ 1`, whence `σ_E(D) = 0`.

## Main results

* `Mori.RDivisor.IsPseudoEffectiveOver.isVeryGeneral_sigma_eq_zero`: for `D` pseudo-effective,
  the property "`σ_E(D) = 0` for every divisor `E` over `X` with `x ∈ Center_X(E)`" holds at a
  very general point `x` of `X`.

## Implementation notes

Varieties are over `ℂ`, so `X` lives in `Scheme.{0}` with structure morphism `sX : X ⟶ Spec ℂ`;
smoothness is `AlgebraicGeometry.IsSmoothVariety ℂ sX`, and pseudo-effectivity is
`Mori.RDivisor.IsPseudoEffectiveOver` along `sX`, which contains the projectivity of `sX`. "At a
very general point" is `IsVeryGeneral` of the set of points with the property.

The divisors over `X` range over `Mori.DivisorOver`, where `f : Y ⟶ X` need not be proper, with
center the closure of `f(E)`. This contains the divisors with proper `f`
(`Flips.ProperDivisorOver.toDivisorOver`), whose center `f(E)` is the same set
(`Flips.ProperDivisorOver.center_eq_toDivisorOver_center`), so the statement covers them.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.3
* [N. Nakayama, *Zariski-decomposition and abundance*][Nakayama2004], III.1
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RDivisor.IsPseudoEffectiveOver

/-- The generic point of an integral scheme is not the generic point of a prime divisor. -/
private theorem genericPoint_ne_genericPoint_aux {X : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] [IsIntegral X] (P : PrimeDivisor X) : P.genericPoint ≠ genericPoint X := by
  intro h
  have h1 : Order.coheight P.genericPoint = 1 :=
    AlgebraicGeometry.PrimeDivisor.coheight_genericPoint P
  rw [h] at h1
  have : Order.coheight (genericPoint X) = 0 := by
    rw [Order.coheight_eq_zero]
    intro y _
    exact (genericPoint_spec X).specializes (Set.mem_univ y)
  rw [this] at h1
  exact zero_ne_one h1

/-- The generic point is not in the support of an `ℝ`-divisor. -/
private theorem genericPoint_notMem_supp {X : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] [IsIntegral X] [CompactSpace X] (C : RDivisor X) :
    genericPoint X ∉ (DivisorWithCoeffs.supp C : Set X) := by
  intro h
  obtain ⟨E, -, hPE⟩ := DivisorWithCoeffs.mem_supp_iff.mp h
  have hspec : E.genericPoint ⤳ genericPoint X := by
    rw [specializes_iff_mem_closure, ← AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact hPE
  exact genericPoint_ne_genericPoint_aux E
    (hspec.antisymm ((genericPoint_spec X).specializes (Set.mem_univ _))).eq

/-- **`σ` vanishes at a very general point.** Let `X` be a smooth projective variety over `ℂ`
and `D` a pseudo-effective `ℝ`-divisor on `X`. Then at a very general closed point `x ∈ X`,
`σ_E(D) = 0` for every divisor `E` over `X` with `x ∈ Center_X(E)`. -/
@[mmp "lem_bpr_very_general_sigma"]
public theorem isVeryGeneral_sigma_eq_zero {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {D : RDivisor X} (hD : D.IsPseudoEffectiveOver sX) :
    IsVeryGeneral
      {x : X | ∀ E : DivisorOver ℂ sX, x ∈ (E.center : Set X) → E.sigma D = 0} := by
  have hXv : IsVariety ℂ sX := inferInstance
  haveI : IsIntegral X := hXv.toIsIntegral
  obtain ⟨N, ι, H, -, -, hH, -⟩ :=
    MMP.Flips.exists_isRelativelyAmpleCartier_divisorialSheaf_iso_pullback_twistOne sX hD.1
  have hA : MMP.Flips.IsRelativelyAmple sX (Divisor.toRDivisor H) :=
    ⟨1, fun _ => 1, fun _ => H, le_rfl, fun _ => one_pos, fun _ => hH, by simp⟩
  have hne : ∀ m : ℕ, ((stableBaseLocusOver sX
      (D + (1 / ((m + 1 : ℕ) : ℝ)) • Divisor.toRDivisor H) : Set X)) ≠ Set.univ := by
    intro m hm
    have hpos : (0 : ℝ) < 1 / ((m + 1 : ℕ) : ℝ) := by positivity
    obtain ⟨m', hm', H', hH'0, -, E', hE'0, k, q, φ, hk⟩ :=
      (hD.2 _ hA _ hpos).exists_qLinearlyEquivalent_inv_smul_add_nonneg
    have hH'R : 0 ≤ Divisor.toRDivisor H' := fun P => by
      have h1 : (0 : ℝ) ≤ (H'.coeff P : ℝ) := by exact_mod_cast hH'0 P
      change (0 : ℝ) ≤ (Divisor.toRDivisor H').coeff P
      rw [Divisor.coeff_toRDivisor]
      exact h1
    have hC0 : 0 ≤ ((m' : ℝ)⁻¹ • Divisor.toRDivisor H' + E') :=
      add_nonneg (smul_nonneg (by positivity) hH'R) hE'0
    have hmem : ((m' : ℝ)⁻¹ • Divisor.toRDivisor H' + E') ∈
        realLinearSystemOver sX (D + (1 / ((m + 1 : ℕ) : ℝ)) • Divisor.toRDivisor H) := by
      refine ⟨hC0, ?_⟩
      refine (rLinearlyEquivalentOver_iff_rLinearlyEquivalent sX _ _).2
        ⟨k, fun i => -(q i : ℝ), φ, ?_⟩
      rw [← neg_sub, hk, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [neg_smul]
    have hle : stableBaseLocusOver sX (D + (1 / ((m + 1 : ℕ) : ℝ)) • Divisor.toRDivisor H) ≤
        DivisorWithCoeffs.supp ((m' : ℝ)⁻¹ • Divisor.toRDivisor H' + E') :=
      iInf₂_le _ hmem
    have hη : genericPoint X ∈ (stableBaseLocusOver sX
        (D + (1 / ((m + 1 : ℕ) : ℝ)) • Divisor.toRDivisor H) : Set X) := by
      rw [hm]; exact Set.mem_univ _
    exact genericPoint_notMem_supp _ (hle hη)
  refine ⟨fun m => (stableBaseLocusOver sX
      (D + (1 / ((m + 1 : ℕ) : ℝ)) • Divisor.toRDivisor H) : Set X),
    fun m => ⟨(TopologicalSpace.Closeds.isClosed _), hne m⟩, ?_⟩
  rintro x ⟨-, hx⟩ E hE
  rw [Set.mem_iUnion] at hx
  push Not at hx
  refine DivisorOver.sigma_eq_zero_of_not_center_subset_stableBaseLocusOver E hD hA fun m hm hsub => ?_
  apply hx (m - 1)
  have := hsub hE
  have hcast : ((m - 1 + 1 : ℕ) : ℝ) = (m : ℝ) := by
    rw [Nat.sub_add_cancel hm]
  rw [hcast]
  exact this

end MMP.Mori.RDivisor.IsPseudoEffectiveOver

end
