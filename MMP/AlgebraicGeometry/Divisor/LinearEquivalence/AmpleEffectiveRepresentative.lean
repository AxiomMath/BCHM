module
public import MMP.AlgebraicGeometry.Positivity.Ample.EffectiveAvoidingPoints
public import MMP.AlgebraicGeometry.Divisor.LinearEquivalence.RLinearEquivalenceOverPoint

/-!
# An ample `ℝ`-divisor is `ℝ`-linearly equivalent to an effective one

Let `X` be a normal projective variety over a field `k` and `H` an ample `ℝ`-Cartier divisor on
`X`. Then there is an effective `ℝ`-divisor `H' ≥ 0` with `H ∼_ℝ H'`. Writing
`H = ∑ⱼ rⱼ Hⱼ` with `rⱼ > 0` and ample Cartier divisors `Hⱼ`, Serre's theorem makes some multiple
`nⱼ Hⱼ` globally generated, so `nⱼ Hⱼ ∼ Gⱼ` with `Gⱼ ≥ 0`, and `H' = ∑ⱼ (rⱼ / nⱼ) Gⱼ`.

## Main results

* `Flips.IsRelativelyAmple.exists_nonneg_rLinearlyEquivalent`: an ample `ℝ`-Cartier divisor
  is `ℝ`-linearly equivalent to an effective `ℝ`-divisor.

## Implementation notes

[BCHM] works over `ℂ`; the argument uses no property of `ℂ`, so the field `k` is arbitrary.
Ampleness of `H` is `Flips.IsRelativelyAmple` along the structure morphism `sX : X ⟶ Spec k`, i.e.
`H` is a positive real combination of ample Cartier divisors. [BCHM] asks `X` to be projective; the
argument only uses the ampleness of `H`, so no projectivity or finite-type condition on `sX` is
imposed. The variety `X` is an irreducible normal scheme, hence integral; local Noetherianity and
quasi-compactness of `X` are instance arguments because `ℝ`-divisors and `∼_ℝ` are stated under
them.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Flips

open MMP.Mori

/-- **An ample divisor is `ℝ`-linearly equivalent to an effective one.** Let `X` be a normal
variety over a field `k` with structure morphism `sX` and `H` an ample `ℝ`-Cartier divisor on
`X`. Then there is an `ℝ`-divisor `H' ≥ 0` with `H ∼_ℝ H'`. -/
@[mmp "lem_bnv_ample_effective"]
public theorem IsRelativelyAmple.exists_nonneg_rLinearlyEquivalent {k : Type u} [Field k]
    {X : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] [IrreducibleSpace X]
    {sX : X ⟶ Spec (.of k)} {H : RDivisor X} (hH : IsRelativelyAmple sX H) :
    ∃ H' : RDivisor X, 0 ≤ H' ∧ H.RLinearlyEquivalent H' := by
  haveI : IsNormal (Spec (.of k)) := isNormal_spec_of_isIntegrallyClosed _
  haveI : IsIntegral X := by
    haveI : ∀ x : X, IsDomain (X.presheaf.stalk x) := IsNormal.stalk_isDomain
    haveI : IsReduced X := isReduced_of_isReduced_stalk X
    exact isIntegral_of_irreducibleSpace_of_isReduced X
  have hU : MMP.Mori.IsQuasiProjectiveVariety k (𝟙 (Spec (CommRingCat.of k))) := by
    rw [MMP.Mori.IsQuasiProjectiveVariety, isQuasiProjectiveVariety_iff]
    refine ⟨?_, isQuasiProjective_of_locallyQuasiFinite_of_isSeparated _⟩
    haveI : IsIntegral (Spec (CommRingCat.of k)) := inferInstance
    haveI : IsSeparated (𝟙 (Spec (CommRingCat.of k))) := inferInstance
    haveI : LocallyOfFiniteType (𝟙 (Spec (CommRingCat.of k))) := inferInstance
    haveI : QuasiCompact (𝟙 (Spec (CommRingCat.of k))) := inferInstance
    exact { }
  obtain ⟨E, hE, hEH, -⟩ :=
    IsRelativelyAmple.exists_nonneg_rLinearlyEquivalentOver_disjoint_supp hU hH
      (Ξ := (∅ : Set X)) Set.finite_empty
  obtain ⟨n, r, φ, h⟩ := (RDivisor.rLinearlyEquivalentOver_iff_rLinearlyEquivalent sX E H).1 hEH
  refine ⟨E, hE, n, fun i => -r i, φ, ?_⟩
  simp only [neg_smul, Finset.sum_neg_distrib, ← h]
  abel

end MMP.Flips
