module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Positivity.Ample.SemiampleOver
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalenceOver
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleNumericalInvariance
public import MMP.AlgebraicGeometry.MMP.MinimalModel.BigBoundaryToAmple
public import MMP.AlgebraicGeometry.Intersection.LinearEquivalenceNumerical
public import MMP.AlgebraicGeometry.Singularities.KltSmallerBoundary
public import MMP.AlgebraicGeometry.Positivity.Big.AmplePlusEffectiveBigOver
public import MMP.AlgebraicGeometry.MMP.BasepointFree.KltRealSemiample
public import MMP.AlgebraicGeometry.MMP.Flip.FlippedCurveDiscrepancy
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyCanonicalChoice
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleOperations
public import MMP.AlgebraicGeometry.Divisor.LinearlyTrivialOver

/-!
# Nef adjoint divisors with a big boundary are semiample

Let `π : X ⟶ U` be a morphism of normal complex projective varieties and `(X, Δ)` a Kawamata log
terminal pair such that `Δ` is big over `U` and `K_X + Δ` is nef over `U`. Then `K_X + Δ` is
semiample over `U`.

The bigness of `Δ` lets one trade it, up to `ℝ`-linear equivalence over `U`, for a klt boundary
`A' + B'` with `A'` an effective `π`-ample `ℚ`-Cartier `ℚ`-divisor and `B' ≥ 0`. Then `(X, B')` is
klt, `K_X + Δ - (K_X + B')` is `ℝ`-linearly equivalent over `U` to `A'`, hence `π`-ample, nef and
big over `U`, and the basepoint-free theorem `Flips.IsKawamataLogTerminal.isSemiampleOver` applies
to `K_X + Δ`.

## Main results

* `Flips.IsKawamataLogTerminal.isSemiampleOver_of_isBigOver`: if `(X, Δ)` is klt, `Δ` is big over
  `U` and `K_X + Δ` is nef over `U`, then `K_X + Δ` is semiample over `U`.

## Implementation notes

The varieties are over `ℂ`, in universe `0`: `X` and `U` are projective varieties through their
structure morphisms `sX` and `sU`, both are normal, and `π` is a morphism over `ℂ`, that is
`π ≫ sU = sX`. The projectivity of `π` follows and is not a hypothesis. The canonical divisor `K`
of dimension `n` is an explicit datum of the klt pair, and the adjoint divisor is `K + Δ` as an
`ℝ`-divisor. Nefness over `U` is `Flips.IsRelativelyNef`, bigness over `U` is
`Mori.RDivisor.IsBigOver` and semiampleness over `U` is `Mori.RDivisor.IsSemiampleOver`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, Corollary 3.9.2][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-- **Nef adjoints with a big boundary are semiample.** Let `π : X ⟶ U` be a morphism of normal
complex projective varieties and `(X, Δ)` a klt pair, with canonical divisor `K`, such that `Δ`
is big over `U` and `K + Δ` is nef over `U`. Then `K + Δ` is semiample over `U`. -/
@[mmp "thm_bcv_base"]
public theorem IsKawamataLogTerminal.isSemiampleOver_of_isBigOver
    {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] [IsNormal U] (hX : Mori.IsProjectiveVariety ℂ sX)
    (hU : Mori.IsProjectiveVariety ℂ sU) {π : X ⟶ U} (hπ : π ≫ sU = sX)
    {n : ℕ} {K : Divisor X} {Δ : RDivisor X} (hΔ : IsKawamataLogTerminal sX n K Δ)
    (hbig : Δ.IsBigOver π) (hnef : IsRelativelyNef ℂ sX π (Divisor.toRDivisor K + Δ)) :
    (Divisor.toRDivisor K + Δ).IsSemiampleOver π := by
  classical
  haveI : IsDominant π := hbig.2.1
  have hlc : IsLogCanonical sX n K (Δ + 0) := by
    rw [add_zero]
    exact ⟨hΔ.1, hΔ.2.1, hΔ.2.2.1, fun F hF a ha => by
      have := hΔ.2.2.2 F hF (1 + a) ⟨a, ha, rfl⟩
      linarith⟩
  have hΔ0 : 0 ≤ Δ := Finsupp.le_def.2 fun P => (hΔ.1.isBoundary P).1
  have hZ : ∀ Z : Set X, MMP.BCHM.IsNonKltCentre sX (Δ + 0) Z →
      ¬ Z ⊆ (RDivisor.augmentedBaseLocusOver π Δ : Set X) := by
    intro Z hZ
    exfalso
    obtain ⟨-, F, n', K', b, -, hb, hb0⟩ := hZ
    rw [add_zero] at hb
    have hb' := MMP.Flips.IsLogDiscrepancy.of_isCanonicalDivisor
      hΔ.2.1 hΔ.2.2.1 hb
    exact absurd (hΔ.2.2.2 F.valuation
      (MMP.Flips.ProperDivisorOver.hasNonemptyCenter F) b hb')
      (not_lt.2 hb0)
  obtain ⟨A', B', hA'e, hA'q, hA'amp, hB'0, hklt', hrle⟩ :=
    IsLogCanonical.exists_isKawamataLogTerminal_add_rLinearlyEquivalentOver hX hU hπ hlc hΔ0
      hbig (le_refl (0 : RDivisor X)) hZ hΔ
  have hA'0 : 0 ≤ QDivisor.toRDivisor A' := by
    have h0 := DivisorWithCoeffs.isEffective_iff_nonneg.1 hA'e
    intro P
    have h1 : (0 : ℝ) ≤ ((A' P : ℚ) : ℝ) := by exact_mod_cast h0 P
    exact h1
  have hCart : IsCartierCombination (Divisor.toRDivisor K + B') := by
    have h1 := isCartierCombination_sub hklt'.2.2.1 hA'amp.isCartierCombination
    have e : Divisor.toRDivisor K + B' =
        Divisor.toRDivisor K + (QDivisor.toRDivisor A' + B') - QDivisor.toRDivisor A' := by
      abel
    rw [e]
    exact h1
  have hkltB : IsKawamataLogTerminal sX n K B' :=
    IsKawamataLogTerminal.of_le hklt' hB'0 (by
      intro P
      have := hA'0 P
      simp only [Finsupp.add_apply]
      have h2 : (0 : ℝ) ≤ (QDivisor.toRDivisor A') P := this
      linarith) hCart
  set E : RDivisor X := Divisor.toRDivisor K + Δ - (Divisor.toRDivisor K + B') with hEdef
  have hrleE : RDivisor.RLinearlyEquivalentOver π E (QDivisor.toRDivisor A') := by
    obtain ⟨k, l, r, φ, s, L, hL, e⟩ := hrle
    refine ⟨k, l, -r, φ, -s, L, hL, ?_⟩
    have e1 : E - QDivisor.toRDivisor A' =
        -((Divisor.toRDivisor K + (QDivisor.toRDivisor A' + B')) -
          (Divisor.toRDivisor K + (Δ + 0))) := by
      rw [hEdef]; abel
    rw [e1, e]
    simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
    abel
  have hUv : Mori.IsVariety ℂ sU := hU.toIsVariety
  have hXv : Mori.IsVariety ℂ sX := hX.toIsVariety
  have hnum := RDivisor.RLinearlyEquivalentOver.isWeilNumericallyEquivalentOver
    (k := ℂ) (sX := sX) hrleE
  have hEamp : IsRelativelyAmple π E :=
    IsRelativelyAmple.of_isWeilNumericallyEquivalentOver hX hU hπ hA'amp hnum
  haveI : QuasiCompact sX := inferInstance
  have hEnef : IsRelativelyNef ℂ sX π E := IsRelativelyAmple.isRelativelyNef sX hEamp
  have hEbig : RDivisor.IsBigOver π E :=
    RDivisor.isBigOver_of_rLinearlyEquivalentOver_add hUv π hbig.1 hA'amp (le_refl 0)
      (by rw [add_zero]; exact hrleE)
  have hπ' : IsProjectiveSetting ℂ sX sU π :=
    ⟨inferInstance, inferInstance, hX, hU, hπ⟩
  refine IsKawamataLogTerminal.isSemiampleOver hπ' hkltB hnef (a := 1) one_pos ?_ ?_
  · rw [one_smul]; exact hEnef
  · rw [one_smul]; exact hEbig

end MMP.Flips
