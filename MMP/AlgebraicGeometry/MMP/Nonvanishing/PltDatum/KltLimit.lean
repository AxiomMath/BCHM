module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.Defs
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModel
public import MMP.AlgebraicGeometry.Singularities.Adjunction.FormIndependentDifferent
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.FamilyAmple
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.ModelPlt
public import MMP.AlgebraicGeometry.Singularities.Adjunction.PltAdjunctionKlt

/-!
# Klt adjunction boundaries on log terminal models of a plt datum

Let `X` be a smooth projective complex variety of dimension `n + 1` with canonical divisor `K`, let
`S` be a prime divisor of `X`, `B` an effective `ℝ`-divisor and `A₀` an ample `ℚ`-divisor, and let
`D` be a plt datum for `(X, S, B, A₀)` (`BCHM.NonvanishingPltDatum`), which provides ample
`ℚ`-divisors `H` and `A` on `X` and a real number `α > 0`. Let `B'` be an `ℝ`-divisor supported on
the components of `B` and `t` a real number with `‖B' - B‖ < α t`, where `‖·‖` is the maximum of
the absolute values of the coefficients (`DivisorWithCoeffs.supNorm`). Let `ψ : X ⤏ Z` be a log
terminal model of `K + S + A + B' + t H`, and suppose that `T = ψ_* S` is a normal prime divisor of
`Z`. Then the different `Diff_T(ψ_*(A + B))` is a Kawamata log terminal boundary on `T`.

By `NonvanishingPltDatum.isRelativelyAmple_sub_add_smul` the divisor `B' - B + t H` is ample, so by
`NonvanishingPltDatum.isPurelyLogTerminal_transformDivisor_of_isLogTerminalModel` the pair
`(Z, ψ_*(S + A + B))` is plt with round-down `T`, and adjunction for plt pairs shows that
`(T, Diff_T(ψ_*(A + B)))` is klt.

## Main results

* `BCHM.NonvanishingPltDatum.isKawamataLogTerminal_of_isLogTerminalModel`: the pair
  `(T, Diff_T(ψ_*(A + B)))` is klt.

## Implementation notes

Varieties are complex varieties in `Scheme.{0}` and the log terminal model is over `Spec ℂ`. The
hypotheses on `(B', t)` are `B'.support ⊆ B.support` and `‖B' - B‖ < α t`; [BCHM] also assumes
`t ≤ 1`, which is not needed. In [BCHM] the result is stated for the log terminal model of a single
pair `(B', t)`; here it is stated for every log terminal model of every such pair.

The divisor `T = ψ_* S` is a prime divisor `T` of `Z` with
`Mori.RationalMap.transformDivisor ψ (Finsupp.single S 1) = Finsupp.single T 1`, carrying its
reduced closed subscheme structure `T.idealSheaf.subscheme`, whose normality is assumed. In [BCHM]
the different is computed with the rational top forms `σ` on `X` and `ρ = Res_S σ` on `S` carried
by the plt datum (`NonvanishingPltDatum.σ`, `NonvanishingPltDatum.ρ`), transported to `Z` and `T`;
since the different does not depend on the choice of forms, it is given here as an `ℝ`-divisor `Θ`
on `T` with `Θ = Diff_T(ψ_*(A + B))` in the sense of `Mori.RDivisor.IsFormIndependentDifferent`.
Kawamata log terminality is asserted for every canonical divisor `K_T` of `T`, of dimension `n`.
The instances on `Z` and on `T` used to speak of pairs on them are read off the quasi-projectivity
of `Z`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5 (the purely log terminal case of non-vanishing)
-/

open CategoryTheory AlgebraicGeometry

attribute [local instance] AlgebraicGeometry.PrimeDivisor.integral

namespace MMP.BCHM.NonvanishingPltDatum

open MMP.Mori MMP.Flips

/-- `toRDivisor` sends a prime divisor with integer coefficient to the same with real
coefficient. -/
private theorem toRDivisor_single_aux {Z : Scheme.{0}} (Q : Mori.PrimeDivisor Z) (r : ℤ) :
    Divisor.toRDivisor (Finsupp.single Q r) = Finsupp.single Q (r : ℝ) := by
  rw [Divisor.toRDivisor]
  rw [DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
  exact Finsupp.mapRange_single

/-- `toRDivisor` is injective. -/
private theorem toRDivisor_injective_aux {X' : Scheme.{0}} {D D' : Divisor X'}
    (h : Divisor.toRDivisor D = Divisor.toRDivisor D') : D = D' := by
  refine Finsupp.ext fun P => ?_
  have h2 : ((D.coeff P : ℤ) : ℝ) = ((D'.coeff P : ℤ) : ℝ) := by
    have := congrArg (fun E : RDivisor X' => E.coeff P) h
    simpa only [Divisor.coeff_toRDivisor] using this
  exact Int.cast_injective h2

/-- The push-forward of divisors commutes with the change of coefficients `ℤ → ℝ`. -/
private theorem transformDivisor_single_toRDivisor {X' Y' : Scheme.{0}} (φ : X'.RationalMap Y')
    (P : Mori.PrimeDivisor X') :
    Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor (Finsupp.single P (1 : ℤ))) =
      Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ (Finsupp.single P (1 : ℤ))) := by
  rw [toRDivisor_single_aux, Mori.RationalMap.transformDivisor_single,
    Mori.RationalMap.transformDivisor_single]
  rcases Mori.RationalMap.transformPrimeDivisor φ P with _ | Q
  · exact (map_zero Divisor.toRDivisor).symm
  · exact (toRDivisor_single_aux Q _).symm

/-- **Klt adjunction boundaries on log terminal models of a plt datum.** Let `D` be a plt datum,
with ample `ℚ`-divisors `H`, `A` and radius `α`, for `(X, S, B, A₀)` on a smooth projective
complex variety `X` of dimension `n + 1` with canonical divisor `K`. Let `B'` be supported on the
components of `B` and `t : ℝ` with `‖B' - B‖ < α t`, let `ψ : X ⤏ Z` be a log terminal model of
`K + S + A + B' + t H`, and suppose `ψ_* S = T` is a normal prime divisor. If
`Θ = Diff_T(ψ_*(A + B))`, then `(T, Θ)` is Kawamata log terminal for every canonical divisor `K_T`
of `T`. -/
@[mmp "lem_bnv_plt_klt_limit"]
public theorem isKawamataLogTerminal_of_isLogTerminalModel {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {n : ℕ} {K : Divisor X} {S : Mori.PrimeDivisor X} {B : RDivisor X}
    {A₀ : QDivisor X} (D : NonvanishingPltDatum sX n K S B A₀) {B' : RDivisor X} {t : ℝ}
    (hB' : B'.support ⊆ B.support) (hB'B : DivisorWithCoeffs.supNorm (B' - B) < D.α * t)
    {Z : Scheme.{0}} [IsLocallyNoetherian Z] [IsNormal Z] {sZ : Z ⟶ Spec (.of ℂ)}
    {ψ : X.RationalMap Z}
    (hψ : RationalMap.IsLogTerminalModel sX sZ sX sZ (n + 1) K
      (Finsupp.single S 1 + D.A.toRDivisor + B' + t • D.H.toRDivisor) ψ)
    {T : Mori.PrimeDivisor Z}
    (hT : Mori.RationalMap.transformDivisor ψ (Finsupp.single S (1 : ℝ)) = Finsupp.single T 1)
    [IsNormal T.idealSheaf.subscheme] {Θ : RDivisor T.idealSheaf.subscheme}
    (hΘ : haveI := hψ.isQuasiProjectiveVariety_target.toIsVariety
      haveI := QuasiCompact.compactSpace_of_compactSpace sZ
      haveI := LocallyOfFiniteType.isLocallyNoetherian T.idealSheaf.subschemeι
      haveI := QuasiCompact.compactSpace_of_compactSpace T.idealSheaf.subschemeι
      RDivisor.IsFormIndependentDifferent sZ T.idealSheaf.subschemeι T n
        (Mori.RationalMap.transformDivisor ψ (D.A.toRDivisor + B)) Θ)
    (K_T : Divisor T.idealSheaf.subscheme)
    (hK_T : haveI := hψ.isQuasiProjectiveVariety_target.toIsVariety
      haveI := QuasiCompact.compactSpace_of_compactSpace sZ
      haveI := LocallyOfFiniteType.isLocallyNoetherian T.idealSheaf.subschemeι
      haveI := QuasiCompact.compactSpace_of_compactSpace T.idealSheaf.subschemeι
      K_T.IsCanonicalDivisor (T.idealSheaf.subschemeι ≫ sZ) n) :
    haveI := hψ.isQuasiProjectiveVariety_target.toIsVariety
    haveI := QuasiCompact.compactSpace_of_compactSpace sZ
    haveI := LocallyOfFiniteType.isLocallyNoetherian T.idealSheaf.subschemeι
    haveI := QuasiCompact.compactSpace_of_compactSpace T.idealSheaf.subschemeι
    IsKawamataLogTerminal (T.idealSheaf.subschemeι ≫ sZ) n K_T Θ := by
  classical
  haveI hZv := hψ.isQuasiProjectiveVariety_target.toIsVariety
  haveI := QuasiCompact.compactSpace_of_compactSpace sZ
  haveI := LocallyOfFiniteType.isLocallyNoetherian T.idealSheaf.subschemeι
  haveI := QuasiCompact.compactSpace_of_compactSpace T.idealSheaf.subschemeι
  have ht : 0 < t := by
    have h0 : 0 ≤ DivisorWithCoeffs.supNorm (B' - B) := NNReal.coe_nonneg _
    have := D.α_pos
    by_contra hcon
    have hcon' : t ≤ 0 := not_lt.mp hcon
    nlinarith
  have hample := D.isRelativelyAmple_sub_add_smul hB' ht hB'B
  have hplt := isPurelyLogTerminal_transformDivisor_of_isLogTerminalModel D hB' hB'B hψ
    (B'' := B) (t'' := 0) subset_rfl
    (by simpa [DivisorWithCoeffs.supNorm] using D.α_pos) le_rfl zero_le_one
    (by simpa using hample)
  rw [zero_smul, add_zero] at hplt
  obtain ⟨hplt, hfloor⟩ := hplt
  haveI hXv : Mori.IsNormalVariety ℂ sX := ⟨inferInstance, inferInstance⟩
  have hnX : topologicalKrullDim X = ((n + 1 : ℕ) : WithBot ℕ∞) :=
    D.isCanonicalDivisor.topologicalKrullDim_eq
  have hnZ : topologicalKrullDim Z = ((n + 1 : ℕ) : WithBot ℕ∞) := by
    obtain ⟨W, p, q, hpq, -⟩ := hψ.isNegative.exists_commonResolution
    haveI := hXv.1
    haveI := hpq.isNormalVariety.1
    have hWq : Mori.IsVariety ℂ (q ≫ sZ) := by
      rw [hpq.comp_eq_comp]; exact hpq.isNormalVariety.1
    haveI := hWq
    have hdW : topologicalKrullDim W = ((n + 1 : ℕ) : WithBot ℕ∞) :=
      (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX (p ≫ sX)
        hpq.isBirationalMorphism_fst).symm.trans hnX
    haveI : Mori.IsVariety ℂ sZ := hZv
    exact (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sZ (q ≫ sZ)
      hpq.isBirationalMorphism_snd).trans hdW
  have hTZ : Mori.RationalMap.transformDivisor ψ (Finsupp.single S (1 : ℤ)) =
      Finsupp.single T 1 := by
    apply toRDivisor_injective_aux
    rw [← transformDivisor_single_toRDivisor, toRDivisor_single_aux, toRDivisor_single_aux]
    simpa using hT
  have hdiff : (Mori.RationalMap.transformDivisor ψ
        (Finsupp.single S 1 + D.A.toRDivisor + B) - Finsupp.single T 1 : RDivisor Z) =
      Mori.RationalMap.transformDivisor ψ (D.A.toRDivisor + B) := by
    rw [← hT, add_assoc, map_add]
    abel
  have hP : Set.range T.idealSheaf.subschemeι.base = (T.support : Set Z) :=
    Scheme.IdealSheafData.range_subschemeι _
  haveI : IsIntegral Z := hZv.toIsIntegral
  haveI : LocallyOfFiniteType sZ := hZv.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (T.idealSheaf.subschemeι ≫ sZ) := inferInstance
  haveI := T.integral
  haveI : IsIntegral T.idealSheaf.subscheme := inferInstance
  refine IsPurelyLogTerminal.isKawamataLogTerminal_of_isFormIndependentDifferent hP hnZ hplt
    (hfloor.trans hTZ) ?_ hK_T
  rw [hdiff]
  exact hΘ

end MMP.BCHM.NonvanishingPltDatum
