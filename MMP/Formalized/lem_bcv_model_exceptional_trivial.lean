module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Morphisms.Birational.Transform
public import MMP.AlgebraicGeometry.Divisor.Negativity.NegativityLemma
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforward
public import MMP.AlgebraicGeometry.Singularities.DivisorOver
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.Combinatorics.WeightedGraph.ChainDeterminant
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContraction

/-!
# Exceptional numerically trivial divisors vanish

For a proper birational morphism `q : W ⟶ Y` of normal varieties over a field `k`, an `ℝ`-Cartier
divisor `N` on `W` which is numerically `q`-trivial and has push-forward `q_* N = 0` is zero. As
`N · C = 0` for every curve `C` contracted by `q`, the divisors `N` and `-N` are `q`-nef with
push-forward `0`, and `isEffective_of_isNumericallyEquivalentOver_pullback` shows that `N` and
`-N` are effective.

## Main results

* `IsNumericallyTrivialOver.eq_zero_of_transformDivisor_eq_zero`: a numerically `q`-trivial
  `ℝ`-Cartier divisor with vanishing push-forward is zero.

## Implementation notes

Numerical `q`-triviality `IsNumericallyTrivialOver` contains the `ℝ`-Cartier hypothesis on `N`. The
push-forward `q_* N` is the birational transform `RationalMap.transformDivisor` along the rational
map induced by `q`.

[BCHM] works with projective morphisms of varieties over `ℂ`. Here `q` is only assumed proper and
the base field `k` is arbitrary, as in `isEffective_of_isNumericallyEquivalentOver_pullback`.

## References

* [C. Birkar, P. Cascini, C. Hacon and J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
* [J. Kollár et al., *Flips and abundance for algebraic threefolds*][KollarFlips], 2.19
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-- A prime divisor `E` of `W` that is not exceptional over `Y` lies over a prime divisor `P` of
`Y`, `q` is a local isomorphism at its generic point, and the coefficient of `P` in a push-forward
`q_* D` is the coefficient of `E` in `D`. -/
private theorem exists_transformDivisor_apply_eq_of_not_isExceptionalPrimeDivisor
    {k : Type u} [Field k] {W Y : Scheme.{u}} [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W]
    [IsLocallyNoetherian Y] [IsNormal Y] {sY : Y ⟶ Spec (.of k)} (hY : IsNormalVariety k sY)
    (q : W ⟶ Y) (hW : IsNormalVariety k (q ≫ sY)) [IsProper q] (hqb : IsBirationalMorphism q)
    (E : MMP.Mori.PrimeDivisor W) (hE : ¬ IsExceptionalPrimeDivisor sY q E) :
    ∃ P : MMP.Mori.PrimeDivisor Y, q E.genericPoint = P.genericPoint ∧
      IsIso (q.stalkMap E.genericPoint) ∧
      ∀ D : RDivisor W, MMP.Mori.RationalMap.transformDivisor q.toRationalMap D P = D E := by
  haveI : IsIntegral Y := hY.1.toIsIntegral
  haveI : LocallyOfFiniteType sY := hY.1.toLocallyOfFiniteType
  haveI : IsSeparated sY := hY.1.toIsSeparated
  haveI : IsSeparated q := IsSeparated.of_comp q sY
  haveI : IsDominant q := hqb.isDominant
  set DE : ProperDivisorOver k sY := ProperDivisorOver.mk ⟨W, q, hW, hqb, E⟩ inferInstance
  have hnot : ¬ DE.IsExceptional := fun h => hE ⟨hW, hqb, inferInstance, h⟩
  have hc : ¬ 2 ≤ codimension DE.toDivisorOver.center := by
    intro h2
    refine hnot ?_
    rw [MMP.Positivity.DivisorOver.codimension_center] at h2
    unfold ProperDivisorOver.IsExceptional
    rw [ProperDivisorOver.center_eq_toDivisorOver_center,
      DivisorOver.center_eq_closure_genericPoint]
    have hd := MMP.Flips.topologicalKrullDim_closure_singleton_add_coheight sY
      (DE.toDivisorOver.f DE.toDivisorOver.E.genericPoint)
    rw [← hd]
    gcongr
    rw [← WithBot.coe_ofNat]
    exact WithBot.coe_le_coe.mpr h2
  rw [MMP.Positivity.DivisorOver.two_le_codimension_center_iff hY] at hc
  simp only [not_forall, not_not] at hc
  obtain ⟨P, hv⟩ := hc
  have hEP : q E.genericPoint = P.genericPoint :=
    MMP.Positivity.DivisorOver.map_genericPoint_eq_of_valuation_eq hY.1 hv
  obtain ⟨E', hE'P, hiso', htr⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply hY hW hqb P
  have hbij := hqb.functionFieldMap_bijective
  have := P.isDiscreteValuationRing_localRing
  have : ValuationRing (Y.presheaf.stalk (q E.genericPoint)) := by rw [hEP]; infer_instance
  have : ValuationRing (Y.presheaf.stalk (q E'.genericPoint)) := by rw [hE'P]; infer_instance
  have hiso := MMP.Positivity.isIso_stalkMap_of_valuationRing q hbij E.genericPoint
  have hEE' : E'.genericPoint = E.genericPoint :=
    MMP.Positivity.eq_of_isIso_stalkMap q hbij (hEP.trans hE'P.symm)
  have hEE : E' = E := AlgebraicGeometry.PrimeDivisor.genericPoint_injective hEE'
  subst hEE
  exact ⟨P, hEP, hiso, htr⟩

/-- A combination of Cartier divisors given as a sum of `toRDivisor`s is `ℝ`-Cartier. -/
private theorem isCartierCombination_of_eq_sum {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    [IsNormal Y] {D : RDivisor Y} {m : ℕ} (r : Fin m → ℝ) (L : Fin m → Divisor Y)
    (hL : ∀ j, (L j).IsCartier) (hD : D = ∑ j, r j • Divisor.toRDivisor (L j)) :
    IsCartierCombination D :=
  ⟨m, r, L, hL, by simpa only [MMP.Flips.toRDivisor_eq_mapCoeffs] using hD⟩

/-- A numerically `q`-trivial divisor and its negative are both `q`-nef. -/
private theorem isRelativelyNef_and_neg_of_isNumericallyTrivialOver {k : Type u} [Field k]
    {W Y : Scheme.{u}} [IsLocallyNoetherian W] [IsNormal W] {sW : W ⟶ Spec (.of k)}
    [QuasiCompact sW] {q : W ⟶ Y} {N : RDivisor W} (hN : IsNumericallyTrivialOver k sW q N) :
    IsRelativelyNef k sW q N ∧ IsRelativelyNef k sW q (-N) := by
  obtain ⟨⟨m, r, L, hL, hD⟩, -, h⟩ := hN
  have hD' : N = ∑ j, r j • Divisor.toRDivisor (L j) := by
    simpa only [MMP.Flips.toRDivisor_eq_mapCoeffs] using hD
  have hz : ∀ C : ProperCurve sW,
      IsRIntersectionNumber k sW (0 : RDivisor W) Fin.elim0 Fin.elim0 C 0 := fun C =>
    ⟨fun j => j.elim0, Fin.elim0, by simp, fun j => j.elim0, by simp⟩
  have h0 : ∀ C : ProperCurve sW, C.IsContractedBy q → ∀ {m' : ℕ} (r' : Fin m' → ℝ)
      (L' : Fin m' → Divisor W) (x : ℝ), IsRIntersectionNumber k sW N r' L' C x → x = 0 :=
    fun C hC m' r' L' x hx => h C hC m' r' L' x 0 Fin.elim0 Fin.elim0 0 hx (hz C)
  refine ⟨⟨m, r, L, hL, hD', fun C hC x hx => (h0 C hC r L x hx).ge⟩,
    ⟨m, fun j => -r j, L, hL, ?_, fun C hC x hx => ?_⟩⟩
  · rw [hD']
    simp [Finset.sum_neg_distrib, neg_smul]
  · obtain ⟨hL', d, -, hd, hx⟩ := hx
    have h1 := h0 C hC r L (∑ j, r j * d j) ⟨hL', d, hD', hd, rfl⟩
    have : x = 0 := by
      rw [hx]
      simp [neg_mul, Finset.sum_neg_distrib, h1]
    exact this.ge

/-- **Two-sided negativity.** Let `q : W ⟶ Y` be a proper birational morphism of normal varieties.
An `ℝ`-divisor `F` on `W` with `F` and `-F` both `q`-nef and with vanishing coefficients along the
prime divisors not exceptional over `Y` is zero. -/
private theorem eq_zero_of_isRelativelyNef_of_isRelativelyNef_neg {k : Type u} [Field k]
    {W Y : Scheme.{u}} [IsLocallyNoetherian W] [IsNormal W] [IsLocallyNoetherian Y] [IsNormal Y]
    {sW : W ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} [QuasiCompact sW]
    (hY : IsNormalVariety k sY) (hW : IsNormalVariety k sW) (q : W ⟶ Y) (hqY : q ≫ sY = sW)
    [IsProper q] (hqb : IsBirationalMorphism q) {F : RDivisor W}
    (h₁ : IsRelativelyNef k sW q F) (h₂ : IsRelativelyNef k sW q (-F))
    (hexc : ∀ P : MMP.Mori.PrimeDivisor W, ¬ IsExceptionalPrimeDivisor sY q P → F.coeff P = 0) :
    F = 0 := by
  have h0Y : IsCartierCombination (0 : RDivisor Y) :=
    ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩
  have h0W : IsCartierCombination (0 : RDivisor W) :=
    ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩
  have hpull : IsRCartierPullback q (0 : RDivisor Y) (0 : RDivisor W) :=
    ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp, fun j => j.elim0, by simp⟩
  have hnum : ∀ D : RDivisor W, IsNumericallyEquivalentOver k sW q 0 (-D + D) := fun D => by
    rw [neg_add_cancel]
    exact ⟨h0W, h0W, fun C _ _ r₁ L₁ x₁ _ r₂ L₂ x₂ e₁ e₂ =>
      (IsRIntersectionNumber.eq_and_linear k sW C).1 0 r₁ L₁ r₂ L₂ x₁ x₂ e₁ e₂⟩
  have heff : ∀ D : RDivisor W, IsRelativelyNef k sW q D → IsRelativelyNef k sW q (-D) →
      (∀ P : MMP.Mori.PrimeDivisor W, ¬ IsExceptionalPrimeDivisor sY q P → D.coeff P = 0) →
      D.IsEffective := fun D ⟨_, r, L, hL, hD, _⟩ hnD hexcD =>
    let ⟨_, r', L', hL', hnD', _⟩ := hnD
    isEffective_of_isNumericallyEquivalentOver_pullback k sY sW hY hW q hqY hqb h0Y hpull
      (isCartierCombination_of_eq_sum r' L' hL' hnD') hnD (isCartierCombination_of_eq_sum r L hL hD)
      (fun P hP => (hexcD P hP).ge) (hnum D)
  refine DivisorWithCoeffs.ext' fun P => ?_
  have e₁ := heff F h₁ h₂ hexc P
  have e₂ := heff (-F) h₂ (by rwa [neg_neg]) (fun P hP => by
    rw [DivisorWithCoeffs.coeff_neg, hexc P hP, neg_zero]) P
  rw [DivisorWithCoeffs.coeff_neg] at e₂
  change _ = (0 : ℝ)
  linarith

/-- **An exceptional numerically trivial divisor is zero.** Let `q : W ⟶ Y` be a proper birational
morphism of normal varieties over `k` and `N` an `ℝ`-Cartier divisor on `W` which is numerically
`q`-trivial. If the push-forward `q_* N` vanishes, then `N = 0`. -/
@[mmp "lem_bcv_model_exceptional_trivial"]
public theorem IsNumericallyTrivialOver.eq_zero_of_transformDivisor_eq_zero
    {k : Type u} [Field k] {Y W : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} {sW : W ⟶ Spec (.of k)}
    [QuasiCompact sW] [IsLocallyNoetherian Y] [IsNormal Y] [IsLocallyNoetherian W] [IsNormal W]
    (hY : IsNormalVariety k sY) (hW : IsNormalVariety k sW)
    {q : W ⟶ Y} (hq : q ≫ sY = sW) [IsProper q] (hqb : IsBirationalMorphism q)
    {N : RDivisor W} (hN : IsNumericallyTrivialOver k sW q N)
    (hpush : RationalMap.transformDivisor q.toRationalMap N = 0) :
    N = 0 := by
  haveI : IsIntegral W := hW.1.toIsIntegral
  have hW' : IsNormalVariety k (q ≫ sY) := by rw [hq]; exact hW
  have hexc : ∀ P : MMP.Mori.PrimeDivisor W, ¬ IsExceptionalPrimeDivisor sY q P →
      N.coeff P = 0 := by
    intro P hP
    obtain ⟨Q, -, -, htr⟩ :=
      exists_transformDivisor_apply_eq_of_not_isExceptionalPrimeDivisor hY q hW' hqb P hP
    have h := htr N
    rw [hpush] at h
    rw [DivisorWithCoeffs.coeff_apply]
    exact h.symm
  obtain ⟨h₁, h₂⟩ := isRelativelyNef_and_neg_of_isNumericallyTrivialOver hN
  exact eq_zero_of_isRelativelyNef_of_isRelativelyNef_neg hY hW q hq hqb h₁ h₂ hexc

end MMP.Flips
