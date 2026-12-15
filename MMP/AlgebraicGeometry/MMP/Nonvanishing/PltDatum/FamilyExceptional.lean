module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.Defs
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModel
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.LogTerminalModelExceptional
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.FamilyBig
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.FamilyAmple
public import MMP.AlgebraicGeometry.Positivity.Big.BigPseudoEffective
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrderAmpleDecrease
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrderNumerical
public import MMP.AlgebraicGeometry.Intersection.RLinearEquivalenceNumerical

/-!
# Exceptional divisors of log terminal models of perturbed plt pairs

Let `X` be a smooth projective complex variety of dimension `n + 1` with canonical divisor `K`, let
`S` be a prime divisor, `B` an `ℝ`-divisor and `A₀` a `ℚ`-divisor on `X`, and let `D` be a
`BCHM.NonvanishingPltDatum` for `(X, S, B, A₀)`, with ample divisors `A = D.A` and `H = D.H` and
constant `α = D.α > 0`. Let `t` be a real number and `B'` an `ℝ`-divisor with
`B'.support ⊆ B.support` and `‖B' - B‖ < α t`, where `‖·‖` is `DivisorWithCoeffs.supNorm`, and
let `ψ : X ⤏ Z` be a log terminal model of `K + S + A + B' + t H` to a normal complex variety
`Z`. Then every prime divisor `P` of `X` whose birational transform `ψ_* P`
(`Mori.RationalMap.transformDivisor`) vanishes satisfies `σ_P(K + S + A₀ + B) > 0`, where `σ_P`
is `DivisorOver.sigma`.

The divisor `K + S + A + B' + t H` is big, `ψ` is negative for it onto a `ℚ`-factorial variety with
nef pushforward, so a prime divisor `P` is `ψ`-exceptional exactly when
`σ_P(K + S + A + B' + t H) > 0`. Since `K + S + A + B' + t H` is the sum of `K + S + A + B` and the
ample divisor `B' - B + t H`, and `K + S + A + B` is numerically equivalent to `K + S + A₀ + B`,
one has `σ_P(K + S + A + B' + t H) ≤ σ_P(K + S + A₀ + B)`.

## Main results

* `BCHM.NonvanishingPltDatum.sigma_pos_of_transformDivisor_eq_zero`: every prime divisor
  contracted by a log terminal model of `K + S + A + B' + t H` has `σ_P(K + S + A₀ + B) > 0`.

## Implementation notes

Varieties are complex varieties in `Scheme.{0}`, with structure morphisms to `Spec ℂ`, and the log
terminal model is over `Spec ℂ`. The contracted prime divisors are those `P` with `ψ_* P = 0`, as
in the field `BCHM.NonvanishingPltDatum.exists_iso`. The bound `0 < t` follows from
`‖B' - B‖ < α t`, and no bound `t ≤ 1` is needed.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of log
  general type*][BCHM], §5 (the purely log terminal case of non-vanishing)
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.NonvanishingPltDatum

open MMP.Mori MMP.Flips

/-- Every representative `g` of an inverse of a birational morphism `p` satisfies
`g ≫ p = ι`. -/
private theorem hom_comp_eq_of_isInverse_aux {X W : Scheme.{0}} [IsIntegral W] [IsIntegral X]
    [IsSeparated (X ↘ ⊤_ Scheme)] {p : W ⟶ X} {h : X.RationalMap W}
    (hinv : Mori.RationalMap.IsInverse p.toRationalMap h) (g : X.PartialMap W)
    (hg : g.toRationalMap = h) : g.hom ≫ p = g.domain.ι := by
  have h1 : (g.compHom p).toRationalMap = (Scheme.Hom.toPartialMap (𝟙 X)).toRationalMap := by
    rw [Scheme.RationalMap.compHom_toRationalMap, hg]
    exact hinv.compHom_eq_id
  have h2 := (Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated (S := ⊤_ Scheme)).mp
    (Scheme.PartialMap.toRationalMap_eq_iff.mp h1)
  exact h2.trans (Category.comp_id _)

/-- A prime divisor that a rational map does not send to a prime divisor is exceptional, when the
map factors through a proper birational morphism and a birational morphism. -/
private theorem isExceptional_of_transformPrimeDivisor_eq_none_aux {X Y W : Scheme.{0}}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [IsIntegral W] [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] [IsSeparated (X ↘ ⊤_ Scheme)]
    [IsSeparated (Y ↘ ⊤_ Scheme)]
    {p : W ⟶ X} [IsProper p] [IsDominant p] {q : W ⟶ Y} [IsSeparated q] [IsDominant q]
    (hq : Function.Bijective (functionFieldMap q)) {h : X.RationalMap W}
    (hinv : Mori.RationalMap.IsInverse p.toRationalMap h) {φ : X.RationalMap Y}
    (hcomp : h.compHom q = φ) {G : Mori.PrimeDivisor X}
    (hG : Mori.RationalMap.transformPrimeDivisor φ G = none) :
    Mori.RationalMap.IsExceptional φ G := by
  subst hcomp
  rw [Mori.RationalMap.isExceptional_iff]
  intro _
  have hdom : G.genericPoint ∈ h.domain :=
    MMP.Flips.RationalMap.mem_domain_of_coheight_le_one (𝟙 X) p h
      hinv.compHom_eq_id G.coheight_genericPoint.le
  obtain ⟨g, hgG, hg⟩ := Mori.RationalMap.definedAt_iff.mp hdom
  have hgp := hom_comp_eq_of_isInverse_aux hinv g hg
  have hrep : (g.compHom q).toRationalMap = h.compHom q := by
    rw [Scheme.RationalMap.compHom_toRationalMap, hg]
  rw [MMP.Flips.le_closedsCodimension_iff_le_coheight,
    MMP.Flips.coe_transform_eq_closure_singleton (g.compHom q) hrep G hgG]
  set w := g.hom ⟨G.genericPoint, hgG⟩ with hw
  have hpw : p w = G.genericPoint := by
    change (g.hom ≫ p) ⟨G.genericPoint, hgG⟩ = _
    rw [hgp]; rfl
  set y := q w with hy
  have hy' : (g.compHom q).hom ⟨G.genericPoint, hgG⟩ = y := rfl
  suffices h2 : 2 ≤ Order.coheight y by
    intro x hx
    have hxy : x ≤ y := specializes_iff_mem_closure.mpr hx
    exact h2.trans (Order.coheight_anti hxy)
  by_contra hlt
  push Not at hlt
  have hy1 : Order.coheight y ≤ 1 := by
    by_contra h
    push Not at h
    exact absurd (Order.add_one_le_of_lt h) (by rw [one_add_one_eq_two]; exact not_le.mpr hlt)
  rcases eq_or_ne (Order.coheight y) 0 with h0 | h0
  · have hmax : IsMax y := Order.coheight_eq_zero.mp h0
    have hgen : y = genericPoint Y := by
      have h1 : y ≤ genericPoint Y :=
        specializes_iff_mem_closure.mpr ((genericPoint_spec Y).specializes trivial).mem_closure
      exact (Specializes.antisymm (hmax h1) h1).eq
    have hqW : q (genericPoint W) = genericPoint Y :=
      map_genericPoint_of_isDominant q
    haveI : ValuationRing (Y.presheaf.stalk (q (genericPoint W))) := by
      rw [hqW]; exact inferInstanceAs (ValuationRing Y.functionField)
    haveI : ValuationRing (Y.presheaf.stalk (q w)) := by
      rw [← hy, hgen]; exact inferInstanceAs (ValuationRing Y.functionField)
    haveI := MMP.Positivity.isIso_stalkMap_of_valuationRing q hq (genericPoint W)
    haveI := MMP.Positivity.isIso_stalkMap_of_valuationRing q hq w
    have heq : w = genericPoint W :=
      MMP.Positivity.eq_of_isIso_stalkMap q hq (by rw [hqW, ← hy, hgen])
    have h1 := G.coheight_genericPoint
    rw [← hpw, heq, map_genericPoint_of_isDominant p] at h1
    have h0X : Order.coheight (genericPoint X) = 0 :=
      Order.coheight_eq_zero.mpr fun z _ =>
        specializes_iff_mem_closure.mpr ((genericPoint_spec X).specializes trivial).mem_closure
    rw [h0X] at h1
    exact zero_ne_one h1
  · have h1 : Order.coheight y = 1 := le_antisymm hy1 (Order.one_le_iff_ne_zero.mpr h0)
    have hF := AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne y h1
    rw [MMP.Flips.transformPrimeDivisor_eq_some_of_genericPoint_eq (g.compHom q) hrep hgG
      (E := AlgebraicGeometry.PrimeDivisor.ofCoheightOne y h1) (hF.trans hy'.symm)] at hG
    exact Option.some_ne_none _ hG

/-- A prime divisor with zero birational transform under a negative contraction is exceptional. -/
private theorem isExceptional_of_transformDivisor_single_eq_zero_aux {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {sY : Y ⟶ Spec (.of ℂ)} [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y]
    (hY : Fourfold.IsQFactorial sY) {D : RDivisor X} {φ : X.RationalMap Y}
    (hφ : MMP.BCHM.RationalMap.IsNegative sX sY sX sY φ D) (P : Mori.PrimeDivisor X)
    (hP : Mori.RationalMap.transformDivisor φ (Finsupp.single P (1 : ℝ)) = 0) :
    Mori.RationalMap.IsExceptional φ P := by
  classical
  obtain ⟨W, p, q, hpq, hWlN, hWN, -⟩ := hφ.exists_commonResolution
  haveI := hWlN
  haveI := hWN
  have hXv : IsNormalVariety ℂ sX := ⟨inferInstance, inferInstance⟩
  have hYv : IsNormalVariety ℂ sY := hY.1
  have hWp : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  haveI : IsIntegral X := hXv.1.toIsIntegral
  haveI : IsIntegral Y := hYv.1.toIsIntegral
  haveI : IsIntegral W := hWp.1.toIsIntegral
  have hqb : IsBirationalMorphism q := hpq.isBirationalMorphism_snd
  have hpb : IsBirationalMorphism p := hpq.isBirationalMorphism_fst
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  haveI : IsDominant p := hpb.isDominant
  haveI : IsDominant q := hqb.isDominant
  have hsep : ∀ {Z : Scheme.{0}} {s : Z ⟶ Spec (.of ℂ)}, IsNormalVariety ℂ s →
      IsSeparated (Z ↘ ⊤_ Scheme) := fun {Z s} hZ => by
    have := hZ.1
    rw [show (Z ↘ ⊤_ Scheme) = s ≫ (Spec (.of ℂ) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  haveI : IsSeparated (X ↘ ⊤_ Scheme) := hsep hXv
  haveI : IsSeparated (Y ↘ ⊤_ Scheme) := hsep hYv
  have hss : q ≫ sY = p ≫ sX := hpq.comp_eq_comp
  have hWq : IsNormalVariety ℂ (q ≫ sY) := by rw [hss]; exact hWp
  haveI : IsSeparated q := IsSeparated.of_comp q (Y ↘ ⊤_ Scheme)
  have hφP : Mori.RationalMap.transformPrimeDivisor φ P = none := by
    rcases hφP : Mori.RationalMap.transformPrimeDivisor φ P with _ | Q
    · rfl
    · rw [Mori.RationalMap.transformDivisor_single_of_eq_some hφP] at hP
      exact absurd hP (Finsupp.single_ne_zero.mpr one_ne_zero)
  obtain ⟨h, hinv, hcomp⟩ := hpq.exists_isInverse_compHom
  exact isExceptional_of_transformPrimeDivisor_eq_none_aux hqb.functionFieldMap_bijective hinv
    hcomp hφP

/-- Let `D` be a `NonvanishingPltDatum` for `(X, S, B, A₀)` on a smooth projective complex variety
`X` of dimension `n + 1` with canonical divisor `K`, with `A = D.A`, `H = D.H` and `α = D.α`. If
`B'` is supported on the components of `B`, `‖B' - B‖ < α t`, and `ψ : X ⤏ Z` is a log terminal
model of `K + S + A + B' + t H`, then every prime divisor `P` with `ψ_* P = 0` has
`σ_P(K + S + A₀ + B) > 0`. -/
@[mmp "lem_bnv_plt_family_exceptional"]
public theorem sigma_pos_of_transformDivisor_eq_zero {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {n : ℕ} {K : Divisor X} {S : Mori.PrimeDivisor X} {B : RDivisor X}
    {A₀ : QDivisor X} (D : NonvanishingPltDatum sX n K S B A₀) {B' : RDivisor X} {t : ℝ}
    (hB' : B'.support ⊆ B.support) (hB'B : DivisorWithCoeffs.supNorm (B' - B) < D.α * t)
    {Z : Scheme.{0}} [IsLocallyNoetherian Z] [IsNormal Z] {sZ : Z ⟶ Spec (.of ℂ)}
    {ψ : X.RationalMap Z}
    (hψ : RationalMap.IsLogTerminalModel sX sZ sX sZ (n + 1) K
      (Finsupp.single S 1 + D.A.toRDivisor + B' + t • D.H.toRDivisor) ψ) :
    ∀ P : Mori.PrimeDivisor X,
      Mori.RationalMap.transformDivisor ψ (Finsupp.single P (1 : ℝ)) = 0 →
        0 < (DivisorOver.ofPrimeDivisor ℂ
          (⟨inferInstance, inferInstance⟩ : Mori.IsNormalVariety ℂ sX) P).sigma
          (Divisor.toRDivisor K + Finsupp.single S 1 + A₀.toRDivisor + B) := by
  intro P hP
  have ht : 0 < t := by
    have h0 : 0 ≤ DivisorWithCoeffs.supNorm (B' - B) := by
      unfold DivisorWithCoeffs.supNorm; positivity
    have h1 := lt_of_le_of_lt h0 hB'B
    by_contra hneg
    push Not at hneg
    nlinarith [D.α_pos, mul_nonneg D.α_pos.le (neg_nonneg.2 hneg)]
  haveI : IsIntegral X := (inferInstance : AlgebraicGeometry.IsVariety ℂ sX).toIsIntegral
  haveI : QuasiCompact sZ := hψ.isQuasiProjectiveVariety_target.toIsVariety.toQuasiCompact
  haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace sZ
  have hpe := (D.isBigOver_add hB' ht hB'B).isPseudoEffectiveOver
  have hexc := isExceptional_of_transformDivisor_single_eq_zero_aux hψ.isQFactorial_target
    hψ.isNegative P hP
  have h1 := (MMP.BCHM.RationalMap.IsNegative.isExceptional_iff_sigma_pos hψ.isQFactorial_target
    hpe hψ.isNegative hψ.isRelativelyNef P).1 hexc
  have hlin : (Divisor.toRDivisor K + Finsupp.single S 1 + D.A.toRDivisor + B).RLinearlyEquivalent
      (Divisor.toRDivisor K + Finsupp.single S 1 + A₀.toRDivisor + B) := by
    obtain ⟨k, q, φ, h⟩ := D.qLinearlyEquivalent
    refine ⟨k, fun i => (q i : ℝ), φ, ?_⟩
    rw [← h]; abel
  have h2 := DivisorOver.sigma_add_le_of_isRelativelyAmple
    (DivisorOver.ofPrimeDivisor ℂ
      (⟨inferInstance, inferInstance⟩ : Mori.IsNormalVariety ℂ sX) P)
    (Divisor.toRDivisor K + Finsupp.single S 1 + D.A.toRDivisor + B)
    (D.isRelativelyAmple_sub_add_smul hB' ht hB'B)
  have h3 := DivisorOver.sigma_eq_of_isWeilNumericallyEquivalentOver
    (DivisorOver.ofPrimeDivisor ℂ
      (⟨inferInstance, inferInstance⟩ : Mori.IsNormalVariety ℂ sX) P) D.isPseudoEffectiveOver
    (RDivisor.RLinearlyEquivalent.isWeilNumericallyEquivalentOver sX sX hlin)
  have e : Divisor.toRDivisor K + (Finsupp.single S 1 + D.A.toRDivisor + B' + t • D.H.toRDivisor) =
      (Divisor.toRDivisor K + Finsupp.single S 1 + D.A.toRDivisor + B) +
        (B' - B + t • D.H.toRDivisor) := by
    abel
  rw [e] at h1
  exact lt_of_lt_of_le h1 (h2.trans h3.le)

end MMP.BCHM.NonvanishingPltDatum
