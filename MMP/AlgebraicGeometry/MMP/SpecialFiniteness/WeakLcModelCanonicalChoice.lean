module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakLcModel
public import MMP.AlgebraicGeometry.Divisor.Canonical.Basic
public import MMP.AlgebraicGeometry.MMP.Threefold.Canonical
public import MMP.AlgebraicGeometry.Divisor.Negativity.NefPerturbation
public import MMP.AlgebraicGeometry.Positivity.RelativeNefSum
public import MMP.AlgebraicGeometry.MMP.ExceptionalCodimensionCartier
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyExistence

/-!
# Weak log canonical models do not depend on the choice of canonical divisor

Let `π : X ⟶ U` be a morphism, `φ : X ⤏ Y` a rational map and `π_Y : Y ⟶ U`, with `X`, `Y`
normal varieties over a perfect field `k`. Being a weak log canonical model of `K_X + Δ` over `U`
refers to a chosen canonical divisor `K_X` of `X`. Any two canonical divisors `K`, `K'` differ by
a principal divisor `div_X(g)`; the birational transform of `div_X(g)` along the birational
contraction `φ` is `div_Y(g)`, which is Cartier and numerically trivial over `U`, and
discrepancies do not see the choice of `K_X`. Hence `φ` is a weak log canonical model of
`K + Δ` over `U` if and only if it is one of `K' + Δ`.

## Main results

* `BCHM.RationalMap.IsWeakLogCanonicalModel.of_isCanonicalDivisor`: a weak log canonical model of
  `K + Δ` over `U` is a weak log canonical model of `K' + Δ` over `U` for every other canonical
  divisor `K'` of `X`.

## Implementation notes

In [BCHM] the result is stated for the canonical divisors `div_X(ω)` and `div_X(ω')` of two nonzero
rational top forms `ω`, `ω'`. Over a perfect field the divisor of a nonzero rational top form is a
canonical divisor (`Spreading.CanonExist.isCanonicalDivisor_topFormDivisor`), so the statement
here, for an arbitrary canonical divisor `K'`, contains it: the canonical divisor `K` of the
hypothesis is already part of `BCHM.RationalMap.IsWeakLogCanonicalModel`. [BCHM] works over `ℂ`;
any perfect field suffices, as canonical divisors are then unique up to linear equivalence
(`Threefold.Mori.linearlyEquivalent_of_isCanonicalDivisor`). The projectivity of `π_Y`, the
quasi-projectivity of `Y` and the birationality of `φ` over `U` are fields of
`BCHM.RationalMap.IsWeakLogCanonicalModel`, so they are not separate hypotheses.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

section Aux

private theorem pb_add {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian Y] [IsNormal Y] {f : Y ⟶ X} {D₁ D₂ : RDivisor X} {G₁ G₂ : RDivisor Y}
    (h₁ : IsRCartierPullback f D₁ G₁) (h₂ : IsRCartierPullback f D₂ G₂) :
    IsRCartierPullback f (D₁ + D₂) (G₁ + G₂) := by
  simpa only [one_smul] using h₁.smul_add_smul h₂ 1 1

/-- A principal divisor is numerically trivial, hence nef over any base. -/
private theorem isRelativelyNef_principal {k : Type u} [Field k] {Y V : Scheme.{u}}
    {sY : Y ⟶ Spec (.of k)} [QuasiCompact sY] [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNormal Y] [CompactSpace Y] {g : Y ⟶ V} (ψ : (RationalFunctions Y)ˣ) :
    IsRelativelyNef k sY g (Divisor.toRDivisor (principalDivisor ψ)) := by
  have hcart := Divisor.isCartier_principalDivisor ψ
  refine ⟨1, fun _ => 1, fun _ => principalDivisor ψ, fun _ => hcart, by simp, fun C _ x hx => ?_⟩
  obtain ⟨hL, d, -, hd, rfl⟩ := hx
  have h0 := Divisor.degreeOn_eq_zero_of_linearlyEquivalent sY C.ι C.dim_le hcart
    (Divisor.linearlyEquivalent_principalDivisor_zero ψ)
  have h1 := (hd 0).eq_degreeOn
  simp [h1, h0]

/-- The push-forward of a principal divisor along a `D`-non-positive map is principal, and the
pull-backs of a principal divisor along a common resolution agree. -/
private theorem isNonPositive_add_principal {k : Type u} [Field k] {X Y U : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} {π : X ⟶ U} {πY : Y ⟶ U}
    {φ : X.RationalMap Y} {D : RDivisor X} (hX : IsNormalVariety k sX)
    (hY : IsNormalVariety k sY) (h : IsNonPositive sX sY π πY φ D)
    (g : (RationalFunctions X)ˣ) :
    IsNonPositive sX sY π πY φ (D + Divisor.toRDivisor (principalDivisor g)) ∧
      ∃ ψ : (RationalFunctions Y)ˣ,
        Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor (principalDivisor g)) =
          Divisor.toRDivisor (principalDivisor ψ) := by
  classical
  have hφ := h.isBirationalContractionOver
  obtain ⟨W, p, q, hpq, hWln, hWno, pD, qD, hpD, hqD, hE0, hexc⟩ := h.exists_commonResolution
  have hW : IsNormalVariety k (p ≫ sX) := hpq.isNormalVariety
  haveI : IsIntegral W := hW.1.toIsIntegral
  haveI : QuasiCompact (p ≫ sX) := hW.1.toQuasiCompact
  haveI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace (p ≫ sX)
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  have hqY : q ≫ sY = p ≫ sX := hpq.comp_eq_comp
  have hW' : IsNormalVariety k (q ≫ sY) := by rw [hqY]; exact hW
  have hqb : IsBirationalMorphism q := hpq.isBirationalMorphism_snd
  obtain ⟨χ, hχ⟩ : ∃ χ : (RationalFunctions W)ˣ, (principalDivisor g).IsPullback p
      (MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant p _) (principalDivisor χ) :=
    ⟨_, Divisor.isPullback_principalDivisor_functionFieldMap p g⟩
  obtain ⟨ψ, hψ', hψχ⟩ := MMP.Fourfold.exists_pullbackRationalFunction_eq hqb χ
  have hpT : IsRCartierPullback p (Divisor.toRDivisor (principalDivisor g))
      (Divisor.toRDivisor (principalDivisor χ)) :=
    ⟨1, fun _ => 1, fun _ => principalDivisor g, fun _ => principalDivisor χ,
      fun _ => Divisor.isCartier_principalDivisor _, by simp, fun _ => ⟨_, hχ⟩, by simp⟩
  have hqT : IsRCartierPullback q (Divisor.toRDivisor (principalDivisor ψ))
      (Divisor.toRDivisor (principalDivisor χ)) :=
    ⟨1, fun _ => 1, fun _ => principalDivisor ψ, fun _ => principalDivisor χ,
      fun _ => Divisor.isCartier_principalDivisor _, by simp, fun _ => ⟨hψ', by
        have := Divisor.isPullback_principalDivisor ψ hψ'
        rwa [hψχ] at this⟩, by simp⟩
  have h1 := IsBirationalContractionOver.transformDivisor_of_isRCartierPullback hX hY hφ hpq hpT
  have h2 := MMP.Flips.transformDivisor_of_isRCartierPullback hY hW' hqb hqT
  have hφP : Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor (principalDivisor g)) =
      Divisor.toRDivisor (principalDivisor ψ) := by rw [← h1, h2]
  refine ⟨⟨hφ, W, p, q, hpq, hWln, hWno, pD + Divisor.toRDivisor (principalDivisor χ),
    qD + Divisor.toRDivisor (principalDivisor χ), pb_add hpD hpT, ?_, ?_, ?_⟩, ψ, hφP⟩
  · rw [map_add, hφP]; exact pb_add hqD hqT
  · rw [add_sub_add_right_eq_sub]; exact hE0
  · intro G hG
    rw [add_sub_add_right_eq_sub] at hG
    exact hexc G hG

end Aux

/-- **Weak log canonical models do not depend on the canonical divisor.** Let `X` and `Y` be
normal schemes over a perfect field `k`, `π : X ⟶ U`, `π_Y : Y ⟶ U`, and `K`, `K'` canonical
divisors of `X` (of dimension `n`). If `φ : X ⤏ Y` is a weak log canonical model of `K + Δ` over
`U`, then it is a weak log canonical model of `K' + Δ` over `U`. -/
@[mmp "lem_bsl_bad_plt_canonical_choice"]
public theorem IsWeakLogCanonicalModel.of_isCanonicalDivisor {k : Type u} [Field k]
    [PerfectField k] {X Y U : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsLocallyNoetherian Y] [IsNormal Y] {π : X ⟶ U} {πY : Y ⟶ U} {n : ℕ} {K K' : Divisor X}
    {Δ : RDivisor X} {φ : X.RationalMap Y}
    (hφ : IsWeakLogCanonicalModel sX sY π πY n K Δ φ) (hK' : K'.IsCanonicalDivisor sX n) :
    IsWeakLogCanonicalModel sX sY π πY n K' Δ φ := by
  classical
  have hlc := hφ.isLogCanonical
  have hX : IsNormalVariety k sX := hlc.1.1
  have hYq := hφ.isQuasiProjectiveVariety_target
  have hY : IsNormalVariety k sY := ⟨hYq.toIsVariety, inferInstance⟩
  obtain ⟨g, hg⟩ := MMP.Threefold.Mori.linearlyEquivalent_of_isCanonicalDivisor sX hX hK' hlc.2.1
  have hK'eq : K' = K + principalDivisor g := by rw [← hg]; abel
  have hD' : Divisor.toRDivisor K' + Δ =
      (Divisor.toRDivisor K + Δ) + Divisor.toRDivisor (principalDivisor g) := by
    rw [hK'eq, map_add]; abel
  have hPc : IsCartierCombination (Divisor.toRDivisor (principalDivisor g)) :=
    ⟨1, fun _ => 1, fun _ => principalDivisor g, fun _ => Divisor.isCartier_principalDivisor g, by
      simp [← toRDivisor_eq_mapCoeffs]⟩
  have hKΔc : IsCartierCombination (Divisor.toRDivisor K + Δ) := hlc.2.2.1
  have hK'Δc : IsCartierCombination (Divisor.toRDivisor K' + Δ) := by
    rw [hD']; exact Helpers_lem_bsl_snc_terminal.isCartierCombination_add hKΔc hPc
  have hlc' : IsLogCanonical sX n K' Δ := by
    refine ⟨hlc.1, hK', hK'Δc, fun F hF a ha => ?_⟩
    have h0 := ((isLogCanonical_iff_logDiscrepancy sX n K Δ).1 hlc).2.2.2 F hF (1 + a)
      (MMP.Flips.IsLogDiscrepancy.of_isCanonicalDivisor hlc.2.1 hKΔc ⟨a, ha, rfl⟩)
    linarith
  haveI : QuasiCompact sY := hYq.toIsVariety.toQuasiCompact
  haveI : IsIntegral Y := hY.1.toIsIntegral
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  obtain ⟨hnp, ψ, hψ⟩ := isNonPositive_add_principal hX hY hφ.isNonPositive g
  rw [← hD'] at hnp
  refine ⟨hlc', hYq, hnp, ?_⟩
  rw [hD', map_add, hψ]
  exact hφ.isRelativelyNef.add (isRelativelyNef_principal ψ)

end MMP.BCHM.RationalMap
