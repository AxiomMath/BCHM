module
public import MMP.AlgebraicGeometry.MMP.Contraction.NonPositiveContraction
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackValuation

/-!
# Non-positivity is seen on every common resolution

Let `π : X ⟶ U` and `πY : Y ⟶ U` be projective morphisms of normal quasi-projective varieties,
`φ : X ⤏ Y` a birational contraction over `U` and `(X, Δ)` a log pair with canonical divisor
`K_X`, such that `K_Y + Γ = φ_* (K_X + Δ)` is `ℝ`-Cartier and `φ` is `(K_X + Δ)`-non-positive.
Non-positivity asks for the effectivity of `p₀^*(K_X + Δ) - q₀^*(K_Y + Γ)` on *some* common
resolution `(W₀, p₀, q₀)` of `φ`. On an arbitrary common resolution `(W, p, q)` the difference
`E = p^*(K_X + Δ) - q^*(K_Y + Γ)` still has effective push-forward `p_* E ≥ 0`: the coefficient
of `p_* E` at a prime divisor `P` of `X` is the coefficient of `E` at the strict transform of `P`
on `W`, which is a difference of log discrepancies `a_ℓ(ord_P, Y, Γ) - a_ℓ(ord_P, X, Δ) ≥ 0`.

## Main results

* `BCHM.RationalMap.IsNonPositive.transformDivisor_sub_nonneg`: on every common resolution
  `(W, p, q)` of a `(K_X + Δ)`-non-positive birational contraction,
  `p_* (p^*(K_X + Δ) - q^*(K_Y + Γ)) ≥ 0`.

## Implementation notes

The canonical divisor `K_X`, for the dimension `n`, is an explicit argument `K`, and `K_Y + Γ` is
written `φ_* (K_X + Δ)`, the birational transform `Mori.RationalMap.transformDivisor` of
`K_X + Δ`. The hypothesis that `K_Y + Γ` is `ℝ`-Cartier is part of the datum of its pull-back
`q^*(K_Y + Γ)`, `Flips.IsRCartierPullback`. The push-forward `p_*` is
`Mori.RationalMap.transformDivisor` along `p` viewed as a rational map. The projectivity of `π`
and `πY` is recorded in the birational contraction contained in
`BCHM.RationalMap.IsNonPositive`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.6
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

/-- **Non-positivity is seen on every common resolution.** Let `φ : X ⤏ Y` be a
`(K_X + Δ)`-non-positive birational contraction over `U` of normal quasi-projective varieties,
with `(X, Δ)` a log pair, `K_X = K` a canonical divisor of `X` and `K_Y + Γ = φ_* (K_X + Δ)`
`ℝ`-Cartier. Then for every common resolution `(W, p, q)` of `φ` and pull-backs `p^*(K_X + Δ)`,
`q^*(K_Y + Γ)`, the push-forward `p_* (p^*(K_X + Δ) - q^*(K_Y + Γ))` is effective. -/
@[mmp "lem_bcv_model_nonpositive_pushforward_effective"]
public theorem IsNonPositive.transformDivisor_sub_nonneg {k : Type u} [Field k]
    {X Y U W : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y]
    [IsNormal Y] [IsLocallyNoetherian W] [IsNormal W]
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (hXq : Mori.IsQuasiProjectiveVariety k sX) (hYq : Mori.IsQuasiProjectiveVariety k sY)
    {n : ℕ} {K : Divisor X} (hK : K.IsCanonicalDivisor sX n) {Δ : RDivisor X}
    (hΔ : IsLogPair sX Δ) {π : X ⟶ U} {πY : Y ⟶ U} {φ : X.RationalMap Y}
    (hφ : IsNonPositive sX sY π πY φ (Divisor.toRDivisor K + Δ))
    {p : W ⟶ X} {q : W ⟶ Y} (hres : IsCommonResolution sX sY φ p q) {pD qD' : RDivisor W}
    (hpD : IsRCartierPullback p (Divisor.toRDivisor K + Δ) pD)
    (hqD : IsRCartierPullback q
      (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)) qD') :
    0 ≤ Mori.RationalMap.transformDivisor (X := W) p.toRationalMap (pD - qD') := by
  classical
  have hXv : AlgebraicGeometry.IsVariety k sX := hXq.1
  have hYv : AlgebraicGeometry.IsVariety k sY := hYq.1
  have hX : IsNormalVariety k sX := ⟨hXv, ‹IsNormal X›⟩
  have hY : IsNormalVariety k sY := ⟨hYv, ‹IsNormal Y›⟩
  haveI : IsIntegral X := hXv.toIsIntegral
  haveI : IsIntegral Y := hYv.toIsIntegral
  haveI : LocallyOfFiniteType sX := hXv.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType sY := hYv.toLocallyOfFiniteType
  haveI : CompactSpace X := by
    haveI := hXv.toQuasiCompact
    exact QuasiCompact.compactSpace_of_compactSpace sX
  haveI : CompactSpace Y := by
    haveI := hYv.toQuasiCompact
    exact QuasiCompact.compactSpace_of_compactSpace sY
  obtain ⟨W₀, p₀, q₀, hres₀, hWl₀, hWn₀, pD₀, qD₀, hpD₀, hqD₀, hE₀, -⟩ :=
    hφ.exists_commonResolution
  haveI := hWl₀
  haveI := hWn₀
  have hWp : IsNormalVariety k (p ≫ sX) := hres.isNormalVariety
  have hWq : IsNormalVariety k (q ≫ sY) := by rw [hres.comp_eq_comp]; exact hWp
  haveI : IsIntegral W := hWp.1.toIsIntegral
  haveI : IsProper p := hres.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hres.isGrothendieckProjective_snd.isProper
  haveI : IsDominant p := hres.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hres.isBirationalMorphism_snd.isDominant
  have hWp₀ : IsNormalVariety k (p₀ ≫ sX) := hres₀.isNormalVariety
  have hWq₀ : IsNormalVariety k (q₀ ≫ sY) := by rw [hres₀.comp_eq_comp]; exact hWp₀
  haveI : IsIntegral W₀ := hWp₀.1.toIsIntegral
  haveI : IsProper p₀ := hres₀.isGrothendieckProjective_fst.isProper
  haveI : IsProper q₀ := hres₀.isGrothendieckProjective_snd.isProper
  haveI : IsDominant p₀ := hres₀.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q₀ := hres₀.isBirationalMorphism_snd.isDominant
  obtain ⟨h, hinv, hcomp⟩ := hres.exists_isInverse_compHom
  obtain ⟨h₀, hinv₀, hcomp₀⟩ := hres₀.exists_isInverse_compHom
  refine Finsupp.le_def.2 fun P => ?_
  rw [Finsupp.coe_zero, Pi.zero_apply]
  obtain ⟨G, hGP, hGiso, hG⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{u, 0}
      hX hWp hres.isBirationalMorphism_fst P
  obtain ⟨G₀, hGP₀, hGiso₀, -⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{u, 0}
      hX hWp₀ hres₀.isBirationalMorphism_fst P
  rw [hG (R := ℝ)]
  have hvX : G.divisorialValuation.comap (functionFieldMap p) =
      G₀.divisorialValuation.comap (functionFieldMap p₀) :=
    (G.divisorialValuation_comap_functionFieldMap_of_isIso p P hGP).trans
      (G₀.divisorialValuation_comap_functionFieldMap_of_isIso p₀ P hGP₀).symm
  have hvY : G.divisorialValuation.comap (functionFieldMap q) =
      G₀.divisorialValuation.comap (functionFieldMap q₀) :=
    Mori.RationalMap.comap_functionFieldMap_snd_eq
      hres.isBirationalMorphism_fst.functionFieldMap_bijective hinv hcomp hinv₀ hcomp₀ hvX
  have h1 : pD.coeff G = pD₀.coeff G₀ :=
    hpD.coeff_eq_of_comap_eq hX hWp hWp₀ hres.isBirationalMorphism_fst
      hres₀.isBirationalMorphism_fst G G₀ hvX hpD₀
  have h2 : qD'.coeff G = qD₀.coeff G₀ :=
    hqD.coeff_eq_of_comap_eq hY hWq hWq₀ hres.isBirationalMorphism_snd
      hres₀.isBirationalMorphism_snd G G₀ hvY hqD₀
  have h3 : 0 ≤ (pD₀ - qD₀).coeff G₀ := hE₀ G₀
  have h4 : (pD - qD') G = pD.coeff G - qD'.coeff G := rfl
  have h5 : (pD₀ - qD₀).coeff G₀ = pD₀.coeff G₀ - qD₀.coeff G₀ := rfl
  rw [h4, h1, h2]
  linarith

end MMP.BCHM.RationalMap
