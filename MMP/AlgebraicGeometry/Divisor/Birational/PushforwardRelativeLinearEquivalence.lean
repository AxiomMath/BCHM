module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalenceOver
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Morphisms.Birational.Transform
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardPullback
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardLinearEquivalence
public import MMP.AlgebraicGeometry.Singularities.LogResolution.AntiAmpleCommonResolution
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackPushforward
public import MMP.AlgebraicGeometry.Morphisms.Birational.CommonResolutionOver
public import MMP.AlgebraicGeometry.Divisor.Birational.PullbackLinearEquivalence
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.MMP.Fourfold.GoodModelFixedParts

/-!
# Push-forward along a birational contraction preserves relative `ℝ`-linear equivalence

Let `π : X ⟶ U` and `π_Y : Y ⟶ U` be projective morphisms of normal complex varieties, with `U`
quasi-projective, and let `φ : X ⤏ Y` be a birational contraction over `U`. If two `ℝ`-divisors
`G, G'` on `X` are `ℝ`-linearly equivalent over `U`, `G ∼_{ℝ,U} G'`, then so are their
push-forwards: `φ_* G ∼_{ℝ,U} φ_* G'`.

Writing `G - G' = ∑ᵢ rᵢ div(ψᵢ) + ∑ⱼ sⱼ Lⱼ` with `𝒪_X(Lⱼ) ≅ π^* 𝒩ⱼ`, one passes to a common
resolution `(W, p, q)` of `φ`; there `φ_* div_X(ψ) = div_Y(ψ)`, and `φ_* Lⱼ = q_* p^* Lⱼ` is a
Cartier divisor `Mⱼ` with `𝒪_Y(Mⱼ) ≅ π_Y^* 𝒩ⱼ` up to a principal divisor.

## Main results

* `Mori.RDivisor.RLinearlyEquivalentOver.transformDivisor_of_isBirationalContractionOver`:
  `G ∼_{ℝ,U} G'` along `π` implies `φ_* G ∼_{ℝ,U} φ_* G'` along `π_Y`.

## Implementation notes

The varieties are schemes over `Spec ℂ` through structure morphisms `s_X`, `s_Y`, `s_U`, and `π`,
`π_Y` are morphisms over `ℂ`: `π ≫ s_U = s_X` and `π_Y ≫ s_U = s_Y`. In [BCHM], `X`, `Y` and `U`
are normal quasi-projective varieties. Quasi-projectivity of `X` and `Y` follows from that of `U`,
since `π` and `π_Y` are projective, and normality of `U` is not used; so only `U` is asked to be
quasi-projective and only `X`, `Y` to be normal. The push-forward `φ_*` of `ℝ`-divisors is the
birational transform `Mori.RationalMap.transformDivisor`. The instances `IsLocallyNoetherian`,
`CompactSpace` and `IsNormal` on `X` and `Y` are those under which
`Mori.RDivisor.RLinearlyEquivalentOver` is stated; they follow from the normal-variety hypotheses.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RDivisor

open MMP.Mori MMP.Flips

/-- A scheme with a separated structure morphism to `Spec k` is separated. -/
private theorem scheme_isSeparated_aux {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} (_ : IsSeparated sX) : X.IsSeparated :=
  ⟨by rw [← Limits.terminal.comp_from sX]; infer_instance⟩

/-- An `ℝ`-divisor which is `ℝ`-linearly equivalent to `0` over a base is an `ℝ`-Cartier
combination. -/
private theorem isCartierCombination_of_rLE_zero {X U : Scheme.{u}} [IsLocallyNoetherian X]
    [CompactSpace X] [IsNormal X] {π : X ⟶ U} {A : RDivisor X}
    (h : RLinearlyEquivalentOver π A 0) : IsCartierCombination A := by
  obtain ⟨k, l, r, φ, s, L, hL, hA⟩ := h
  refine ⟨k + l, Fin.append r s,
    Fin.append (fun i => principalDivisor (φ i)) L, fun j => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa using Divisor.isCartier_principalDivisor (φ i)
    · simpa using (hL i).1
  · rw [sub_zero] at hA
    rw [hA, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, toRDivisor_eq_mapCoeffs]

/-- **Push-forward along a birational contraction preserves `ℝ`-linear equivalence over `U`.**
Let `π : X ⟶ U` and `π_Y : Y ⟶ U` be projective morphisms of normal complex varieties, `U`
quasi-projective, and `φ : X ⤏ Y` a birational contraction over `U`. If `G ∼_{ℝ,U} G'` along
`π`, then `φ_* G ∼_{ℝ,U} φ_* G'` along `π_Y`. -/
@[mmp "lem_bcv_scaling_pushforward_linear_equivalence"]
public theorem RLinearlyEquivalentOver.transformDivisor_of_isBirationalContractionOver
    {X Y U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    (sU : U ⟶ Spec (.of ℂ)) [IsQuasiProjectiveVariety ℂ sU]
    [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y]
    (hX : IsNormalVariety ℂ sX) (hY : IsNormalVariety ℂ sY)
    {π : X ⟶ U} {πY : Y ⟶ U} (hπs : π ≫ sU = sX) (hπYs : πY ≫ sU = sY)
    {φ : X.RationalMap Y} (hφ : BCHM.RationalMap.IsBirationalContractionOver π πY φ)
    {G G' : RDivisor X} (h : RLinearlyEquivalentOver π G G') :
    RLinearlyEquivalentOver πY (RationalMap.transformDivisor φ G)
      (RationalMap.transformDivisor φ G') := by
  classical
  obtain ⟨W, p, q, hpq, -, hLN, hN, hC, -⟩ :=
    MMP.Mori.RationalMap.IsBirational.exists_isCommonResolution_isRelativelyAmpleCartier_neg sU hX
      hY hφ.isGrothendieckProjective hφ.isGrothendieckProjective_target hπs hπYs hφ.isBirational
      hφ.isOver
  haveI := hLN
  haveI := hN
  haveI := hC
  have hWn := hpq.isNormalVariety
  have hW' : IsNormalVariety ℂ (q ≫ sY) := by rw [hpq.comp_eq_comp]; exact hWn
  haveI : IsIntegral W := hWn.1.toIsIntegral
  haveI : IsIntegral X := hX.1.toIsIntegral
  haveI : IsIntegral Y := hY.1.toIsIntegral
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  haveI : U.IsSeparated := scheme_isSeparated_aux
    (((isQuasiProjectiveVariety_iff ℂ sU).1 inferInstance).1.toIsSeparated)
  have hbase : p ≫ π = q ≫ πY := hpq.comp_eq_comp_of_isOver hφ.isOver
  have hD0 : RLinearlyEquivalentOver π (G - G') 0 := by
    obtain ⟨k, l, r, ψ, s, L, hL, hGG⟩ := h
    exact ⟨k, l, r, ψ, s, L, hL, by rw [sub_zero]; exact hGG⟩
  have hcc : IsCartierCombination (G - G') := isCartierCombination_of_rLE_zero hD0
  obtain ⟨D', hD', -⟩ := existsUnique_isRCartierPullback p hcc
  have hlin : RLinearlyEquivalentOver (p ≫ π) D' 0 :=
    RLinearlyEquivalentOver.pullback hD0 hD' (MMP.Fourfold.isRCartierPullback_zero p)
  rw [hbase] at hlin
  have hq := RLinearlyEquivalentOver.transformDivisor hY hW' hpq.isBirationalMorphism_snd hlin
  rw [BCHM.RationalMap.IsBirationalContractionOver.transformDivisor_of_isRCartierPullback hX hY
    hφ hpq hD', map_zero, map_sub] at hq
  obtain ⟨k, l, r, ψ, s, L, hL, hGG⟩ := hq
  exact ⟨k, l, r, ψ, s, L, hL, by rw [sub_zero] at hGG; exact hGG⟩

end MMP.Mori.RDivisor
