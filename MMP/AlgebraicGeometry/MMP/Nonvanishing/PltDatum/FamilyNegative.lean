module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.Defs
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModel
public import MMP.AlgebraicGeometry.MMP.Contraction.NegativeContraction
public import MMP.AlgebraicGeometry.Divisor.Negativity.NefPerturbation
public import MMP.AlgebraicGeometry.Positivity.Ample.PullbackNef

/-!
# Log terminal models are negative for smaller boundaries

Let `X` be a smooth projective complex variety of dimension `n + 1` with canonical divisor `K_X`,
let `S` be a prime divisor and `B`, `A₀` divisors on `X`, and let `D` be a
`BCHM.NonvanishingPltDatum` for `(X, S, B, A₀)`, with divisors `A = D.A` and `H = D.H`. Write
`Δ(B', t) = S + A + B' + t H`, and let `ψ : X ⤏ Z` be a log terminal model of
`K_X + Δ(B', t)`. If `B''` and `t''` are such that `B' - B'' + (t - t'') H` is ample, then `ψ` is
`(K_X + Δ(B'', t''))`-negative.

Every log terminal model `ψ : X ⤏ Z` of `K_X + Δ(B', t)` is `(K_X + Δ(B', t))`-negative with `Z`
`ℚ`-factorial, and `K_X + Δ(B'', t'') = K_X + Δ(B', t) - P` with `P = B' - B'' + (t - t'') H`
ample, hence nef; a `ℚ`-factorial negative map stays negative after subtracting a nef divisor.

## Main results

* `BCHM.NonvanishingPltDatum.isNegative_of_isLogTerminalModel`: a log terminal model of
  `K_X + Δ(B', t)` is `(K_X + Δ(B'', t''))`-negative whenever `B' - B'' + (t - t'') H` is ample.

## Implementation notes

Varieties are complex varieties in `Scheme.{0}`, with structure morphisms `sX : X ⟶ Spec ℂ` and
`sZ : Z ⟶ Spec ℂ`. The map `ψ` satisfies `BCHM.RationalMap.IsLogTerminalModel` over `Spec ℂ` in
dimension `n + 1` relative to `sX` and `sZ`, and negativity is `BCHM.RationalMap.IsNegative` over
`Spec ℂ`. The boundary `Δ(B', t)` is the divisor `S + A + B' + t • H`, with `S` written
`Finsupp.single S 1`.

The only hypothesis of `BCHM.NonvanishingPltDatum.isNegative_of_isLogTerminalModel` on `B'`, `B''`,
`t` and `t''` is that `B' - B'' + (t - t'') H` is ample. In [BCHM] it is also assumed that `B'` and
`B''` are supported on `Supp B`, that `0 < t ≤ 1` and `0 ≤ t'' ≤ t`, and that `‖B' - B‖ < D.α * t`
in the sup norm on coefficients.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5 (the purely log terminal case of non-vanishing)
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.NonvanishingPltDatum

open MMP.Mori MMP.Flips

/-- The pull-back of a divisor along the identity is the divisor itself. -/
private theorem isPullback_id' {W : Scheme.{0}} [IsIntegral W] [IsLocallyNoetherian W]
    [IsNormal W] (M : Divisor W)
    (hB : ∀ Z : irreducibleComponents W, (𝟙 W : W ⟶ W) (componentGenericPoint W Z) ∉ M.supp) :
    M.IsPullback (𝟙 W) hB M := by
  intro U φ hφ E hE
  have hmem := E.map_componentGenericPoint_mem (𝟙 W) hE
  obtain ⟨a, ha⟩ := hφ.exists_unit_stalk hmem (hB E.component)
    (isGenericPoint_componentGenericPoint W E.component).mem
  rw [pullbackComponent_eq hB hφ hmem (isGenericPoint_componentGenericPoint W E.component).mem a
    ha]
  rw [hφ E hE, PrimeDivisor.ord_eq_ordUnit]
  congr 1
  ext
  change (φ : RationalFunctions W) E.component = _
  rw [← ha]
  unfold stalkToRationalFunctions
  simp [TopCat.Presheaf.stalkSpecializes_refl]
  rfl

/-- **Log terminal models are negative for smaller boundaries.** Let `D` be a
`NonvanishingPltDatum` for `(X, S, B, A₀)` on a smooth projective complex variety `X` of dimension
`n + 1` with canonical divisor `K`, with divisors `A = D.A` and `H = D.H`, and let `ψ : X ⤏ Z` be a
log terminal model of `K + S + A + B' + t H`. If `B' - B'' + (t - t'') H` is ample, then `ψ` is
`(K + S + A + B'' + t'' H)`-negative. -/
@[mmp "lem_bnv_plt_family_negative"]
public theorem isNegative_of_isLogTerminalModel {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] {n : ℕ}
    {K : Divisor X} {S : Mori.PrimeDivisor X} {B : RDivisor X} {A₀ : QDivisor X}
    (D : NonvanishingPltDatum sX n K S B A₀) {B' B'' : RDivisor X} {t t'' : ℝ}
    {Z : Scheme.{0}} [IsLocallyNoetherian Z] [IsNormal Z] {sZ : Z ⟶ Spec (.of ℂ)}
    {ψ : X.RationalMap Z}
    (hψ : RationalMap.IsLogTerminalModel sX sZ sX sZ (n + 1) K
      (Finsupp.single S 1 + D.A.toRDivisor + B' + t • D.H.toRDivisor) ψ)
    (hP : IsRelativelyAmple sX (B' - B'' + (t - t'') • D.H.toRDivisor)) :
    RationalMap.IsNegative sX sZ sX sZ ψ
      (Divisor.toRDivisor K +
        (Finsupp.single S 1 + D.A.toRDivisor + B'' + t'' • D.H.toRDivisor)) := by
  have hXp : Mori.IsProjectiveVariety ℂ sX := D.isProjectiveVariety
  haveI : IsIntegral X := AlgebraicGeometry.IsVariety.toIsIntegral sX
  have hGP : IsGrothendieckProjective sX := (isProjectiveVariety_iff_isProjective ℂ sX).mp hXp
  have hpb : IsRCartierPullback (𝟙 X) (B' - B'' + (t - t'') • D.H.toRDivisor)
      (B' - B'' + (t - t'') • D.H.toRDivisor) := by
    obtain ⟨m, r, L, -, -, hL, hPe⟩ := hP
    exact ⟨m, r, L, L, fun j => (hL j).1, hPe, fun j => ⟨fun Z =>
      MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant (𝟙 X) (L j) Z,
      isPullback_id' (L j) _⟩, hPe⟩
  have hnef : IsRelativelyNef ℂ sX sX (B' - B'' + (t - t'') • D.H.toRDivisor) :=
    IsRCartierPullback.isRelativelyNef_of_isRelativelyAmple sX sX hGP hGP (f := 𝟙 X)
      (Category.id_comp _) hP hpb
  refine RationalMap.IsNegative.of_rLinearlyEquivalent_sub (⟨inferInstance, inferInstance⟩ : Mori.IsNormalVariety ℂ sX)
    hψ.isQFactorial_target hψ.isNegative hnef ⟨0, finZeroElim, finZeroElim, ?_⟩
  simp only [Finset.univ_eq_empty, Finset.sum_empty]
  module

end MMP.BCHM.NonvanishingPltDatum
