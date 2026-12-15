module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModel
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Positivity.Ample.SemiampleOver
public import MMP.AlgebraicGeometry.MMP.Contraction.NegativeContraction
public import MMP.AlgebraicGeometry.MMP.Contraction.NonPositiveContraction
public import MMP.AlgebraicGeometry.Divisor.QFactorialRCartier
public import MMP.AlgebraicGeometry.Positivity.BigPushforwardContraction
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
public import MMP.AlgebraicGeometry.MMP.ProjectiveSettingOfProjective
public import MMP.AlgebraicGeometry.Singularities.KltNonPositiveContraction
public import MMP.AlgebraicGeometry.MMP.BasepointFree.NefAdjointBigBoundarySemiample
public import MMP.AlgebraicGeometry.MMP.BasepointFree.KltRealSemiample

/-!
# Log terminal models over a projective base are semiample

Let `π : X ⟶ U` be a morphism of normal projective complex varieties and `(X, Δ)` a Kawamata log
terminal pair such that `Δ` is big over `U` or `K_X + Δ` is big over `U`. If `φ : X ⤏ Y` is a log
terminal model of `K_X + Δ` over `U` and `Γ = φ_* Δ`, then `K_Y + Γ` is semiample over `U`.

Indeed `Y` is a `ℚ`-factorial normal projective variety, so `K_Y + Γ` is `ℝ`-Cartier, and `(Y, Γ)`
is klt because `φ` is `(K_X + Δ)`-negative; moreover `K_Y + Γ` is nef over `U`. If `Δ` is big over
`U`, so is `Γ`, and `Flips.IsKawamataLogTerminal.isSemiampleOver_of_isBigOver` applies. If
`K_X + Δ` is big over `U`, so is `K_Y + Γ = φ_* (K_X + Δ)`, and
`Flips.IsKawamataLogTerminal.isSemiampleOver` applies to `D = K_Y + Γ` with `a = 2`.

## Main results

* `BCHM.RationalMap.IsLogTerminalModel.isSemiampleOver`: `K_Y + Γ` is semiample over `U`.

## Implementation notes

The varieties are over `ℂ`, in `Scheme.{0}`. The divisor `K_Y + Γ` is written `φ_* (K_X + Δ)`, the
birational transform `Mori.RationalMap.transformDivisor φ (K + Δ)`, as in the nefness clause of
`BCHM.RationalMap.IsLogTerminalModel`. Projectivity of `X` is not assumed: both bigness hypotheses
contain projectivity of `π`, and `U` is projective. The compactness of `Y`, needed to speak of
semiampleness on `Y`, follows from the quasi-projectivity of `Y` contained in the log terminal
model, and is taken as an instance argument.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, proof of Theorem 1.2][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

/-- The push-forward of divisors commutes with the change of coefficients `ℤ → ℝ`. -/
private theorem transformDivisor_toRDivisor_aux {X' Y' : Scheme.{0}} (φ : X'.RationalMap Y')
    (D : Divisor X') :
    Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor D) =
      Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ D) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D D' h h' => simp only [map_add, h, h']
  | single P r =>
    have h1 : ∀ (Z : Scheme.{0}) (Q : Mori.PrimeDivisor Z),
        Divisor.toRDivisor (Finsupp.single Q r) = Finsupp.single Q (r : ℝ) := fun Z Q => by
      rw [Divisor.toRDivisor]
      rw [DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
      exact Finsupp.mapRange_single
    rw [h1, Mori.RationalMap.transformDivisor_single, Mori.RationalMap.transformDivisor_single]
    rcases Mori.RationalMap.transformPrimeDivisor φ P with _ | Q
    · exact (map_zero Divisor.toRDivisor).symm
    · exact (h1 Y' Q).symm

/-- **Log terminal models over a projective base are semiample.** Let `π : X ⟶ U` be a morphism
over `ℂ` to a normal projective complex variety `U`, and `(X, Δ)` a klt pair, computed with a
canonical divisor `K` of dimension `n`, such that `Δ` or `K + Δ` is big over `U`. If
`φ : X ⤏ Y` is a log terminal model of `K + Δ` over `U`, with `π_Y : Y ⟶ U` over `ℂ`, then
`K_Y + φ_* Δ = φ_* (K + Δ)` is semiample over `U`. -/
@[mmp "lem_bmn_proj_semiample"]
public theorem IsLogTerminalModel.isSemiampleOver
    {U : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)} [IsNormal U] (hU : Mori.IsProjectiveVariety ℂ sU)
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] {π : X ⟶ U} (hπ : π ≫ sU = sX)
    {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)} [IsLocallyNoetherian Y] [IsNormal Y]
    [CompactSpace Y] {πY : Y ⟶ U} (hπY : πY ≫ sU = sY)
    {n : ℕ} {K : Divisor X} {Δ : RDivisor X} {φ : X.RationalMap Y}
    (hφ : IsLogTerminalModel sX sY π πY n K Δ φ) (hklt : IsKawamataLogTerminal sX n K Δ)
    (hbig : Δ.IsBigOver π ∨ (Divisor.toRDivisor K + Δ).IsBigOver π) :
    RDivisor.IsSemiampleOver πY
      (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)) := by
  classical
  have hYq := hφ.isQuasiProjectiveVariety_target
  have hYv : Mori.IsVariety ℂ sY := hYq.toIsVariety
  haveI : IsIntegral Y := hYv.1
  haveI : LocallyOfFiniteType sY := hYv.toLocallyOfFiniteType
  haveI : QuasiCompact sY := hYv.toQuasiCompact
  have hneg := hφ.isNegative
  have hbc := hneg.isBirationalContractionOver
  have hπproj : IsGrothendieckProjective π := hbc.isGrothendieckProjective
  have hXp : Mori.IsProjectiveVariety ℂ sX := Mori.IsProjectiveVariety.of_isProjective hU hπproj hπ
  have hYp : Mori.IsProjectiveVariety ℂ sY :=
    Mori.IsProjectiveVariety.of_isProjective hU hbc.isGrothendieckProjective_target hπY
  have hnp : IsNonPositive sX sY π πY φ (Divisor.toRDivisor K + Δ) := by
    obtain ⟨W, p, q, hc, hW, hWn, pD, qD, h1, h2, h3, h4, -⟩ := hneg.exists_commonResolution
    exact ⟨hbc, W, p, q, hc, hW, hWn, pD, qD, h1, h2, h3, h4⟩
  have hYn : IsNormalVariety ℂ sY := ⟨hYv, inferInstance⟩
  have hXn : IsNormalVariety ℂ sX := ⟨hXp.toIsVariety, inferInstance⟩
  have hkltY := IsNonPositive.isKawamataLogTerminal_transformDivisor hnp hklt hYn
  have hsum : Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ K) +
      Mori.RationalMap.transformDivisor φ Δ =
      Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ) := by
    rw [map_add, transformDivisor_toRDivisor_aux]
  have hnef : IsRelativelyNef ℂ sY πY
      (Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ K) +
        Mori.RationalMap.transformDivisor φ Δ) := by
    rw [hsum]
    exact hφ.isRelativelyNef
  have hUv : Mori.IsVariety ℂ sU := hU.toIsVariety
  haveI hUs : U.IsSeparated := by
    haveI : IsSeparated sU := hUv.toIsSeparated
    refine ⟨?_⟩
    rw [show (Limits.terminal.from U) = sU ≫ (Limits.terminal.from (Spec (.of ℂ))) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  have hsetting : IsProjectiveSetting ℂ sY sU πY :=
    Mori.IsProjectiveSetting.of_isProjective hU hbc.isGrothendieckProjective_target hπY
  rcases hbig with hΔ | hKΔ
  · have hΓ : RDivisor.IsBigOver πY (Mori.RationalMap.transformDivisor φ Δ) :=
      IsBirationalContractionOver.isBigOver_transformDivisor hXn hYn hbc hΔ
    rw [← hsum]
    exact IsKawamataLogTerminal.isSemiampleOver_of_isBigOver hYp hU hπY hkltY hΓ hnef
  · have hD : RDivisor.IsBigOver πY
        (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)) :=
      IsBirationalContractionOver.isBigOver_transformDivisor hXn hYn hbc hKΔ
    rw [← hsum] at hD ⊢
    refine IsKawamataLogTerminal.isSemiampleOver hsetting hkltY hnef (a := 2) two_pos ?_ ?_
    · convert hnef using 1
      module
    · convert hD using 1
      module

end MMP.BCHM.RationalMap
