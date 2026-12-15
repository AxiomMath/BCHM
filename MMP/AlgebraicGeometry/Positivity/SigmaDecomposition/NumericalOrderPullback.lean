module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrder
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Singularities.CrepantBoundary
public import MMP.AlgebraicGeometry.Positivity.Big.AmpleBig
public import MMP.AlgebraicGeometry.Positivity.Big.BigPullback
public import MMP.AlgebraicGeometry.Positivity.AmpleHyperplaneDivisor
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.BirationalPullback
public import MMP.AlgebraicGeometry.Positivity.PseudoEffective.Pullback
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackLinear
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrderBigPerturbation
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrderLimit

/-!
# Numerical orders under a birational pull-back

Let `π : Y ⟶ X` be a birational morphism of smooth projective varieties over `ℂ`, `D` a
pseudo-effective `ℝ`-divisor on `X` with pull-back `π^*D`, and `(Y', g, E)` a divisor over `Y`. The
numerical order (`Mori.DivisorOver.sigma`) of `π^*D` along `(Y', g, E)` equals the numerical order
of `D` along the divisor `(Y', π ∘ g, E)` over `X`: `σ_{(Y',g,E)}(π^*D) = σ_{(Y',π∘g,E)}(D)`.

For an ample Cartier divisor `H` on `X`, the pull-back `π^*H` is big and `π^*D` is
pseudo-effective, so `σ_{(Y',g,E)}(π^*D)` is the limit as `ε → 0⁺` of the asymptotic orders
(`Mori.DivisorOver.asymptoticOrder`) of `π^*D + ε π^*H = π^*(D + ε H)` along `(Y', g, E)`. The
asymptotic order of `π^*(D + ε H)` along `(Y', g, E)` equals the asymptotic order of `D + ε H`
along `(Y', π ∘ g, E)`, and the asymptotic order of `D + ε H` along `(Y', π ∘ g, E)` tends to
`σ_{(Y',π∘g,E)}(D)` as `ε → 0⁺`.

## Main results

* `Mori.DivisorOver.sigma_of_isRCartierPullback`: `σ_{(Y',g,E)}(π^*D) = σ_{(Y',π∘g,E)}(D)`.

## Implementation notes

Varieties are over `ℂ`, so `X` and `Y` live in `Scheme.{0}`. Writing `sX : X ⟶ Spec ℂ` for the
structure morphism of `X`, the variety `Y` carries the structure morphism `π ≫ sX`, so a divisor
over `Y` is a `Mori.DivisorOver ℂ (π ≫ sX)`, and `(Y', π ∘ g, E)` is `Mori.IsPair.compDivisorOver`,
whose hypothesis that `Y` is normal follows from smoothness. Smoothness is
`AlgebraicGeometry.IsSmoothVariety`. The instances `IsLocallyNoetherian`, `CompactSpace` and
`IsNormal` follow from smoothness, and are assumed separately because `Mori.DivisorOver.sigma` and
`Mori.RDivisor.IsPseudoEffectiveOver` require the instances `IsLocallyNoetherian`, `CompactSpace`
and `IsNormal`. Projectivity of `X` is part of `Mori.RDivisor.IsPseudoEffectiveOver`, while
projectivity of `Y` is `IsGrothendieckProjective (π ≫ sX)`. The pull-back `π^*D` is a divisor `P`
with `Flips.IsRCartierPullback π D P`.

## References

* [N. Nakayama, *Zariski-decomposition and abundance*][Nakayama2004], III.1
-/

open CategoryTheory AlgebraicGeometry

open scoped ENNReal

namespace MMP.Mori.DivisorOver

/-- **Numerical orders under a birational pull-back.** Let `π : Y ⟶ X` be a birational morphism
of smooth projective varieties over `ℂ`, `Y` having structure morphism `π ≫ sX`, `D` a
pseudo-effective `ℝ`-divisor on `X` with pull-back `P = π^*D`, and `E = (Y', g, E)` a divisor
over `Y`. Then `σ_E(P) = σ_{(Y', π ∘ g, E)}(D)`. -/
@[mmp "lem_nak_sigma_pullback"]
public theorem sigma_of_isRCartierPullback {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] {π : Y ⟶ X}
    [IsSmoothVariety ℂ (π ≫ sX)] [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y]
    (hY : IsGrothendieckProjective (π ≫ sX)) (hπ : IsBirationalMorphism π) {D : RDivisor X}
    (hD : D.IsPseudoEffectiveOver sX) {P : RDivisor Y} (hP : MMP.Flips.IsRCartierPullback π D P)
    (E : DivisorOver ℂ (π ≫ sX)) :
    E.sigma P = (IsPair.compDivisorOver π ⟨inferInstance, inferInstance⟩ hπ E).sigma D := by
  classical
  haveI : IsIntegral X := (inferInstance : IsVariety ℂ sX).toIsIntegral
  haveI : IsIntegral Y := (inferInstance : IsVariety ℂ (π ≫ sX)).toIsIntegral
  haveI : IsDominant π := hπ.isDominant
  have hX : IsGrothendieckProjective sX := hD.1
  haveI : IsProper sX := hX.isProper
  haveI : IsProper (π ≫ sX) := hY.isProper
  haveI : IsProper π := IsProper.of_comp π sX
  obtain ⟨-, -, H, -, -, hH, -⟩ :=
    MMP.Flips.exists_isRelativelyAmpleCartier_divisorialSheaf_iso_pullback_twistOne sX hX
  have hHamp : MMP.Flips.IsRelativelyAmple sX (Divisor.toRDivisor H) := by
    have : MMP.Flips.IsRelativelyAmple sX (1 • Divisor.toRDivisor H) :=
      ⟨1, fun _ => 1, fun _ => H, le_rfl, fun _ => one_pos, fun _ => hH, by simp⟩
    simpa using this
  have hHc : MMP.Flips.IsCartierCombination (Divisor.toRDivisor H) :=
    ⟨1, fun _ => 1, fun _ => H, fun _ => hH.1, by simp [MMP.Flips.toRDivisor_eq_mapCoeffs]⟩
  obtain ⟨GH, hGH, -⟩ := MMP.Flips.existsUnique_isRCartierPullback π hHc
  have hPpseff : P.IsPseudoEffectiveOver (π ≫ sX) :=
    RDivisor.IsPseudoEffectiveOver.of_isRCartierPullback hY rfl hπ hD hP
  have hGHbig : GH.IsBigOver (π ≫ sX) :=
    RDivisor.IsBigOver.of_isRCartierPullback hY rfl hπ
      (RDivisor.isBigOver_of_isRelativelyAmple sX hX hHamp) hGH
  have hXn : IsNormalVariety ℂ sX := ⟨inferInstance, inferInstance⟩
  have hYn : IsNormalVariety ℂ (π ≫ sX) := ⟨inferInstance, inferInstance⟩
  set E' := IsPair.compDivisorOver π ⟨inferInstance, inferInstance⟩ hπ E with hE'
  have h1 := tendsto_asymptoticOrder_add_smul_of_isBigOver E hPpseff hGHbig
  have h2 := tendsto_asymptoticOrder_add_smul hX E' D hHamp
  have hcc0 : MMP.Flips.IsCartierCombination (0 : RDivisor Y) :=
    ⟨0, Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, by simp⟩
  have h3 : ∀ ε : ℝ, E.asymptoticOrder (P + ε • GH) =
      E'.asymptoticOrder (D + ε • Divisor.toRDivisor H) := by
    intro ε
    have hlin := MMP.Flips.IsRCartierPullback.smul_add_smul hP hGH 1 ε
    simp only [one_smul] at hlin
    have := asymptoticOrder_add_of_isRCartierPullback hXn hYn hπ hlin (G := 0) le_rfl hcc0
      (by simp) E
    have h0 : E.ord (0 : RDivisor Y) = 0 := by
      have hl := ord_smul_add_smul E hcc0 hcc0 1 1
      simp only [smul_zero, add_zero, one_mul] at hl
      linarith
    rw [h0] at this
    simpa using this
  have h1' : Filter.Tendsto (fun ε : ℝ => E'.asymptoticOrder (D + ε • Divisor.toRDivisor H))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (E.sigma P)) := by
    simpa only [h3] using h1
  exact tendsto_nhds_unique h1' h2

end MMP.Mori.DivisorOver
