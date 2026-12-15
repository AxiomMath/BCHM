module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogCanonicalModel
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.MMP.MinimalModel.Existence.LcModelQuasiProjectiveBase
public import MMP.AlgebraicGeometry.Morphisms.ProjectiveNormalizeBase
public import MMP.AlgebraicGeometry.Positivity.Big.FiniteBaseModification
public import MMP.AlgebraicGeometry.MMP.MinimalModel.Existence.LogTerminalModelFiniteBase
public import MMP.AlgebraicGeometry.MMP.MinimalModel.Existence.SemiampleModelAmpleModel
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleAffineComp
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverQuasiProjective
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionComp
public import MMP.AlgebraicGeometry.MMP.Contraction.ProperBirationalContraction
public import MMP.AlgebraicGeometry.Morphisms.Birational.PartialMapComp

/-!
# Existence of log canonical models

Let `(X, Δ)` be a klt pair with `K_X + Δ` `ℝ`-Cartier and `π : X ⟶ U` a projective morphism to a
quasi-projective complex variety `U`. If `K_X + Δ` is big over `U`, then `K_X + Δ` has a log
canonical model over `U`.

## Main results

* `Mori.IsQuasiProjectiveVariety.exists_isLogCanonicalModel`: if `K_X + Δ` is big over the
  quasi-projective variety `U`, then it has a log canonical model over `U`.

## Implementation notes

Varieties are schemes over `ℂ` in `Scheme.{0}`, the scheme-theoretic properties of `X` are
instances, and `π` is a morphism over `ℂ`, `π ≫ s_U = s_X`. The canonical divisor `K` of `X` is
explicit, and the klt hypothesis on `(X, Δ)` contains that `(X, Δ)` is a log pair, that `K_X + Δ`
is `ℝ`-Cartier, that `X` is a normal variety and that `dim X = n`.

The only positivity hypothesis is bigness of `K_X + Δ` over `U`. The projectivity of `π` is not a
separate hypothesis: bigness over `U` (`Mori.RDivisor.IsBigOver`) contains
`IsGrothendieckProjective π`. The quasi-projectivity of `X` follows from the projectivity of `π`
over the quasi-projective variety `U`.

The log canonical model is a normal scheme `Y` with a morphism `π_Y : Y ⟶ U` over `ℂ` and a
rational map `φ : X ⤏ Y` with `BCHM.RationalMap.IsLogCanonicalModel`, which contains that `Y` is a
quasi-projective variety, that `π_Y` is projective, that `φ` is a birational contraction over `U`,
and that `φ` is, with some `ℝ`-divisor on `Y`, an ample model of `K_X + Δ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Theorem 1.2 (2)
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.IsQuasiProjectiveVariety

open MMP.Mori MMP.Flips MMP.BCHM

/-- A birational rational map is dominant. -/
private theorem isDominant_of_isBirational_lcm {X Y : Scheme.{0}} {φ : X.RationalMap Y}
    (hφ : Mori.RationalMap.IsBirational φ) : φ.IsDominant := by
  obtain ⟨e, rfl⟩ := hφ
  exact (Scheme.PartialMap.isDominant_toRationalMap_iff _).mpr
    e.isDominant_toPartialMap_hom

/-- **Existence of log canonical models** ([BCHM], Theorem 1.2 (2)). Let `U` be a quasi-projective
complex variety, `π : X ⟶ U` a morphism over `ℂ`, `K` a canonical divisor of `X` of dimension
`n` and `(X, Δ)` a klt pair (so `K + Δ` is `ℝ`-Cartier) such that `K + Δ` is big over `U` (so `π`
is projective). Then `K + Δ` has a log canonical model `φ : X ⤏ Y` over `U`. -/
@[mmp "thm_bmn_main_lcm"]
public theorem exists_isLogCanonicalModel {n : ℕ}
    {U : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)} (hU : Mori.IsQuasiProjectiveVariety ℂ sU)
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] {π : X ⟶ U} (hπ : π ≫ sU = sX)
    {K : Divisor X} {Δ : RDivisor X} (hklt : IsKawamataLogTerminal sX n K Δ)
    (hbig : (Divisor.toRDivisor K + Δ).IsBigOver π) :
    ∃ (Y : Scheme.{0}) (_ : IsLocallyNoetherian Y) (_ : IsNormal Y) (sY : Y ⟶ Spec (.of ℂ))
      (πY : Y ⟶ U) (φ : X.RationalMap Y),
      πY ≫ sU = sY ∧ RationalMap.IsLogCanonicalModel sX sY π πY n K Δ φ := by
  classical
  have hπp : IsGrothendieckProjective π := hbig.1
  haveI hdom : IsDominant π := hbig.2.1
  have hXv : IsNormalVariety ℂ sX := hklt.1.isNormalVariety
  have hXv' : IsNormalVariety ℂ (π ≫ sU) := by rw [hπ]; exact hXv
  obtain ⟨Ũ, ν, π', hUt, hŨN, hfin, hbir, -, -, hπ'p, hcomp⟩ :=
    MMP.exists_normalization_factorization_of_isDominant (k := ℂ) sU hU π hXv' hπp
  haveI := hŨN
  haveI := hfin
  subst hcomp
  haveI : IsIntegral Ũ := (hUt.toIsVariety).toIsIntegral
  haveI : IsIntegral U := hU.toIsVariety.toIsIntegral
  haveI : IrreducibleSpace X := inferInstance
  have hπ'' : π' ≫ (ν ≫ sU) = sX := by rw [← Category.assoc]; exact hπ
  have hbig' : (Divisor.toRDivisor K + Δ).IsBigOver π' :=
    (RDivisor.isBigOver_comp_iff hbir hπp _).1 hbig
  obtain ⟨Y, hYLN, hYN, hYC, sY, πY, φ, hπYs, hφ, Z, hZLN, hZN, hZC, sZ, πZ, h, H, G, hZnv,
    hπZp, hπZs, hbc, hhπ, hamp, hpb, hlin⟩ :=
    MMP.BCHM.exists_isLogTerminalModel_isBirationalContraction_of_isBigOver hUt hπ'' hklt hbig'
  haveI := hYLN
  haveI := hYN
  haveI := hYC
  haveI := hZLN
  haveI := hZN
  haveI := hZC
  haveI hUvar : IsVariety ℂ sU := hU.toIsVariety
  haveI : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace sU
  haveI : QuasiSeparatedSpace U := quasiSeparatedSpace_of_quasiSeparated sU
  haveI : IsSeparated sU := hUvar.toIsSeparated
  haveI hUs : U.IsSeparated := ⟨by rw [← Limits.terminal.comp_from sU]; infer_instance⟩
  have hltmU := RationalMap.IsLogTerminalModel.comp_of_isFinite ν rfl hφ
  have hbcφ := hltmU.isNegative.isBirationalContractionOver
  have hπZ' : IsGrothendieckProjective (πZ ≫ ν) :=
    MMP.isProjective_comp hπZp (Stacks.FiniteMorphismProjective.isProjective_of_isFinite ν)
  have hZs' : (πZ ≫ ν) ≫ sU = sZ := by rw [Category.assoc]; exact hπZs
  haveI : IsIntegral Z := hZnv.1.toIsIntegral
  have hZqp : Mori.IsQuasiProjectiveVariety ℂ sZ :=
    Mori.IsQuasiProjectiveVariety.of_isGrothendieckProjective hU hπZ' hZs'
  have hnp : RationalMap.IsNonPositive sX sY (π' ≫ ν) (πY ≫ ν) φ
      (Divisor.toRDivisor K + Δ) := by
    obtain ⟨W, p, q, hres, hl, hn, pD, qD, h1, h2, h3, h4, -⟩ :=
      hltmU.isNegative.exists_commonResolution
    exact ⟨hbcφ, W, p, q, hres, hl, hn, pD, qD, h1, h2, h3, h4⟩
  have hhc := hbc.toIsContraction
  have hhZ' : h ≫ (πZ ≫ ν) = πY ≫ ν := by rw [← Category.assoc, hhπ]
  have hamp' : Flips.IsRelativelyAmple (πZ ≫ ν) H := by
    obtain ⟨m, r, L, hm, hr, hL, hA⟩ := hamp
    exact ⟨m, r, L, hm, hr, fun j => Flips.IsRelativelyAmpleCartier.comp ν (hL j), hA⟩
  have hΔ : IsLogPair sX Δ :=
    ⟨hXv, DivisorWithCoeffs.isEffective_iff_nonneg.2 fun P => (hklt.1.isBoundary P).1,
      n, K, hklt.2.1, hklt.2.2.1⟩
  have hamodel := RationalMap.IsNonPositive.isAmpleModel_compHom hU hπ hklt.2.1 hΔ hnp
    hπZ' hhc hhZ' hamp' hpb hlin
  have hYv : Mori.IsVariety ℂ sY := hltmU.isQuasiProjectiveVariety_target.toIsVariety
  haveI : IsIntegral Y := hYv.toIsIntegral
  haveI : Nonempty Y := inferInstance
  haveI hdomφ : φ.IsDominant := isDominant_of_isBirational_lcm hbcφ.isBirational
  have hbirh : IsBirationalMorphism h :=
    (IsBirationalContraction.surjective_and_isBirational (k := ℂ) hbc).2
  haveI : IsProper h := hhc.isProper
  have hhbc : RationalMap.IsBirationalContractionOver (πY ≫ ν) (πZ ≫ ν) h.toRationalMap :=
    RationalMap.isBirationalContractionOver_toRationalMap hYv hZnv hhc.comp_eq hbirh
      hbcφ.isGrothendieckProjective_target hπZ' hhZ'
  have hcomp := RationalMap.IsBirationalContractionOver.comp (sX := sX) hbcφ hhbc hXv
  rw [Scheme.RationalMap.comp_toRationalMap] at hcomp
  refine ⟨Z, hZLN, hZN, sZ, πZ ≫ ν, φ.compHom h, hZs', ?_⟩
  exact ⟨hltmU.isLogCanonical, hZqp, hcomp, H, hamodel⟩

end MMP.Mori.IsQuasiProjectiveVariety
