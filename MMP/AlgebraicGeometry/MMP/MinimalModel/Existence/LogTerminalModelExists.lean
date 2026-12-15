module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModel
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Morphisms.ProjectiveNormalizeBase
public import MMP.AlgebraicGeometry.Positivity.Big.FiniteBaseModification
public import MMP.AlgebraicGeometry.Positivity.PseudoEffective.FiniteBaseModification
public import MMP.AlgebraicGeometry.MMP.MinimalModel.Existence.LogTerminalModelFiniteBase
public import MMP.AlgebraicGeometry.MMP.MinimalModel.Existence.LogTerminalModelQuasiProjectiveBase

/-!
# Existence of log terminal models

Let `(X, Δ)` be a klt pair with `K_X + Δ` `ℝ`-Cartier and `π : X ⟶ U` a projective morphism to a
quasi-projective complex variety `U`. If either `Δ` is big over `U` and `K_X + Δ` is
pseudo-effective over `U`, or `K_X + Δ` is big over `U`, then `K_X + Δ` has a log terminal model
over `U`.

The base need not be normal. Bigness over `U` makes `π` dominant, so `π` factors as
`X ⟶ Ũ ⟶ U` through the normalization `ν : Ũ ⟶ U`, a finite birational morphism from a normal
quasi-projective variety. Bigness and pseudo-effectivity over `U` pass to `Ũ`,
`BCHM.exists_isLogTerminalModel_of_isBigOver_of_isQuasiProjectiveVariety` gives a log terminal
model over the normal base `Ũ`, and composing its structure morphism with `ν` gives a log terminal
model over `U`.

## Main results

* `Mori.IsQuasiProjectiveVariety.exists_isLogTerminalModel`: under either bigness hypothesis,
  `K_X + Δ` has a log terminal model over the quasi-projective variety `U`.

## Implementation notes

Varieties are over `ℂ` in `Scheme.{0}`, with structure morphisms `sX : X ⟶ Spec ℂ` and
`sU : U ⟶ Spec ℂ`. The scheme-theoretic properties of `X` are instances, and `π` is a morphism
over `ℂ`, that is `π ≫ sU = sX`. The canonical divisor `K` of `X` is explicit, and the klt
condition `Flips.IsKawamataLogTerminal sX n K Δ` contains that `(X, Δ)` is a log pair, that
`K + Δ` is `ℝ`-Cartier, that `X` is a normal variety and that `dim X = n`.

The projectivity of `π` is not a separate hypothesis: both bigness over `U`
(`Mori.RDivisor.IsBigOver`) and pseudo-effectivity over `U` (`Mori.RDivisor.IsPseudoEffectiveOver`)
contain `IsGrothendieckProjective π`. That `X` is quasi-projective follows from the projectivity of
`π` over the quasi-projective `U`.

The log terminal model is a normal scheme `Y` with a morphism `πY : Y ⟶ U` over `ℂ` and a rational
map `φ : X ⤏ Y` with `BCHM.RationalMap.IsLogTerminalModel`, which contains that `Y` is a
`ℚ`-factorial quasi-projective variety and that `πY` is projective.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Theorem 1.2 (1)
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.IsQuasiProjectiveVariety

open MMP.Mori MMP.Flips MMP.BCHM

/-- **Existence of log terminal models** (BCHM Theorem 1.2 (1)). Let `U` be a quasi-projective
complex variety, `π : X ⟶ U` a morphism over `ℂ`, `K` a canonical divisor of `X` of dimension
`n` and `(X, Δ)` a klt pair (so `K + Δ` is `ℝ`-Cartier) such that either `Δ` is big over `U` and
`K + Δ` is pseudo-effective over `U`, or `K + Δ` is big over `U` (in either case `π` is
projective). Then `K + Δ` has a log terminal model `φ : X ⤏ Y` over `U`. -/
@[mmp "thm_bmn_main_ltm"]
public theorem exists_isLogTerminalModel {n : ℕ}
    {U : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)} (hU : Mori.IsQuasiProjectiveVariety ℂ sU)
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] {π : X ⟶ U} (hπ : π ≫ sU = sX)
    {K : Divisor X} {Δ : RDivisor X} (hklt : IsKawamataLogTerminal sX n K Δ)
    (hbig : (Δ.IsBigOver π ∧ (Divisor.toRDivisor K + Δ).IsPseudoEffectiveOver π) ∨
      (Divisor.toRDivisor K + Δ).IsBigOver π) :
    ∃ (Y : Scheme.{0}) (_ : IsLocallyNoetherian Y) (_ : IsNormal Y) (sY : Y ⟶ Spec (.of ℂ))
      (πY : Y ⟶ U) (φ : X.RationalMap Y),
      πY ≫ sU = sY ∧ RationalMap.IsLogTerminalModel sX sY π πY n K Δ φ := by
  classical
  have hπp : IsGrothendieckProjective π := hbig.elim (·.1.1) (·.1)
  haveI hdom : IsDominant π := hbig.elim (·.1.2.1) (·.2.1)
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
  have hbig' : (Δ.IsBigOver π' ∧ (Divisor.toRDivisor K + Δ).IsPseudoEffectiveOver π') ∨
      (Divisor.toRDivisor K + Δ).IsBigOver π' := by
    rcases hbig with ⟨h1, h2⟩ | h1
    · exact Or.inl ⟨(RDivisor.isBigOver_comp_iff hbir hπp _).1 h1,
        RDivisor.IsPseudoEffectiveOver.of_comp_isFinite hbir hπ'p rfl h2⟩
    · exact Or.inr ((RDivisor.isBigOver_comp_iff hbir hπp _).1 h1)
  obtain ⟨Y, hYN, hYn, sY, πY, φ, hsY, hφ⟩ :=
    MMP.BCHM.exists_isLogTerminalModel_of_isBigOver_of_isQuasiProjectiveVariety hUt hπ'' hklt hbig'
  haveI := hYN
  haveI := hYn
  haveI hUvar : IsVariety ℂ sU := hU.toIsVariety
  haveI : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace sU
  haveI : QuasiSeparatedSpace U := quasiSeparatedSpace_of_quasiSeparated sU
  refine ⟨Y, hYN, hYn, sY, πY ≫ ν, φ, ?_, ?_⟩
  · rw [Category.assoc]; exact hsY
  · exact RationalMap.IsLogTerminalModel.comp_of_isFinite ν rfl hφ

end MMP.Mori.IsQuasiProjectiveVariety
