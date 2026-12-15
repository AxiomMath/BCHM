module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.FiniteType
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.RelativeSectionAlgebra
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Morphisms.ProjectiveNormalizeBase
public import MMP.AlgebraicGeometry.Positivity.Big.FiniteBaseModification
public import MMP.AlgebraicGeometry.Positivity.PseudoEffective.FiniteBaseModification
public import MMP.AlgebraicGeometry.MMP.FiniteGeneration.FiniteBaseChange
public import MMP.AlgebraicGeometry.MMP.FiniteGeneration.QuasiProjectiveBase

/-!
# Finite generation of the log canonical ring

Let `(X, Δ)` be a klt pair with `K_X + Δ` `ℚ`-Cartier and `π : X ⟶ U` a projective morphism to a
quasi-projective complex variety `U`. If either `Δ` is big over `U` and `K_X + Δ` is
pseudo-effective over `U`, or `K_X + Δ` is big over `U`, then the section algebra
`R(π, K_X + Δ) = ⊕_{m ∈ ℕ} π_* 𝒪_X(⌊m(K_X + Δ)⌋)` is finitely generated over `U`.

The base need not be normal. Bigness over `U` makes `π` dominant, so `π` factors as
`X ⟶ Ũ ⟶ U` through the normalization `ν : Ũ ⟶ U`, a finite birational morphism from a normal
quasi-projective variety. Bigness and pseudo-effectivity over `U` pass to `Ũ`, the normal case
gives finite generation over `Ũ`, and finite generation passes along the finite morphism `ν`.

## Main results

* `Mori.IsQuasiProjectiveVariety.sectionAlgebraFiniteType`: under either bigness hypothesis, if
  `K_X + Δ` is `ℚ`-Cartier then `R(π, K_X + Δ)` is finitely generated over the quasi-projective
  variety `U`.

## Implementation notes

`X` and `U` are varieties over `ℂ` in `Scheme.{0}`, the scheme-theoretic properties of `X` are
instances, and `π` is a morphism over `ℂ`, `π ≫ s_U = s_X`. The normal case is
`BCHM.sectionAlgebraFiniteType_of_isBigOver_of_isQuasiProjectiveVariety`. The canonical divisor
`K` of `X` is explicit, and the klt condition `Flips.IsKawamataLogTerminal sX n K Δ` contains that
`(X, Δ)` is a log pair and that `K_X + Δ` is `ℝ`-Cartier.

The projectivity of `π` is not a separate hypothesis: both bigness over `U`
(`Mori.RDivisor.IsBigOver`) and pseudo-effectivity over `U` (`Mori.RDivisor.IsPseudoEffectiveOver`)
contain `IsGrothendieckProjective π`. That `X` is quasi-projective follows from the projectivity
of `π` over the quasi-projective `U`.

"`K_X + Δ` is `ℚ`-Cartier" means that the `ℝ`-divisor `K + Δ` is the image of a `ℚ`-Cartier
`ℚ`-divisor `D`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Theorem 1.2 (3)
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.IsQuasiProjectiveVariety

open MMP.Mori MMP.Flips MMP.BCHM

/-- **Finite generation of the log canonical ring** (BCHM Theorem 1.2 (3)). Let `U` be a
quasi-projective complex variety, `π : X ⟶ U` a morphism over `ℂ`, `K` a canonical divisor of `X`
of dimension `n` and `(X, Δ)` a klt pair such that either `Δ` is big over `U` and `K + Δ` is
pseudo-effective over `U`, or `K + Δ` is big over `U` (in either case `π` is projective). If
`K + Δ` is `ℚ`-Cartier, that is, the image of a `ℚ`-Cartier `ℚ`-divisor `D`, then the section
algebra `R(π, K + Δ)` is finitely generated over `U`. -/
@[mmp "thm_bmn_main_fg"]
public theorem sectionAlgebraFiniteType {n : ℕ}
    {U : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)} (hU : Mori.IsQuasiProjectiveVariety ℂ sU)
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] {π : X ⟶ U} (hπ : π ≫ sU = sX)
    {K : Divisor X} {Δ : RDivisor X} (hklt : IsKawamataLogTerminal sX n K Δ)
    {D : QDivisor X} (hD : D.toRDivisor = Divisor.toRDivisor K + Δ) (hDQ : D.IsQCartier)
    (hbig : (Δ.IsBigOver π ∧ (Divisor.toRDivisor K + Δ).IsPseudoEffectiveOver π) ∨
      (Divisor.toRDivisor K + Δ).IsBigOver π) :
    (Divisor.toRDivisor K + Δ).SectionAlgebraFiniteType π := by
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
  have hfg := sectionAlgebraFiniteType_of_isBigOver_of_isQuasiProjectiveVariety hUt hπ'' hklt hD
    hDQ hbig'
  exact DivisorWithCoeffs.SectionAlgebraFiniteType.comp hfg ν

end MMP.Mori.IsQuasiProjectiveVariety
