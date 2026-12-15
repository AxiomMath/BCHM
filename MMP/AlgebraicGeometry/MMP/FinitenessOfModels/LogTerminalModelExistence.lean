module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Induction.ExistenceOfLogTerminalModels
public import MMP.AlgebraicGeometry.MMP.Induction.Nonvanishing
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModel
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Positivity.PseudoEffectiveDominant
public import MMP.AlgebraicGeometry.Positivity.Big.AmplePlusEffectiveBigOver

/-!
# Log terminal models of klt pairs whose boundary has an ample part

Assume the existence of log terminal models (`ExistenceOfLogTerminalModels n`) and non-vanishing
(`Nonvanishing n`) in dimension `n`. Let `π : X ⟶ U` be a morphism of complex varieties with `U` a
normal projective variety, and let `(X, Δ)` be a klt pair of dimension `n` with `Δ = A + B`, where
`A` is a `π`-ample `ℝ`-Cartier divisor and `B ≥ 0`, such that `K_X + Δ` is pseudo-effective over
`U`. Then `K_X + Δ` has a log terminal model over `U`.

Indeed `π` is dominant, so `Δ`, being ample plus effective over `U`, is big over `U`;
non-vanishing gives `D ≥ 0` with `K_X + Δ ∼_{ℝ,U} D`, and the existence of log terminal models
for such pairs then gives the log terminal model.

## Main results

* `ExistenceOfLogTerminalModels.exists_isLogTerminalModel_of_isPseudoEffectiveOver`: under
  `ExistenceOfLogTerminalModels n` and `Nonvanishing n`, a klt pair `(X, A + B)` with `A` ample
  over `U`, `B ≥ 0` and `K_X + A + B` pseudo-effective over `U` has a log terminal model over `U`.

## Implementation notes

The setting is that of `ExistenceOfLogTerminalModels` and `Nonvanishing`: varieties over `ℂ` in
`Scheme.{0}`, the scheme-theoretic properties of `X` as instances, and `π` a morphism over `ℂ`,
`π ≫ s_U = s_X`. The canonical divisor `K` of `X` is explicit; the klt condition
`IsKawamataLogTerminal sX n K Δ` contains that `(X, Δ)` is a log pair, that `X` is a normal
variety and, through `K.IsCanonicalDivisor sX n`, that `dim X = n`.

Lemma 7.1 of [BCHM] also assumes that `X` is projective. This is not a hypothesis here:
pseudo-effectivity over `U` (`RDivisor.IsPseudoEffectiveOver`) contains the projectivity of `π`,
and that together with the projectivity of `U` is all that `ExistenceOfLogTerminalModels n` and
`Nonvanishing n` require of `X`.

The `π`-ample `ℝ`-Cartier divisor `A` is `IsRelativelyAmple π A`, a positive real combination of
`π`-ample Cartier divisors. The decomposition of `Δ` is the hypothesis `hΔ : Δ = A + B`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], proof of Lemma 7.1 and of Theorem F
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- **Log terminal models exist for klt boundaries with an ample part.** Assume
`ExistenceOfLogTerminalModels n` and `Nonvanishing n`. Let `U` be a normal projective complex
variety, `π : X ⟶ U` a morphism over `ℂ`, `K` a canonical divisor of `X` of dimension `n`, and
`Δ = A + B` with `A` an `ℝ`-Cartier divisor ample over `U` and `B ≥ 0`, such that `(X, Δ)` is klt
and `K + Δ` is pseudo-effective over `U`. Then `K + Δ` has a log terminal model `φ : X ⤏ Y` over
`U`. -/
@[mmp "lem_bfm_ltm_exists"]
public theorem ExistenceOfLogTerminalModels.exists_isLogTerminalModel_of_isPseudoEffectiveOver
    {n : ℕ} (hC : ExistenceOfLogTerminalModels n) (hD : Nonvanishing n)
    {U : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)} [IsNormal U] (hU : Mori.IsProjectiveVariety ℂ sU)
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] {π : X ⟶ U} (hπ : π ≫ sU = sX)
    {K : Divisor X} {Δ A B : RDivisor X} (hΔ : Δ = A + B)
    (hA : MMP.Flips.IsRelativelyAmple π A) (hB : 0 ≤ B)
    (hklt : IsKawamataLogTerminal sX n K Δ)
    (hpseff : (Divisor.toRDivisor K + Δ).IsPseudoEffectiveOver π) :
    ∃ (Y : Scheme.{0}) (_ : IsLocallyNoetherian Y) (_ : IsNormal Y) (sY : Y ⟶ Spec (.of ℂ))
      (πY : Y ⟶ U) (φ : X.RationalMap Y),
      πY ≫ sU = sY ∧ RationalMap.IsLogTerminalModel sX sY π πY n K Δ φ := by
  haveI : IsDominant π := RDivisor.IsPseudoEffectiveOver.isDominant hpseff
  have hbig : Δ.IsBigOver π := by
    refine RDivisor.isBigOver_of_rLinearlyEquivalentOver_add (A := A) (B := B) hU.toIsVariety π
      hpseff.1 hA hB ?_
    rw [← hΔ]
    exact ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, by simp⟩
  obtain ⟨D, hD0, hlin⟩ := hD U sU hU X sX π hpseff.1 hπ K Δ hklt hbig hpseff
  exact hC U sU hU X sX π hπ K Δ hklt hbig D (DivisorWithCoeffs.isEffective_iff_nonneg.2 hD0) hlin

end MMP.BCHM
