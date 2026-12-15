module
public import MMP.AlgebraicGeometry.MMP.FinitenessOfModels.FiniteGenerationDatum
public import MMP.AlgebraicGeometry.MMP.FinitenessOfModels.LogTerminalModelExistence

/-!
# Log terminal models for finite generation data

Assume the existence of log terminal models (`ExistenceOfLogTerminalModels`) and nonvanishing
(`Nonvanishing`) in dimension `n`. Let `(π, A, B)` be a finite generation datum
(`IsFiniteGenerationDatum`) of dimension `n`, with `π : X ⟶ Z`, and $\Delta = A + B$. Then
$K_X + \Delta$ has a log terminal model over `Z`.

## Main results

* `IsFiniteGenerationDatum.exists_isLogTerminalModel`: under `ExistenceOfLogTerminalModels n`
  and `Nonvanishing n`, $K_X + A + B$ has a log terminal model over `Z` for a finite generation
  datum `(π, A, B)` of dimension `n`.

## Implementation notes

`ExistenceOfLogTerminalModels` and `Nonvanishing` are stated for complex varieties in
`Scheme.{0}`, so the datum is taken with `k = ℂ` and `X Z : Scheme.{0}`. The conclusion provides
a locally noetherian normal scheme `Y` with a morphism `πY : Y ⟶ Z` over `ℂ` and a log terminal
model `φ : X ⤏ Y` of `K + A + B` over `Z`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], proof of Lemma 8.1
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- Assume `ExistenceOfLogTerminalModels n` and `Nonvanishing n`. If `(π, A, B)` is a finite
generation datum of dimension `n`, with `π : X ⟶ Z` and canonical divisor `K` of `X`, then
`K + A + B` has a log terminal model `φ : X ⤏ Y` over `Z`. -/
@[mmp "lem_bfm_e_to_f_1"]
public theorem IsFiniteGenerationDatum.exists_isLogTerminalModel {n : ℕ}
    {X Z : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sZ : Z ⟶ Spec (.of ℂ)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {π : X ⟶ Z} {K : Divisor X} {A : QDivisor X} {B : RDivisor X}
    (hF : IsFiniteGenerationDatum sX sZ π n K A B)
    (hC : ExistenceOfLogTerminalModels n) (hD : Nonvanishing n) :
    ∃ (Y : Scheme.{0}) (_ : IsLocallyNoetherian Y) (_ : IsNormal Y) (sY : Y ⟶ Spec (.of ℂ))
      (πY : Y ⟶ Z) (φ : X.RationalMap Y),
      πY ≫ sZ = sY ∧ RationalMap.IsLogTerminalModel sX sY π πY n K (A.toRDivisor + B) φ := by
  haveI := hF.isNormalVariety_base.2
  exact ExistenceOfLogTerminalModels.exists_isLogTerminalModel_of_isPseudoEffectiveOver hC hD
    hF.isProjectiveVariety_base hF.comp_eq rfl hF.isRelativelyAmple hF.nonneg_B
    hF.isKawamataLogTerminal hF.isPseudoEffectiveOver

end MMP.BCHM
