module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.MinimalModel.Existence.TheoremsAToF
public import MMP.AlgebraicGeometry.MMP.Induction.SpecialFinitenessOfFiniteness
public import MMP.AlgebraicGeometry.MMP.Induction.LogTerminalModelsOfSpecialFiniteness
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.InductionStep
public import MMP.AlgebraicGeometry.MMP.FinitenessOfModels.FinitenessFromExistence
public import MMP.AlgebraicGeometry.MMP.FinitenessOfModels.FiniteGenerationFromExistence
public import MMP.AlgebraicGeometry.MMP.Induction.PlFlipsOfLogTerminalModels
public import MMP.AlgebraicGeometry.MMP.Induction.PlFlipsLowDimension
public import MMP.AlgebraicGeometry.MMP.MinimalModel.Existence.SpecialFinitenessDimZero
public import MMP.AlgebraicGeometry.MMP.MinimalModel.Existence.LogTerminalModelDimZero

/-!
# Induction on dimension for the existence of minimal models

For a natural number `n`, the proposition `TheoremsAToF n` is the conjunction of Theorems A–F of
[BCHM] in dimension `n`: the existence of pl flips (`ExistenceOfPlFlips`), special finiteness
(`SpecialFiniteness`), the existence of log terminal models (`ExistenceOfLogTerminalModels`),
non-vanishing (`Nonvanishing`), finiteness of models (`FinitenessOfModels`) and finite generation
(`FiniteGeneration`). If `TheoremsAToF d` holds for every `d < n`, then `TheoremsAToF n` holds.

The six statements in dimension `n` are obtained as follows:

* the existence of pl flips in dimension `n` holds by `existenceOfPlFlips_of_le_two` when `n ≤ 2`,
  and follows from the existence of log terminal models in dimension `n - 1` by
  `ExistenceOfLogTerminalModels.existenceOfPlFlips` when `n > 2`;
* special finiteness in dimension `n` holds by `specialFiniteness_zero` when `n = 0`, and follows
  from finiteness of models in dimension `n - 1` by `FinitenessOfModels.specialFiniteness_succ`
  when `n > 0`;
* the existence of log terminal models in dimension `n` holds by
  `existenceOfLogTerminalModels_zero` when `n = 0`, and follows from the existence of pl flips and
  special finiteness in dimension `n` by `ExistenceOfPlFlips.existenceOfLogTerminalModels` when
  `n > 0`;
* non-vanishing in dimension `n` follows from special finiteness and the existence of log terminal
  models in dimension `n`, together with non-vanishing in every dimension `d < n`, by
  `SpecialFiniteness.nonvanishing`;
* finiteness of models and finite generation in dimension `n` follow from the existence of log
  terminal models and non-vanishing in dimension `n`, by
  `ExistenceOfLogTerminalModels.finitenessOfModels` and
  `ExistenceOfLogTerminalModels.finiteGeneration`.

## Main results

* `theoremsAToF_of_forall_lt`: `TheoremsAToF d` for all `d < n` implies `TheoremsAToF n`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §1
-/

namespace MMP.BCHM

/-- If `TheoremsAToF d` holds for every dimension `d < n`, then `TheoremsAToF n` holds. -/
@[mmp "lem_bmn_step"]
public theorem theoremsAToF_of_forall_lt (n : ℕ) (h : ∀ d < n, TheoremsAToF d) :
    TheoremsAToF n := by
  have hA : ExistenceOfPlFlips n := by
    by_cases hn : n ≤ 2
    · exact existenceOfPlFlips_of_le_two hn
    · exact ExistenceOfLogTerminalModels.existenceOfPlFlips (by omega)
        (h (n - 1) (by omega)).existenceOfLogTerminalModels
  have hB : SpecialFiniteness n := by
    rcases n with _ | m
    · exact specialFiniteness_zero
    · exact FinitenessOfModels.specialFiniteness_succ (h m (by omega)).finitenessOfModels
  have hC : ExistenceOfLogTerminalModels n := by
    rcases n with _ | m
    · exact existenceOfLogTerminalModels_zero
    · exact ExistenceOfPlFlips.existenceOfLogTerminalModels (by omega) hA hB
  have hD : Nonvanishing n :=
    SpecialFiniteness.nonvanishing hB hC fun d hd => (h d hd).nonvanishing
  exact ⟨hA, hB, hC, hD, ExistenceOfLogTerminalModels.finitenessOfModels hC hD,
    ExistenceOfLogTerminalModels.finiteGeneration hC hD⟩

end MMP.BCHM
