module
public import Mathlib
public import MMP.Attr
public import MMP.Formalized.def_bqp_thm_c
public import MMP.Formalized.def_bqp_thm_d
public import MMP.Formalized.def_bqp_thm_f
public import MMP.Formalized.def_bfm_f_datum
public import MMP.Formalized.lem_bfd_projective_over_projective
public import MMP.Formalized.lem_bfm_e_to_f_1
public import MMP.Formalized.lem_bfm_e_to_f_1p
public import MMP.Formalized.lem_bfm_e_to_f_2
public import MMP.Formalized.lem_bfm_e_to_f_3

/-!
# Existence of log terminal models and non-vanishing imply finite generation

If existence of log terminal models (`ExistenceOfLogTerminalModels`) and non-vanishing
(`Nonvanishing`) hold in dimension `n`, then finite generation (`FiniteGeneration`) holds in
dimension `n`: for a klt pair `(X, A + B)` with `A` ample over a normal projective base `Z` and
`K_X + A + B` pseudo-effective over `Z`, the divisor `K_X + A + B` has a log terminal model over
`Z`, its section algebra is finitely generated when it is `ℚ`-Cartier, and the stable fixed divisor
behaves well near `A + B`.

## Main results

* `ExistenceOfLogTerminalModels.finiteGeneration`: `ExistenceOfLogTerminalModels n` and
  `Nonvanishing n` imply `FiniteGeneration n`.

## Implementation notes

The predicates `ExistenceOfLogTerminalModels`, `Nonvanishing` and `FiniteGeneration` are all stated
for varieties over `ℂ` in `Scheme.{0}`, and the implication holds for every `n`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, Lemma 8.1][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

/-- If existence of log terminal models (`ExistenceOfLogTerminalModels`) and non-vanishing
(`Nonvanishing`) hold in dimension `n`, then finite generation (`FiniteGeneration`) holds in
dimension `n`. -/
@[mmp "lem_bfm_e_to_f"]
public theorem ExistenceOfLogTerminalModels.finiteGeneration {n : ℕ}
    (hC : ExistenceOfLogTerminalModels n) (hD : Nonvanishing n) : FiniteGeneration n := by
  intro X sX _ _ _ _ _ Z sZ _ hZp π hπ hcomp K hK A hA0 hAQ hAamp B hB0 hklt hpseff
  have hXp : Mori.IsProjectiveVariety ℂ sX :=
    Mori.IsProjectiveVariety.of_isProjective hZp hπ hcomp
  have hF : IsFiniteGenerationDatum sX sZ π n K A B :=
    { comp_eq := hcomp
      isNormalVariety := ⟨hXp.toIsVariety, inferInstance⟩
      isProjectiveVariety := hXp
      isNormalVariety_base := ⟨hZp.toIsVariety, inferInstance⟩
      isProjectiveVariety_base := hZp
      isCanonicalDivisor := hK
      nonneg_A := hA0
      isQCartier := hAQ
      isRelativelyAmple := hAamp
      nonneg_B := hB0
      isKawamataLogTerminal := hklt
      isPseudoEffectiveOver := hpseff }
  exact ⟨hF.exists_isLogTerminalModel hC hD,
    fun D hDeq hDQ => hF.sectionAlgebraFiniteType hC hD D hDeq hDQ,
    hF.exists_pos_mem_stableFixedDivisorOver hC hD,
    hF.exists_fixedDivisorOver_subset_stableFixedDivisorOver hC hD⟩

end MMP.BCHM
