module
public import MMP.AlgebraicGeometry.MMP.Induction.ExistenceOfPlFlips
public import MMP.AlgebraicGeometry.MMP.Induction.SpecialFiniteness
public import MMP.AlgebraicGeometry.MMP.Induction.ExistenceOfLogTerminalModels
public import MMP.AlgebraicGeometry.MMP.Induction.Nonvanishing
public import MMP.AlgebraicGeometry.MMP.Induction.FinitenessOfModels
public import MMP.AlgebraicGeometry.MMP.Induction.FiniteGeneration

/-!
# Theorems A–F in a given dimension

The predicate `TheoremsAToF n` asserts that six statements all hold in dimension `n`: existence of
pl-flips (`ExistenceOfPlFlips`), special finiteness (`SpecialFiniteness`), existence of log
terminal models (`ExistenceOfLogTerminalModels`), non-vanishing (`Nonvanishing`), finiteness of
models (`FinitenessOfModels`) and finite generation (`FiniteGeneration`).

## Main definitions

* `TheoremsAToF`: Theorems A, B, C, D, E and F all hold in dimension `n`.

## Implementation notes

The predicate is a structure in `Prop` with one field for each theorem, so that each statement
is available by projection, e.g. `h.nonvanishing : Nonvanishing n`, and a proof is
built by anonymous constructor notation.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §1
-/

namespace MMP.BCHM

/-- *Theorems A–F hold in dimension `n`*: Theorem A (existence of pl-flips), Theorem B (special
finiteness), Theorem C (existence of log terminal models), Theorem D (non-vanishing), Theorem E
(finiteness of models) and Theorem F (finite generation) all hold in dimension `n`. -/
@[mmp "def_bmn_all_theorems"]
public structure TheoremsAToF (n : ℕ) : Prop where
  /-- Theorem A holds in dimension `n`. -/
  existenceOfPlFlips : ExistenceOfPlFlips n
  /-- Theorem B holds in dimension `n`. -/
  specialFiniteness : SpecialFiniteness n
  /-- Theorem C holds in dimension `n`. -/
  existenceOfLogTerminalModels : ExistenceOfLogTerminalModels n
  /-- Theorem D holds in dimension `n`. -/
  nonvanishing : Nonvanishing n
  /-- Theorem E holds in dimension `n`. -/
  finitenessOfModels : FinitenessOfModels n
  /-- Theorem F holds in dimension `n`. -/
  finiteGeneration : FiniteGeneration n

end MMP.BCHM
