module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.SpreadingOut.CanonicalDivisor
public import MMP.AlgebraicGeometry.MMP.Fourfold.TerminalChain.ComparisonLemmas
public import MMP.AlgebraicGeometry.Morphisms.Birational.GenericStalkMap
public import MMP.AlgebraicGeometry.Morphisms.Birational.FunctionFieldBijection
public import MMP.AlgebraicGeometry.Intersection.RCartierPresentation
public import MMP.AlgebraicGeometry.Positivity.RelativeNefSum
public import MMP.AlgebraicGeometry.Positivity.NumericallyTrivialNef
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform

/-!
Helpers of card `lem_bsl_terminal_negative_c`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bsl_terminal_negative_c` is a card.
-/

@[expose] public section

namespace Helpers_lem_bsl_terminal_negative_c

universe u

open CategoryTheory AlgebraicGeometry
open MMP.Mori MMP.Flips
attribute [local instance] AlgebraicGeometry.PrimeDivisor.integral




attribute [local instance] AlgebraicGeometry.PrimeDivisor.integral













/-- On a scheme all of whose prime divisors are Cartier, every `ℝ`-divisor is `ℝ`-Cartier. -/
theorem isCartierCombination_of_forall_isCartier_c {X : Scheme.{0}}
    [IsLocallyNoetherian X] [IsNormal X] (hcart : ∀ D : Divisor X, D.IsCartier)
    (D : RDivisor X) : IsCartierCombination D := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩
  | add D D' h h' => exact h.add h'
  | single P r =>
    refine ⟨1, fun _ => r, fun _ => Finsupp.single P 1,
      fun _ => hcart _, ?_⟩
    ext Q
    simp only [← MMP.Flips.toRDivisor_eq_mapCoeffs, Fin.sum_univ_one,
      DivisorWithCoeffs.coeff_smul, Divisor.coeff_toRDivisor, smul_eq_mul]
    by_cases hQ : P = Q
    · subst hQ
      simp [DivisorWithCoeffs.coeff]
    · simp [DivisorWithCoeffs.coeff, Finsupp.single_apply, hQ]

/-- The pull-back of a Cartier divisor is a pull-back in the sense of `ℝ`-divisors. -/
theorem isRCartierPullback_of_isPullback_c {X Y : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y] {f : Y ⟶ X} {L : Divisor X}
    (hL : L.IsCartier) {L' : Divisor Y}
    {hB : ∀ Z : irreducibleComponents Y, f (componentGenericPoint Y Z) ∉ L.supp}
    (h : L.IsPullback f hB L') :
    IsRCartierPullback f (Divisor.toRDivisor L) (Divisor.toRDivisor L') :=
  ⟨1, fun _ => 1, fun _ => L, fun _ => L', fun _ => hL, by simp, fun _ => ⟨hB, h⟩, by simp⟩

/-- `toRDivisor` is injective. -/
theorem toRDivisor_injective_c {X' : Scheme.{0}} {D D' : Divisor X'}
    (h : Divisor.toRDivisor D = Divisor.toRDivisor D') : D = D' := by
  refine Finsupp.ext fun P => ?_
  have h2 : ((D.coeff P : ℤ) : ℝ) = ((D'.coeff P : ℤ) : ℝ) := by
    have := congrArg (fun E : RDivisor X' => E.coeff P) h
    simpa only [Divisor.coeff_toRDivisor] using this
  exact Int.cast_injective h2





end Helpers_lem_bsl_terminal_negative_c
