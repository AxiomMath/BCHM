module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.BoundaryValuationsAux
public import MMP.AlgebraicGeometry.Toric.SplitFreeCoordinateAux

/-!
Helpers of card `lem_tzn1_qt_model_torific_components`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_model_torific_components` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_model_torific_components

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Helpers_lem_tzn1_qt_toric_valuations Helpers_lem_tzn1_qt_monoid_split





/-- The order of a monomial in the localization at a prime is additive. -/
lemma ord_of'_add {k : Type u} [Field k] {P' : Type u} [AddCommMonoid P']
    [IsDomain (AddMonoidAlgebra k P')] (P : Ideal (AddMonoidAlgebra k P')) [P.IsPrime]
    (a b : P') :
    Ring.ord (Localization.AtPrime P) (algebraMap _ (Localization.AtPrime P)
      (AddMonoidAlgebra.of' k P' (a + b))) =
      Ring.ord (Localization.AtPrime P) (algebraMap _ (Localization.AtPrime P)
        (AddMonoidAlgebra.of' k P' a)) +
      Ring.ord (Localization.AtPrime P) (algebraMap _ (Localization.AtPrime P)
        (AddMonoidAlgebra.of' k P' b)) := by
  have hne : algebraMap (AddMonoidAlgebra k P') (Localization.AtPrime P)
      (AddMonoidAlgebra.of' k P' b) ≠ 0 :=
    (map_ne_zero_iff _ (IsLocalization.injective (Localization.AtPrime P)
      P.primeCompl_le_nonZeroDivisors)).2 (of'_ne_zero b)
  rw [of'_add, map_mul, Ring.ord_mul _ (mem_nonZeroDivisors_of_ne_zero hne)]

lemma lift_of_aux' {P P' : Type*} [AddCommMonoid P] [AddCommMonoid P'] [IsCancelAdd P']
    (f : P →+ P') (m : P) :
    Algebra.GrothendieckAddGroup.lift ((Algebra.GrothendieckAddGroup.of (M := P')).comp f)
      (Algebra.GrothendieckAddGroup.of m) = Algebra.GrothendieckAddGroup.of (f m) := by
  have h := Equiv.symm_apply_apply (Algebra.GrothendieckAddGroup.lift (M := P)
    (G := Algebra.GrothendieckAddGroup P')) ((Algebra.GrothendieckAddGroup.of (M := P')).comp f)
  rw [Algebra.GrothendieckAddGroup.lift_symm_apply] at h
  have := congrArg (fun g : P →+ _ => g m) h
  simp only [AddMonoidHom.comp_apply] at this
  exact this




end Helpers_lem_tzn1_qt_model_torific_components
