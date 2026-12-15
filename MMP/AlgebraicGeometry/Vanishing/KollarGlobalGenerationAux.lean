module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Vanishing.SncDirectImageCohomology
public import MMP.AlgebraicGeometry.Cohomology.ProjectionFormulaVectorBundle
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleBasics
public import MMP.AlgebraicGeometry.Vanishing.KodairaCharZero
public import MMP.AlgebraicGeometry.MMP.Threefold.CurveNegativity
public import MMP.AlgebraicGeometry.Positivity.RationalAmpleCombination

/-!
Helpers of card `prop_wpos_kollar_global_generation`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `prop_wpos_kollar_global_generation` is a card.
-/

@[expose] public section

namespace Helpers_prop_wpos_kollar_global_generation

open CategoryTheory AlgebraicGeometry MonoidalCategory
open MMP.Intersection.Scheme.Modules (tensorPow tensorZPow)



section KollarGlobalGenerationHelpers



/-- An invertible module is a line bundle (locally free of rank one). -/
theorem isLineBundle_of_isInvertible_aux {X : Scheme.{0}} (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] :
    MMP.Intersection.Scheme.Modules.IsLineBundle L := by
  intro x
  obtain ⟨U, hxU, ⟨e⟩⟩ :=
    (AlgebraicGeometry.isInvertible_iff_exists_restrict_iso_unit X L).1 ‹_› x
  exact ⟨U, hxU, ⟨e ≪≫ (Limits.coproductUniqueIso (fun _ : ULift.{0} (Fin 1) =>
    SheafOfModules.unit (U : Scheme.{0}).ringCatSheaf)).symm⟩⟩

/-- Tensor powers of an invertible module are invertible. -/
theorem isInvertible_tensorPow_aux {X : Scheme.{0}} (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (r : ℕ) :
    SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (tensorPow L r) := by
  induction r with
  | zero => exact Stacks.Ample.isInvertibleModule_unit X
  | succ n ih =>
    have h1 : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property (tensorPow L n) :=
      ih
    have h2 : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L := ‹_›
    exact Stacks.Chow.isInvertible_tensorObj (tensorPow L n) L






end KollarGlobalGenerationHelpers

end Helpers_prop_wpos_kollar_global_generation
