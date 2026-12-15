module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.LinearSeries
public import MMP.AlgebraicGeometry.Cohomology.CastelnuovoMumford.MumfordStepVanishingAux
public import MMP.AlgebraicGeometry.Cohomology.ProperCoherentSections

/-!
Helpers of card `lem_wpos_regularity_increases`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_wpos_regularity_increases` is a card.
-/

@[expose] public section

namespace Helpers_lem_wpos_regularity_increases

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open Stacks.RelativeVeryAmple Helpers_lem_wpos_mumford_step_vanishing
open Helpers_lem_wpos_mumford_step_vanishing
open Stacks.RelativeVeryAmple Helpers_lem_wpos_mumford_step_vanishing




/-! ### Integral tensor powers -/

section TensorPow

variable {X : Scheme.{u}} (B : X.Modules) [Stacks.Ample.IsInvertibleModule X B]

/-- The dual of `B` is the tensor power `B^{⊗ -1}`. -/
noncomputable def dualSheafIsoTensorPowModuleNegOne :
    Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf B ≅
      Stacks.Ample.tensorPowModule X B (-1) :=
  Stacks.AlgebraicGeometry.ReflexiveModules.dualSheafIsoOfIso
      (Stacks.Ample.tensorPowModuleOneIso X B) ≪≫
    (Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf X.presheaf
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) _ _
      (Stacks.Ample.tensorPowModuleAddIso X B 1 (-1) ≪≫
        Stacks.RelativeVeryAmple.tensorPowModuleCongr X B (add_neg_cancel (1 : ℤ)) ≪≫
        Stacks.Ample.tensorPowModuleZeroIso X B)).symm

theorem nonempty_tensorPow_iso_tensorPowModule_mul (M : X.Modules) (k : ℤ)
    (e : M ≅ Stacks.Ample.tensorPowModule X B k) (n : ℕ) :
    Nonempty (MMP.Intersection.Scheme.Modules.tensorPow M n ≅
      Stacks.Ample.tensorPowModule X B (n * k)) := by
  induction n with
  | zero =>
    exact ⟨(Stacks.Ample.tensorPowModuleZeroIso X B).symm ≪≫
      Stacks.RelativeVeryAmple.tensorPowModuleCongr X B (by simp)⟩
  | succ n ih =>
    obtain ⟨e'⟩ := ih
    exact ⟨(tensorIso e' e : _ ⊗ M ≅ _ ⊗ _) ≪≫ Stacks.Ample.tensorPowModuleAddIso X B _ _ ≪≫
      Stacks.RelativeVeryAmple.tensorPowModuleCongr X B (by push_cast; ring)⟩

/-- The integral tensor power `B^{⊗ k}` is Stacks' `tensorPowModule X B k`. -/
theorem nonempty_tensorZPow_iso_tensorPowModule (k : ℤ) :
    Nonempty (MMP.Intersection.Scheme.Modules.tensorZPow B k ≅
      Stacks.Ample.tensorPowModule X B k) := by
  cases k with
  | ofNat n =>
    obtain ⟨e⟩ := nonempty_tensorPow_iso_tensorPowModule_mul B B 1
      (Stacks.Ample.tensorPowModuleOneIso X B).symm n
    exact ⟨e ≪≫ Stacks.RelativeVeryAmple.tensorPowModuleCongr X B (by simp)⟩
  | negSucc n =>
    obtain ⟨e⟩ := nonempty_tensorPow_iso_tensorPowModule_mul B
      (Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf B) (-1)
      (dualSheafIsoTensorPowModuleNegOne B) (n + 1)
    exact ⟨e ≪≫ Stacks.RelativeVeryAmple.tensorPowModuleCongr X B
      (by rw [Int.negSucc_eq]; push_cast; ring)⟩

/-- `𝓕 ⊗ B^{⊗ k}` is the tensor product of `𝓕` with `Stacks.Ample.tensorPowModule X B k`. -/
theorem nonempty_tensor_tensorZPow_iso (F : X.Modules) (k : ℤ) :
    Nonempty (F ⊗ MMP.Intersection.Scheme.Modules.tensorZPow B k ≅
      Stacks.RelativeVeryAmple.tensorModules X F (Stacks.Ample.tensorPowModule X B k)) := by
  obtain ⟨e⟩ := nonempty_tensorZPow_iso_tensorPowModule B k
  exact ⟨(Stacks.RelativeVeryAmple.tensorModulesMapIso X (Iso.refl F) e :
    Stacks.RelativeVeryAmple.tensorModules X F _ ≅ _)⟩

end TensorPow

/-! ### Dimension shifting along the tensored Koszul complex -/

section Step


variable {X : Scheme.{u}} {ι : Type u} [Fintype ι] [LinearOrder ι] (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A] (u : SheafOfModules.free (R := X.ringCatSheaf) ι ⟶ A)

theorem isZero_per_S {D : Type*} [Category D] [Abelian D] (Φ : X.Modules ⥤ D)
    [Φ.Additive] (F : X.Modules) (n : ℤ) (q : ℕ) (S : Finset ι) :
    IsZero ((Φ.rightDerived q).obj
      ((Tf (tensorModules X F (Stacks.Ample.tensorPowModule X A n))).obj
        ((cube A u).obj (OrderDual.toDual S)))) ↔
    IsZero ((Φ.rightDerived q).obj
      (tensorModules X F (Stacks.Ample.tensorPowModule X A (n - S.card)))) := by
  obtain ⟨e⟩ := cube_iso A u S
  obtain ⟨e'⟩ := nonempty_tensor_pow A F _ _ n e
  have e'' : (Tf (tensorModules X F (Stacks.Ample.tensorPowModule X A n))).obj
      ((cube A u).obj (OrderDual.toDual S)) ≅
      tensorModules X F (Stacks.Ample.tensorPowModule X A (n - S.card)) :=
    e' ≪≫ eqToIso (by rw [show -(S.card : ℤ) + n = n - S.card by ring])
  exact ((Φ.rightDerived q).mapIso e'').isZero_iff






end Step

section Chain



end Chain

section Step'



end Step'

end Helpers_lem_wpos_regularity_increases
