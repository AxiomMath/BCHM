module

public import Mathlib
public import MMP.Attr
public import MMP.RingTheory.Etale.AddMonoidAlgebra

/-!
Helpers of card `lem_tzn1_qt_drop_units_unit_roots`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_drop_units_unit_roots` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_drop_units_unit_roots

universe u v

open AlgebraicGeometry TensorProduct




section PushoutAux

variable {k : Type u} [CommRing k] {R P Q S : Type v} [AddCommMonoid R] [AddCommMonoid P] [AddCommMonoid Q] [AddCommMonoid S]


end PushoutAux

lemma one_tmul_injective (G : Type*) [AddCommGroup G] [Module.IsTorsionFree ℤ G] :
    Function.Injective (fun x : G => (1 : ℚ) ⊗ₜ[ℤ] x) := by
  have h : IsLocalizedModule (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ G 1) :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors ℤ) ℚ _).2
      (TensorProduct.isBaseChange ℤ G ℚ)
  intro x y hxy
  have h0 : TensorProduct.mk ℤ ℚ G 1 (x - y) = 0 := by
    simpa [TensorProduct.tmul_sub, sub_eq_zero] using hxy
  obtain ⟨s, hs⟩ :=
    (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ G 1)).1 h0
  have hs0 : (s : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero s
  have : (s : ℤ) • (x - y) = 0 := hs
  exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left hs0)

/-- The map `P → Pᵍᵖ ⊗ ℚ`, `p ↦ 1 ⊗ p`. -/
noncomputable abbrev iotaHom (P : Type v) [AddCommMonoid P] :
    P →+ ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P :=
  (TensorProduct.mk ℤ ℚ (Algebra.GrothendieckAddGroup P) 1).toAddMonoidHom.comp
    Algebra.GrothendieckAddGroup.of

lemma iotaHom_apply {P : Type v} [AddCommMonoid P] (p : P) :
    iotaHom P p = (1 : ℚ) ⊗ₜ[ℤ] Algebra.GrothendieckAddGroup.of p := rfl




end Helpers_lem_tzn1_qt_drop_units_unit_roots
