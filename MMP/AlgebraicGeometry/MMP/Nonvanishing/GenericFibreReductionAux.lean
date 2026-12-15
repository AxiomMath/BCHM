module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.SpreadingOut.GeometricGenericFibre

/-!
Helpers of card `thm_bfd_generic_fibre_nonvanishing`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `thm_bfd_generic_fibre_nonvanishing` is a card.
-/

@[expose] public section

namespace Helpers_thm_bfd_generic_fibre_nonvanishing

open CategoryTheory AlgebraicGeometry
open MMP.Mori MMP.Flips




theorem alg_of_surj_finite {A B C : Type*} [Field A] [Field B] [Field C]
    (res : A →+* B) (hres : Function.Surjective res) (φ : B →+* C) (hφ : φ.Finite) :
    letI := (φ.comp res).toAlgebra; Algebra.IsAlgebraic A C := by
  letI := (φ.comp res).toAlgebra
  letI := φ.toAlgebra
  haveI : Module.Finite B C := RingHom.finite_algebraMap.mp hφ
  refine ⟨fun x => ?_⟩
  obtain ⟨p, hp, hpx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := B) x
  obtain ⟨p', rfl⟩ := Polynomial.map_surjective res hres p
  refine ⟨p', fun h0 => hp (by rw [h0, Polynomial.map_zero]), ?_⟩
  have key : Polynomial.aeval x (Polynomial.map res p') = Polynomial.aeval x p' := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]
    rfl
  rw [← key]
  exact hpx


end Helpers_thm_bfd_generic_fibre_nonvanishing
