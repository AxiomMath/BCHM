module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.LogCanonicalOneResolution
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Resolution.Principalization.SimultaneousLogResolution
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Divisor.Canonical.Compatible
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforward
public import MMP.AlgebraicGeometry.SpreadingOut.CanonicalDivisor
public import MMP.AlgebraicGeometry.Curves.PluricanonicalSectionsSeparatePoints
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform

/-!
Helpers of card `lem_bcv_polytopal`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bcv_polytopal` is a card.
-/

@[expose] public section

namespace Helpers_lem_bcv_polytopal

universe u

open CategoryTheory AlgebraicGeometry
open MMP.Mori MMP.Flips





section Geometry

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [LocallyOfFiniteType sX]








end Geometry

section Polyhedra




theorem ratAffineForm_single_polytopal {r : ℕ} (i : Fin r) (x : Fin r → ℝ) :
    MMP.Fourfold.ratAffineForm ((Pi.single i (1 : ℚ) : Fin r → ℚ), (0 : ℚ)) x = x i := by
  unfold MMP.Fourfold.ratAffineForm
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_apply, hj]
  · simp

theorem ratAffineForm_neg_single_polytopal {r : ℕ} (i : Fin r) (x : Fin r → ℝ) :
    MMP.Fourfold.ratAffineForm ((-Pi.single i (1 : ℚ) : Fin r → ℚ), (1 : ℚ)) x = 1 - x i := by
  unfold MMP.Fourfold.ratAffineForm
  rw [Finset.sum_eq_single i]
  · simp
    ring
  · intro j _ hj
    simp [Pi.single_apply, hj]
  · simp

theorem ratAffineForm_neg_polytopal {r : ℕ} (a : Fin r → ℚ) (c : ℚ) (x : Fin r → ℝ) :
    MMP.Fourfold.ratAffineForm ((fun i => -a i), 1 - c) x = 1 - (∑ i, (a i : ℝ) * x i + c) := by
  simp [MMP.Fourfold.ratAffineForm, Finset.sum_neg_distrib, neg_mul]
  ring


/-- A finite set of prime divisors is enumerated by `Fin r`. -/
theorem exists_enum_polytopal {α : Type*} (S : Finset α) :
    ∃ (r : ℕ) (E : Fin r → α), Function.Injective E ∧ (∀ P, P ∈ S ↔ ∃ i, E i = P) ∧
      ∀ h : α → ℝ, ∑ P ∈ S, h P = ∑ i, h (E i) := by
  refine ⟨S.card, fun i => (S.equivFin.symm i).1, fun i j hij => ?_, fun P => ?_, fun h => ?_⟩
  · exact S.equivFin.symm.injective (Subtype.ext hij)
  · constructor
    · intro hP
      exact ⟨S.equivFin ⟨P, hP⟩, by simp⟩
    · rintro ⟨i, rfl⟩
      exact (S.equivFin.symm i).2
  · rw [← Finset.sum_coe_sort S h]
    exact (Fintype.sum_equiv S.equivFin.symm (fun i => h (S.equivFin.symm i).1)
      (fun s => h s.1) fun i => rfl).symm

end Polyhedra

section Main

variable {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]




end Main

end Helpers_lem_bcv_polytopal
