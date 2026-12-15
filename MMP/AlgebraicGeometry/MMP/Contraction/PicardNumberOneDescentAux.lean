module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyDefs
public import MMP.AlgebraicGeometry.MMP.Flip.Defs
public import MMP.AlgebraicGeometry.MMP.Contraction.Defs
public import MMP.AlgebraicGeometry.Intersection.ConeOfCurves.Relative
public import MMP.AlgebraicGeometry.Divisor.Principal
public import MMP.AlgebraicGeometry.Divisor.ExceptionalNullDivisor
public import MMP.AlgebraicGeometry.FiberSpace.NumericallyTrivialDescent

/-!
Helpers of card `lem_bcv_scaling_rho_one_descent`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bcv_scaling_rho_one_descent` is a card.
-/

@[expose] public section

namespace Helpers_lem_bcv_scaling_rho_one_descent

open CategoryTheory AlgebraicGeometry
open MMP.Mori




/-- A real combination of elements of an abelian group which has degree zero against a
homomorphism to `ℤ` is a real combination of elements of the kernel. -/
theorem exists_combination_of_sum_mul_eq_zero {H T : Type*} [AddCommGroup H]
    [AddCommGroup T] [Module ℝ T]
    (ι : H →+ T) (φ : H →+ ℤ) {m : ℕ} (s : Fin m → ℝ) (M : Fin m → H)
    (h : ∑ j, s j * (φ (M j) : ℝ) = 0) :
    ∃ (m' : ℕ) (c : Fin m' → ℝ) (Nn : Fin m' → H), (∀ j, φ (Nn j) = 0) ∧
      ∑ j, s j • ι (M j) = ∑ j, c j • ι (Nn j) := by
  classical
  by_cases hz : ∀ j, φ (M j) = 0
  · exact ⟨m, s, M, hz, rfl⟩
  · push Not at hz
    obtain ⟨i, hi⟩ := hz
    have ha : (φ (M i) : ℝ) ≠ 0 := by exact_mod_cast hi
    refine ⟨m, fun j => s j / φ (M i), fun j => φ (M i) • M j - φ (M j) • M i, fun j => ?_, ?_⟩
    · simp only [map_sub, map_zsmul, smul_eq_mul]; ring
    · have key : ∀ j, (s j / (φ (M i) : ℝ)) • ι (φ (M i) • M j - φ (M j) • M i) =
          s j • ι (M j) - (s j * (φ (M j) : ℝ) / (φ (M i) : ℝ)) • ι (M i) := by
        intro j
        simp only [map_sub, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, smul_sub, smul_smul]
        congr 2
        · field_simp
        · ring
      simp only [key, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.sum_div, h, zero_div,
        zero_smul, sub_zero]

/-- The degree of the class of a contracted curve. -/
theorem degree_relativeClass_eq {k : Type} [Field k] {X Z : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {f : X ⟶ Z} (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (C : ProperCurve sX)
    (hC : C.IsContractedBy f) :
    RelativeNumericalCurveClasses.degree sX f L (C.relativeClass f hC) = C.degree k L := by
  rw [ProperCurve.relativeClass, RelativeNumericalCurveClasses.degree_relativeNumericalClass]
  exact OneCycle.degree_cycle ℝ L C

end Helpers_lem_bcv_scaling_rho_one_descent
