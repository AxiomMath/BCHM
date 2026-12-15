module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Contraction.Defs
public import MMP.AlgebraicGeometry.Singularities.SncLogDiscrepancyFormula
public import MMP.AlgebraicGeometry.MMP.Contraction.SmallContractionBasics

/-!
Helpers of card `lem_bcv_scaling_positive_multiplicity`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bcv_scaling_positive_multiplicity` is a card.
-/

@[expose] public section

namespace Helpers_lem_bcv_scaling_positive_multiplicity

universe u

open CategoryTheory AlgebraicGeometry
open scoped WithZero
open MMP.Mori





/-- A section `g` generating the ideal of a prime divisor `P` on an affine open `U ∋ x` is a
non-unit at `x` exactly when `x ∈ P`. -/
lemma mem_support_iff_not_isUnit_germ {X : Scheme.{u}} (P : MMP.Mori.PrimeDivisor X)
    (U : X.affineOpens) (g : Γ(X, U)) (hg : P.idealSheaf.ideal U = Ideal.span {g}) {x : X}
    (hx : x ∈ (U : X.Opens)) :
    x ∈ P.support ↔ ¬ IsUnit (X.presheaf.germ U x hx g) := by
  change x ∈ P.idealSheaf.support ↔ _
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hx, hg, Scheme.mem_zeroLocus_iff,
    ← Scheme.mem_basicOpen X g x hx]
  refine ⟨fun h => h g (Ideal.subset_span rfl), fun h f hf => ?_⟩
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hf
  rw [Scheme.basicOpen_mul]
  exact fun h' => h h'.2

/-- The algebra map from the local ring at `x` to the function field sends the germ of `g` at
`x` to its germ at the generic point. -/
lemma algebraMap_germ {X : Scheme.{u}} [IsIntegral X] (U : X.Opens) (g : Γ(X, U)) {x : X}
    (hx : x ∈ U) :
    algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ U x hx g) =
      X.presheaf.germ U (genericPoint X) (((genericPoint_spec X).specializes trivial).mem_open
        U.isOpen hx) g := by
  change (X.presheaf.germ U x hx ≫ X.presheaf.stalkSpecializes _).hom g = _
  rw [TopCat.Presheaf.germ_stalkSpecializes]

/-- An `ℝ`-divisor is the sum of its coefficients times its prime components, enumerated by `e`. -/
lemma eq_sum_smul_toRDivisor {X : Scheme.{u}} (N : RDivisor X) {m : ℕ}
    (e : N.support ≃ Fin m) :
    N = ∑ j, N.coeff (e.symm j) •
      Divisor.toRDivisor (Finsupp.single (e.symm j : MMP.Mori.PrimeDivisor X) 1) := by
  ext Γ
  rw [MMP.Flips.coeff_sum_smul_toRDivisor,
    Equiv.sum_comp e.symm (fun P : N.support => N.coeff P *
      ((DivisorWithCoeffs.coeff (Finsupp.single (P : MMP.Mori.PrimeDivisor X) (1 : ℤ)) Γ : ℤ) : ℝ)),
    Finset.sum_coe_sort N.support (fun P => N.coeff P *
      ((DivisorWithCoeffs.coeff (Finsupp.single P (1 : ℤ)) Γ : ℤ) : ℝ))]
  by_cases hΓ : Γ ∈ N.support
  · rw [Finset.sum_eq_single Γ (fun P _ hP => by
      rw [DivisorWithCoeffs.coeff_single_of_ne hP]; simp) (absurd hΓ),
      DivisorWithCoeffs.coeff_single_self]
    simp
  · rw [Finset.sum_eq_zero (fun P hP => by
      rw [DivisorWithCoeffs.coeff_single_of_ne (by rintro rfl; exact hΓ hP)]; simp)]
    exact Finsupp.notMem_support_iff.mp hΓ

section

variable {k : Type u} [Field k] {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]


end

end Helpers_lem_bcv_scaling_positive_multiplicity
