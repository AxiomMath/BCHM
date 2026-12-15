module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.AddDivisorAvoidingCentresLcAux
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyCanonicalChoice
public import MMP.AlgebraicGeometry.MMP.Threefold.CurveNegativity

/-!
Helpers of card `lem_bfm_polyope_qfactorial`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bfm_polyope_qfactorial` is a card.
-/

@[expose] public section

namespace Helpers_lem_bfm_polyope_qfactorial

open CategoryTheory AlgebraicGeometry
open MMP.Mori MMP.Flips
open scoped Pointwise




section Aux

variable {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]



theorem isLogCanonical_of_klt_aux {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
    (h : IsKawamataLogTerminal sX n K Δ) : IsLogCanonical sX n K Δ :=
  (isLogCanonical_iff_logDiscrepancy sX n K Δ).2
    ⟨h.1, h.2.1, h.2.2.1, fun F hF b hb => (h.2.2.2 F hF b hb).le⟩


/-- If `Supp (∑ Hₖ)` lies in `Supp Θ`, every component of every effective `Hₖ` is a component
of `Θ`. -/
theorem support_subset_of_supp_le_aux {p : ℕ} {H : Fin p → Divisor X}
    (hHe : ∀ k, (H k).IsEffective) {Θ : RDivisor X}
    (hle : (∑ k, Divisor.toRDivisor (H k)).supp ≤ Θ.supp) (k : Fin p) :
    (H k).support ⊆ Θ.support := by
  intro P hP
  have hnn : ∀ j, 0 ≤ (H j).coeff P := fun j => DivisorWithCoeffs.isEffective_iff_nonneg.1 (hHe j) P
  have hk : 0 < (H k).coeff P := lt_of_le_of_ne (hnn k) (Ne.symm (Finsupp.mem_support_iff.1 hP))
  have hc : (∑ k, Divisor.toRDivisor (H k)).coeff P ≠ 0 := by
    have e : (∑ k, Divisor.toRDivisor (H k)).coeff P = ∑ j, (((H j).coeff P : ℤ) : ℝ) := by
      simp only [DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
      exact Finset.sum_congr rfl fun j _ => Divisor.coeff_toRDivisor (H j) P
    rw [e]
    refine ne_of_gt (lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun j => (((H j).coeff P : ℤ) : ℝ))
      (fun j _ => by exact_mod_cast hnn j) (Finset.mem_univ k)))
    exact_mod_cast hk
  have hg : P.genericPoint ∈ P.support := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl
  have hmem := hle (DivisorWithCoeffs.support_subset_supp hc hg)
  obtain ⟨E, hE, hPE⟩ := DivisorWithCoeffs.mem_supp_iff.1 hmem
  have := MMP.Threefold.Mori.primeDivisor_eq_of_genericPoint_mem_support E P hPE
  subst this
  exact Finsupp.mem_support_iff.2 hE

end Aux

end Helpers_lem_bfm_polyope_qfactorial
