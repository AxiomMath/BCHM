module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Abundance.ComplementedNefThreefold

/-!
Helpers of card `lem_bsl_free_part_base_ideal`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bsl_free_part_base_ideal` is a card.
-/

@[expose] public section

namespace Helpers_lem_bsl_free_part_base_ideal

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open MMP.Mori





section Aux

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]

/-- The functions on `U` of order at least `G` along every prime divisor meeting `U`. -/
noncomputable def ordIdeal (G : Divisor X) (U : X.Opens) : Ideal Γ(X, U) :=
  ((-G).divisorialSubmodule U).comap
    (Algebra.linearMap Γ(X, U) ((rationalFunctionsPresheaf X).obj (op U)))

theorem mem_ordIdeal {G : Divisor X} {U : X.Opens} {a : Γ(X, U)} :
    a ∈ ordIdeal G U ↔ (-G).IsDivisorialSection U (algebraMap Γ(X, U) _ a) := Iff.rfl

theorem ordIdeal_zero (U : X.Opens) : ordIdeal (0 : Divisor X) U = ⊤ := by
  refine top_unique fun a _ => ?_
  rw [mem_ordIdeal, neg_zero]
  exact Divisor.isDivisorialSection_algebraMap le_rfl a

theorem ordIdeal_mul_le (G₁ G₂ : Divisor X) (U : X.Opens) :
    ordIdeal G₁ U * ordIdeal G₂ U ≤ ordIdeal (G₁ + G₂) U := by
  refine Ideal.mul_le.2 fun r hr s hs => ?_
  rw [mem_ordIdeal] at hr hs ⊢
  intro E hE
  have := (hr E hE).mul (hs E hE)
  rw [map_mul]
  refine this.mono (le_of_eq ?_)
  simp only [neg_add_rev, DivisorWithCoeffs.coeff_neg, DivisorWithCoeffs.coeff_add]

theorem ordIdeal_pow_le (G : Divisor X) (U : X.Opens) (n : ℕ) :
    ordIdeal G U ^ n ≤ ordIdeal (n • G) U := by
  induction n with
  | zero => simp [ordIdeal_zero]
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact (Ideal.mul_mono_left ih).trans (ordIdeal_mul_le _ _ U)





theorem sum_single_eq (G : Divisor X) (hG : 0 ≤ G) :
    ∑ Q ∈ G.support, (G Q).toNat • (Finsupp.single Q (1 : ℤ) : Divisor X) = G := by
  classical
  ext E
  rw [DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
  simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  simp only [smul_ite, smul_zero, Finset.sum_ite_eq', DivisorWithCoeffs.coeff_apply]
  have h0 : 0 ≤ G E := hG E
  by_cases hE : E ∈ G.support
  · rw [if_pos hE]
    simp only [nsmul_eq_mul, mul_one]
    exact Int.toNat_of_nonneg h0
  · rw [if_neg hE]
    exact (Finsupp.notMem_support_iff.mp hE).symm


/-- The restriction to `W` of a rational function. -/
noncomputable def resRF (W : X.Opens) (u : RationalFunctions X) :
    ToType ((rationalFunctionsPresheaf X).obj (op W)) := fun Z => u Z.1

theorem resRF_mul (W : X.Opens) (u v : RationalFunctions X) :
    resRF W (u * v) = resRF W u * resRF W v := rfl

theorem resRF_one (W : X.Opens) : resRF W (1 : RationalFunctions X) = 1 := rfl





end Aux

end Helpers_lem_bsl_free_part_base_ideal
