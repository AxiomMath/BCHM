module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.AdmissibleCentre
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.WeightedMonomialPart
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.MonomialCentre

/-!
# The weighted monomial part is admissible

Let `(W, D_W, f)` be a `B`-scheme, `B` lying over a field `k`, and let `(ℐ, a)` be a marked ideal
on `W`. The weighted monomial part `𝒲(ℐ, a) = (ℳ(ℐ), a)` of `(ℐ, a)`
(`MarkedIdeal.weightedMonomialPart`) is `a`-admissible for `ℐ`: `ℐ ⊆ J_a(ℳ(ℐ), a)`. For `a ≥ 1`,
`𝒲(ℐ, a)` is a monomial centre (`IsMonomialIdeal.isToroidalCentre`). Admissibility follows from
`ℐ ⊆ ℳ(ℐ)`: for a section `g` of `ℐ`, `g^a` lies in `ℳ(ℐ)^a`, hence in the integral closure of
`ℳ(ℐ)^a`.

## Main results

* `MarkedIdeal.isAdmissibleFor_weightedMonomialPart`: `𝒲(ℐ, a)` is `a`-admissible for `ℐ`.

## Implementation notes

* `MarkedIdeal.isAdmissibleFor_weightedMonomialPart` holds for every `a`, including `a = 0`, where
  `J_0 = 𝒪_W`. Abramovich, Temkin and Włodarczyk assume `a ≥ 1`, a hypothesis needed for
  `𝒲(ℐ, a)` to be a centre but not for `ℐ ⊆ J_a(ℳ(ℐ), a)`. No log smoothness of `(W, D_W, f)` is
  assumed.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §5
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

namespace MarkedIdeal

/-- The weighted monomial part `𝒲(ℐ, a) = (ℳ(ℐ), a)` of a marked ideal `𝔞 = (ℐ, a)` is
`a`-admissible for `ℐ`: `ℐ ⊆ J_a(ℳ(ℐ), a)`. -/
@[mmp "lem_tzn1_mk_cleaning_admissible"]
public theorem isAdmissibleFor_weightedMonomialPart {k : Type u} [Field k] {B W : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (f : W ⟶ B) (DW : W.IdealSheafData) (𝔞 : MarkedIdeal W) :
    IsAdmissibleFor (weightedMonomialPart sB f DW 𝔞).I (weightedMonomialPart sB f DW 𝔞).m
      𝔞.I 𝔞.m := by
  rw [IsAdmissibleFor, weightedSectionIdeal, Scheme.IdealSheafData.le_ofIdeals_iff]
  intro U g hg
  have hmem : g ∈ (monomialSaturation sB f DW 𝔞.I).ideal U := by
    have : 𝔞.I ≤ monomialSaturation sB f DW 𝔞.I :=
      le_sInf fun J hJ V g hg => hJ V [] (fun _ h => by cases h) g hg
    exact this U hg
  apply Ideal.subset_span
  refine ⟨Polynomial.X - Polynomial.C (g ^ 𝔞.m), Polynomial.monic_X_sub_C _, ?_, ?_⟩
  · exact (by rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self] :
      Polynomial.eval (g ^ 𝔞.m) (Polynomial.X - Polynomial.C (g ^ 𝔞.m)) = 0)
  · intro i
    by_cases h10 : (1 : Γ(W, U.1)) = 0
    · have hs : Subsingleton Γ(W, U.1) := subsingleton_of_zero_eq_one h10.symm
      have h0 : (Polynomial.X - Polynomial.C (g ^ 𝔞.m)).coeff i = 0 := Subsingleton.elim _ _
      rw [h0]
      exact Ideal.zero_mem _
    haveI : Nontrivial Γ(W, U.1) := ⟨⟨1, 0, h10⟩⟩
    rw [Polynomial.natDegree_X_sub_C]
    rcases Nat.lt_or_ge 1 i with h | h
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        (by rw [Polynomial.natDegree_X_sub_C]; exact h)]
      exact Ideal.zero_mem _
    · interval_cases i
      · simp only [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
          zero_sub, Nat.sub_zero, pow_one, Ideal.neg_mem_iff]
        simp only [Int.toNat_natCast, Scheme.IdealSheafData.ideal_pow]
        exact Ideal.pow_mem_pow hmem _
      · simp [Polynomial.coeff_X, Polynomial.coeff_C]

end MarkedIdeal

end MMP

end
