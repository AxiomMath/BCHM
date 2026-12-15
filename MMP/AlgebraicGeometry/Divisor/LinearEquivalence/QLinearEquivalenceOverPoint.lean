module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.LinearEquivalence.QLinearEquivalence
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.QLinearEquivalenceOver
public import MMP.AlgebraicGeometry.Divisor.TrivialSheafPrincipal
public import MMP.AlgebraicGeometry.Modules.InvertibleSubsingleton

/-!
# `ℚ`-linear equivalence over a point

For an integral, locally Noetherian, quasi-compact, normal scheme over the spectrum of a field,
two `ℝ`-divisors are `ℚ`-linearly equivalent over the base (`QLinearlyEquivalentOver`) if and
only if they are `ℚ`-linearly equivalent (`QLinearlyEquivalent`).

## Main results

* `RDivisor.qLinearlyEquivalentOver_iff_qLinearlyEquivalent`: over the spectrum of a field,
  `ℚ`-linear equivalence over the base coincides with `ℚ`-linear equivalence.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RDivisor

/-- Over the spectrum of a field, `ℚ`-linear equivalence over the base is `ℚ`-linear equivalence:
`QLinearlyEquivalentOver π D D' ↔ QLinearlyEquivalent D D'`. -/
@[mmp "lem_nak_q_linear_equivalence_over_point"]
public theorem qLinearlyEquivalentOver_iff_qLinearlyEquivalent {k : Type u} [Field k]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    (π : X ⟶ Spec (.of k)) (D D' : RDivisor X) :
    QLinearlyEquivalentOver π D D' ↔ QLinearlyEquivalent D D' := by
  constructor
  · rintro ⟨k₁, l, r, φ, s, L, hL, h⟩
    have hψ : ∀ j, ∃ ψ : (RationalFunctions X)ˣ, L j = principalDivisor ψ := by
      intro j
      obtain ⟨-, N, hN, ⟨e⟩⟩ := hL j
      obtain ⟨eN⟩ := Scheme.Modules.nonempty_iso_unit_of_subsingleton N
        (⟨⊥, inferInstance⟩ : PrimeSpectrum k) hN
      exact Divisor.exists_eq_principalDivisor_of_divisorialSheaf_iso (L j)
        (e ≪≫ (Scheme.Modules.pullback π).mapIso eN ≪≫ Scheme.Modules.pullbackUnitIso π)
    choose ψ hψ using hψ
    refine ⟨k₁ + l, Fin.append r s, Fin.append φ ψ, ?_⟩
    rw [h, Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right, hψ]
  · rintro ⟨k₁, r, φ, h⟩
    exact ⟨k₁, 0, r, φ, Fin.elim0, Fin.elim0, fun j => j.elim0, by simpa using h⟩

end MMP.Mori.RDivisor
