module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalenceOver
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalence
public import MMP.AlgebraicGeometry.Divisor.TrivialSheafPrincipal
public import MMP.AlgebraicGeometry.Modules.InvertibleSubsingleton

/-!
# `ℝ`-linear equivalence over a point

Over the spectrum of a field, relative `ℝ`-linear equivalence is absolute `ℝ`-linear
equivalence: every invertible module on `Spec k` is trivial, so a Cartier divisor whose
divisorial sheaf is a pull-back from `Spec k` has trivial divisorial sheaf and is principal.

## Main results

* `RDivisor.rLinearlyEquivalentOver_iff_rLinearlyEquivalent`: for any morphism `π : X ⟶ Spec k`
  with `k` a field, `D ∼_{ℝ,Spec k} D' ↔ D ∼_ℝ D'`.

## Implementation notes

[BCHM] states the equivalence for the structure morphism of a normal complex variety. The proof
only uses that invertible modules on the spectrum of a field are trivial and that a Weil divisor
with trivial divisorial sheaf on an integral normal scheme is principal, so `ℂ` is replaced by an
arbitrary field `k`, `π` is any morphism to `Spec k`, and `X` is an integral, locally Noetherian,
quasi-compact normal scheme.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

namespace RDivisor

/-- Over the spectrum of a field, `D ∼_{ℝ,Spec k} D'` if and only if `D ∼_ℝ D'`. -/
@[mmp "lem_bfd_r_linear_equivalence_over_point"]
public theorem rLinearlyEquivalentOver_iff_rLinearlyEquivalent {k : Type u} [Field k]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    (π : X ⟶ Spec (.of k)) (D D' : RDivisor X) :
    D.RLinearlyEquivalentOver π D' ↔ D.RLinearlyEquivalent D' := by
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

end RDivisor

end MMP.Mori
