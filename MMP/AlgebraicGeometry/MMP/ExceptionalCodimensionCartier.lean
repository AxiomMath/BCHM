module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.SncLogDiscrepancyFormula
public import MMP.AlgebraicGeometry.Singularities.DivisorOver
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContraction
public import MMP.AlgebraicGeometry.Resolution.Surface.NegativeDefinite.LogDiscrepancyVector

/-!
Helpers of card `lem_bsl_snc_terminal`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bsl_snc_terminal` is a card.
-/

@[expose] public section

namespace Helpers_lem_bsl_snc_terminal

universe u

open CategoryTheory AlgebraicGeometry
open MMP.Mori





/-- If `d + c = n` and `d + 2 ≤ n` in `WithBot ℕ∞`, then `2 ≤ c`. -/
theorem two_le_of_add_eq {d : WithBot ℕ∞} {c : ℕ∞} {n : ℕ} (h : d + c = n)
    (h2 : d + 2 ≤ n) : 2 ≤ c := by
  induction d using WithBot.recBotCoe with
  | bot => simp at h
  | coe d =>
    induction d using ENat.recTopCoe with
    | top =>
      exfalso
      have : ((⊤ : ℕ∞) : WithBot ℕ∞) + c = ((⊤ : ℕ∞) : WithBot ℕ∞) := by
        rw [← WithBot.coe_add, top_add]
      rw [this] at h
      exact ENat.top_ne_natCast n (WithBot.coe_injective h)
    | coe d =>
      induction c using ENat.recTopCoe with
      | top => exact le_top
      | coe c =>
        have h' : d + c = n := by exact_mod_cast h
        have h2' : d + 2 ≤ n := by
          rw [show ((d : ℕ∞) : WithBot ℕ∞) + 2 = (((d + 2 : ℕ) : ℕ∞) : WithBot ℕ∞) from rfl,
            show (n : WithBot ℕ∞) = ((n : ℕ∞) : WithBot ℕ∞) from rfl, WithBot.coe_le_coe,
            Nat.cast_le] at h2
          exact h2
        exact_mod_cast (show 2 ≤ c by omega)

/-- The centre of an exceptional divisor over a variety has codimension at least two. -/
theorem two_le_codimension_center {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [LocallyOfFiniteType sX] {n : ℕ}
    (hn : topologicalKrullDim X = n) {E : MMP.Flips.ProperDivisorOver k sX}
    (hE : E.IsExceptional) : 2 ≤ codimension E.center := by
  unfold MMP.Flips.ProperDivisorOver.IsExceptional at hE
  rw [E.center_eq_toDivisorOver_center, E.toDivisorOver.center_eq_closure_genericPoint, hn]
    at hE
  have h := MMP.Flips.topologicalKrullDim_closure_singleton_add_coheight sX
    (E.f E.E.genericPoint)
  rw [hn] at h
  rw [E.center_eq_toDivisorOver_center, MMP.Positivity.DivisorOver.codimension_center]
  exact two_le_of_add_eq h hE

/-- The sum of two `ℝ`-Cartier divisors is `ℝ`-Cartier. -/
theorem isCartierCombination_add {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    {D D' : RDivisor X} (h : MMP.Flips.IsCartierCombination D)
    (h' : MMP.Flips.IsCartierCombination D') : MMP.Flips.IsCartierCombination (D + D') := by
  obtain ⟨m, r, L, hL, rfl⟩ := h
  obtain ⟨m', r', L', hL', rfl⟩ := h'
  refine ⟨m + m', Fin.append r r', Fin.append L L',
    Fin.addCases (fun j => by simpa using hL j) (fun j => by simpa using hL' j), ?_⟩
  simp [Fin.sum_univ_add]

/-- On a smooth scheme every `ℝ`-divisor is `ℝ`-Cartier. -/
theorem isCartierCombination_of_forall_isCartier {X : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] (hcart : ∀ D : Divisor X, D.IsCartier)
    (D : RDivisor X) : MMP.Flips.IsCartierCombination D := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩
  | add D D' h h' => exact isCartierCombination_add h h'
  | single P r =>
    refine ⟨1, fun _ => r, fun _ => Finsupp.single P 1,
      fun _ => hcart _, ?_⟩
    ext Q
    simp only [← MMP.Flips.toRDivisor_eq_mapCoeffs, Fin.sum_univ_one,
      DivisorWithCoeffs.coeff_smul, Divisor.coeff_toRDivisor, smul_eq_mul]
    by_cases hQ : P = Q
    · subst hQ
      simp [DivisorWithCoeffs.coeff]
    · simp [DivisorWithCoeffs.coeff, Finsupp.single_apply, hQ]

end Helpers_lem_bsl_snc_terminal
