module

public import MMP.AlgebraicGeometry.Singularities.SncDiscrepancy
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContraction
public import MMP.AlgebraicGeometry.MMP.Threefold.Canonical

/-!
# Exceptional divisors with proper model, and log discrepancies from discrepancies

A divisor `(Y, f, E)` over a normal variety `X` with `f` proper
(`MMP.Flips.ProperDivisorOver`) is exceptional when `dim f(E) ≤ dim X - 2`; as a divisor over `X`
(`MMP.Mori.DivisorOver`) it is exceptional when `f` is not an isomorphism at the generic point of
`E`. On a variety of finite dimension `n` the two notions agree, since both say that the center
`f(E)` has codimension at least two. As the center depends only on the valuation `ord_E`, a
divisor with proper model whose valuation is that of an exceptional divisor over `X` is
exceptional.

A discrepancy `a(F, D_X)` in the sense of *Flips and abundance* (`MMP.Flips.IsDiscrepancy`) is
computed on a divisor with proper model whose valuation is `F`, with a rational top form and a
presentation of `K_X + D_X` as an `ℝ`-combination of Cartier divisors. The same data compute the
log discrepancy `1 + a(F, D_X)` of that divisor (`MMP.Intersection.IsLogDiscrepancy`).

## Main results

* `MMP.Flips.ProperDivisorOver.isExceptional_iff_isExceptional_toDivisorOver`: the two notions of
  exceptional divisor agree.
* `MMP.Flips.ProperDivisorOver.isExceptional_of_valuation_eq`: a divisor with proper model with
  the valuation of an exceptional divisor over `X` is exceptional.
* `MMP.Flips.IsDiscrepancy.exists_isLogDiscrepancy_one_add`: a discrepancy `a` gives the log
  discrepancy `1 + a` of a divisor with proper model with the same valuation.

## References

* [J. Kollár et al., *Flips and abundance for algebraic threefolds*][KollarFlips], 1.6, 2.5
* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KollarMori], 2.25
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry
open scoped WithZero

/-- In `WithBot ℕ∞`, if `d + c = n` then `d + 2 ≤ n` iff `2 ≤ c`. -/
private theorem ENat.WithBot.add_two_le_iff_of_add_eq {d : WithBot ℕ∞} {c : ℕ∞} {n : ℕ}
    (h : d + c = n) : d + 2 ≤ n ↔ 2 ≤ c := by
  induction d using WithBot.recBotCoe with
  | bot => simp at h
  | coe d =>
    norm_cast at h
    rw [show ((n : ℕ) : WithBot ℕ∞) = ((n : ℕ∞) : WithBot ℕ∞) from rfl, ← h,
      show (d : WithBot ℕ∞) + 2 = ((d + 2 : ℕ∞) : WithBot ℕ∞) from rfl, WithBot.coe_le_coe]
    exact ENat.add_le_add_iff_left (ne_top_of_le_ne_top (ENat.coe_ne_top n) (h ▸ le_self_add))

namespace MMP.Flips

open MMP.Mori

namespace ProperDivisorOver

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsNormal X]

/-- On a normal variety of dimension `n`, a divisor with proper model is exceptional
(`dim f(E) ≤ n - 2`) if and only if it is exceptional as a divisor over `X`. -/
theorem isExceptional_iff_isExceptional_toDivisorOver (hX : IsNormalVariety k sX) {n : ℕ}
    (hn : topologicalKrullDim X = n) (E : ProperDivisorOver k sX) :
    E.IsExceptional ↔ E.toDivisorOver.IsExceptional := by
  have : LocallyOfFiniteType sX := hX.1.toLocallyOfFiniteType
  have h := topologicalKrullDim_closure_singleton_add_coheight sX (E.f E.E.genericPoint)
  rw [hn] at h
  rw [DivisorOver.isExceptional_iff_two_le_coheight hX, IsExceptional,
    E.center_eq_toDivisorOver_center, E.toDivisorOver.center_eq_closure_genericPoint, hn]
  exact ENat.WithBot.add_two_le_iff_of_add_eq h

/-- A divisor with proper model whose valuation is that of an exceptional divisor over `X` is
exceptional. -/
theorem isExceptional_of_valuation_eq (hX : IsNormalVariety k sX) {n : ℕ}
    (hn : topologicalKrullDim X = n) {D : DivisorOver k sX} (hD : D.IsExceptional)
    {E : ProperDivisorOver k sX} (hv : E.valuation = D.valuation) : E.IsExceptional := by
  rw [E.isExceptional_iff_isExceptional_toDivisorOver hX hn,
    DivisorOver.isExceptional_iff_two_le_coheight hX,
    MMP.Threefold.Mori.ModelIndependence.center_eq_of_valuation_eq hX hv]
  exact (DivisorOver.isExceptional_iff_two_le_coheight hX D).mp hD

end ProperDivisorOver

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- The data computing a discrepancy `a(F, B)` compute the log discrepancy `1 + a(F, B)` of a
divisor with proper model whose valuation is `F`. -/
theorem IsDiscrepancy.exists_isLogDiscrepancy_one_add {n : ℕ} {K : Divisor X}
    {B : RDivisor X} {F : Valuation X.functionField ℤᵐ⁰} {a : ℝ}
    (h : IsDiscrepancy sX n K B F a) :
    ∃ E : ProperDivisorOver k sX, E.valuation = F ∧
      MMP.Intersection.IsLogDiscrepancy sX n B E.toDivisorOver (1 + a) := by
  obtain ⟨hK, -, -, E, ω, m, r, L, hEF, hω, hX, -, hω0, hLc, hsum, L', hpb, rfl⟩ := h
  refine ⟨E, hEF, hX, E.isProper, ω, hω0, ⟨K, hK, fun Γ => by rw [← hω]; rfl⟩, m, r, L, L',
    hLc, fun Γ => ?_, hpb, by ring⟩
  simpa only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor, coeff_divisorOfForm,
    coeff_sum_smul_toRDivisor] using congrArg (fun D : RDivisor X => D.coeff Γ) hsum

end MMP.Flips
