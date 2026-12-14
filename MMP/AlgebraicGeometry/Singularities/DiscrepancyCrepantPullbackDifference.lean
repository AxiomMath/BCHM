module

public import MMP.AlgebraicGeometry.Divisor.Canonical.CrepantPullback

/-!
# Crepant pull-back of discrepancies, with the boundary as a difference

Let `f : Y ⟶ X` be a proper birational morphism of normal varieties over a perfect field `k`,
`ω ≠ 0` a rational top form on `X` with canonical divisor `K_X = div_X(ω)`, and `D` an
`ℝ`-divisor on `X`. If `G` is an `ℝ`-Cartier pull-back `f^*(K_X + D)` to `Y`, then the
discrepancies of `(X, D)` are those of `(Y, G - K_Y)`, where `K_Y = div_Y(f^*ω)`. This file
records that form of crepant pull-back invariance, together with two pieces of bookkeeping used
alongside it: discrepancies and divisors over a variety do not depend on the presentation of its
structure morphism up to equality, and negating a presentation of an `ℝ`-divisor negates its
multiplicity along a divisor.

## Main results

* `MMP.Flips.isDiscrepancy_comap_functionFieldMap_iff_sub`: `a` is the discrepancy
  `a(ord_E, D)` over `X` if and only if it is the discrepancy `a(ord_E, G - K_Y)` over `Y`.
* `MMP.Flips.isDiscrepancy_congr_structureMorphism`: discrepancies over equal structure
  morphisms agree.
* `MMP.Flips.ProperDivisorOver.exists_valuation_eq_of_structureMorphism_eq`: a divisor over `X`
  for one structure morphism is a divisor over `X` for an equal one, with the same valuation.
* `MMP.Flips.IsMultiplicityAlong.neg`: `mult_F(-G) = -mult_F(G)` for the negated presentation.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry
open scoped WithZero

namespace MMP.Flips

open MMP.Mori

/-- Discrepancies over a normal variety do not change when its structure morphism is replaced by
an equal one. -/
theorem isDiscrepancy_congr_structureMorphism {k : Type u} [Field k] {W : Scheme.{u}}
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]
    {s s' : W ⟶ Spec (.of k)} (h : s = s') [LocallyOfFiniteType s] [LocallyOfFiniteType s']
    {n : ℕ} {K : Divisor W} {D : RDivisor W} {v : Valuation W.functionField ℤᵐ⁰} {a : ℝ} :
    IsDiscrepancy s n K D v a ↔ IsDiscrepancy s' n K D v a := by
  subst h
  rfl

/-- A divisor over `W` with respect to one structure morphism is a divisor over `W` with respect
to an equal structure morphism, with the same valuation. -/
theorem ProperDivisorOver.exists_valuation_eq_of_structureMorphism_eq {k : Type u} [Field k]
    {W : Scheme.{u}} [IsIntegral W] {s s' : W ⟶ Spec (.of k)} (h : s = s')
    (E : ProperDivisorOver k s) :
    ∃ E' : ProperDivisorOver k s', E'.valuation = E.valuation := by
  subst h
  exact ⟨E, rfl⟩

/-- Negating a presentation `G = ∑ r_j L_j` negates the multiplicity: if `μ = mult_F(G)`, then
`-μ = mult_F(-G)` for the presentation `-G = ∑ (-r_j) L_j`. -/
theorem IsMultiplicityAlong.neg {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] {G : RDivisor X} {m : ℕ} {r : Fin m → ℝ}
    {L : Fin m → Divisor X} {F : Valuation X.functionField ℤᵐ⁰} {E : ProperDivisorOver k sX}
    {μ : ℝ} (h : IsMultiplicityAlong sX G r L F E μ) :
    IsMultiplicityAlong sX (-G) (-r) L F E (-μ) := by
  obtain ⟨hX, hF, hE, hL, hG, L', hpb, hμ⟩ := h
  refine ⟨hX, hF, hE, hL, ?_, L', hpb, ?_⟩
  · simp [hG, neg_smul]
  · simp [hμ]

open Helpers_lem_bcv_add_divisor_avoiding_centres_same in
/-- **Discrepancies are invariant under crepant pull-back**, with the boundary on `Y` written as
a difference: if `G` is an `ℝ`-Cartier pull-back `f^*(K_X + D)` of `K_X + D = div_X(ω) + D`,
then `a` is the discrepancy `a(ord_E, D)` over `X` if and only if it is the discrepancy
`a(ord_E, G - K_Y)` over `Y`, where `K_Y = div_Y(f^*ω)`. This is
`MMP.Flips.isDiscrepancy_comap_functionFieldMap_iff` with `D_Y = G - K_Y`. -/
theorem isDiscrepancy_comap_functionFieldMap_iff_sub {k : Type u} [Field k] [PerfectField k]
    {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] (hX : IsNormalVariety k sX) {n : ℕ}
    {D : RDivisor X} {ω : RationalPluriForms sX n 1} (hω : ω ≠ 0)
    (hK : (divisorOfForm ω).IsCanonicalDivisor sX n) (f : Y ⟶ X) [IsProper f] [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType (f ≫ sX)]
    (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f) {G : RDivisor Y}
    (hG : IsRCartierPullback f (Divisor.toRDivisor (divisorOfForm ω) + D) G)
    (E : ProperDivisorOver k (f ≫ sX)) (a : ℝ) :
    haveI : IsDominant f := hf.isDominant
    IsDiscrepancy sX n (divisorOfForm ω) D (E.valuation.comap (functionFieldMap f)) a ↔
      IsDiscrepancy (f ≫ sX) n (divisorOfForm (pullbackRationalPluriForms sX f ω))
        (G - Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f ω)))
        E.valuation a := by
  haveI : IsDominant f := hf.isDominant
  have hKD : IsCartierCombination (Divisor.toRDivisor (divisorOfForm ω) + D) := by
    obtain ⟨m, r, L, L', hL, hD, -, -⟩ := hG
    exact ⟨m, r, L, hL, by rw [hD]; simp only [toRDivisor_eq_mapCoeffs]⟩
  exact isDiscrepancy_comap_functionFieldMap_iff hX hω hK hKD f hY hf
    (by rwa [add_sub_cancel])
    (isCanonicalDivisor_divisorOfForm_pullback_and_transformDivisor_eq hX hω hK f hY hf).1 E a

end MMP.Flips
