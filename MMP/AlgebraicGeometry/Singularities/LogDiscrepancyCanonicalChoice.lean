module

public import MMP.AlgebraicGeometry.Resolution.SNCWeight.Subtraction
public import MMP.AlgebraicGeometry.SpreadingOut.CanonicalDivisor
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyExistence

/-!
# Log discrepancies do not depend on the choice of canonical divisor

Let `X` be a normal variety over a field `k` and `D` an `ℝ`-divisor on `X`. The *Flips and
abundance* discrepancy `a(F, X, D)` of a divisor `F` over `X` is computed from a canonical divisor
`K` of `X` with `K + D` an `ℝ`-Cartier combination, a rational top form `ω` with `div ω = K`, and
a model `(Y, f, E)` of `F` with `f` proper. This file shows that the choices do not matter: every
divisor over `X` has a discrepancy, and a log discrepancy computed with one canonical divisor is a
log discrepancy computed with any other. It also records that for a proper birational morphism
`f : Y ⟶ X` of normal varieties over a perfect field, the divisor of the pull-back `f^*ω` is a
canonical divisor of `Y` whose push-forward is `div ω`.

## Main results

* `MMP.Mori.isCanonicalDivisor_and_transformDivisor_divisorOfForm_pullback`: `div_Y(f^*ω)` is a
  canonical divisor of `Y` with `f_* div_Y(f^*ω) = div_X(ω)`.
* `MMP.Flips.ProperDivisorOver.hasNonemptyCenter`: the valuation of a divisor over `X` with a
  proper model has nonempty centre on `X`.
* `MMP.Flips.ProperDivisorOver.exists_isDiscrepancy`: every divisor over `X` with a proper model
  has a discrepancy with respect to `D`, once `K + D` is an `ℝ`-Cartier combination.
* `MMP.Flips.IsLogDiscrepancy.of_isCanonicalDivisor`: a log discrepancy computed with one canonical
  divisor is a log discrepancy computed with any other.

## Implementation notes

`MMP.Flips.ProperDivisorOver.hasNonemptyCenter` is
`MMP.Flips.ProperDivisorOver.hasNonemptyCenter_valuation` without the perfectness of `k` and the
finiteness hypotheses on `X`: only the integrality of `X` is used.

## References

* [J. Kollár et al., *Flips and abundance for algebraic threefolds*][KollarFlips], 2.13
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry
open scoped WithZero

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}

namespace MMP.Mori

/-- The pull-back `div_Y(f^*ω)` of a rational top form along a proper birational morphism of
normal varieties is a canonical divisor of `Y` with `f_* div_Y(f^*ω) = div_X(ω)`. -/
theorem isCanonicalDivisor_and_transformDivisor_divisorOfForm_pullback [PerfectField k]
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    (hX : IsNormalVariety k sX) {n : ℕ} {ω : RationalPluriForms sX n 1}
    (hω : ω ≠ 0) (hK : (divisorOfForm ω).IsCanonicalDivisor sX n) {Y : Scheme.{u}} (f : Y ⟶ X)
    [IsProper f] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    [LocallyOfFiniteType (f ≫ sX)] [IsDominant f] (hY : IsNormalVariety k (f ≫ sX))
    (hf : IsBirationalMorphism f) :
    (divisorOfForm (pullbackRationalPluriForms sX f ω)).IsCanonicalDivisor (f ≫ sX) n ∧
      RationalMap.transformDivisor (X := Y) f.toRationalMap
        (divisorOfForm (pullbackRationalPluriForms sX f ω)) = divisorOfForm ω := by
  have hn := hK.topologicalKrullDim_eq
  have hd := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX) hn
  have hnY : topologicalKrullDim Y = n := by
    have := hX.1
    have := hY.1
    exact (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX (f ≫ sX)
      hf).symm.trans hn
  obtain ⟨K₀, hK₀⟩ := exists_isCanonicalDivisor_of_isNormalVariety (f ≫ sX) hY hnY
  refine ⟨hK₀.of_linearlyEquivalent (by
    simpa using MMP.Positivity.linearlyEquivalent_divisorOfForm_zsmul hY hK₀
      (MMP.Fourfold.SNCWeight.SNCModel.pullbackRationalPluriForms_ne_zero' f
        hf.functionFieldMap_bijective hd hω)), Finsupp.ext fun P => ?_⟩
  obtain ⟨E', hE', _, htr⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply hX hY hf P
  rw [htr]
  exact MMP.Positivity.ordForm_pullbackRationalPluriForms_of_isIso f hf.functionFieldMap_bijective
    hd E' P hE' ω

end MMP.Mori

namespace MMP.Flips

open MMP.Mori

variable [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
  [LocallyOfFiniteType sX]

/-- Given a presentation `div ω + D = ∑ r_j L_j` by Cartier divisors, every divisor over `X` with
a proper model has a discrepancy computed with these choices. -/
private theorem ProperDivisorOver.exists_isDiscrepancyWith (hX : IsNormalVariety k sX) {n : ℕ}
    (hn : topologicalKrullDim X = n) {D : RDivisor X} {ω : RationalPluriForms sX n 1}
    (hω : ω ≠ 0) {m : ℕ} {r : Fin m → ℝ} {L : Fin m → Divisor X} (hLc : ∀ j, (L j).IsCartier)
    (hsum : Divisor.toRDivisor (divisorOfForm ω) + D = ∑ j, r j • Divisor.toRDivisor (L j))
    (E : ProperDivisorOver k sX) : ∃ b, IsDiscrepancyWith sX n D ω r L E b := by
  have := E.isIntegral
  have := E.isNormal
  have := E.isLocallyNoetherian
  have := E.isDominant
  have := E.isProper
  have : CompactSpace E.Y := QuasiCompact.compactSpace_of_compactSpace E.f
  choose L' hL' using fun j => MMP.Threefold.Bridges.exists_isPullback_of_isDominant E.f (hLc j)
  exact ⟨_, hX, hn, hω, hLc, hsum, L', fun j => ⟨_, hL' j⟩, rfl⟩

/-- Every divisor over `X` with a proper model has a discrepancy with respect to every `D` with
`div ω + D` an `ℝ`-Cartier combination. -/
theorem ProperDivisorOver.exists_isDiscrepancy (hX : IsNormalVariety k sX) {n : ℕ}
    {ω : RationalPluriForms sX n 1} (hω : ω ≠ 0)
    (hK : (divisorOfForm ω).IsCanonicalDivisor sX n) {D : RDivisor X}
    (hKD : IsCartierCombination (Divisor.toRDivisor (divisorOfForm ω) + D))
    (E : ProperDivisorOver k sX) :
    ∃ a, IsDiscrepancy sX n (divisorOfForm ω) D E.valuation a := by
  obtain ⟨m, r, L, hLc, hsum⟩ := id hKD
  obtain ⟨a, ha⟩ := E.exists_isDiscrepancyWith hX hK.topologicalKrullDim_eq hω hLc hsum
  exact ⟨a, hK, hKD, E.hasNonemptyCenter, E, ω, m, r, L, rfl, rfl, ha⟩

end MMP.Flips

@[deprecated MMP.Flips.IsLogDiscrepancy.of_isCanonicalDivisor (since := "2026-11-28")]
alias Helpers_lem_bcv_general_ample_lc_centres.isLogDiscrepancy_of_canonical_aux :=
  MMP.Flips.IsLogDiscrepancy.of_isCanonicalDivisor

@[deprecated MMP.Flips.ProperDivisorOver.hasNonemptyCenter (since := "2026-11-28")]
alias Helpers_lem_bcv_general_ample_lc_centres.hasNonemptyCenter_valuation_aux' :=
  MMP.Flips.ProperDivisorOver.hasNonemptyCenter
