module

public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Resolution.SNCWeight.Subtraction

/-!
# Existence of discrepancies, and independence of the canonical divisor

Let `X` be a normal variety of dimension `n` over a field `k`, `D` an `ℝ`-divisor on `X` and
`ω ≠ 0` a rational top form on `X`. A presentation `div(ω) + D = ∑ⱼ rⱼ Lⱼ` by Cartier divisors
`Lⱼ` pulls back to the model `Y` of every divisor `(Y, f, E)` over `X` with `f` proper, so the
discrepancy `a_ω(E, D)` computed with these choices exists.

Over a perfect field this discrepancy does not depend on the choices, so the log discrepancy
`a_ℓ(F, X, D)` of a divisor `F` of `k(X)` does not depend on the canonical divisor `K` it is
computed with, as long as `K + D` is `ℝ`-Cartier. Finally the valuation `ord_E` of a divisor
`(Y, f, E)` over `X` with `f` proper has nonempty center on `X`.

## Main results

* `MMP.Flips.exists_isDiscrepancyWith_of_isCartier`: a presentation of `div(ω) + D` by Cartier
  divisors computes a discrepancy of every divisor over `X` with proper model.
* `MMP.Flips.IsLogDiscrepancy.of_isCanonicalDivisor`: a log discrepancy computed with one
  canonical divisor is a log discrepancy computed with any other canonical divisor `K` with
  `K + D` `ℝ`-Cartier.
* `MMP.Flips.ProperDivisorOver.hasNonemptyCenter`: `ord_E` has nonempty center on `X`.

## References

* [J. Kollár et al., *Flips and abundance for algebraic threefolds*][KollarFlips], 2.5.2
-/

public section

universe u

open CategoryTheory AlgebraicGeometry
open scoped WithZero

namespace MMP.Flips

open MMP.Mori

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

omit [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] in
/-- The valuation `ord_E` of a divisor `(Y, f, E)` over `X` with `f` proper has nonempty center
on `X`. -/
theorem ProperDivisorOver.hasNonemptyCenter (E : ProperDivisorOver k sX) :
    HasNonemptyCenter k sX E.valuation := by
  haveI := E.isIntegral
  haveI := E.isNormal
  haveI := E.isLocallyNoetherian
  haveI := E.isDominant
  exact ⟨⟨E.Y, E.f ≫ sX, E.isNormalVariety, E.E,
    functionFieldAlgEquiv sX E.f E.isBirationalMorphism.functionFieldMap_bijective, rfl⟩, E, rfl⟩

/-- A presentation `div(ω) + D = ∑ⱼ rⱼ Lⱼ` by Cartier divisors computes a discrepancy
`a_ω(E, D)` of every divisor `(Y, f, E)` over `X` with `f` proper: the `Lⱼ` pull back to `Y`. -/
theorem exists_isDiscrepancyWith_of_isCartier (hX : IsNormalVariety k sX) {n : ℕ}
    (hn : topologicalKrullDim X = n) {D : RDivisor X} {ω : RationalPluriForms sX n 1}
    (hω : ω ≠ 0) {m : ℕ} {r : Fin m → ℝ} {L : Fin m → Divisor X} (hLc : ∀ j, (L j).IsCartier)
    (hsum : Divisor.toRDivisor (divisorOfForm ω) + D = ∑ j, r j • Divisor.toRDivisor (L j))
    (E : ProperDivisorOver k sX) : ∃ b, IsDiscrepancyWith sX n D ω r L E b := by
  haveI := E.isIntegral
  haveI := E.isNormal
  haveI := E.isLocallyNoetherian
  haveI := E.isDominant
  haveI := E.isProper
  haveI : CompactSpace E.Y := QuasiCompact.compactSpace_of_compactSpace E.f
  choose L' hL' using fun j => MMP.Threefold.Bridges.exists_isPullback_of_isDominant E.f (hLc j)
  exact ⟨_, hX, hn, hω, hLc, hsum, L', fun j => ⟨_, hL' j⟩, rfl⟩

/-- Over a perfect field, a log discrepancy `a_ℓ(F, X, D)` computed with a canonical divisor `K'`
(of index `n'`) is also the log discrepancy computed with any canonical divisor `K` of index `n`
with `K + D` `ℝ`-Cartier: present `K = div(ω)` and `K + D` by Cartier divisors, and compare the
two discrepancies by `MMP.Flips.IsDiscrepancyWith.eq`. -/
theorem IsLogDiscrepancy.of_isCanonicalDivisor [PerfectField k] {n n' : ℕ} {K K' : Divisor X}
    {D : RDivisor X} (hK : K.IsCanonicalDivisor sX n)
    (hKD : IsCartierCombination (Divisor.toRDivisor K + D))
    {F : Valuation X.functionField ℤᵐ⁰} {b : ℝ} (hb : IsLogDiscrepancy sX n' K' D F b) :
    IsLogDiscrepancy sX n K D F b := by
  obtain ⟨a, ha, rfl⟩ := hb
  obtain ⟨-, -, hF, E, _, _, _, _, hE, -, hwd'⟩ := id ha
  obtain ⟨hX, hn', -⟩ := id hwd'
  have hn : topologicalKrullDim X = n := hK.topologicalKrullDim_eq
  obtain rfl : n = n' := by exact_mod_cast hn.symm.trans hn'
  obtain ⟨ω, hω0, hω⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hX hK
  have hDiv : divisorOfForm ω = K := DivisorWithCoeffs.ext' fun Γ => by
    rw [coeff_divisorOfForm, hω]
  obtain ⟨m, r, L, hLc, hsum⟩ := id hKD
  rw [← hDiv] at hsum
  obtain ⟨a₀, ha₀⟩ := exists_isDiscrepancyWith_of_isCartier hX hn hω0 hLc hsum E
  exact ⟨a₀, ⟨hK, hKD, hF, E, ω, m, r, L, hE, hDiv, ha₀⟩, by rw [ha₀.eq hwd' rfl]⟩

end MMP.Flips

@[deprecated MMP.Flips.exists_isDiscrepancyWith_of_isCartier (since := "2026-11-28")]
alias Helpers_lem_bcv_non_klt_centres_strata.exists_isDiscrepancyWith_of_presentation_aux :=
  MMP.Flips.exists_isDiscrepancyWith_of_isCartier

@[deprecated MMP.Flips.IsLogDiscrepancy.of_isCanonicalDivisor (since := "2026-11-28")]
alias Helpers_lem_bcv_non_klt_centres_strata.isLogDiscrepancy_of_canonical_aux :=
  MMP.Flips.IsLogDiscrepancy.of_isCanonicalDivisor

@[deprecated MMP.Flips.ProperDivisorOver.hasNonemptyCenter (since := "2026-11-28")]
alias Helpers_lem_bcv_non_klt_centres_strata.hasNonemptyCenter_valuation_aux' :=
  MMP.Flips.ProperDivisorOver.hasNonemptyCenter
