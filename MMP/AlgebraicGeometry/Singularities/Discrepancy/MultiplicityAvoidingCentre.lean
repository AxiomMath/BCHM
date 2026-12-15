module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Contraction.Defs
public import MMP.AlgebraicGeometry.Singularities.SncLogDiscrepancyFormula
public import MMP.AlgebraicGeometry.Singularities.DivisorOverPrimePullback

/-!
# Multiplicities of divisors avoiding the centre

Let `Y` be a smooth variety over a field `k`, `F` a divisor of `k(Y)` with nonempty centre
`T = Center_Y(F)`, and `N = ∑ⱼ nⱼ Bⱼ` an `ℝ`-divisor on `Y` such that `nⱼ = 0` for every prime
divisor `Bⱼ` containing `T`. Then `mult_F N = 0`. Every prime divisor is Cartier on the smooth
`Y`, so `N = ∑ⱼ nⱼ Bⱼ` is a presentation of `N` by Cartier divisors, and
`mult_F N = ∑ⱼ nⱼ mult_F Bⱼ`. If `T ⊄ Bⱼ`, a local equation of `Bⱼ` is a unit at the generic point
of `T`, hence has value `0` under `F`, so `mult_F Bⱼ = 0`; otherwise `nⱼ = 0`.

## Main results

* `BCHM.exists_isMultiplicityAlong_zero_of_coeff_eq_zero`: `mult_F N = 0`, computed on a
  presentation of `N` by Cartier divisors and any divisor over `Y` realizing `F`.

## Implementation notes

The multiplicity `Flips.IsMultiplicityAlong` is a relation between a presentation
`N = ∑ⱼ rⱼ Lⱼ` by Cartier divisors, a divisor `E` over `Y` realizing `F`, and a real number;
`BCHM.exists_isMultiplicityAlong_zero_of_coeff_eq_zero` provides a presentation on which the
multiplicity is `0`, for every realization `E`. By `Flips.IsMultiplicityAlong.eq_and_eq_neg_log`
every other presentation then also gives `0`. The centre `T` is `E.center`.

In [BCHM], §3.1, `N` is supported on an snc divisor `Σ = ∑ⱼ Bⱼ` with `nⱼ = 0` whenever
`T ⊆ Bⱼ`. The proof only uses that prime divisors on `Y` are Cartier, so
`BCHM.exists_isMultiplicityAlong_zero_of_coeff_eq_zero` asks instead that the coefficient of
`N` vanish at every prime divisor containing `T`; for `N` supported on `Σ` this is the hypothesis
of [BCHM], §3.1.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry
open scoped WithZero

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- **Multiplicities of divisors avoiding the centre.** Let `Y` be a smooth variety over `k`,
`F` a divisor of `k(Y)` with nonempty centre on `Y`, realized by a divisor `E` over `Y`, and
`N` an `ℝ`-divisor on `Y` whose coefficient vanishes at every prime divisor containing the centre
`T = Center_Y(F)`. Then `mult_F N = 0`: there is a presentation `N = ∑ⱼ rⱼ Lⱼ` by Cartier divisors
on which the multiplicity of `N` along `F`, computed on `E`, is `0`. -/
@[mmp "lem_bcv_mult_snc"]
public theorem exists_isMultiplicityAlong_zero_of_coeff_eq_zero {k : Type u} [Field k]
    {Y : Scheme.{u}} (sY : Y ⟶ Spec (.of k)) [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    [CompactSpace Y] [LocallyOfFiniteType sY] (hY : Mori.IsVariety k sY)
    (hsm : IsSmoothScheme sY) {F : Valuation Y.functionField ℤᵐ⁰}
    (hF : HasNonemptyCenter k sY F) (E : ProperDivisorOver k sY) (hE : E.valuation = F)
    {N : RDivisor Y}
    (hN : ∀ P : Mori.PrimeDivisor Y, (E.center : Set Y) ⊆ P.support → N.coeff P = 0) :
    ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor Y), IsMultiplicityAlong sY N r L F E 0 := by
  have : Smooth sY := MMP.Mori.IsSmoothScheme.smooth hsm
  have : AlgebraicGeometry.IsVariety k sY := hY
  have : IsSmoothVariety k sY := ⟨⟩
  obtain ⟨hcart, hloc, -⟩ := Divisor.cartier_weil_dictionary_of_isSmoothVariety k sY
  have := E.isLocallyNoetherian
  have := E.isNormal
  have := E.isIntegral
  have := E.isDominant
  have : IsProper E.f := E.isProper
  have : CompactSpace E.Y := QuasiCompact.compactSpace_of_compactSpace E.f
  choose U hxU g φ hφg hφ hg using fun P => hloc P (E.f E.E.genericPoint)
  choose M hM using fun P : MMP.Mori.PrimeDivisor Y =>
    MMP.Threefold.Bridges.exists_isPullback_of_isDominant E.f (hcart (Finsupp.single P 1))
  have hn := fun P => E.coeff_isPullback_single_nonneg_and_eq_zero_iff P (U P) (g P) (φ P)
    (hφg P) (hφ P) (hg P) (hxU P) (M P) ⟨_, hM P⟩
  let e := N.support.equivFin
  refine ⟨N.support.card, fun j => N.coeff (e.symm j),
    fun j => Finsupp.single (e.symm j : MMP.Mori.PrimeDivisor Y) 1, ?_⟩
  have hμ : ∑ j, N.coeff (e.symm j) * (M (e.symm j)).coeff E.E = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hT : (E.center : Set Y) ⊆ (e.symm j : MMP.Mori.PrimeDivisor Y).support
    · rw [hN _ hT, zero_mul]
    · rw [((hn _).2).mpr (fun h => hT ((E.center_subset_support_iff _).mpr h))]
      simp
  rw [← hE] at hF ⊢
  rw [← hμ]
  exact ⟨⟨hY, inferInstance⟩, hF, rfl, fun j => hcart _, N.eq_sum_smul_toRDivisor e,
    fun j => M (e.symm j), fun j => ⟨_, hM _⟩, rfl⟩

end MMP.BCHM
