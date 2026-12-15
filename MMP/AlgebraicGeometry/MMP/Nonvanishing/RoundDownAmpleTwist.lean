module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.FractionalPartAmple

/-!
# Ampleness of twists of round-downs of an `ℝ`-divisor by an ample divisor

Let `X` be a smooth projective variety over a field `k`, `H` an ample Cartier divisor, `D` an
`ℝ`-divisor on `X` and `n` a natural number. Then there is an integer `c ≥ 1` such that
`⌊mD⌋ + (c + n - t) H - (mD + H)` is ample for every integer `m ≥ 0` and every integer `t` with
`0 ≤ t ≤ n - 1`.

Indeed `⌊mD⌋ - mD = -{mD}` has coefficients in `(-1, 0]`, supported on the components of `D`, so
the divisor in question is `(c + n - t - 1) H - {mD}` with `c + n - t - 1 ≥ c`. Absorbing the
fractional parts into `c H` gives an ample divisor, and adding the nonnegative multiple
`(n - t - 1) H` of the ample `H` keeps it ample.

## Main results

* `Mori.RDivisor.exists_isRelativelyAmple_roundDown_add_smul_sub`: one integer `c ≥ 1` makes
  `⌊mD⌋ + (c + n - t) H - (mD + H)` ample for all `m` and all `0 ≤ t < n`.

## Implementation notes

The statement in [BCHM] is over `ℂ`; the argument works over any field `k`, and the statement is
made in that generality. Projectivity is replaced by properness of the structure morphism `sX`:
with the ample `H`, a proper `X` is projective. The instances `IsLocallyNoetherian X`,
`CompactSpace X` and `IsNormal X` follow from smoothness and are assumed because the divisor
predicates are stated under them. Ampleness of `H` is `Flips.IsRelativelyAmpleCartier` along `sX`
and ampleness of the `ℝ`-divisor is `Flips.IsRelativelyAmple` along `sX`. The integer `m` ranges
over all of `ℕ` (the case `m = 0` holds as well), and `t` over the naturals with `t < n`, which is
the range `0 ≤ t ≤ n - 1`; for `n = 0` this range is empty, so the hypothesis `n ≥ 1` is not
needed.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
* [N. Nakayama, *Zariski-decomposition and abundance*][Nakayama2004], V.1.12
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RDivisor

/-- Adding a nonnegative multiple of an ample Cartier divisor preserves ampleness. -/
private theorem isRelativelyAmple_add_smul_aux {Y Z : Scheme.{u}} [IsLocallyNoetherian Y]
    [IsNormal Y] [CompactSpace Y] {f : Y ⟶ Z} {A : RDivisor Y} {H : Divisor Y}
    (hA : Flips.IsRelativelyAmple f A) (hH : Flips.IsRelativelyAmpleCartier f H) {s : ℝ}
    (hs : 0 ≤ s) : Flips.IsRelativelyAmple f (A + s • Divisor.toRDivisor H) := by
  rcases hs.eq_or_lt with rfl | hs
  · simpa using hA
  · exact hA.add (hH.isRelativelyAmple_toRDivisor.smul hs)

/-- **Ampleness of the twists `⌊mD⌋ + (c + n - t)H - (mD + H)`.** Let `X` be a smooth proper
variety over a field `k` with structure morphism `sX`, `H` an ample Cartier divisor, `D` an
`ℝ`-divisor on `X` and `n` a natural number. Then there is an integer `c ≥ 1` such that
`⌊mD⌋ + (c + n - t) H - (mD + H)` is ample for every `m : ℕ` and every `t < n`. -/
@[mmp "lem_nud_growth_movable_twist_ample"]
public theorem exists_isRelativelyAmple_roundDown_add_smul_sub {k : Type u} [Field k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsSmoothVariety k sX] [IsProper sX]
    [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] {H : Divisor X}
    (hH : Flips.IsRelativelyAmpleCartier sX H) (D : RDivisor X) (n : ℕ) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ m t : ℕ, t < n →
      Flips.IsRelativelyAmple sX
        (Divisor.toRDivisor (DivisorWithCoeffs.roundDown ((m : ℝ) • D)) +
            ((c : ℝ) + n - t) • Divisor.toRDivisor H -
          ((m : ℝ) • D + Divisor.toRDivisor H)) := by
  classical
  obtain ⟨c, hc1, hc⟩ := exists_isRelativelyAmple_nsmul_sub_sum_single hH
    (fun j : D.support => (j : PrimeDivisor X))
  refine ⟨c, hc1, fun m t ht => ?_⟩
  have hamp := hc (fun j => Int.fract ((m : ℝ) * D j)) (fun j =>
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  have hnt : (0 : ℝ) ≤ (n : ℝ) - t - 1 := by
    have : (t : ℝ) + 1 ≤ n := by exact_mod_cast ht
    linarith
  have key := isRelativelyAmple_add_smul_aux hamp hH hnt
  convert key using 1
  refine Finsupp.ext fun P => ?_
  have h1 : ((DivisorWithCoeffs.roundDown ((m : ℝ) • D)) P : ℝ) = ⌊(m : ℝ) * D P⌋ := by
    have := DivisorWithCoeffs.coeff_roundDown ((m : ℝ) • D) P
    simp only [DivisorWithCoeffs.coeff_apply] at this
    rw [this]
    simp
  have h2 : (∑ j : D.support, Finsupp.single (j : PrimeDivisor X)
      (Int.fract ((m : ℝ) * D j))) P = Int.fract ((m : ℝ) * D P) := by
    rw [Finsupp.finset_sum_apply]
    simp only [Finsupp.single_apply]
    rw [Finset.sum_coe_sort D.support
      (fun x => if x = P then Int.fract ((m : ℝ) * D x) else 0), Finset.sum_ite_eq']
    by_cases hP : P ∈ D.support
    · simp [hP]
    · have : D P = 0 := by simpa using hP
      simp [hP, this]
  simp only [Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply]
  have h4 : (Divisor.toRDivisor (DivisorWithCoeffs.roundDown ((m : ℝ) • D))) P
      = ((DivisorWithCoeffs.roundDown ((m : ℝ) • D)) P : ℝ) := rfl
  rw [h2, h4, h1]
  rw [Int.fract]
  ring

end MMP.Mori.RDivisor

end
