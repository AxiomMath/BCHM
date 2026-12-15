module
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrder

/-!
# Adding an ample divisor decreases the numerical order

Let `X` be a normal variety over a field `k`, `E` a divisor over `X`, `D` an `ℝ`-divisor and `A`
an ample `ℝ`-divisor on `X`. Then Nakayama's numerical order
`σ_E(D) = sup {o_E(D + A') | A' ample}` (`Mori.DivisorOver.sigma`) satisfies
`σ_E(D + A) ≤ σ_E(D)`.

For every ample `A'` the divisor `A + A'` is ample, so
`o_E((D + A) + A') = o_E(D + (A + A')) ≤ σ_E(D)`; taking the supremum over `A'` gives
`σ_E(D + A) ≤ σ_E(D)`.

## Main results

* `Mori.DivisorOver.sigma_add_le_of_isRelativelyAmple`: `σ_E(D + A) ≤ σ_E(D)` for ample `A`.

## Implementation notes

In [Nakayama2004], III.1, `σ_E(D + A) ≤ σ_E(D)` is stated for a pseudo-effective `D` on a smooth
projective complex variety and proved through bigness of `D + A`. Closedness of the ample cone
under addition needs neither pseudo-effectivity of `D` nor smoothness or projectivity of `X`, so
`Mori.DivisorOver.sigma_add_le_of_isRelativelyAmple` holds for every `ℝ`-divisor `D` in the setting
of `Mori.DivisorOver.sigma`: a locally Noetherian, quasi-compact, normal scheme over a field `k`.
Ampleness is `Flips.IsRelativelyAmple` for the structure morphism `sX`.

## References

* [N. Nakayama, *Zariski-decomposition and abundance*][Nakayama2004], III.1
* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §2.8][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.DivisorOver

/-- A sum of two ample `ℝ`-divisors is ample. -/
private theorem isRelativelyAmple_add_aux {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    {A A' : RDivisor X} (hA : Flips.IsRelativelyAmple sX A)
    (hA' : Flips.IsRelativelyAmple sX A') : Flips.IsRelativelyAmple sX (A + A') := by
  obtain ⟨m, r, L, hm, hr, hL, rfl⟩ := hA
  obtain ⟨m', r', L', -, hr', hL', rfl⟩ := hA'
  refine ⟨m + m', Fin.append r r', Fin.append L L', by omega, fun j => ?_, fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hr j
    · simpa using hr' j
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL j
    · simpa using hL' j
  · rw [Fin.sum_univ_add]; simp

/-- **Adding an ample divisor decreases `σ`.** For a divisor `E` over `X`, an `ℝ`-divisor `D`
and an ample `ℝ`-divisor `A` on `X`, `σ_E(D + A) ≤ σ_E(D)`. -/
@[mmp "lem_nak_sigma_ample_decrease"]
public theorem sigma_add_le_of_isRelativelyAmple {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    (E : DivisorOver k sX) (D : RDivisor X) {A : RDivisor X}
    (hA : Flips.IsRelativelyAmple sX A) :
    E.sigma (D + A) ≤ E.sigma D := by
  unfold sigma
  refine iSup₂_le fun A' hA' => ?_
  rw [add_assoc]
  exact le_iSup₂_of_le (A + A') (isRelativelyAmple_add_aux hA hA') le_rfl

end MMP.Mori.DivisorOver
