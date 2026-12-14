module
public import Mathlib
public import MMP.Attr

/-!
# Local rings of partially inverted polynomial rings are regular

Let `k` be a field, `σ` a finite set of variables and `s ⊆ σ` a subset of them. The ring
`R = k[x_i : i ∈ σ][x_i⁻¹ : i ∈ s]`, i.e. the localization of the polynomial ring
`k[x_i : i ∈ σ]` away from the monomial `∏_{i ∈ s} x_i`, is a regular ring: for every prime
ideal `𝔮 ⊂ R`, the localization `R_𝔮` is a regular local ring.

With `k = ℂ`, `σ = Fin n` and `s = Finset.univ.filter (r ≤ ·)` (indices from `0`) this is the
ring `ℂ[x_1, …, x_r, x_{r+1}^{±1}, …, x_n^{±1}]`, the coordinate ring of the affine toric chart
of a smooth cone.

## Main results

* `isRegularLocalRing_localization_atPrime_away_prod_X`: the localization of
  `Localization.Away (∏ i ∈ s, X i : MvPolynomial σ k)` at any prime ideal is a regular local ring.

## References

* [The Stacks Project, Tag 00OE][stacks-project]
-/

open MvPolynomial

namespace MMP

/-- Let `k` be a field and `s` a finite set of the variables of `k[x_i : i ∈ σ]`. Every
localization at a prime ideal of `k[x_i : i ∈ σ][x_i⁻¹ : i ∈ s]` is a regular local ring. -/
@[mmp "lem_tsr_blow_coordinate_regular"]
public theorem isRegularLocalRing_localization_atPrime_away_prod_X {k : Type*} [Field k]
    {σ : Type*} [Finite σ] (s : Finset σ)
    (q : Ideal (Localization.Away (∏ i ∈ s, X i : MvPolynomial σ k))) [q.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime q) := by
  have h : IsLocalization.AtPrime (Localization.AtPrime q)
      (q.comap (algebraMap (MvPolynomial σ k)
        (Localization.Away (∏ i ∈ s, X i : MvPolynomial σ k)))) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (Submonoid.powers (∏ i ∈ s, X i : MvPolynomial σ k))
      (S := Localization.Away (∏ i ∈ s, X i : MvPolynomial σ k)) (Localization.AtPrime q) (p := q)
  have := IsRegularRing.isRegularLocalRing_localization (R := MvPolynomial σ k)
    (q.comap (algebraMap (MvPolynomial σ k)
      (Localization.Away (∏ i ∈ s, X i : MvPolynomial σ k))))
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv (q.comap (algebraMap (MvPolynomial σ k)
      (Localization.Away (∏ i ∈ s, X i : MvPolynomial σ k)))).primeCompl
      (Localization.AtPrime (q.comap (algebraMap (MvPolynomial σ k)
        (Localization.Away (∏ i ∈ s, X i : MvPolynomial σ k)))))
      (Localization.AtPrime q)).toRingEquiv

end MMP
