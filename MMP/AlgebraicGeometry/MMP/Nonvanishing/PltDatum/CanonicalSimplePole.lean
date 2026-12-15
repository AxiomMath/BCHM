module
public import MMP.AlgebraicGeometry.Divisor.Canonical.Basic
public import MMP.AlgebraicGeometry.Divisor.DivisorialSheafQuasicoherent

/-!
# Canonical divisors with a simple pole along a prime divisor

Let `X` be a normal scheme over a field `k`, let `K` be a canonical divisor of `X` and let `S` be a
prime divisor of `X`. The local ring of `X` at the generic point of `S` is a discrete valuation
ring, so some rational function `φ` on `X` has order `-(c + 1)` along `S`, where `c` is the
coefficient of `S` in `K`. The divisor `K + div(φ)`, with `div(φ)` the principal divisor of `φ`, is
linearly equivalent to `K`, hence is a canonical divisor, and the coefficient of `S` in
`K + div(φ)` is `-1`.

## Main results

* `IsCanonicalDivisor.exists_coeff_eq_neg_one`: for a canonical divisor `K` and a prime divisor
  `S`, some unit `φ` of `RationalFunctions X` makes `K + div(φ)` a canonical divisor with
  coefficient `-1` along `S`.

## Implementation notes

In the non-vanishing argument of Birkar, Cascini, Hacon and McKernan (§6 of the reference below),
`X` is a normal variety over `k`. The theorem `IsCanonicalDivisor.exists_coeff_eq_neg_one` assumes
only that `X` is a locally Noetherian, normal, quasi-compact scheme with an arbitrary morphism
`f : X ⟶ Spec k`, relative to which canonical divisors are taken. Normality makes the local ring at
the generic point of a prime divisor a discrete valuation ring, and quasi-compactness ensures that
principal divisors are defined. Since `X` need not be integral, `φ` is a unit of the ring
`RationalFunctions X` of rational functions, the product of the function fields of the irreducible
components of `X`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §6
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.Divisor

/-- On a locally Noetherian normal scheme `X`, every prime divisor `S` has a unit of the ring of
rational functions of `X` of order exactly `1` along `S`: a uniformizer of the local ring of `X` at
the generic point of `S` on each irreducible component containing `S`, and `1` on each irreducible
component not containing `S`. -/
private theorem exists_ord_eq_one {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    (S : PrimeDivisor X) : ∃ w : (RationalFunctions X)ˣ, S.ord w = 1 := by
  classical
  have := S.isDiscreteValuationRing_localRing
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible S.localRing
  have hne : ∀ (Z : irreducibleComponents X) (hZ : S.genericPoint ∈ Z.1),
      (stalkToRationalFunctions X hZ).hom ϖ ≠ 0 := fun Z hZ h0 =>
    hϖ.ne_zero (stalkToRationalFunctions_injective hZ (h0.trans (map_zero _).symm))
  let u : ∀ Z : irreducibleComponents X, (X.presheaf.stalk (componentGenericPoint X Z))ˣ :=
    fun Z => if hZ : S.genericPoint ∈ Z.1 then (isUnit_of_ne_zero_stalk Z (hne Z hZ)).unit
      else 1
  refine ⟨(RationalFunctions.unitsEquiv X).symm u, ?_⟩
  refine S.ord_eq_one_of_irreducible hϖ ?_
  have : ((RationalFunctions.unitsEquiv X).symm u : RationalFunctions X) S.component =
      (u S.component : X.presheaf.stalk (componentGenericPoint X S.component)) := rfl
  rw [this]
  simp only [u, dif_pos S.genericPoint_mem_component]
  rfl

/-- **A canonical divisor with coefficient `-1` along a prime divisor.** If `K` is a canonical
divisor of a locally Noetherian, normal, quasi-compact scheme `X` over `k` and `S` is a prime
divisor of `X`, there are a canonical divisor `K'` whose coefficient along `S` is `-1` and a unit
`φ` of `RationalFunctions X` with `K' = K + principalDivisor φ`. -/
@[mmp "lem_bnv_plt_canonical_normalization"]
public theorem IsCanonicalDivisor.exists_coeff_eq_neg_one {k : Type u} [Field k]
    {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    {n : ℕ} {K : Divisor X} (hK : K.IsCanonicalDivisor f n) (S : PrimeDivisor X) :
    ∃ K' : Divisor X, K'.IsCanonicalDivisor f n ∧ K'.coeff S = -1 ∧
      ∃ φ : (RationalFunctions X)ˣ, K' = K + principalDivisor φ := by
  classical
  obtain ⟨w, hw⟩ := exists_ord_eq_one S
  refine ⟨K + principalDivisor (w ^ (-(K.coeff S + 1))), ?_, ?_, _, rfl⟩
  · refine hK.of_linearlyEquivalent ⟨w ^ (-(K.coeff S + 1)), ?_⟩
    rw [add_sub_cancel_left]
  · rw [DivisorWithCoeffs.coeff_add, coeff_principalDivisor, PrimeDivisor.ord_zpow, hw]
    simp

end MMP.Mori.Divisor
