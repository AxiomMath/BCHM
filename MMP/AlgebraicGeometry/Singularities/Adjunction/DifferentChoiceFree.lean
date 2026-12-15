module
public import MMP.AlgebraicGeometry.Singularities.Adjunction.FormIndependentDifferent
public import MMP.AlgebraicGeometry.Singularities.Adjunction.DifferentFormIndependence

/-!
# Independence of the different from a choice of top forms

Let `X` be a normal variety of dimension `n + 1` over a field `k` of characteristic zero, `P` a
prime divisor of `X`, `S` a normal integral scheme with a closed immersion `j : S ⟶ X` whose image
is the support of `P`, and `B` an `ℝ`-divisor on `X` in which `P` has coefficient zero. Call a pair
`(σ, ρ)` of nonzero rational top forms on `X` and on `S` admissible if `ρ` is the residue of `σ`
along `S` (`Mori.IsTopFormResidue`) and the divisor of `σ` (`Mori.formDivisor`) plus `P + B` is
`ℝ`-Cartier (`Flips.IsCartierCombination`). For an admissible pair `(σ, ρ)`, write
`Diff^{σ,ρ}_S(B)` for the different of `B` on `S` computed with `(σ, ρ)`
(`Mori.RDivisor.IsDifferent`), and `Diff_S(B)` for the common value of `Diff^{σ',ρ'}_S(B)` over all
admissible pairs `(σ', ρ')` (`Mori.RDivisor.IsFormIndependentDifferent`). Then
`Diff^{σ,ρ}_S(B) = Diff_S(B)`: an `ℝ`-divisor `Θ` on `S` satisfies `Mori.RDivisor.IsDifferent` for
`(σ, ρ)` if and only if it satisfies `Mori.RDivisor.IsFormIndependentDifferent`.

## Main results

* `Mori.RDivisor.isDifferent_iff_isFormIndependentDifferent`: `Θ = Diff^{σ,ρ}_S(B)` if and only if
  `Θ = Diff_S(B)`.

## Implementation notes

Both differents are predicates on `Θ`, so the equality `Diff^{σ,ρ}_S(B) = Diff_S(B)` is stated as
the equivalence of the two predicates for every `Θ`. The forms `σ` and `ρ` have degrees `n + 1` on
`X` and `n` on `S`, so that they are top forms when `dim X = n + 1`. [BCHM] works over `ℂ`; here
`k` is any field of characteristic zero, over which resolution of singularities is available.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of log
  general type*][BCHM]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

/-- Let `X` be a normal variety of dimension `n + 1` over a field of characteristic zero,
`j : S ⟶ X` the inclusion of a normal prime divisor `P`, `B` an `ℝ`-divisor with `B.coeff P = 0`,
and `σ`, `ρ` nonzero rational top forms on `X` and `S` such that `ρ` is the residue of `σ` along
`S` and the divisor of `σ` plus `P + B` is `ℝ`-Cartier. Then `Θ` is the different of `B` on `S`
computed with `(σ, ρ)` if and only if it is the different of `B` on `S`. -/
@[mmp "lem_bpr_different_is_choice_free"]
public theorem RDivisor.isDifferent_iff_isFormIndependentDifferent {k : Type u} [Field k]
    [CharZero k] {X S : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    [IsIntegral S] [IsLocallyNoetherian S] [CompactSpace S] [IsNormal S]
    {sX : X ⟶ Spec (.of k)} [LocallyOfFiniteType sX] (hX : IsNormalVariety k sX)
    {j : S ⟶ X} [IsClosedImmersion j] [LocallyOfFiniteType (j ≫ sX)]
    {P : PrimeDivisor X} (hP : Set.range j.base = (P.support : Set X))
    {n : ℕ} (hn : topologicalKrullDim X = (n + 1 : ℕ))
    {σ : RationalTopForms sX (n + 1)} {ρ : RationalTopForms (j ≫ sX) n}
    (hσ : σ ≠ 0) (hρ : ρ ≠ 0) (hres : IsTopFormResidue sX j σ ρ)
    {B : RDivisor X} (hB : B.coeff P = 0)
    (hD : MMP.Flips.IsCartierCombination
      (Divisor.toRDivisor (formDivisor sX σ) + Finsupp.single P 1 + B))
    (Θ : RDivisor S) :
    RDivisor.IsDifferent sX j P σ ρ B Θ ↔ RDivisor.IsFormIndependentDifferent sX j P n B Θ := by
  have hP' : j (genericPoint S) = P.genericPoint := by
    have h1 := (genericPoint_spec S).image j.base.hom.continuous
    rw [Set.image_univ, j.isClosedEmbedding.isClosed_range.closure_eq, hP] at h1
    have h2 : IsGenericPoint P.genericPoint (P.support : Set X) := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact isGenericPoint_closure
    exact h1.eq h2
  constructor
  · intro h
    exact ⟨⟨σ, ρ, hσ, hρ, hres, hD⟩, fun σ' ρ' h1 h2 h3 _ =>
      RDivisor.IsDifferent.of_isTopFormResidue hX hP' hn hσ hρ hres h1 h2 h3 h⟩
  · intro h
    exact h.2 σ ρ hσ hρ hres hD

end MMP.Mori

end
