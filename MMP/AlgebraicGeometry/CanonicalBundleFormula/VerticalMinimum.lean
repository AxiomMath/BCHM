module
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.FormalSumPullback

/-!
# The vertical minimum of a `ℚ`-divisor

Let `h : V ⟶ T` be a proper surjective morphism from a normal variety to a smooth variety and `G`
a `ℚ`-divisor on `V`. Let `𝒫(G)` be the finite set of prime divisors `P` of `T` such that
`h(Q)` is dense in `P` for some component `Q` of `Supp G`. For `P ∈ 𝒫(G)` put
`γ_P = min {coeff_Q(G) / coeff_Q(h^*P) : Q a prime divisor of V with closure h(Q) = P}`, where
`h^*P` is the pull-back of the Cartier divisor `P` of the smooth `T`. The *vertical minimum* of `G`
is the `ℚ`-divisor `D_G = ∑_{P ∈ 𝒫(G)} γ_P P` on `T`.

## Main definitions

* `verticalMinimum`: the vertical minimum `D_G` of a `ℚ`-divisor `G` on `V` along `h : V ⟶ T`.

## Implementation notes

For a prime divisor `Q` of `V` and a prime divisor `P` of `T`, the closure of `h(Q)` is `P`
exactly when `h` maps the generic point of `Q` to the generic point of `P`; this is the form used.

The coefficient `coeff_Q(h^*P)` at a prime divisor `Q` lying over `P` is `ord_Q(h^* u_P)` for a
rational function `u_P` on `T` with `ord_P(u_P) = 1`: near the generic point of `P` the divisor
`P` has local equation `u_P` up to a unit. This is the coefficient at `Q` of the pull-back
`Mori.formalSumPullback h` of the formal sum `P`, which is how it is computed; it needs no
Cartier hypothesis on `P`.

The prime divisors `Q` over `P` not in `Supp G` contribute the value `0` to the minimum, so the
set of quotients is contained in the finite set of quotients over `Supp G` together with `0`, and
it is nonempty for `P ∈ 𝒫(G)`. The minimum is taken over all prime divisors `Q` over `P`.

The definition needs only that `V` and `T` be locally Noetherian integral schemes (for the orders
of vanishing) and `h` dominant (for `h^*` on function fields). Properness and surjectivity of `h`,
normality of `V` and smoothness of `T` are hypotheses of the results about it.

## References

* [O. Fujino, S. Mori, *A canonical bundle formula*][FujinoMori2000], Proposition 4.2
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

open scoped Classical in
/-- The *vertical minimum* `D_G = ∑_{P ∈ 𝒫(G)} γ_P P` of a `ℚ`-divisor `G` on `V` along
`h : V ⟶ T`. Here `𝒫(G)` is the finite set of prime divisors `P` of `T` such that `h` maps the
generic point of some component `Q` of `Supp G` to the generic point of `P`, and
`γ_P = min {coeff_Q(G) / coeff_Q(h^*P)}` over all prime divisors `Q` of `V` whose generic point
maps to that of `P`, with `coeff_Q(h^*P)` the coefficient at `Q` of the pull-back
`Mori.formalSumPullback h` of the formal sum `P`. -/
@[expose, mmp "def_cbf_vertical_minimum"]
public noncomputable def verticalMinimum {V T : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V]
    [IsIntegral T] [IsLocallyNoetherian T] (h : V ⟶ T) [IsDominant h] (G : QDivisor V) :
    QDivisor T :=
  -- the quotient `coeff_Q(G) / coeff_Q(h^*P)`
  let ratio : Mori.PrimeDivisor T → Mori.PrimeDivisor V → ℚ := fun P Q =>
    G.coeff Q / formalSumPullback (R := ℚ) h (Pi.single P 1) Q
  -- the prime divisors `Q` of `V` over `P`
  let above : Mori.PrimeDivisor T → Set (Mori.PrimeDivisor V) := fun P =>
    {Q | h Q.genericPoint = P.genericPoint}
  -- the set `𝒫(G)`
  let bases : Set (Mori.PrimeDivisor T) :=
    {P | ∃ Q ∈ G.support, h Q.genericPoint = P.genericPoint}
  have hbases : bases.Finite :=
    ((G.support.finite_toSet.image fun Q => h Q.genericPoint).preimage
      AlgebraicGeometry.PrimeDivisor.genericPoint_injective.injOn).subset
      fun P ⟨Q, hQ, hQP⟩ => ⟨Q, hQ, hQP⟩
  have hfin : ∀ P, (ratio P '' above P).Finite := fun P =>
    ((G.support.finite_toSet.image (ratio P)).insert 0).subset <| by
      rintro _ ⟨Q, -, rfl⟩
      by_cases hQ : Q ∈ G.support
      · exact Or.inr ⟨Q, hQ, rfl⟩
      · refine Or.inl ?_
        simp only [ratio, DivisorWithCoeffs.coeff_apply, Finsupp.notMem_support_iff.mp hQ,
          zero_div]
  -- the minimum `γ_P`, for `P ∈ 𝒫(G)`
  let γ : Mori.PrimeDivisor T → ℚ := fun P =>
    if hP : P ∈ bases then
      (hfin P).toFinset.min' <| by
        obtain ⟨Q, -, hQP⟩ := hP
        exact ⟨ratio P Q, (hfin P).mem_toFinset.mpr ⟨Q, hQP, rfl⟩⟩
    else 0
  ∑ P ∈ hbases.toFinset, Finsupp.single P (γ P)

end MMP.Flips
