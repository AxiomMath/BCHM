module
public import MMP.AlgebraicGeometry.Bertini.VeryGeneralMember
public import MMP.AlgebraicGeometry.MMP.SpecialFiniteness.ContainsGeneralAmple

/-!
# Sets containing every general ample divisor contain very general members

Let `X` be a normal projective variety over an algebraically closed field `k` and `𝒜` a set of
`ℚ`-divisors on `X` containing every general ample `ℚ`-divisor. Then `𝒜` contains a very general
member of the class of every ample `ℚ`-Cartier `ℚ`-divisor `A₀`: for every `m ≥ 2` such that `m A₀`
is a very ample Cartier divisor `H`, the conditions defining `ContainsGeneralAmple` and
`ContainsVeryGeneralMember` at `m` and `H` coincide.

## Main results

* `ContainsGeneralAmple.containsVeryGeneralMember`: a set containing every general ample
  `ℚ`-divisor contains a very general member of the class of every `ℚ`-divisor `A₀`.

## Implementation notes

The result holds for every `ℚ`-divisor `A₀`, with no ampleness or `ℚ`-Cartier hypothesis: the
condition defining `ContainsVeryGeneralMember` only concerns the multiples `m A₀` which are very
ample Cartier divisors, and is vacuous when there are none. Projectivity of `X` is not assumed
either, since both definitions take the finite-dimensionality of `H⁰(X, 𝒪_X(H))` as a hypothesis.

## References

* C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, J. Amer. Math. Soc. 23 (2010), 405–468.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori

/-- A set `𝒜` of `ℚ`-divisors containing every general ample `ℚ`-divisor contains a very general
member of the class of every `ℚ`-divisor `A₀` (in particular of every ample `ℚ`-Cartier one). -/
@[mmp "lem_bnv_general_ample_member"]
public theorem ContainsGeneralAmple.containsVeryGeneralMember {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [IsIntegral X] {𝒜 : Set (QDivisor X)} (h : ContainsGeneralAmple sX 𝒜)
    (A₀ : QDivisor X) : ContainsVeryGeneralMember sX A₀ 𝒜 := by
  intro m hm H hH hC hV hfin
  exact h m (by omega) H hC hV hfin

end MMP.BCHM
