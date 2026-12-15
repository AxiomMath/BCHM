module
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.LogCanonicalBoundaries
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.RationalAffineSubspace
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.RationalPolytope
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree

/-!
# Klt polytope data

Let `n ≥ 0`. A *klt polytope datum of dimension `n`* is a quadruple `(π, A, V, 𝒞)`: a morphism
`π : X ⟶ U` of normal projective varieties with `dim X = n`, an effective `π`-ample `ℚ`-Cartier
`ℚ`-divisor `A` on `X`, a rational affine subspace `V` of the `ℝ`-divisors on `X`, and a nonempty
rational polytope `𝒞 ⊆ 𝓛_A(V)` such that `(X, Δ)` is a klt pair for every `Δ ∈ 𝒞`. Here `𝓛_A(V)`
is the set `BCHM.logCanonicalBoundaries` of `Δ = A + B` with `B ∈ V`, `B ≥ 0` and `(X, Δ)` log
canonical.

## Main definitions

* `BCHM.IsKltPolytopeDatum`: `(π, A, V, 𝒞)` is a klt polytope datum of dimension `n`.

## Implementation notes

The varieties are `k`-schemes with structure morphisms `sX : X ⟶ Spec k` and `sU : U ⟶ Spec k`,
for an arbitrary field `k`; [BCHM] works over `ℂ`. The morphism `π` is over `k`, `π ≫ sU = sX`.
The canonical divisor `K` of `X` is an explicit argument, as in `BCHM.logCanonicalBoundaries` and
`Flips.IsKawamataLogTerminal`; the condition `K.IsCanonicalDivisor sX n` records that `dim X = n`.

The `ℚ`-divisor `A` enters `𝓛_A(V)` and ampleness through `Mori.QDivisor.toRDivisor`. Being
`π`-ample is `Flips.IsRelativelyAmple π A.toRDivisor`, being `ℚ`-Cartier is
`Mori.QDivisor.IsQCartier`, rational affine subspaces are `Mori.RDivisor.IsRationalAffineSubspace`
and rational polytopes of divisors are `Mori.RDivisor.IsRationalPolytope`. A klt pair is
`Flips.IsKawamataLogTerminal`, which contains that `(X, Δ)` is a log pair.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], proof of Lemma 7.1
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- `(π, A, V, 𝒞)` is a *klt polytope datum of dimension `n`*: `π : X ⟶ U` is a morphism over `k`
of normal projective varieties, `K` is a canonical divisor of `X` with `dim X = n`, `A` is an
effective `π`-ample `ℚ`-Cartier `ℚ`-divisor, `V` is a rational affine subspace of the
`ℝ`-divisors on `X`, and `𝒞 ⊆ 𝓛_A(V)` is a nonempty rational polytope such that `(X, Δ)` is klt
for every `Δ ∈ 𝒞`. -/
@[mmp "def_bfm_klt_polytope_datum"]
public structure IsKltPolytopeDatum {k : Type u} [Field k] {X U : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sU : U ⟶ Spec (.of k)) [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] (π : X ⟶ U) (n : ℕ) (K : Divisor X)
    (A : QDivisor X) (V : Set (RDivisor X)) (𝒞 : Set (RDivisor X)) : Prop where
  /-- `π` is a morphism over `k`. -/
  comp_eq : π ≫ sU = sX
  /-- `X` is a normal variety. -/
  isNormalVariety : IsNormalVariety k sX
  /-- `X` is projective. -/
  isProjectiveVariety : Mori.IsProjectiveVariety k sX
  /-- `U` is a normal variety. -/
  isNormalVariety_base : IsNormalVariety k sU
  /-- `U` is projective. -/
  isProjectiveVariety_base : Mori.IsProjectiveVariety k sU
  /-- `K` is a canonical divisor of `X`, which has dimension `n`. -/
  isCanonicalDivisor : K.IsCanonicalDivisor sX n
  /-- `A` is effective. -/
  isEffective : A.IsEffective
  /-- `A` is `π`-ample. -/
  isRelativelyAmple : IsRelativelyAmple π A.toRDivisor
  /-- `A` is `ℚ`-Cartier. -/
  isQCartier : A.IsQCartier
  /-- `V` is a rational affine subspace. -/
  isRationalAffineSubspace : RDivisor.IsRationalAffineSubspace V
  /-- `𝒞` is a rational polytope. -/
  isRationalPolytope : RDivisor.IsRationalPolytope 𝒞
  /-- `𝒞` is nonempty. -/
  nonempty : 𝒞.Nonempty
  /-- `𝒞 ⊆ 𝓛_A(V)`. -/
  subset : 𝒞 ⊆ logCanonicalBoundaries sX n K A.toRDivisor V
  /-- `(X, Δ)` is klt for every `Δ ∈ 𝒞`. -/
  isKawamataLogTerminal : ∀ Δ ∈ 𝒞, IsKawamataLogTerminal sX n K Δ

end MMP.BCHM

end
