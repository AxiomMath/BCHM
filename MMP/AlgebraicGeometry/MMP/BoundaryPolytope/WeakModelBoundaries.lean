module
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.PseudoEffectiveBoundaries
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakLcModel

/-!
# Boundaries for which a birational contraction is a weak log canonical model

Let `π : X ⟶ U` be a projective morphism of normal quasi-projective varieties, `K_X` a canonical
divisor of `X`, `V` an affine subspace of the space of Weil `ℝ`-divisors on `X`, `A ≥ 0` an
`ℝ`-divisor on `X`, and `φ : X ⤏ Y` a birational contraction over `U` onto a normal
quasi-projective variety `Y` with a projective morphism `π_Y : Y ⟶ U`. Let `𝓔_{A,π}(V)` be the
set of log canonical boundaries `Δ ∈ A + V` such that `K_X + Δ` is pseudo-effective over `U`. We
define the set
`𝓦_{φ,A,π}(V) = {Δ ∈ 𝓔_{A,π}(V) : φ is a weak log canonical model of K_X + Δ over U}`.

## Main definitions

* `BCHM.weakLogCanonicalModelBoundaries`: the set `𝓦_{φ,A,π}(V)`.

## Implementation notes

The set `𝓔_{A,π}(V)` is `BCHM.pseudoEffectiveBoundaries`, taken with respect to a fixed canonical
divisor `K` of `X` and the dimension `n` of `X`, which are explicit arguments of
`BCHM.weakLogCanonicalModelBoundaries`. Being a weak log canonical model is
`BCHM.RationalMap.IsWeakLogCanonicalModel`, which includes the conditions that `φ` is a birational
contraction over `U`, that `π` and `π_Y : Y ⟶ U` are projective, and that `Y` is quasi-projective,
so `BCHM.weakLogCanonicalModelBoundaries` has no separate hypotheses asserting that `φ` is a
birational contraction, that `π` and `π_Y` are projective, or that `Y` is quasi-projective. The
normality of `Y` is the instance argument `IsNormal Y`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Definition 1.1.4
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- The set `𝓦_{φ,A,π}(V) = {Δ ∈ 𝓔_{A,π}(V) : φ is a weak log canonical model of K_X + Δ over U}`
of boundaries `Δ ∈ 𝓔_{A,π}(V)` for which the rational map `φ : X ⤏ Y` is a weak log canonical
model of `K + Δ` over `U` (along `π : X ⟶ U` and `π_Y : Y ⟶ U`), with respect to the canonical
divisor `K` of `X` of dimension `n`. -/
@[mmp "def_bcv_cones_weak"]
public def weakLogCanonicalModelBoundaries {k : Type u} [Field k] {X Y U : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)) [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] [IsLocallyNoetherian Y] [IsNormal Y]
    (n : ℕ) (K : Divisor X) (π : X ⟶ U) (πY : Y ⟶ U) (φ : X.RationalMap Y) (A : RDivisor X)
    (V : Set (RDivisor X)) : Set (RDivisor X) :=
  {Δ ∈ pseudoEffectiveBoundaries sX n K π A V |
    RationalMap.IsWeakLogCanonicalModel sX sY π πY n K Δ φ}

/-- `Δ` lies in `weakLogCanonicalModelBoundaries` iff it lies in `pseudoEffectiveBoundaries` and
`φ` is a weak log canonical model of `K + Δ` over `U`. -/
@[simp]
public theorem mem_weakLogCanonicalModelBoundaries_iff {k : Type u} [Field k] {X Y U : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] [IsLocallyNoetherian Y] [IsNormal Y]
    {n : ℕ} {K : Divisor X} {π : X ⟶ U} {πY : Y ⟶ U} {φ : X.RationalMap Y} {A : RDivisor X}
    {V : Set (RDivisor X)} {Δ : RDivisor X} :
    Δ ∈ weakLogCanonicalModelBoundaries sX sY n K π πY φ A V ↔
      Δ ∈ pseudoEffectiveBoundaries sX n K π A V ∧
        RationalMap.IsWeakLogCanonicalModel sX sY π πY n K Δ φ :=
  Iff.rfl

end MMP.BCHM

end
