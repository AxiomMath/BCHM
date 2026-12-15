module
public import MMP.Analysis.Convex.Polyhedron.AffineDimension
public import MMP.AlgebraicGeometry.MMP.FinitenessOfModels.KltPolytopeDatum
public import MMP.AlgebraicGeometry.MMP.FinitenessOfModels.LogTerminalModelCover

/-!
# The covering property `P(n, d)`

Let `n, d ≥ 0`. The *covering property `P(n, d)`* holds if for every klt polytope datum
`(π, A, V, 𝒞)` of dimension `n`, with `π : X ⟶ U`, such that `dim 𝒞 ≤ d`, there is a finite
family of birational maps `φ_i : X ⤏ Y_i` over `U` which covers `𝒞` by log terminal models over
`U`: for every `Δ ∈ 𝒞` with `K_X + Δ` pseudo-effective over `U`, some `φ_i` is a log terminal
model of `K_X + Δ` over `U`.

## Main definitions

* `BCHM.CoveringProperty k n d`: the covering property `P(n, d)` for varieties over `k`.

## Implementation notes

The varieties are `k`-schemes in `Scheme.{u}` for a field `k : Type u`, where [BCHM] works over
`ℂ`. The property quantifies over all such data: the schemes `X` and `U`, their structure
morphisms, `π`, a canonical divisor `K` of `X`, `A`, `V` and `𝒞`, with `BCHM.IsKltPolytopeDatum`
expressing that `(π, A, V, 𝒞)` is a klt polytope datum of dimension `n`. The dimension of `𝒞` is
`BCHM.affineDim ℝ 𝒞`.

The family is indexed by a type `ι : Type u`, with schemes `Y i`, structure morphisms
`sY i : Y i ⟶ Spec k`, morphisms `πY i : Y i ⟶ U` and rational maps `φ i : X ⤏ Y i`; its
finiteness, and the conditions that the `φ i` be birational maps over `U` onto normal varieties
projective over `U`, are fields of `BCHM.CoversByLogTerminalModels`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], proof of Lemma 7.1
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- The *covering property `P(n, d)`* over the field `k`: for every klt polytope datum
`(π, A, V, 𝒞)` of dimension `n` (with `π : X ⟶ U` and `K` a canonical divisor of `X`) such that
`dim 𝒞 ≤ d`, there is a finite family of birational maps `φ i : X ⤏ Y i` over `U` which covers
`𝒞` by log terminal models over `U`. -/
@[mmp "def_bfm_cover_property"]
public abbrev CoveringProperty (k : Type u) [Field k] (n d : ℕ) : Prop :=
  ∀ {X U : Scheme.{u}} (sX : X ⟶ Spec (.of k)) (sU : U ⟶ Spec (.of k)) [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    (π : X ⟶ U) (K : Divisor X) (A : QDivisor X) (V 𝒞 : Set (RDivisor X)),
    IsKltPolytopeDatum sX sU π n K A V 𝒞 → affineDim ℝ 𝒞 ≤ d →
    ∃ (ι : Type u) (Y : ι → Scheme.{u}) (_ : ∀ i, IsLocallyNoetherian (Y i))
      (_ : ∀ i, IsNormal (Y i)) (sY : ∀ i, Y i ⟶ Spec (.of k)) (πY : ∀ i, Y i ⟶ U)
      (φ : ∀ i, X.RationalMap (Y i)), CoversByLogTerminalModels sX π n K 𝒞 sY πY φ

end MMP.BCHM

end
