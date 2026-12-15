module
public import MMP.Analysis.Convex.Polyhedron.AffineDimension
public import MMP.AlgebraicGeometry.MMP.FinitenessOfModels.KltPolytopeDatum
public import MMP.AlgebraicGeometry.MMP.FinitenessOfModels.LogTerminalModelCover
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalenceOver

/-!
# The covering property for polytopes through a trivial adjoint divisor

For natural numbers `n` and `d`, the property `T(n, d)` holds if for every klt polytope datum
`(π, A, V, 𝒞)` (`IsKltPolytopeDatum`) of dimension `n`, with `π : X ⟶ U` and `K_X` a canonical
divisor of `X`, such that `dim 𝒞 ≤ d` and `K_X + Δ₀ ∼_{ℝ,U} 0` for some `Δ₀ ∈ 𝒞`, there is a finite
family of birational maps `φ_i : X ⤏ Y_i` over `U` which covers `𝒞` by log terminal models over
`U` (`CoversByLogTerminalModels`): for every `Δ ∈ 𝒞` with `K_X + Δ` pseudo-effective over `U`, some
`φ_i` is a log terminal model of `K_X + Δ` over `U`.

## Main definitions

* `TrivialAdjointCoverProperty`: the property `T(n, d)`.

## Implementation notes

Varieties over `ℂ` live in `Scheme.{0}`; a variety is a scheme with a structure morphism to
`Spec ℂ`. The hypotheses on `X` under which `IsKltPolytopeDatum` is stated (integral, locally
Noetherian, normal, quasi-compact, locally of finite type) are quantified as instances.
`IsKltPolytopeDatum` contains that `π` is a morphism over `ℂ` of normal projective varieties and
that `K` is a canonical divisor of `X` with `dim X = n`. The dimension of
`𝒞` is `affineDim ℝ 𝒞`.

The finite family is indexed by a type `ι`, each `Y i` being a scheme over `ℂ` with structure
morphism `sY i` and a morphism `πY i : Y i ⟶ U` over `ℂ` (`πY i ≫ sU = sY i`); finiteness of `ι`
and the remaining conditions on the family are those of `CoversByLogTerminalModels`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], proof of Lemma 7.1
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- The covering property `T(n, d)`: for every klt polytope datum `(π, A, V, 𝒞)` of dimension `n`
over `ℂ`, with `π : X ⟶ U` and `K` a canonical divisor of `X`, such that `dim 𝒞 ≤ d` and
`K + Δ₀ ∼_{ℝ,U} 0` for some `Δ₀ ∈ 𝒞`, there is a finite family of birational maps
`φ i : X ⤏ Y i` over `U`, with `πY i : Y i ⟶ U` morphisms over `ℂ`, which covers `𝒞` by log
terminal models over `U`. -/
@[expose, mmp "def_bfm_trivial_cover_property"]
public def TrivialAdjointCoverProperty (n d : ℕ) : Prop :=
  ∀ (U : Scheme.{0}) (sU : U ⟶ Spec (.of ℂ)) (X : Scheme.{0}) (sX : X ⟶ Spec (.of ℂ))
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    (π : X ⟶ U) (K : Divisor X) (A : QDivisor X) (V 𝒞 : Set (RDivisor X)),
    IsKltPolytopeDatum sX sU π n K A V 𝒞 → affineDim ℝ 𝒞 ≤ d →
    (∃ Δ₀ ∈ 𝒞, (Divisor.toRDivisor K + Δ₀).RLinearlyEquivalentOver π 0) →
    ∃ (ι : Type) (Y : ι → Scheme.{0}) (_ : ∀ i, IsLocallyNoetherian (Y i))
      (_ : ∀ i, IsNormal (Y i)) (sY : ∀ i, Y i ⟶ Spec (.of ℂ)) (πY : ∀ i, Y i ⟶ U)
      (φ : ∀ i, X.RationalMap (Y i)),
      (∀ i, πY i ≫ sU = sY i) ∧ CoversByLogTerminalModels sX π n K 𝒞 sY πY φ

end MMP.BCHM
