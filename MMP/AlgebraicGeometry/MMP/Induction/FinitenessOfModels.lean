module
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.RationalAffineSubspace
public import MMP.AlgebraicGeometry.MMP.SpecialFiniteness.ContainsGeneralAmple
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakLcModel

/-!
# Finiteness of models in a given dimension

Finiteness of models holds in dimension `n` if, whenever `U` is a normal projective variety over
`ℂ`, `π : X ⟶ U` is a projective morphism from a normal variety `X` of dimension `n`, `V` is a
rational affine subspace of the `ℝ`-divisors on `X` and `(X, Δ₀)` is a klt pair with canonical
divisor `K`, for every general ample `ℚ`-divisor `A ≥ 0` on `X` there are finitely many birational
maps `ψ_j : X ⤏ Z_j` over `U` such that every weak log canonical model `φ : X ⤏ Y` of `K + A + B`
over `U`, with `B ∈ V` and `B ≥ 0`, is `ξ ∘ ψ_j` for some `j` and some isomorphism `ξ : Z_j ≅ Y`.

## Main definitions

* `BCHM.FinitenessOfModels`: finiteness of models in dimension `n`.

## Implementation notes

Varieties over `ℂ` live in `Scheme.{0}`; a variety `X` is a scheme with a structure morphism
`s_X : X ⟶ Spec ℂ`, and the scheme-theoretic properties under which the predicates on divisors
are stated (integral, locally Noetherian, normal, quasi-compact, locally of finite type) are
quantified as instances. The dimension of `X` is its topological Krull dimension, and `π` is a
morphism of varieties: `π ≫ s_U = s_X`.

The canonical divisor is not fixed in advance: `K` is the canonical divisor for which `(X, Δ₀)`
is klt (`Flips.IsKawamataLogTerminal`, which contains that `K` is a canonical divisor and that `X`
is a normal variety), and the weak log canonical models are those of `K + A + B`. That
`(X, A + B)` is log canonical is part of `BCHM.RationalMap.IsWeakLogCanonicalModel`, so it is not
repeated as a hypothesis; the model `Y` is a variety over `U`, `π_Y ≫ s_U = s_Y`.

The finitely many maps are indexed by `Fin l`. Being a birational map over `U` is
`Mori.RationalMap.IsBirational` together with `Flips.RationalMap.IsOver`, and the composite
`ξ ∘ ψ_j` of a rational map with an isomorphism is `AlgebraicGeometry.Scheme.RationalMap.compHom`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Theorem E
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- Finiteness of models in dimension `n`: for every normal projective variety `U` over `ℂ`, every
projective morphism `π : X ⟶ U` from a normal variety `X` of dimension `n`, every rational affine
subspace `V` of the `ℝ`-divisors on `X` and every klt pair `(X, Δ₀)` with canonical divisor `K`,
the set of `ℚ`-divisors `A ≥ 0` on `X` for which there are finitely many birational maps
`ψ_j : X ⤏ Z_j` over `U` such that every weak log canonical model `φ : X ⤏ Y` of `K + A + B` over
`U` with `B ∈ V`, `B ≥ 0` is `ξ ∘ ψ_j` for some `j` and some isomorphism `ξ : Z_j ≅ Y`, contains
every general ample `ℚ`-divisor. -/
@[expose, mmp "def_bqp_thm_e"]
public def FinitenessOfModels (n : ℕ) : Prop :=
  ∀ (U : Scheme.{0}) (sU : U ⟶ Spec (.of ℂ)), IsNormalVariety ℂ sU →
    Mori.IsProjectiveVariety ℂ sU →
  ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (.of ℂ)) [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX],
    topologicalKrullDim X = n →
    ∀ π : X ⟶ U, IsGrothendieckProjective π → π ≫ sU = sX →
    ∀ V : Set (RDivisor X), RDivisor.IsRationalAffineSubspace V →
    ∀ (K : Divisor X) (Δ₀ : RDivisor X), IsKawamataLogTerminal sX n K Δ₀ →
    ContainsGeneralAmple sX {A : QDivisor X | 0 ≤ A ∧
      ∃ (l : ℕ) (Z : Fin l → Scheme.{0}) (πZ : ∀ j, Z j ⟶ U) (ψ : ∀ j, X.RationalMap (Z j)),
        (∀ j, Mori.RationalMap.IsBirational (ψ j) ∧ Flips.RationalMap.IsOver π (πZ j) (ψ j)) ∧
        ∀ B ∈ V, 0 ≤ B →
        ∀ (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ)) [IsLocallyNoetherian Y] [IsNormal Y]
          (πY : Y ⟶ U) (φ : X.RationalMap Y), πY ≫ sU = sY →
          RationalMap.IsWeakLogCanonicalModel sX sY π πY n K (QDivisor.toRDivisor A + B) φ →
          ∃ (j : Fin l) (ξ : Z j ≅ Y), φ = (ψ j).compHom ξ.hom}

end MMP.BCHM
