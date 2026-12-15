module
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.RationalAffineSubspace
public import MMP.AlgebraicGeometry.MMP.SpecialFiniteness.ContainsGeneralAmple
public import MMP.AlgebraicGeometry.Singularities.Pair.DivisoriallyLogTerminal
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakLcModel
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program

/-!
# Special finiteness in a given dimension

Special finiteness in dimension `n` asserts that for every normal projective variety `U`,
projective morphism `π : X ⟶ U` from a `ℚ`-factorial normal variety `X` of dimension `n`, rational
affine subspace `V` of the `ℝ`-divisors on `X`, sum `S` of finitely many distinct prime divisors of
`X`, dlt pair `(X, Δ₀)` with `S ≤ Δ₀` and finite set `𝔈` of prime divisors of `X`, every general
ample `ℚ`-divisor `A` admits finitely many birational contractions `φᵢ : X ⤏ Yᵢ` over `U` such that
for every weak log canonical model `φ : X ⤏ Y` over `U` of `K_X + S + A + B`, with `Y`
`ℚ`-factorial, `B ∈ V` and `B ≥ 0`, whose exceptional prime divisors all lie in `𝔈` and which does
not contract every component of `S`, some `φ ∘ φᵢ⁻¹` restricts to an isomorphism from an open
neighbourhood of `Supp φᵢ_* S` onto an open neighbourhood of `Supp φ_* S`.

## Main definitions

* `BCHM.SpecialFiniteness`: special finiteness holds in dimension `n`.

## Implementation notes

Varieties over `ℂ` live in `Scheme.{0}`, with structure morphisms to `Spec ℂ`; the
scheme-theoretic properties under which the predicates on divisors are stated are quantified as
instances. All the varieties over `U` are varieties over `ℂ` through `U`: `π ≫ s_U = s_X`, and the
structure morphism of `Y` is `π_Y ≫ s_U`. The targets `Yᵢ` are normal varieties.

The divisor `S` is `∑_{P ∈ S} P` for a finite set `S` of prime divisors, and a prime divisor `P`
is `φ`-exceptional when `φ_* P = 0`, for the birational transform
`Mori.RationalMap.transformDivisor`. The canonical divisor `K` of `X` is quantified over;
log canonicity of `(X, S + A + B)` is part of `BCHM.RationalMap.IsWeakLogCanonicalModel`.

That `φ ∘ φᵢ⁻¹ : Yᵢ ⤏ Y` restricts to an isomorphism `ι : Oᵢ ≅ O` is written without
composing rational maps: some representative `g` of `φᵢ` takes its domain into `Oᵢ`, and
following it by `ι` represents `φ`. Since `φᵢ` is birational and `Oᵢ` is a nonempty open
(it is isomorphic to `O ⊇ Supp φ_* S ≠ ∅`), this says exactly that `φ ∘ φᵢ⁻¹` is defined on
`Oᵢ` and agrees there with `ι`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Theorem B
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori

/-- Special finiteness in dimension `n`: for every normal projective variety `U` over `ℂ`,
projective morphism `π : X ⟶ U` from a `ℚ`-factorial normal variety `X` of dimension `n`, rational
affine subspace `V` of `ℝ`-divisors on `X`, finite set `S` of prime divisors of `X`, dlt pair
`(X, Δ₀)` with `∑_{P ∈ S} P ≤ Δ₀` and finite set `𝔈` of prime divisors of `X`, the set of
`ℚ`-divisors `A` with the following property contains every general ample `ℚ`-divisor: there are
finitely many birational contractions `φᵢ : X ⤏ Yᵢ` over `U` onto normal varieties such that,
whenever `φ : X ⤏ Y` is a weak log canonical model of `K_X + S + A + B` over `U` with `Y`
`ℚ`-factorial, `B ∈ V`, `B ≥ 0`, every `φ`-exceptional prime divisor in `𝔈` and `φ_* P ≠ 0` for
some `P ∈ S`, there are `i` and opens `Oᵢ ⊇ Supp φᵢ_* S` of `Yᵢ` and `O ⊇ Supp φ_* S` of `Y` such
that `φ ∘ φᵢ⁻¹` restricts to an isomorphism `Oᵢ ≅ O`. -/
@[expose, mmp "def_bqp_thm_b"]
public def SpecialFiniteness (n : ℕ) : Prop :=
  ∀ (U : Scheme.{0}) (sU : U ⟶ Spec (.of ℂ)), Mori.IsProjectiveVariety ℂ sU →
    Mori.IsNormalVariety ℂ sU →
  ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (.of ℂ)) [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX],
    Fourfold.IsQFactorial sX → topologicalKrullDim X = n →
  ∀ π : X ⟶ U, IsGrothendieckProjective π → π ≫ sU = sX →
  ∀ V : Set (RDivisor X), RDivisor.IsRationalAffineSubspace V →
  ∀ (S : Finset (Mori.PrimeDivisor X)) (Δ₀ : RDivisor X), IsDivisoriallyLogTerminal sX Δ₀ →
    ∑ P ∈ S, Finsupp.single P (1 : ℝ) ≤ Δ₀ →
  ∀ 𝔈 : Finset (Mori.PrimeDivisor X),
    ContainsGeneralAmple sX {A : QDivisor X |
      ∃ (N : ℕ) (Y : Fin N → Scheme.{0}) (πY : ∀ i, Y i ⟶ U) (φ : ∀ i, X.RationalMap (Y i)),
        (∀ i, BCHM.RationalMap.IsBirationalContractionOver π (πY i) (φ i) ∧
          Mori.IsNormalVariety ℂ (πY i ≫ sU)) ∧
        ∀ (Y' : Scheme.{0}) (sY : Y' ⟶ Spec (.of ℂ)) [IsLocallyNoetherian Y'] [IsNormal Y']
          (πY' : Y' ⟶ U) (ψ : X.RationalMap Y') (K : Divisor X) (B : RDivisor X),
          πY' ≫ sU = sY → Fourfold.IsQFactorial sY → B ∈ V → 0 ≤ B →
          BCHM.RationalMap.IsWeakLogCanonicalModel sX sY π πY' n K
            (∑ P ∈ S, Finsupp.single P (1 : ℝ) + QDivisor.toRDivisor A + B) ψ →
          (∀ P : Mori.PrimeDivisor X,
            Mori.RationalMap.transformDivisor ψ (Finsupp.single P (1 : ℝ)) = 0 → P ∈ 𝔈) →
          (∃ P ∈ S, Mori.RationalMap.transformDivisor ψ (Finsupp.single P (1 : ℝ)) ≠ 0) →
          ∃ (i : Fin N) (Oi : (Y i).Opens) (O : Y'.Opens) (ι : Oi.toScheme ≅ O.toScheme),
            ((Mori.RationalMap.transformDivisor (φ i)
                (∑ P ∈ S, Finsupp.single P (1 : ℝ))).supp : Set (Y i)) ⊆ Oi ∧
            ((Mori.RationalMap.transformDivisor ψ
                (∑ P ∈ S, Finsupp.single P (1 : ℝ))).supp : Set Y') ⊆ O ∧
            ∃ (g : X.PartialMap (Y i)) (a : g.domain.toScheme ⟶ Oi.toScheme),
              g.toRationalMap = φ i ∧ a ≫ Oi.ι = g.hom ∧
              (Scheme.PartialMap.mk g.domain g.dense_domain (a ≫ ι.hom ≫ O.ι)).toRationalMap =
                ψ}

end MMP.BCHM
