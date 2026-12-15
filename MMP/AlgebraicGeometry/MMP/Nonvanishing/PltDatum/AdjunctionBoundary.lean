module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.Defs
public import MMP.AlgebraicGeometry.Singularities.Adjunction.DifferentWithForms
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModel

/-!
# The adjunction boundary of a plt datum along a rational map

Let `X` be a smooth projective variety of dimension `n + 1` over a field `k`, `S` a prime divisor
of `X`, `B` an `ℝ`-divisor and `A₀` an ample `ℚ`-divisor on `X`, and fix a plt datum `D` for
`(X, S, B, A₀)` (`BCHM.NonvanishingPltDatum`). It carries a rational top form `σ` on `X` with
`K_X = div_X(σ)`, the form `ρ = Res_S σ` on `S`, and an ample `ℚ`-divisor `A ∼_ℚ A₀`. Let
`ψ : X ⤏ Z` be a rational map to a normal variety `Z` over `k` such that `T = ψ_* S` is a normal
prime divisor of `Z`, and let `B''` be an `ℝ`-divisor on `X`. The map `ψ` identifies the function
fields `θ : k(Z) ≅ k(X)`, and, since `ψ` induces an isomorphism `𝒪_{Z,T} ≅ 𝒪_{X,S}` of local rings
compatible with `θ`, also the residue fields `θ_T : k(T) ≅ k(S)`. Through these identifications `σ`
is a rational top form `σ_Z` on `Z` and `ρ` a rational top form `ρ_T` on `T`; one sets
`K_Z = div_Z(σ_Z)` and `K_T = div_T(ρ_T)`, and the *adjunction boundary* `Ψ_ψ(B'')` is the
different `Diff_T(ψ_*(A + B''))` computed with `(σ_Z, ρ_T)`, so that
`(K_Z + T + ψ_*(A + B''))|_T = K_T + Ψ_ψ(B'')`.

## Main definitions

* `BCHM.NonvanishingPltDatum.IsAdjunctionBoundary`: an `ℝ`-divisor `Θ` on `T = ψ_* S` is the
  adjunction boundary `Ψ_ψ(B'')`, computed with the forms `σ_Z`, `ρ_T` corresponding to `σ` and
  `ρ`.

## Implementation notes

The predicate is on the triple `(σ_Z, ρ_T, Θ)`, so that the canonical divisor
`K_T = div_T(ρ_T)` with respect to which `Θ` is computed is named explicitly. The identification
`θ : k(Z) → k(X)` is the ring map inducing `ψ` at the generic points,
`Spec k(X) ⟶ Spec k(Z) ⟶ Z` being `ψ` on `Spec k(X)`, and it is `k`-linear; the form `σ_Z` is
the one whose image under the map `Ω^{n+1}_{k(Z)/k} → Ω^{n+1}_{k(X)/k}` induced by `θ` is `σ`.
The identification `θ_T : k(T) → k(S)` is the `k`-linear map with `θ_T(ā) = b̄` whenever
`a ∈ 𝒪_{Z,T}` and `b ∈ 𝒪_{X,S}` have `θ(a) = b`, where the reductions are the stalk maps of the
closed immersions of `T` and `S` at their generic points; the form `ρ_T` is the one whose image
under the map `Ω^n_{k(T)/k} → Ω^n_{k(S)/k}` induced by `θ_T` is `ρ`. These identifications are
existentially quantified: they are unique, as `θ` is determined by `ψ` and the reductions are
surjective. The condition `T = ψ_* S` is `Mori.RationalMap.transformPrimeDivisor ψ S = some T`,
and the prime divisor `T` carries its reduced closed subscheme structure
`T.idealSheaf.subscheme`. The different is `Mori.RDivisor.IsDifferent`, whose canonical divisor on
`T` is `div_T(ρ_T)`.

The notation `B''` and `Ψ_ψ(B'')` follows [BCHM, §5], where `ψ` is moreover a log terminal model of
a log pair on `X` and `B''` is restricted to a finite-dimensional real vector space of divisors on
`X`; these hypotheses are not needed to state the definition, and are omitted. Of the properties of
`Z` that a log terminal model provides, the definition uses that `Z` is an integral, locally
Noetherian, quasi-compact, normal scheme locally of finite type over `k`; these are instance
arguments. The normality of `T` is an instance argument as well.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5 (the purely log terminal case of non-vanishing)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

attribute [local instance] AlgebraicGeometry.PrimeDivisor.integral

universe u

namespace MMP.BCHM.NonvanishingPltDatum

open MMP.Mori MMP.Flips

/-- **The adjunction boundary along a rational map.** Let `D` be a plt datum for
`(X, S, B, A₀)`, with forms `σ` on `X` and `ρ = Res_S σ` on `S` and ample `ℚ`-divisor `A ∼_ℚ A₀`,
let `ψ : X ⤏ Z` be a rational map to a normal variety, `T` a normal prime divisor of `Z` and `B''`
an `ℝ`-divisor on `X`. The `ℝ`-divisor `Θ` on `T` is the *adjunction boundary* `Ψ_ψ(B'')`,
computed with the forms `σ_Z` on `Z` and `ρ_T` on `T`, if `T = ψ_* S`; `σ_Z` corresponds to `σ`
under the identification `θ : k(Z) ≅ k(X)` induced by `ψ`; `ρ_T` corresponds to `ρ` under the
identification `θ_T : k(T) ≅ k(S)` of residue fields induced by `θ`; and `Θ` is the different
`Diff_T(ψ_*(A + B''))` computed with `(σ_Z, ρ_T)`, that is,
`(div_Z(σ_Z) + T + ψ_*(A + B''))|_T = div_T(ρ_T) + Θ`. -/
@[mmp "def_bnv_plt_adjunction"]
public def IsAdjunctionBoundary {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsSmoothVariety k sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {n : ℕ} {K : Divisor X} {S : Mori.PrimeDivisor X} {B : RDivisor X}
    {A₀ : QDivisor X} (D : NonvanishingPltDatum sX n K S B A₀) {Z : Scheme.{u}}
    (sZ : Z ⟶ Spec (.of k)) [IsIntegral Z] [IsLocallyNoetherian Z] [CompactSpace Z] [IsNormal Z]
    [LocallyOfFiniteType sZ] (ψ : X.RationalMap Z) (T : Mori.PrimeDivisor Z)
    [IsNormal T.idealSheaf.subscheme] (B'' : RDivisor X) (σZ : RationalTopForms sZ (n + 1))
    (ρT : RationalTopForms (T.idealSheaf.subschemeι ≫ sZ) n)
    (Θ : RDivisor T.idealSheaf.subscheme) : Prop :=
  letI := functionFieldAlgebra sX
  letI := functionFieldAlgebra sZ
  letI := functionFieldAlgebra (S.idealSheaf.subschemeι ≫ sX)
  letI := functionFieldAlgebra (T.idealSheaf.subschemeι ≫ sZ)
  haveI : IsLocallyNoetherian T.idealSheaf.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (T.idealSheaf.subschemeι ≫ sZ)
  haveI : CompactSpace T.idealSheaf.subscheme :=
    T.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
  Mori.RationalMap.transformPrimeDivisor ψ S = some T ∧
  ∃ (θ : Z.functionField →+* X.functionField)
    (hθk : θ.comp (algebraMap k Z.functionField) = algebraMap k X.functionField)
    (θT : T.idealSheaf.subscheme.functionField →+* S.idealSheaf.subscheme.functionField)
    (hθTk : θT.comp (algebraMap k T.idealSheaf.subscheme.functionField) =
      algebraMap k S.idealSheaf.subscheme.functionField),
    Spec.map (CommRingCat.ofHom θ) ≫ Z.fromSpecStalk (genericPoint Z) = ψ.fromFunctionField ∧
    (letI := θ.toAlgebra
     haveI : IsScalarTower k Z.functionField X.functionField := .of_algebraMap_eq' hθk.symm
     topFormsMap k Z.functionField X.functionField (n + 1) σZ = D.σ) ∧
    (∀ (a : Z.presheaf.stalk (T.idealSheaf.subschemeι (genericPoint T.idealSheaf.subscheme)))
      (b : X.presheaf.stalk (S.idealSheaf.subschemeι (genericPoint S.idealSheaf.subscheme))),
      θ (algebraMap _ Z.functionField a) = algebraMap _ X.functionField b →
        θT ((T.idealSheaf.subschemeι.stalkMap (genericPoint T.idealSheaf.subscheme)).hom a) =
          (S.idealSheaf.subschemeι.stalkMap (genericPoint S.idealSheaf.subscheme)).hom b) ∧
    (letI := θT.toAlgebra
     haveI : IsScalarTower k T.idealSheaf.subscheme.functionField
         S.idealSheaf.subscheme.functionField := .of_algebraMap_eq' hθTk.symm
     topFormsMap k T.idealSheaf.subscheme.functionField S.idealSheaf.subscheme.functionField n ρT =
       D.ρ) ∧
    RDivisor.IsDifferent sZ T.idealSheaf.subschemeι T σZ ρT
      (Mori.RationalMap.transformDivisor ψ (D.A.toRDivisor + B'')) Θ

end MMP.BCHM.NonvanishingPltDatum

end
