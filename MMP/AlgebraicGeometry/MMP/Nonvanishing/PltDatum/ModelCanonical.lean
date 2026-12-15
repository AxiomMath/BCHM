module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.Defs
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.Divisor.Birational.CanonicalPushforward

/-!
# The canonical divisor on a model of a plt datum

Let `X` be a smooth projective variety over a field `k` with canonical divisor `K_X`, and let `D`
be a plt datum on `X` (a term of `BCHM.NonvanishingPltDatum`), whose rational top form `σ`
satisfies `K_X = div_X(σ)`. Let `ψ : X ⤏ Z` be a birational contraction onto a normal variety `Z`.
Through the identification `θ : k(Z) ≅ k(X)` of function fields given by `ψ`, the form `σ` is a
rational top form `σ_Z` on `Z`. The canonical divisor `K_Z = ψ_* K_X` of `Z` is
`ψ_* div_X(σ) = div_Z(σ_Z)`: every prime divisor of `Z` is `ψ_* P` for exactly one prime divisor
`P` of `X`, and `θ` maps the local ring of `Z` along `ψ_* P` onto the local ring of `X` along `P`,
so the order of `σ_Z` along `ψ_* P` equals the order of `σ` along `P`.

## Main results

* `BCHM.NonvanishingPltDatum.transformDivisor_eq_formDivisor`: `ψ_* K_X = div_Z(σ_Z)`.

## Implementation notes

The canonical divisor `K_Z` of `Z` is the push-forward `ψ_* K_X`, computed by
`Mori.RationalMap.transformDivisor`. The equality `K_X = div_X(σ)` is the field
`BCHM.NonvanishingPltDatum.formDivisor_eq`.

The function fields are identified by a `k`-linear ring map `θ : k(Z) → k(X)` such that `Spec θ`,
followed by the generic point of `Z`, is `ψ` on `Spec k(X)`, and `σ_Z` is the rational top form on
`Z` with image `σ` under the map `Ω^{n+1}_{k(Z)/k} → Ω^{n+1}_{k(X)/k}` induced by `θ`. The
equality `ψ_* div_X(σ) = div_Z(σ_Z)` is
`BCHM.RationalMap.IsBirationalContractionOver.transformDivisor_formDivisor`.

The rational map `ψ` is a birational contraction over `Spec k`, with the structure morphisms of `X`
and `Z`. Of `Z` only integrality, local noetherianity, normality, quasi-compactness and local
finite type over `k` are assumed; separatedness follows from the projectivity of `Z ⟶ Spec k`,
which is part of `ψ` being a birational contraction over `Spec k`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.NonvanishingPltDatum

open MMP.Mori

/-- **The canonical divisor on a model.** Let `D` be a plt datum on `X` with canonical divisor `K`,
so that `K = div_X(σ)` for the rational top form `σ` of `D`, and let `ψ : X ⤏ Z` be a birational
contraction over `Spec k` onto a normal scheme `Z`. Let `θ : k(Z) → k(X)` be the `k`-linear
identification of function fields inducing `ψ`, and `σ_Z` the rational top form on `Z` with
`θ_* σ_Z = σ`. The canonical divisor `K_Z = ψ_* K = ψ_* div_X(σ)` of `Z` equals `div_Z(σ_Z)`. -/
@[mmp "lem_bnv_plt_model_canonical"]
public theorem transformDivisor_eq_formDivisor {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsSmoothVariety k sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {n : ℕ} {K : Divisor X} {S : Mori.PrimeDivisor X} {B : RDivisor X}
    {A₀ : QDivisor X} (D : NonvanishingPltDatum sX n K S B A₀)
    {Z : Scheme.{u}} {sZ : Z ⟶ Spec (.of k)} [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z]
    [CompactSpace Z] [LocallyOfFiniteType sZ]
    {ψ : X.RationalMap Z} (hψ : RationalMap.IsBirationalContractionOver sX sZ ψ)
    (θ : Z.functionField →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Z.fromSpecStalk (genericPoint Z) = ψ.fromFunctionField)
    (hθk : letI := functionFieldAlgebra sX; letI := functionFieldAlgebra sZ
      θ.comp (algebraMap k Z.functionField) = algebraMap k X.functionField)
    (σZ : RationalTopForms sZ (n + 1))
    (hσZ : letI := functionFieldAlgebra sX; letI := functionFieldAlgebra sZ; letI := θ.toAlgebra
      haveI : IsScalarTower k Z.functionField X.functionField := .of_algebraMap_eq' hθk.symm
      topFormsMap k Z.functionField X.functionField (n + 1) σZ = D.σ) :
    Mori.RationalMap.transformDivisor ψ K = formDivisor sZ σZ := by
  classical
  have hX : IsNormalVariety k sX := ⟨inferInstance, inferInstance⟩
  haveI hproj : IsGrothendieckProjective sZ := hψ.isGrothendieckProjective_target
  haveI : IsProper sZ := hproj.isProper
  have hY : IsNormalVariety k sZ :=
    ⟨@AlgebraicGeometry.IsVariety.mk k _ Z sZ inferInstance inferInstance inferInstance
      inferInstance, inferInstance⟩
  rw [← D.formDivisor_eq]
  exact RationalMap.IsBirationalContractionOver.transformDivisor_formDivisor hX hY hψ θ hθ hθk
    D.σ σZ hσZ

end MMP.BCHM.NonvanishingPltDatum

end
