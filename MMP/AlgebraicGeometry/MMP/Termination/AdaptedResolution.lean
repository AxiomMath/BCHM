module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Adjunction.FormIndependentDifferent
public import MMP.AlgebraicGeometry.DeRham.RationalForms.FormDivisor
public import MMP.AlgebraicGeometry.Singularities.Adjunction.TopFormResidue
public import MMP.AlgebraicGeometry.Divisor.Restriction.Defs
public import MMP.AlgebraicGeometry.MMP.Termination.InducedMap
public import MMP.AlgebraicGeometry.MMP.Termination.RestrictionSetting
public import MMP.AlgebraicGeometry.Morphisms.Birational.CommonResolution
public import MMP.AlgebraicGeometry.Variety.SmoothEmbedding

/-!
# Adapted resolutions

Let `X` be a normal variety of dimension `n + 1` and `Y` a normal separated variety over a field
`k`, `Δ` an `ℝ`-divisor on `X` and `φ : X ⤏ Y` a rational map. Let `S = ⌊Δ⌋` be a prime divisor,
`T = φ_* S` normal, `Γ = φ_* Δ`, `Θ = (Δ - S)|_S`, and `φ_S : S ⤏ T` the induced map. An
*adapted resolution* is a tuple `(W, p, q, Θ_R, Ψ_R, σ, ρ, ρ_T)` such that

* `W` is a smooth variety and `p : W ⟶ X`, `q : W ⟶ Y` are projective birational morphisms with
  `q = φ ∘ p`;
* the strict transform `R = p⁻¹_* S` is smooth and equals `q⁻¹_* T`, and `g = φ_S ∘ f`, where
  `f = p|_R : R ⟶ S` and `g = q|_R : R ⟶ T`;
* `Θ_R ≥ Ψ_R` are `ℝ`-divisors on `R` with `f_* Θ_R = Θ` and `g_* Ψ_R = Diff_T(Γ - T)`;
* `σ` is a nonzero rational top form on `X`, regarded as a form on `Y` through `φ`, and `ρ`,
  `ρ_T` are nonzero rational top forms on `S` and `T` with `ρ = Res_S σ`, `ρ_T = Res_T σ` and
  `f^* ρ = g^* ρ_T`;
* with `K_S = div_S(ρ)`, `K_T = div_T(ρ_T)` and `K_R = div_R(f^* ρ)`,
  `K_R + Θ_R = f^*(K_S + Θ)` and `K_R + Ψ_R = g^*(K_T + g_* Ψ_R)`.

## Main definitions

* `MMP.BCHM.IsAdaptedResolution`: `(W, p, q, Θ_R, Ψ_R, σ, ρ, ρ_T)` is an adapted resolution.

## Implementation notes

The prime divisors `S`, `T` and `R` carry their reduced closed subscheme structures
`AlgebraicGeometry.Scheme.IdealSheafData.subscheme` of their ideal sheaves, as in
`MMP.BCHM.RationalMap.inducedMap`; `ι_S`, `ι_T` and `ι_R` denote the closed immersions
`AlgebraicGeometry.Scheme.IdealSheafData.subschemeι` of these into `X`, `Y` and `W`, and `s_X`,
`s_Y` the structure morphisms of `X` and `Y`.
The divisor `S` is determined by `MMP.BCHM.IsAdaptedResolution.roundDown_eq` (`⌊Δ⌋ = S`); the
divisor `T` is given together with a proof that `φ_* S = T`
(`MMP.Mori.RationalMap.transformPrimeDivisor`) from which the induced map is built. The strict
transform `R` and the restrictions `f`, `g` are determined by
`MMP.BCHM.IsAdaptedResolution.transformPrimeDivisor_inverse_fst` and
`MMP.BCHM.IsAdaptedResolution.transformPrimeDivisor_inverse_snd` (`R = p⁻¹_* S = q⁻¹_* T`, using
`MMP.Mori.RationalMap.transformPrimeDivisor` of the inverse of `p`, resp. `q`) and by
`MMP.BCHM.IsAdaptedResolution.comp_fst` and `MMP.BCHM.IsAdaptedResolution.comp_snd`
(`f ≫ ι_S = ι_R ≫ p` and `g ≫ ι_T = ι_R ≫ q`), which characterize `f` and `g` since closed
immersions are monomorphisms. Dominance of `f` and `g`
(`MMP.BCHM.IsAdaptedResolution.isDominant_fst` and
`MMP.BCHM.IsAdaptedResolution.isDominant_snd`) follows from `R` being the strict transform of `S`
and of `T`; it is included because the pull-backs `f^*ρ`, `g^*ρ_T` of forms are defined for
dominant morphisms.

The resolution `(W, p, q)` is a common resolution of `φ` (`MMP.Mori.IsCommonResolution`), which
gives that `W` is a normal variety with structure morphism `p ≫ s_X`, that `p` and `q` are
projective and birational, and `q = φ ∘ p`; smoothness of `W` and of `R` is smoothness of the
structure morphisms `p ≫ s_X` and `ι_R ≫ p ≫ s_X`. The normality of `S` (smooth, since `(X, Δ)`
is log smooth) and of `T` are instance arguments: they are needed to form the restriction
`(Δ - S)|_S`, the different on `T` and the pull-backs along `f` and `g`.

`X` has dimension `n + 1`, so that top forms on `X` and `Y` have degree `n + 1` and on `S`, `T`,
`R` degree `n`. The restriction `Θ = (Δ - S)|_S` (`MMP.Mori.RDivisor.IsRestriction`) and the
different `Diff_T(Γ - T)` (`MMP.Mori.RDivisor.IsFormIndependentDifferent`) are relations which
determine their last argument, so `f_* Θ_R = Θ` says that `f_* Θ_R` is the restriction of
`Δ - S` to `S`, and `g_* Ψ_R = Diff_T(Γ - T)` that `g_* Ψ_R` is the different; accordingly
`K_S + Θ` is written `K_S + f_* Θ_R`. Push-forwards along `f`, `g` and `φ` are birational
transforms (`MMP.Mori.RationalMap.transformDivisor`) and pull-backs of `ℝ`-Cartier divisors are
`MMP.Flips.IsRCartierPullback`.

The form `σ` regarded on `Y` is the rational top form `σ_Y` on `Y` with `p^* σ = q^* σ_Y` on `W`;
it is unique since `q^*` is injective. Pull-backs of forms along dominant morphisms are the maps
`MMP.Mori.topFormsMap` induced by the extensions of function fields; the function field of `R`
is a `k`-algebra through `ι_R ≫ p ≫ s_X`, which agrees with `f ≫ ι_S ≫ s_X` and
`g ≫ ι_T ≫ s_Y` by `MMP.BCHM.IsAdaptedResolution.comp_fst` and
`MMP.BCHM.IsAdaptedResolution.comp_snd`.

Birkar–Cascini–Hacon–McKernan work over `ℂ`; `MMP.BCHM.IsAdaptedResolution` is stated over any
field `k`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*], §5
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

attribute [local instance] AlgebraicGeometry.PrimeDivisor.integral

universe u

namespace MMP.BCHM

open MMP.Mori

/-- **Adapted resolution.** Let `X` be a normal variety of dimension `n + 1` and `Y` a normal
separated variety over `k`, `Δ` an `ℝ`-divisor on `X`, `φ : X ⤏ Y`, `S = ⌊Δ⌋` a prime divisor with
`T = φ_* S`, both normal, and `φ_S : S ⤏ T` the induced map. The tuple
`(W, p, q, Θ_R, Ψ_R, σ, ρ, ρ_T)`, with strict transform `R` and restrictions `f = p|_R : R ⟶ S`,
`g = q|_R : R ⟶ T`, is an *adapted resolution* if `W` is smooth and `(W, p, q)` is a common
resolution of `φ`; `R = p⁻¹_* S = q⁻¹_* T` is smooth and `g = φ_S ∘ f`; `Ψ_R ≤ Θ_R`,
`f_* Θ_R = (Δ - S)|_S` and `g_* Ψ_R = Diff_T(φ_* Δ - T)`; `σ`, `ρ`, `ρ_T` are nonzero with
`ρ = Res_S σ`, `ρ_T = Res_T σ` (with `σ` regarded on `Y`) and `f^* ρ = g^* ρ_T`; and
`K_R + Θ_R = f^*(K_S + f_* Θ_R)`, `K_R + Ψ_R = g^*(K_T + g_* Ψ_R)` for `K_S = div_S(ρ)`,
`K_T = div_T(ρ_T)`, `K_R = div_R(f^* ρ)`. -/
@[mmp "def_bsl_adapted_resolution"]
public structure IsAdaptedResolution {k : Type u} [Field k] {X Y W : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    [Y.IsSeparated] (n : ℕ) (Δ : RDivisor X) (φ : X ⤏ Y)
    {S : Mori.PrimeDivisor X} {T : Mori.PrimeDivisor Y}
    (hST : Mori.RationalMap.transformPrimeDivisor φ S = some T)
    [IsNormal S.idealSheaf.subscheme] [IsNormal T.idealSheaf.subscheme]
    (p : W ⟶ X) (q : W ⟶ Y) (R : Mori.PrimeDivisor W)
    (f : R.idealSheaf.subscheme ⟶ S.idealSheaf.subscheme)
    (g : R.idealSheaf.subscheme ⟶ T.idealSheaf.subscheme)
    (Θ_R Ψ_R : RDivisor R.idealSheaf.subscheme) (σ : RationalTopForms sX (n + 1))
    (ρ : RationalTopForms (S.idealSheaf.subschemeι ≫ sX) n)
    (ρ_T : RationalTopForms (T.idealSheaf.subschemeι ≫ sY) n) : Prop where
  /-- `X` has dimension `n + 1`. -/
  topologicalKrullDim_eq : topologicalKrullDim X = n + 1
  /-- `S = ⌊Δ⌋`. -/
  roundDown_eq : DivisorWithCoeffs.roundDown Δ = Finsupp.single S 1
  /-- `(W, p, q)` is a common resolution of `φ`: `W` is a normal variety, `p` and `q` are
  projective birational morphisms, and `q = φ ∘ p`. -/
  isCommonResolution : IsCommonResolution sX sY φ p q
  /-- `W` is smooth. -/
  smooth : Smooth (p ≫ sX)
  /-- `R = p⁻¹_* S`. -/
  transformPrimeDivisor_inverse_fst :
    Mori.RationalMap.transformPrimeDivisor
      (Mori.RationalMap.IsBirational.inverse isCommonResolution.isBirationalMorphism_fst) S =
      some R
  /-- `R = q⁻¹_* T`. -/
  transformPrimeDivisor_inverse_snd :
    Mori.RationalMap.transformPrimeDivisor
      (Mori.RationalMap.IsBirational.inverse isCommonResolution.isBirationalMorphism_snd) T =
      some R
  /-- `R` is smooth. -/
  smooth_subscheme : Smooth (R.idealSheaf.subschemeι ≫ p ≫ sX)
  /-- `f` is the restriction of `p` to `R`. -/
  comp_fst : f ≫ S.idealSheaf.subschemeι = R.idealSheaf.subschemeι ≫ p
  /-- `g` is the restriction of `q` to `R`. -/
  comp_snd : g ≫ T.idealSheaf.subschemeι = R.idealSheaf.subschemeι ≫ q
  /-- `f` is dominant. -/
  isDominant_fst : IsDominant f
  /-- `g` is dominant. -/
  isDominant_snd : IsDominant g
  /-- `g = φ_S ∘ f` as maps. -/
  comp_inducedMap :
    haveI := isDominant_fst
    f.toRationalMap.comp (RationalMap.inducedMap φ hST) = g.toRationalMap
  /-- `f_* Θ_R = Θ` is the restriction `(Δ - S)|_S`. -/
  isRestriction :
    haveI : IsLocallyNoetherian S.idealSheaf.subscheme :=
      LocallyOfFiniteType.isLocallyNoetherian (S.idealSheaf.subschemeι ≫ sX)
    (Δ - Finsupp.single S 1).IsRestriction S.idealSheaf.subschemeι S
      (Mori.RationalMap.transformDivisor f.toRationalMap Θ_R)
  /-- `g_* Ψ_R = Diff_T(Γ - T)` for `Γ = φ_* Δ`. -/
  isFormIndependentDifferent :
    haveI : IsLocallyNoetherian T.idealSheaf.subscheme :=
      LocallyOfFiniteType.isLocallyNoetherian (T.idealSheaf.subschemeι ≫ sY)
    haveI : CompactSpace T.idealSheaf.subscheme :=
      T.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
    RDivisor.IsFormIndependentDifferent sY T.idealSheaf.subschemeι T n
      (Mori.RationalMap.transformDivisor φ Δ - Finsupp.single T 1)
      (Mori.RationalMap.transformDivisor g.toRationalMap Ψ_R)
  /-- `Ψ_R ≤ Θ_R`. -/
  le : Ψ_R ≤ Θ_R
  /-- `σ ≠ 0`. -/
  ne_zero : σ ≠ 0
  /-- `ρ ≠ 0`. -/
  ne_zero_fst : ρ ≠ 0
  /-- `ρ_T ≠ 0`. -/
  ne_zero_snd : ρ_T ≠ 0
  /-- `ρ = Res_S σ`. -/
  isTopFormResidue : IsTopFormResidue sX S.idealSheaf.subschemeι σ ρ
  /-- `ρ_T = Res_T σ`, for `σ` regarded as a form `σ_Y` on `Y`, that is, `p^* σ = q^* σ_Y`. -/
  exists_isTopFormResidue :
    haveI : IsIntegral W := isCommonResolution.isNormalVariety.1.toIsIntegral
    haveI : IsDominant p := isCommonResolution.isBirationalMorphism_fst.isDominant
    haveI : IsDominant q := isCommonResolution.isBirationalMorphism_snd.isDominant
    letI := functionFieldAlgebra sX
    letI := functionFieldAlgebra sY
    letI := functionFieldAlgebra (p ≫ sX)
    letI := functionFieldMapAlgebra p
    letI := functionFieldMapAlgebra q
    haveI := isScalarTower_functionFieldMap sX p
    haveI : IsScalarTower k Y.functionField W.functionField := by
      have h := isScalarTower_functionFieldMap sY q
      rwa [isCommonResolution.comp_eq_comp] at h
    ∃ σ_Y : RationalTopForms sY (n + 1),
      topFormsMap k X.functionField W.functionField (n + 1) σ =
        topFormsMap k Y.functionField W.functionField (n + 1) σ_Y ∧
      IsTopFormResidue sY T.idealSheaf.subschemeι σ_Y ρ_T
  /-- `f^* ρ = g^* ρ_T`. -/
  topFormsMap_eq :
    haveI := isDominant_fst
    haveI := isDominant_snd
    letI := functionFieldAlgebra (S.idealSheaf.subschemeι ≫ sX)
    letI := functionFieldAlgebra (T.idealSheaf.subschemeι ≫ sY)
    letI := functionFieldAlgebra (R.idealSheaf.subschemeι ≫ p ≫ sX)
    letI := functionFieldMapAlgebra f
    letI := functionFieldMapAlgebra g
    haveI : IsScalarTower k S.idealSheaf.subscheme.functionField
        R.idealSheaf.subscheme.functionField := by
      have h := isScalarTower_functionFieldMap (S.idealSheaf.subschemeι ≫ sX) f
      rwa [← Category.assoc, comp_fst, Category.assoc] at h
    haveI : IsScalarTower k T.idealSheaf.subscheme.functionField
        R.idealSheaf.subscheme.functionField := by
      have h := isScalarTower_functionFieldMap (T.idealSheaf.subschemeι ≫ sY) g
      rwa [← Category.assoc, comp_snd, Category.assoc, isCommonResolution.comp_eq_comp] at h
    topFormsMap k S.idealSheaf.subscheme.functionField R.idealSheaf.subscheme.functionField n ρ =
      topFormsMap k T.idealSheaf.subscheme.functionField R.idealSheaf.subscheme.functionField n ρ_T
  /-- `K_R + Θ_R = f^*(K_S + Θ)`, with `K_S = div_S(ρ)`, `K_R = div_R(f^* ρ)`, `Θ = f_* Θ_R`. -/
  isRCartierPullback_fst :
    haveI := isDominant_fst
    haveI : IsLocallyNoetherian S.idealSheaf.subscheme :=
      LocallyOfFiniteType.isLocallyNoetherian (S.idealSheaf.subschemeι ≫ sX)
    haveI : CompactSpace S.idealSheaf.subscheme :=
      S.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
    haveI : LocallyOfFiniteType (p ≫ sX) :=
      isCommonResolution.isNormalVariety.1.toLocallyOfFiniteType
    haveI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (p ≫ sX)
    haveI : CompactSpace W := haveI := isCommonResolution.isNormalVariety.1.toQuasiCompact
      QuasiCompact.compactSpace_of_compactSpace (p ≫ sX)
    haveI : IsLocallyNoetherian R.idealSheaf.subscheme :=
      LocallyOfFiniteType.isLocallyNoetherian (R.idealSheaf.subschemeι ≫ p ≫ sX)
    haveI : CompactSpace R.idealSheaf.subscheme :=
      R.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
    haveI : IsNormal R.idealSheaf.subscheme :=
      haveI := smooth_subscheme
      isNormal_of_smooth_over_field (R.idealSheaf.subschemeι ≫ p ≫ sX)
    letI := functionFieldAlgebra (S.idealSheaf.subschemeι ≫ sX)
    letI := functionFieldAlgebra (R.idealSheaf.subschemeι ≫ p ≫ sX)
    letI := functionFieldMapAlgebra f
    haveI : IsScalarTower k S.idealSheaf.subscheme.functionField
        R.idealSheaf.subscheme.functionField := by
      have h := isScalarTower_functionFieldMap (S.idealSheaf.subschemeι ≫ sX) f
      rwa [← Category.assoc, comp_fst, Category.assoc] at h
    MMP.Flips.IsRCartierPullback f
      (Divisor.toRDivisor (formDivisor (S.idealSheaf.subschemeι ≫ sX) ρ) +
        Mori.RationalMap.transformDivisor f.toRationalMap Θ_R)
      (Divisor.toRDivisor (formDivisor (R.idealSheaf.subschemeι ≫ p ≫ sX)
        (topFormsMap k S.idealSheaf.subscheme.functionField R.idealSheaf.subscheme.functionField
          n ρ)) + Θ_R)
  /-- `K_R + Ψ_R = g^*(K_T + g_* Ψ_R)`, with `K_T = div_T(ρ_T)`, `K_R = div_R(f^* ρ)`. -/
  isRCartierPullback_snd :
    haveI := isDominant_fst
    haveI : IsLocallyNoetherian T.idealSheaf.subscheme :=
      LocallyOfFiniteType.isLocallyNoetherian (T.idealSheaf.subschemeι ≫ sY)
    haveI : CompactSpace T.idealSheaf.subscheme :=
      T.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
    haveI : LocallyOfFiniteType (p ≫ sX) :=
      isCommonResolution.isNormalVariety.1.toLocallyOfFiniteType
    haveI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (p ≫ sX)
    haveI : CompactSpace W := haveI := isCommonResolution.isNormalVariety.1.toQuasiCompact
      QuasiCompact.compactSpace_of_compactSpace (p ≫ sX)
    haveI : IsLocallyNoetherian R.idealSheaf.subscheme :=
      LocallyOfFiniteType.isLocallyNoetherian (R.idealSheaf.subschemeι ≫ p ≫ sX)
    haveI : CompactSpace R.idealSheaf.subscheme :=
      R.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
    haveI : IsNormal R.idealSheaf.subscheme :=
      haveI := smooth_subscheme
      isNormal_of_smooth_over_field (R.idealSheaf.subschemeι ≫ p ≫ sX)
    letI := functionFieldAlgebra (S.idealSheaf.subschemeι ≫ sX)
    letI := functionFieldAlgebra (R.idealSheaf.subschemeι ≫ p ≫ sX)
    letI := functionFieldMapAlgebra f
    haveI : IsScalarTower k S.idealSheaf.subscheme.functionField
        R.idealSheaf.subscheme.functionField := by
      have h := isScalarTower_functionFieldMap (S.idealSheaf.subschemeι ≫ sX) f
      rwa [← Category.assoc, comp_fst, Category.assoc] at h
    MMP.Flips.IsRCartierPullback g
      (Divisor.toRDivisor (formDivisor (T.idealSheaf.subschemeι ≫ sY) ρ_T) +
        Mori.RationalMap.transformDivisor g.toRationalMap Ψ_R)
      (Divisor.toRDivisor (formDivisor (R.idealSheaf.subschemeι ≫ p ≫ sX)
        (topFormsMap k S.idealSheaf.subscheme.functionField R.idealSheaf.subscheme.functionField
          n ρ)) + Ψ_R)

end MMP.BCHM

end
