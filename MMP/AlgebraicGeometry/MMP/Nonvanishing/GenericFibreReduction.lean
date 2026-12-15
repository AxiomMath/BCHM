module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.AbsoluteDefs
public import MMP.AlgebraicGeometry.Divisor.RestrictAlongDominant
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.GenericFibre.GeometricGenericFibre
public import MMP.AlgebraicGeometry.GenericFibre.SteinFieldFinite
public import MMP.AlgebraicGeometry.FunctionField.EmbeddingIntoComplex
public import MMP.AlgebraicGeometry.GenericFibre.Integral
public import MMP.AlgebraicGeometry.GenericFibre.GeometricNormal
public import MMP.AlgebraicGeometry.GenericFibre.ProjectiveVariety
public import MMP.AlgebraicGeometry.GenericFibre.Big
public import MMP.AlgebraicGeometry.GenericFibre.PseudoEffective
public import MMP.AlgebraicGeometry.GenericFibre.Klt
public import MMP.AlgebraicGeometry.GenericFibre.FiniteLevelDescent
public import MMP.AlgebraicGeometry.GenericFibre.EffectiveNormDescent
public import MMP.AlgebraicGeometry.SpreadingOut.GeometricGenericFibre

/-!
# Reduction of non-vanishing to the generic fibre

Let `π : X ⟶ U` be a surjective projective morphism of normal projective varieties over `ℂ`, let
`η` be the generic point of `U`, `j : X_η ⟶ X` the generic fibre and `d = dim X - dim U`. Let
`(X, Δ)` be a klt pair with `Δ` big over `U` and `K_X + Δ` pseudo-effective over `U`. If absolute
non-vanishing holds in dimension `d` (`BCHM.AbsoluteNonvanishing d`), then the restriction
`j^♮ (K_X + Δ)` of `K_X + Δ` along `j` (`Mori.DivisorWithCoeffs.restrictAlong`) is `ℝ`-linearly
equivalent on `X_η` to an effective `ℝ`-divisor: there are `B' ≥ 0` on `X_η`, real numbers `sᵢ`
and rational functions `χᵢ` with `j^♮ (K_X + Δ) - B' = ∑ᵢ sᵢ div(χᵢ)`.

Let `Y = π.geometricGenericFibre ι` be the geometric generic fibre of `π` along an embedding
`ι : π.steinField →+* ℂ` of the Stein field of `π`, and let `K_Y` and `Δ_Y` be the restrictions
of `K_X` and `Δ` to `Y`. Then `Y` is a normal projective variety of dimension `d`, the pair
`(Y, Δ_Y)` is klt, `Δ_Y` is big and `K_Y + Δ_Y` is pseudo-effective. An effective `ℝ`-divisor
`ℝ`-linearly equivalent to `K_Y + Δ_Y` on `Y` descends to the base change of `X_η` to a finite
extension of the function field of `U`, and from that base change to `X_η`.

## Main results

* `BCHM.AbsoluteNonvanishing.exists_nonneg_restrictAlong_fiberι_sub_eq_sum`: absolute non-vanishing
  in dimension `d` gives an effective `ℝ`-divisor `ℝ`-linearly equivalent to `j^♮ (K_X + Δ)` on
  the generic fibre.

## Implementation notes

Varieties over `ℂ` live in `Scheme.{0}`, with structure morphisms `sX` and `sU`, and `π` is a
morphism over `ℂ` (`π ≫ sU = sX`). Projectivity of `π` is `IsGrothendieckProjective`.

The klt condition `Flips.IsKawamataLogTerminal sX n K Δ` takes a canonical divisor `K` of `X`
for dimension `n`, which forces `dim X = n`; with `dim U = b`, the relative dimension is the
natural number `d = n - b`.

The generic fibre is `π.fiber (genericPoint U)` with projection `π.fiberι (genericPoint U)`. The
facts that it is an irreducible, Noetherian, normal scheme and that `j` is dominant, which the
restriction `j^♮` and principal divisors on `X_η` require in order to be defined, are taken as
instance hypotheses. In [BCHM] the `χᵢ` lie in the function field `ℂ(X)`; in Lean they are
rational functions of `X_η`, which `j` identifies with `ℂ(X)`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

private theorem alg_of_surj_finite {A B C : Type*} [Field A] [Field B] [Field C]
    (res : A →+* B) (hres : Function.Surjective res) (φ : B →+* C) (hφ : φ.Finite) :
    letI := (φ.comp res).toAlgebra; Algebra.IsAlgebraic A C := by
  letI := (φ.comp res).toAlgebra
  letI := φ.toAlgebra
  haveI : Module.Finite B C := RingHom.finite_algebraMap.mp hφ
  refine ⟨fun x => ?_⟩
  obtain ⟨p, hp, hpx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := B) x
  obtain ⟨p', rfl⟩ := Polynomial.map_surjective res hres p
  refine ⟨p', fun h0 => hp (by rw [h0, Polynomial.map_zero]), ?_⟩
  have key : Polynomial.aeval x (Polynomial.map res p') = Polynomial.aeval x p' := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]
    rfl
  rw [← key]
  exact hpx

private theorem exists_embedding_steinField {X U : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral U] [LocallyOfFiniteType sU] (π : X ⟶ U) [IsIntegral X] [IsDominant π]
    [UniversallyClosed π] [LocallyOfFiniteType π] :
    ∃ ι : π.steinField →+* ℂ, letI := ι.toAlgebra; Algebra.IsAlgebraic π.steinField ℂ := by
  have hK := MMP.Scheme.Hom.isField_steinField_and_finite π
  letI : Field π.steinField := hK.1.toField
  let res : U.functionField →+* U.residueField (genericPoint U) :=
    (U.residue (genericPoint U)).hom
  have hres : Function.Surjective res := IsLocalRing.residue_surjective
  let φ : U.residueField (genericPoint U) →+* π.steinField :=
    ((Scheme.ΓSpecIso (U.residueField (genericPoint U))).inv ≫
        (π.fiberToSpecResidueField (genericPoint U)).appTop).hom
  letI : Algebra U.functionField π.steinField := (φ.comp res).toAlgebra
  haveI : Algebra.IsAlgebraic U.functionField π.steinField := alg_of_surj_finite res hres φ hK.2
  obtain ⟨ι, hι⟩ := MMP.Mori.exists_ringHom_complex_isAlgebraic_fieldRange sU π.steinField
  refine ⟨ι, ?_⟩
  letI := ι.toAlgebra
  letI : Algebra π.steinField ι.fieldRange := ι.rangeRestrictField.toAlgebra
  haveI : IsScalarTower π.steinField ι.fieldRange ℂ :=
    IsScalarTower.of_algebraMap_eq (fun x => rfl)
  haveI : Algebra.IsAlgebraic π.steinField ι.fieldRange := by
    refine ⟨fun y => ?_⟩
    obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.mp y.2
    have : y = algebraMap π.steinField ι.fieldRange x := Subtype.ext hx.symm
    rw [this]
    exact isAlgebraic_algebraMap x
  exact Algebra.IsAlgebraic.trans (R := π.steinField) (S := ι.fieldRange) (A := ℂ)

/-- **Reduction of non-vanishing to the generic fibre.** Let `π : X ⟶ U` be a surjective
projective morphism of normal projective varieties over `ℂ`, with generic fibre
`j : X_η ⟶ X`, let `(X, Δ)` be klt with canonical divisor `K` of dimension `n`, `dim U = b`, `Δ`
big over `U` and `K + Δ` pseudo-effective over `U`. If absolute non-vanishing holds in dimension
`n - b`, then `j^♮ (K + Δ) - B' = ∑ᵢ sᵢ div(χᵢ)` for an effective `ℝ`-divisor `B'` on `X_η`, real
numbers `sᵢ` and rational functions `χᵢ` of `X_η`. -/
@[mmp "thm_bfd_generic_fibre_nonvanishing"]
public theorem AbsoluteNonvanishing.exists_nonneg_restrictAlong_fiberι_sub_eq_sum
    {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] [IsIntegral U] [IsNormal U]
    (hX : Mori.IsProjectiveVariety ℂ sX) (hU : Mori.IsProjectiveVariety ℂ sU)
    {π : X ⟶ U} [Surjective π] (hπ : IsGrothendieckProjective π) (hπs : π ≫ sU = sX)
    [TopologicalSpace.NoetherianSpace (π.fiber (genericPoint U))]
    [IrreducibleSpace (π.fiber (genericPoint U))]
    [IsLocallyNoetherian (π.fiber (genericPoint U))] [CompactSpace (π.fiber (genericPoint U))]
    [IsNormal (π.fiber (genericPoint U))] [IsDominant (π.fiberι (genericPoint U))]
    {n b : ℕ} (hUdim : topologicalKrullDim U = b)
    {K : Divisor X} {Δ : RDivisor X} (hklt : IsKawamataLogTerminal sX n K Δ)
    (hbig : Δ.IsBigOver π) (hpsef : (Divisor.toRDivisor K + Δ).IsPseudoEffectiveOver π)
    (hAN : AbsoluteNonvanishing (n - b)) :
    ∃ B' : RDivisor (π.fiber (genericPoint U)), 0 ≤ B' ∧
      ∃ (m : ℕ) (s : Fin m → ℝ) (χ : Fin m → (RationalFunctions (π.fiber (genericPoint U)))ˣ),
        DivisorWithCoeffs.restrictAlong (π.fiberι (genericPoint U))
            (Divisor.toRDivisor K + Δ) - B' =
          ∑ i, s i • Divisor.toRDivisor (principalDivisor (χ i)) := by
  classical
  haveI : IsDominant π := inferInstance
  haveI hpπ : IsProper π := AlgebraicGeometry.IsProjective.isProper hπ
  haveI : LocallyOfFiniteType π := by
    haveI : LocallyOfFiniteType (π ≫ sU) := hπs ▸ ‹LocallyOfFiniteType sX›
    exact locallyOfFiniteType_of_comp π sU
  haveI : IsIntegral (π.fiber (genericPoint U)) := MMP.Scheme.Hom.isIntegral_fiber_genericPoint π
  have hK := MMP.Scheme.Hom.isField_steinField_and_finite π
  haveI hsU : LocallyOfFiniteType sU := by
    haveI := hU
    infer_instance
  obtain ⟨ι, hι⟩ := exists_embedding_steinField (sU := sU) π
  letI : Field π.steinField := hK.1.toField
  have hιr : Algebra.IsAlgebraic ι.range ℂ := ι.isAlgebraic_range hι
  have hYvar := MMP.Scheme.Hom.isProjectiveVariety_geometricGenericFibre sU π hπ ι
  haveI hYint : IsIntegral (π.geometricGenericFibre ι) := by
    haveI := hYvar
    infer_instance
  haveI hYnorm : IsNormal (π.geometricGenericFibre ι) :=
    MMP.Scheme.Hom.isNormal_geometricGenericFibre π ι
  haveI hYlft : LocallyOfFiniteType
      (Limits.pullback.snd _ _ : π.geometricGenericFibre ι ⟶ Spec (.of ℂ)) := by
    haveI := hYvar
    infer_instance
  haveI hYloc : IsLocallyNoetherian (π.geometricGenericFibre ι) :=
    LocallyOfFiniteType.isLocallyNoetherian
      (Limits.pullback.snd _ _ : π.geometricGenericFibre ι ⟶ Spec (.of ℂ))
  haveI hYcomp : CompactSpace (π.geometricGenericFibre ι) := by
    haveI := hYvar
    infer_instance
  haveI hYnoeth : TopologicalSpace.NoetherianSpace (π.geometricGenericFibre ι) := by
    haveI : IsNoetherian (π.geometricGenericFibre ι) := {}
    infer_instance
  haveI hYirr : IrreducibleSpace (π.geometricGenericFibre ι) := inferInstance
  haveI hYdom : IsDominant
      (Limits.pullback.fst _ _ : π.geometricGenericFibre ι ⟶ π.fiber (genericPoint U)) :=
    π.isDominant_geometricGenericFibre_fst hK.1 ι
  haveI hUirr : IrreducibleSpace U := inferInstance
  have hKY := IsKawamataLogTerminal.restrictAlong_geometricGenericFibre hX hU hπ hπs ι hι hUdim hklt
  have hbigY : RDivisor.IsBigOver
      (Limits.pullback.snd _ _ : π.geometricGenericFibre ι ⟶ Spec (.of ℂ))
      (DivisorWithCoeffs.restrictAlong
        (Limits.pullback.fst _ _ : π.geometricGenericFibre ι ⟶ π.fiber (genericPoint U))
        (DivisorWithCoeffs.restrictAlong (π.fiberι (genericPoint U)) Δ)) := by
    letI := ι.toAlgebra
    haveI := hι
    exact RDivisor.IsBigOver.restrictAlong_pullbackFst_restrictAlong_fiberι
      (L := ℂ) (sX := sX) (sU := sU) (π := π)
      ((AlgebraicGeometry.isProjectiveVariety_iff ℂ sX).1 hX).1
      (AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sU) hπs hbig
  have hpsY := RDivisor.IsPseudoEffectiveOver.restrictAlong_geometricGenericFibre
    (sX := sX) (sU := sU) hX hU hπs ι hιr hpsef
  have hsplit := DivisorWithCoeffs.restrictAlong_restrictAlong_toRDivisor_add
    (π.fiberι (genericPoint U))
    (Limits.pullback.fst _ _ : π.geometricGenericFibre ι ⟶ π.fiber (genericPoint U)) K Δ
  obtain ⟨G, hG0, m, r, φ, hrel⟩ := hAN _
    (Limits.pullback.snd _ _ : π.geometricGenericFibre ι ⟶ Spec (.of ℂ)) hYvar _ _ hKY hbigY
    (by rw [← hsplit]; exact hpsY)
  rw [← hsplit] at hrel
  obtain ⟨L, hL, hfin, hint, hnorm, hloc, hnoe, hdom, Gfin, hGfin, ψ, hψ⟩ :=
    MMP.Scheme.Hom.exists_subfield_finite_restrictAlong_sub_eq_sum π ι
      (DivisorWithCoeffs.restrictAlong (π.fiberι (genericPoint U)) (Divisor.toRDivisor K + Δ))
      G hG0 r φ hrel
  haveI := hint
  haveI := hnorm
  haveI := hloc
  haveI := hnoe
  haveI := hdom
  haveI : IrreducibleSpace (π.geometricGenericFibre (ι.codRestrict L hL)) := inferInstance
  haveI : CompactSpace (π.geometricGenericFibre (ι.codRestrict L hL)) := inferInstance
  haveI : CharZero L := inferInstance
  obtain ⟨B', hB', s, χ, h⟩ :=
    MMP.Scheme.Hom.exists_nonneg_sub_eq_sum_of_restrictAlong_geometricGenericFibre π
      (L := L) (ι.codRestrict L hL) hfin
      (DivisorWithCoeffs.restrictAlong (π.fiberι (genericPoint U)) (Divisor.toRDivisor K + Δ))
      Gfin hGfin r ψ hψ
  exact ⟨B', hB', m, s, χ, h⟩

end MMP.BCHM
