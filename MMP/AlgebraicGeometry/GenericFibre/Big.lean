module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.RestrictAlongDominant
public import MMP.AlgebraicGeometry.GenericFibre.GeometricGenericFibre
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Positivity.Big.BigAmplePlusEffective
public import MMP.AlgebraicGeometry.GenericFibre.GeometricAmple
public import MMP.AlgebraicGeometry.GenericFibre.GeometricLinearEquivalence
public import MMP.AlgebraicGeometry.GenericFibre.GeometricNormal
public import MMP.AlgebraicGeometry.GenericFibre.ProjectiveVariety
public import MMP.AlgebraicGeometry.Positivity.Big.AmplePlusEffectiveBigAbsolute

/-!
# Bigness restricts to the geometric generic fibre

Let `π : X ⟶ U` be a morphism of complex varieties, `X` normal and `U` quasi-projective, with
generic point `η` of `U`, generic fibre `j : X_η ⟶ X` and Stein field `K' = Γ(X_η, 𝒪_{X_η})`.
Let `K' ⟶ L` be an algebraic field extension, `Y = X_η ×_{K'} Spec L` the geometric generic
fibre and `q : Y ⟶ X_η` its projection. If an `ℝ`-divisor `D` on `X` is big over `U`, then its
restriction `D_Y = q^♮ j^♮ D` is big on `Y`, that is, big over `Spec L`.

The proof writes `D ∼_{ℝ,U} A + B` with `A` a `π`-ample `ℚ`-Cartier divisor and `B ≥ 0`;
restriction to `Y` turns this into `D_Y ∼_ℝ A_Y + B_Y` with `A_Y` ample and `B_Y ≥ 0`, and an
ample plus an effective divisor on the normal projective variety `Y` is big.

## Main results

* `IsBigOver.restrictAlong_pullbackFst_restrictAlong_fiberι`: `D_Y` is big.

## Implementation notes

Complex varieties live in `Scheme.{0}`, with structure morphisms `sX` and `sU`, and `π` is a
morphism over `ℂ` (`π ≫ sU = sX`). In [BCHM], `π` is a surjective projective morphism of normal
projective varieties and `L = ℂ`, embedded through `ι : K' → ℂ` with `ℂ` algebraic over `ι(K')`.
Projectivity and dominance of `π` are part of `IsBigOver`, so they are not repeated; `U` is only
required to be a quasi-projective variety, and its normality is dropped. The field `L` is any
algebraic `K'`-algebra which is a field, and `ι` is recovered as `algebraMap`; `Y` lies over
`Spec L` through `pullback.snd`, and `q` is `pullback.fst`.

The facts that `X_η` is irreducible with Noetherian underlying space and `j` dominant, and that
`Y` is an irreducible, locally Noetherian, normal scheme with Noetherian underlying space and `q`
dominant, are what the restrictions `j^♮`, `q^♮` and bigness on `Y` need in order to be stated;
they hold in this setting and enter as instance arguments.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MMP.Mori.RDivisor

section aux

variable {Y Z : Scheme.{0}} [TopologicalSpace.NoetherianSpace Y] [IrreducibleSpace Y]
  (q : Y ⟶ Z) [IsDominant q]

open scoped Classical in
private theorem coeff_restrictAlong_big {R : Type*} [Zero R] (D : DivisorWithCoeffs R Z)
    (Q : PrimeDivisor Y) :
    (D.restrictAlong q).coeff Q =
      if hQ : Order.coheight (q Q.genericPoint) = 1 then
        D.coeff (AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ hQ) else 0 := by
  rw [DivisorWithCoeffs.restrictAlong, DivisorWithCoeffs.coeff, Finsupp.ofSupportFinite_coe]

private theorem restrictAlong_add_big (D D' : RDivisor Z) :
    (D + D').restrictAlong q = D.restrictAlong q + D'.restrictAlong q := by
  ext Q
  rw [DivisorWithCoeffs.coeff_add, coeff_restrictAlong_big, coeff_restrictAlong_big,
    coeff_restrictAlong_big]
  split_ifs <;> simp

private theorem restrictAlong_nonneg_big {D : RDivisor Z} (hD : 0 ≤ D) :
    0 ≤ D.restrictAlong q := by
  intro Q
  change 0 ≤ (D.restrictAlong q).coeff Q
  rw [coeff_restrictAlong_big]
  split_ifs
  · exact hD _
  · exact le_rfl

private theorem restrictAlong_smul_big (r : ℝ) (D : RDivisor Z) :
    (r • D).restrictAlong q = r • D.restrictAlong q := by
  ext Q
  rw [DivisorWithCoeffs.coeff_smul, coeff_restrictAlong_big, coeff_restrictAlong_big]
  split_ifs <;> simp

private theorem restrictAlong_toRDivisor_big (L : Divisor Z) :
    (Divisor.toRDivisor L).restrictAlong q = Divisor.toRDivisor (L.restrictAlong q) := by
  ext Q
  rw [Divisor.coeff_toRDivisor, coeff_restrictAlong_big, coeff_restrictAlong_big]
  split_ifs <;> simp

private noncomputable def restrictLinBig : RDivisor Z →ₗ[ℝ] RDivisor Y where
  toFun D := D.restrictAlong q
  map_add' := restrictAlong_add_big q
  map_smul' := restrictAlong_smul_big q

end aux

private theorem restrict_principal_big
    {X U : Scheme.{0}} (π : X ⟶ U) [IsIntegral U]
    [IsIntegral (π.fiber (genericPoint U))] [IsLocallyNoetherian (π.fiber (genericPoint U))]
    [CompactSpace (π.fiber (genericPoint U))]
    [IsNormal (π.fiber (genericPoint U))]
    (hK : IsField π.steinField) {L : Type} [Field L] [CharZero L]
    [Algebra π.steinField L] [Algebra.IsAlgebraic π.steinField L]
    [IsIntegral (π.geometricGenericFibre (algebraMap π.steinField L))]
    [IsLocallyNoetherian (π.geometricGenericFibre (algebraMap π.steinField L))]
    [CompactSpace (π.geometricGenericFibre (algebraMap π.steinField L))]
    [TopologicalSpace.NoetherianSpace (π.geometricGenericFibre (algebraMap π.steinField L))]
    [IsNormal (π.geometricGenericFibre (algebraMap π.steinField L))]
    [IsDominant (pullback.fst (π.fiber (genericPoint U)).toSpecΓ
      (Spec.map (CommRingCat.ofHom (algebraMap π.steinField L))))]
    (ψ : (RationalFunctions (π.fiber (genericPoint U)))ˣ) :
    (principalDivisor ψ).restrictAlong
        (pullback.fst (π.fiber (genericPoint U)).toSpecΓ
          (Spec.map (CommRingCat.ofHom (algebraMap π.steinField L)))) =
      principalDivisor (Units.map
        ((rationalFunctionsEquivFunctionField
            (π.geometricGenericFibre (algebraMap π.steinField L))).symm.toRingHom.comp
          ((functionFieldMap (pullback.fst (π.fiber (genericPoint U)).toSpecΓ
              (Spec.map (CommRingCat.ofHom (algebraMap π.steinField L))))).comp
            (rationalFunctionsEquivFunctionField
              (π.fiber (genericPoint U))).toRingHom)).toMonoidHom ψ) := by
  classical
  letI : Field π.steinField := hK.toField
  haveI : CharZero π.steinField := (algebraMap π.steinField L).charZero
  ext Q
  obtain ⟨P, -, hP⟩ := PrimeDivisor.exists_support_eq_closure_pullback_fst_genericPoint
    (k := π.steinField) (L := L) (π.fiber (genericPoint U)).toSpecΓ Q
  rw [DivisorWithCoeffs.coeff_restrictAlong_of_genericPoint_eq _ _ hP,
    coeff_principalDivisor, coeff_principalDivisor]
  exact (PrimeDivisor.ord_map_pullback_fst_genericPoint (k := π.steinField)
    (L := L) (π.fiber (genericPoint U)).toSpecΓ Q P hP ψ).symm

/-- `ℝ`-linear equivalence over the base restricts to the geometric generic fibre, without
projectivity or normality of the base. -/
private theorem rLinearlyEquivalent_big
    {X U : Scheme.{0}}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [IsIntegral U] {π : X ⟶ U} [IsDominant π] [UniversallyClosed π] [LocallyOfFiniteType π]
    [TopologicalSpace.NoetherianSpace (π.fiber (genericPoint U))]
    [IrreducibleSpace (π.fiber (genericPoint U))]
    [IsLocallyNoetherian (π.fiber (genericPoint U))] [CompactSpace (π.fiber (genericPoint U))]
    [IsNormal (π.fiber (genericPoint U))] [IsDominant (π.fiberι (genericPoint U))]
    {L : Type} [Field L] [Algebra π.steinField L] [Algebra.IsAlgebraic π.steinField L]
    [CharZero L]
    [TopologicalSpace.NoetherianSpace (π.geometricGenericFibre (algebraMap π.steinField L))]
    [IrreducibleSpace (π.geometricGenericFibre (algebraMap π.steinField L))]
    [IsLocallyNoetherian (π.geometricGenericFibre (algebraMap π.steinField L))]
    [CompactSpace (π.geometricGenericFibre (algebraMap π.steinField L))]
    [IsNormal (π.geometricGenericFibre (algebraMap π.steinField L))]
    [IsDominant (pullback.fst (π.fiber (genericPoint U)).toSpecΓ
      (Spec.map (CommRingCat.ofHom (algebraMap π.steinField L))))]
    {D D' : RDivisor X} (h : RLinearlyEquivalentOver π D D') :
    RLinearlyEquivalent
      ((D.restrictAlong (π.fiberι (genericPoint U))).restrictAlong
        (pullback.fst (π.fiber (genericPoint U)).toSpecΓ
          (Spec.map (CommRingCat.ofHom (algebraMap π.steinField L)))))
      ((D'.restrictAlong (π.fiberι (genericPoint U))).restrictAlong
        (pullback.fst (π.fiber (genericPoint U)).toSpecΓ
          (Spec.map (CommRingCat.ofHom (algebraMap π.steinField L))))) := by
  classical
  haveI : IsIntegral (π.fiber (genericPoint U)) := Scheme.Hom.isIntegral_fiber_genericPoint π
  haveI : IsNoetherian (π.fiber (genericPoint U)) := AlgebraicGeometry.IsNoetherian.mk
  haveI : IsIntegral (π.geometricGenericFibre (algebraMap π.steinField L)) := by
    haveI : ∀ x : π.geometricGenericFibre (algebraMap π.steinField L), _root_.IsReduced
        ((π.geometricGenericFibre (algebraMap π.steinField L)).presheaf.stalk x) := fun x => by
      haveI := IsNormal.stalk_isDomain
        (X := π.geometricGenericFibre (algebraMap π.steinField L)) x
      infer_instance
    haveI : AlgebraicGeometry.IsReduced
        (π.geometricGenericFibre (algebraMap π.steinField L)) :=
      isReduced_of_isReduced_stalk (π.geometricGenericFibre (algebraMap π.steinField L))
    exact isIntegral_of_irreducibleSpace_of_isReduced _
  have hK : IsField π.steinField := (Scheme.Hom.isField_steinField_and_finite π).1
  obtain ⟨k, t, ψ, hψ⟩ := RLinearlyEquivalentOver.exists_restrictAlong_fiberι_sub_eq_sum h
  refine ⟨k, t, fun i => Units.map
    ((rationalFunctionsEquivFunctionField
        (π.geometricGenericFibre (algebraMap π.steinField L))).symm.toRingHom.comp
      ((functionFieldMap (pullback.fst (π.fiber (genericPoint U)).toSpecΓ
          (Spec.map (CommRingCat.ofHom (algebraMap π.steinField L))))).comp
        (rationalFunctionsEquivFunctionField
          (π.fiber (genericPoint U))).toRingHom)).toMonoidHom (ψ i), ?_⟩
  have key : ∀ A B : RDivisor X,
      (A.restrictAlong (π.fiberι (genericPoint U))).restrictAlong
          (pullback.fst (π.fiber (genericPoint U)).toSpecΓ
            (Spec.map (CommRingCat.ofHom (algebraMap π.steinField L)))) -
        (B.restrictAlong (π.fiberι (genericPoint U))).restrictAlong
          (pullback.fst (π.fiber (genericPoint U)).toSpecΓ
            (Spec.map (CommRingCat.ofHom (algebraMap π.steinField L)))) =
      (A.restrictAlong (π.fiberι (genericPoint U)) -
          B.restrictAlong (π.fiberι (genericPoint U))).restrictAlong
          (pullback.fst (π.fiber (genericPoint U)).toSpecΓ
            (Spec.map (CommRingCat.ofHom (algebraMap π.steinField L)))) :=
    fun A B => (map_sub (restrictLinBig
      (pullback.fst (π.fiber (genericPoint U)).toSpecΓ
        (Spec.map (CommRingCat.ofHom (algebraMap π.steinField L))))) _ _).symm
  rw [key, hψ]
  change restrictLinBig
      (pullback.fst (π.fiber (genericPoint U)).toSpecΓ
        (Spec.map (CommRingCat.ofHom (algebraMap π.steinField L))))
      (∑ i, t i • Divisor.toRDivisor (principalDivisor (ψ i))) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  congr 1
  change (Divisor.toRDivisor (principalDivisor (ψ i))).restrictAlong _ = _
  rw [restrictAlong_toRDivisor_big]
  congr 1
  exact restrict_principal_big π hK (L := L) (ψ i)

/-- **Bigness restricts to the geometric generic fibre.** Let `π : X ⟶ U` be a morphism over `ℂ`
from a normal variety to a quasi-projective variety, with generic fibre `j : X_η ⟶ X`, let `L`
be an algebraic field extension of the Stein field `K'` of `π`, and `q : Y ⟶ X_η` the projection
from the geometric generic fibre `Y = X_η ×_{K'} Spec L`. If an `ℝ`-divisor `D` on `X` is big
over `U`, then `q^♮ j^♮ D` is big on `Y` over `Spec L`. -/
@[mmp "lem_bfd_geometric_generic_fibre_big"]
public theorem IsBigOver.restrictAlong_pullbackFst_restrictAlong_fiberι
    {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsLocallyNoetherian X] [IsNormal X] [IrreducibleSpace X] (hX : IsVariety ℂ sX)
    [IrreducibleSpace U] (hU : IsQuasiProjectiveVariety ℂ sU) {π : X ⟶ U} (hπ : π ≫ sU = sX)
    [TopologicalSpace.NoetherianSpace (π.fiber (genericPoint U))]
    [IrreducibleSpace (π.fiber (genericPoint U))] [IsDominant (π.fiberι (genericPoint U))]
    {L : Type} [Field L] [Algebra π.steinField L] [Algebra.IsAlgebraic π.steinField L]
    [TopologicalSpace.NoetherianSpace (π.geometricGenericFibre (algebraMap π.steinField L))]
    [IrreducibleSpace (π.geometricGenericFibre (algebraMap π.steinField L))]
    [IsLocallyNoetherian (π.geometricGenericFibre (algebraMap π.steinField L))]
    [IsNormal (π.geometricGenericFibre (algebraMap π.steinField L))]
    [IsDominant (pullback.fst (π.fiber (genericPoint U)).toSpecΓ
      (Spec.map (CommRingCat.ofHom (algebraMap π.steinField L))))]
    {D : RDivisor X} (hD : D.IsBigOver π) :
    RDivisor.IsBigOver
      (pullback.snd (π.fiber (genericPoint U)).toSpecΓ
        (Spec.map (CommRingCat.ofHom (algebraMap π.steinField L))))
      (DivisorWithCoeffs.restrictAlong (R := ℝ)
        (pullback.fst (π.fiber (genericPoint U)).toSpecΓ
          (Spec.map (CommRingCat.ofHom (algebraMap π.steinField L))))
        (DivisorWithCoeffs.restrictAlong (R := ℝ) (π.fiberι (genericPoint U)) D)) := by
  classical
  haveI : IsIntegral X := hX.toIsIntegral
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  obtain ⟨hvarU, -⟩ := (isQuasiProjectiveVariety_iff ℂ sU).1 hU
  haveI : IsIntegral U := hvarU.toIsIntegral
  obtain ⟨A, -, hAamp, B, hB, hlin⟩ := hD.exists_isRelativelyAmple_add_nonneg hX hU hπ
  have hproj : IsGrothendieckProjective π := hD.1
  haveI : IsDominant π := hD.2.1
  haveI : IsProper π := AlgebraicGeometry.IsProjective.isProper hproj
  haveI : UniversallyClosed π := inferInstance
  haveI : LocallyOfFiniteType π := inferInstance
  haveI : IsIntegral (π.fiber (genericPoint U)) := MMP.Scheme.Hom.isIntegral_fiber_genericPoint π
  haveI : IsNormal (π.fiber (genericPoint U)) := MMP.Scheme.Hom.isNormal_fiber_genericPoint π
  haveI : IsLocallyNoetherian (π.fiber (genericPoint U)) := by
    have hsq : IsPullback (π.fiberι (genericPoint U)) (π.fiberToSpecResidueField (genericPoint U))
        π (U.fromSpecResidueField (genericPoint U)) := IsPullback.of_hasPullback _ _
    haveI : LocallyOfFiniteType (π.fiberToSpecResidueField (genericPoint U)) :=
      MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) hsq ‹_›
    exact LocallyOfFiniteType.isLocallyNoetherian (π.fiberToSpecResidueField (genericPoint U))
  haveI : CompactSpace (π.fiber (genericPoint U)) := inferInstance
  have hK : IsField π.steinField := (MMP.Scheme.Hom.isField_steinField_and_finite π).1
  letI : Field π.steinField := hK.toField
  haveI : CharZero π.steinField := by
    let c : CommRingCat.of ℂ ⟶ π.steinField :=
      (Scheme.ΓSpecIso (.of ℂ)).inv ≫ (π.fiberι (genericPoint U) ≫ π ≫ sU).appTop
    exact (RingHom.charZero_iff (ϕ := c.hom) c.hom.injective).1 inferInstance
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap π.steinField L).injective
  have hPV := MMP.Scheme.Hom.isProjectiveVariety_geometricGenericFibre (k := ℂ) sU π hproj
    (algebraMap π.steinField L)
  obtain ⟨hVY, -⟩ := (isProjectiveVariety_iff _ _).1 hPV
  haveI : IsIntegral (π.geometricGenericFibre (algebraMap π.steinField L)) := hVY.toIsIntegral
  haveI : CompactSpace (π.geometricGenericFibre (algebraMap π.steinField L)) :=
    QuasiCompact.compactSpace_of_compactSpace
      (pullback.snd (π.fiber (genericPoint U)).toSpecΓ
        (Spec.map (CommRingCat.ofHom (algebraMap π.steinField L))))
  have hsnd : IsGrothendieckProjective
      (pullback.snd (π.fiber (genericPoint U)).toSpecΓ
        (Spec.map (CommRingCat.ofHom (algebraMap π.steinField L)))) :=
    (isProjectiveVariety_iff_isProjective L _).1 hPV
  have hamp := Flips.IsRelativelyAmple.restrictAlong_geometricGenericFibre
    (π := π) (L := L) (algebraMap π.steinField L) hAamp
  have hlin' := rLinearlyEquivalent_big (L := L) hlin
  rw [restrictAlong_add_big (π.fiberι (genericPoint U)), restrictAlong_add_big
    (pullback.fst (π.fiber (genericPoint U)).toSpecΓ
      (Spec.map (CommRingCat.ofHom (algebraMap π.steinField L))))] at hlin'
  have hB' : 0 ≤ (B.restrictAlong (π.fiberι (genericPoint U))).restrictAlong
      (pullback.fst (π.fiber (genericPoint U)).toSpecΓ
        (Spec.map (CommRingCat.ofHom (algebraMap π.steinField L)))) :=
    restrictAlong_nonneg_big _ (restrictAlong_nonneg_big _ hB)
  exact isBigOver_of_rLinearlyEquivalent_add (k := L) _ hsnd hamp hB' hlin'

end MMP.Mori.RDivisor
