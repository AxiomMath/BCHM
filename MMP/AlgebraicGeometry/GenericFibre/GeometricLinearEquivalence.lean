module
public import MMP.AlgebraicGeometry.GenericFibre.GeometricGenericFibre
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalence
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.GenericFibre.LinearEquivalence
public import MMP.AlgebraicGeometry.GenericFibre.SteinFieldFinite
public import MMP.AlgebraicGeometry.Geometrically.BaseFieldExtensionOrders

/-!
# Restricting `ℝ`-linear equivalence over a base to the geometric generic fibre

Let `π : X ⟶ U` be a surjective projective morphism of normal projective varieties over `ℂ`, let
`η` be the generic point of `U`, `j : X_η ⟶ X` the inclusion of the generic fibre of `π`, `K'`
the Stein field of `π` and `ι : K' →+* ℂ` a field embedding over whose image `ℂ` is algebraic. Let
`Y = X_η ×_{Spec K', ι} Spec ℂ` be the geometric generic fibre, with projection `q : Y ⟶ X_η`, and
write `D_Y = q^♮ j^♮ D` for the restriction of an `ℝ`-divisor `D` on `X` to `Y`. For
`ℝ`-divisors `D` and `D'` on `X` with `D ∼_{ℝ,U} D'`, we have `D_Y ∼_ℝ D'_Y` on `Y`.

## Main results

* `Mori.RDivisor.RLinearlyEquivalentOver.rLinearlyEquivalent_restrictAlong_geometricGenericFibre`:
  `D ∼_{ℝ,U} D'` implies `q^♮ j^♮ D ∼_ℝ q^♮ j^♮ D'`.

## Implementation notes

Varieties over `ℂ` live in `Scheme.{0}`, with structure morphisms `sX` and `sU`, and `π` is a
morphism over `ℂ` (`π ≫ sU = sX`). Projectivity of `π` is `IsGrothendieckProjective`. The condition
that `ℂ` be algebraic over `ι(K')` is `Algebra.IsAlgebraic K' ℂ` for the algebra structure
`RingHom.toAlgebra ι`.

The generic fibre is `AlgebraicGeometry.Scheme.Hom.fiber` at `genericPoint U`, with projection
`AlgebraicGeometry.Scheme.Hom.fiberι`; the geometric generic fibre is
`AlgebraicGeometry.Scheme.Hom.geometricGenericFibre` along `ι`, with projection
`CategoryTheory.Limits.pullback.fst`. The properties of these schemes that the restrictions `j^♮`,
`q^♮` and principal divisors on `Y` need in order to be defined (Noetherian, irreducible, normal,
quasi-compact, and `j`, `q` dominant) are taken as instance hypotheses; each holds for a
surjective projective morphism of normal projective varieties over `ℂ`.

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
private theorem coeff_restrictAlong_aux {R : Type*} [Zero R] (D : DivisorWithCoeffs R Z)
    (Q : PrimeDivisor Y) :
    (D.restrictAlong q).coeff Q =
      if hQ : Order.coheight (q Q.genericPoint) = 1 then
        D.coeff (AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ hQ) else 0 := by
  rw [DivisorWithCoeffs.restrictAlong, DivisorWithCoeffs.coeff, Finsupp.ofSupportFinite_coe]

private theorem restrictAlong_add_aux (D D' : RDivisor Z) :
    (D + D').restrictAlong q = D.restrictAlong q + D'.restrictAlong q := by
  ext Q
  rw [DivisorWithCoeffs.coeff_add, coeff_restrictAlong_aux, coeff_restrictAlong_aux,
    coeff_restrictAlong_aux]
  split_ifs <;> simp

private theorem restrictAlong_smul_aux (r : ℝ) (D : RDivisor Z) :
    (r • D).restrictAlong q = r • D.restrictAlong q := by
  ext Q
  rw [DivisorWithCoeffs.coeff_smul, coeff_restrictAlong_aux, coeff_restrictAlong_aux]
  split_ifs <;> simp

private theorem restrictAlong_toRDivisor_aux (L : Divisor Z) :
    (Divisor.toRDivisor L).restrictAlong q = Divisor.toRDivisor (L.restrictAlong q) := by
  ext Q
  rw [Divisor.coeff_toRDivisor, coeff_restrictAlong_aux, coeff_restrictAlong_aux]
  split_ifs <;> simp

/-- Restriction along `q` as an `ℝ`-linear map. -/
private noncomputable def restrictLinAux : RDivisor Z →ₗ[ℝ] RDivisor Y where
  toFun D := D.restrictAlong q
  map_add' := restrictAlong_add_aux q
  map_smul' := restrictAlong_smul_aux q

end aux

private theorem restrict_principal_aux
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

/-- **`ℝ`-linear equivalence over the base restricts to the geometric generic fibre.** Let
`π : X ⟶ U` be a surjective projective morphism of normal projective varieties over `ℂ`, with
generic fibre `j : X_η ⟶ X`, and let `q : Y ⟶ X_η` be the geometric generic fibre along a field
embedding `ι` of the Stein field of `π` into `ℂ` over whose image `ℂ` is algebraic. If
`D ∼_{ℝ,U} D'`, then `q^♮ j^♮ D ∼_ℝ q^♮ j^♮ D'` on `Y`. -/
@[mmp "lem_bfd_geometric_generic_fibre_linear_equivalence"]
public theorem RLinearlyEquivalentOver.rLinearlyEquivalent_restrictAlong_geometricGenericFibre
    {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] [IsIntegral U] [IsNormal U]
    (hX : Mori.IsProjectiveVariety ℂ sX) (hU : Mori.IsProjectiveVariety ℂ sU)
    {π : X ⟶ U} [Surjective π] (hπ : IsGrothendieckProjective π) (hπs : π ≫ sU = sX)
    [TopologicalSpace.NoetherianSpace (π.fiber (genericPoint U))]
    [IrreducibleSpace (π.fiber (genericPoint U))]
    [IsLocallyNoetherian (π.fiber (genericPoint U))] [CompactSpace (π.fiber (genericPoint U))]
    [IsNormal (π.fiber (genericPoint U))] [IsDominant (π.fiberι (genericPoint U))]
    (ι : π.steinField →+* ℂ) (hι : letI := ι.toAlgebra; Algebra.IsAlgebraic π.steinField ℂ)
    [TopologicalSpace.NoetherianSpace (π.geometricGenericFibre ι)]
    [IrreducibleSpace (π.geometricGenericFibre ι)]
    [IsLocallyNoetherian (π.geometricGenericFibre ι)] [CompactSpace (π.geometricGenericFibre ι)]
    [IsNormal (π.geometricGenericFibre ι)]
    [IsDominant (pullback.fst (π.fiber (genericPoint U)).toSpecΓ
      (Spec.map (CommRingCat.ofHom ι)))]
    {D D' : RDivisor X} (h : RLinearlyEquivalentOver π D D') :
    RLinearlyEquivalent
      ((D.restrictAlong (π.fiberι (genericPoint U))).restrictAlong
        (pullback.fst (π.fiber (genericPoint U)).toSpecΓ (Spec.map (CommRingCat.ofHom ι))))
      ((D'.restrictAlong (π.fiberι (genericPoint U))).restrictAlong
        (pullback.fst (π.fiber (genericPoint U)).toSpecΓ (Spec.map (CommRingCat.ofHom ι)))) := by
  classical
  haveI : IsProper π := AlgebraicGeometry.IsProjective.isProper hπ
  haveI : IsIntegral (π.fiber (genericPoint U)) := Scheme.Hom.isIntegral_fiber_genericPoint π
  haveI : IsNoetherian (π.fiber (genericPoint U)) := AlgebraicGeometry.IsNoetherian.mk
  haveI : IsIntegral (π.geometricGenericFibre ι) := by
    haveI : ∀ x : π.geometricGenericFibre ι, _root_.IsReduced
        ((π.geometricGenericFibre ι).presheaf.stalk x) := fun x => by
      haveI := IsNormal.stalk_isDomain (X := π.geometricGenericFibre ι) x
      infer_instance
    haveI : AlgebraicGeometry.IsReduced (π.geometricGenericFibre ι) :=
      isReduced_of_isReduced_stalk (π.geometricGenericFibre ι)
    exact isIntegral_of_irreducibleSpace_of_isReduced _
  have hK : IsField π.steinField := (Scheme.Hom.isField_steinField_and_finite π).1
  obtain ⟨k, t, ψ, hψ⟩ := RLinearlyEquivalentOver.exists_restrictAlong_fiberι_sub_eq_sum h
  letI : Algebra π.steinField ℂ := ι.toAlgebra
  haveI : Algebra.IsAlgebraic π.steinField ℂ := hι
  refine ⟨k, t, fun i => Units.map
    ((rationalFunctionsEquivFunctionField
        (π.geometricGenericFibre ι)).symm.toRingHom.comp
      ((functionFieldMap (pullback.fst (π.fiber (genericPoint U)).toSpecΓ
          (Spec.map (CommRingCat.ofHom ι)))).comp
        (rationalFunctionsEquivFunctionField
          (π.fiber (genericPoint U))).toRingHom)).toMonoidHom (ψ i), ?_⟩
  have key : ∀ A B : RDivisor X,
      (A.restrictAlong (π.fiberι (genericPoint U))).restrictAlong
          (pullback.fst (π.fiber (genericPoint U)).toSpecΓ (Spec.map (CommRingCat.ofHom ι))) -
        (B.restrictAlong (π.fiberι (genericPoint U))).restrictAlong
          (pullback.fst (π.fiber (genericPoint U)).toSpecΓ (Spec.map (CommRingCat.ofHom ι))) =
      (A.restrictAlong (π.fiberι (genericPoint U)) -
          B.restrictAlong (π.fiberι (genericPoint U))).restrictAlong
          (pullback.fst (π.fiber (genericPoint U)).toSpecΓ (Spec.map (CommRingCat.ofHom ι))) :=
    fun A B => (map_sub (restrictLinAux
      (pullback.fst (π.fiber (genericPoint U)).toSpecΓ (Spec.map (CommRingCat.ofHom ι)))) _ _).symm
  rw [key, hψ]
  change restrictLinAux
      (pullback.fst (π.fiber (genericPoint U)).toSpecΓ (Spec.map (CommRingCat.ofHom ι)))
      (∑ i, t i • Divisor.toRDivisor (principalDivisor (ψ i))) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  congr 1
  change (Divisor.toRDivisor (principalDivisor (ψ i))).restrictAlong _ = _
  rw [restrictAlong_toRDivisor_aux]
  congr 1
  exact restrict_principal_aux π hK (L := ℂ) (ψ i)

end MMP.Mori.RDivisor
