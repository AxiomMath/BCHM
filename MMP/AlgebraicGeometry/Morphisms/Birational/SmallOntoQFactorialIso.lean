module
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleBasics
public import MMP.AlgebraicGeometry.Morphisms.Birational.NoContractedCurveIso
public import MMP.AlgebraicGeometry.Intersection.ContractedCurveDegree

/-!
# A morphism onto a `ℚ`-factorial variety contracting no divisor is an isomorphism

For a field `k`, a projective birational morphism `z : Z ⟶ X` of normal `k`-varieties with `X`
`ℚ`-factorial, such that the image of every prime divisor of `Z` is a prime divisor of `X`, is an
isomorphism.

The morphism `z` is an isomorphism near the generic point of every prime divisor of `Z`. For a
`z`-ample Cartier divisor `A` on `Z` and `m ≥ 1` with `m z_* A` Cartier, the Cartier divisors
`z^*(m z_* A)` and `m A` agree along every prime divisor of the normal scheme `Z`, hence are equal.
Therefore `A` has degree zero on every curve contracted by `z`, whereas a `z`-ample divisor has
positive degree on such a curve. So `z` contracts no curve, and a proper birational morphism onto
a normal variety contracting no curve is an isomorphism.

## Main results

* `Fourfold.IsQFactorial.isIso_of_isBirationalMorphism`: a projective birational morphism
  of normal varieties onto a `ℚ`-factorial variety, mapping every prime divisor onto a prime
  divisor, is an isomorphism.

## Implementation notes

`Z` is a variety over `k` through the structure morphism `z ≫ sX`, so `z` is a morphism of
`k`-varieties. That `z(P)` is a prime divisor of `X` is expressed through generic points: as `z`
is proper, `z(P)` is the closure of `z(η_P)`, so it is a prime divisor exactly when `z(η_P)` is
the generic point of a prime divisor `Q` of `X`. A proper birational morphism onto a normal
variety contracting no curve is an isomorphism over every open set by
`Mori.isIso_morphismRestrict_of_forall_isContractedBy`.

## References

* [C. Birkar, P. Cascini, C. D. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM10]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Fourfold

section Helpers

variable {k : Type u} [Field k]

/-- A birational morphism of normal varieties which maps the prime divisor `E` onto the prime
divisor `Q` is an isomorphism at the generic point of `E`, and the coefficient of `Q` in `z_* A`
is that of `E` in `A`. -/
private theorem isIso_stalkMap_and_transformDivisor_apply {X Z : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Z] [IsNormal Z]
    {sX : X ⟶ Spec (.of k)} (hX : Mori.IsNormalVariety k sX) {z : Z ⟶ X}
    (hZ : Mori.IsNormalVariety k (z ≫ sX)) [IsProper z] (hzb : Mori.IsBirationalMorphism z)
    (E : Mori.PrimeDivisor Z) (Q : Mori.PrimeDivisor X)
    (hEQ : Q.genericPoint = z E.genericPoint) (A : Mori.Divisor Z) :
    IsIso (z.stalkMap E.genericPoint) ∧
      Mori.RationalMap.transformDivisor (X := Z) z.toRationalMap A Q = A E := by
  have : IsIntegral Z := hZ.1.toIsIntegral
  have : IsSeparated (X ↘ Limits.terminal Scheme) := by
    rw [show (X ↘ Limits.terminal Scheme) = sX ≫ (Spec (.of k) ↘ Limits.terminal Scheme) from
      Limits.terminal.hom_ext _ _]
    have := hX.1
    infer_instance
  obtain ⟨E', hE'Q, hiso, hE'⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply hX hZ hzb Q
  have hEQ' := (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff z E Q).mpr hEQ.symm
  have hEE' : E' = E := by
    by_contra hne
    have h1 := hE' (Finsupp.single E (1 : ℤ))
    rw [Mori.RationalMap.transformDivisor_single_of_eq_some hEQ'] at h1
    simp [Ne.symm hne] at h1
  subst hEE'
  exact ⟨hiso, hE' A⟩

end Helpers

/-- **A projective birational morphism onto a `ℚ`-factorial variety that maps every prime
divisor onto a prime divisor is an isomorphism.** Let `z : Z ⟶ X` be a projective birational
morphism of normal `k`-varieties with `X` `ℚ`-factorial, such that for every prime divisor `P`
of `Z` the image `z(η_P)` of its generic point is the generic point of a prime divisor of `X`.
Then `z` is an isomorphism. -/
@[mmp "lem_bqp_small_onto_qfactorial"]
public theorem IsQFactorial.isIso_of_isBirationalMorphism {k : Type u} [Field k]
    {X Z : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] {sX : X ⟶ Spec (.of k)}
    (hX : IsQFactorial sX) {z : Z ⟶ X} (hZ : Mori.IsNormalVariety k (z ≫ sX))
    (hz : IsGrothendieckProjective z) (hzb : Mori.IsBirationalMorphism z)
    (hP : ∀ P : Mori.PrimeDivisor Z,
      ∃ Q : Mori.PrimeDivisor X, Q.genericPoint = z P.genericPoint) :
    IsIso z := by
  have hZv := hZ.1
  haveI : IsIntegral Z := hZv.toIsIntegral
  haveI : IsIntegral X := hX.1.1.toIsIntegral
  haveI : IsNormal Z := hZ.2
  haveI : LocallyOfFiniteType (z ≫ sX) := hZv.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (z ≫ sX)
  haveI : QuasiCompact (z ≫ sX) := hZv.toQuasiCompact
  haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace (z ≫ sX)
  haveI : IsProper z := hz.isProper
  haveI : IsDominant z := hzb.isDominant
  obtain ⟨⟨L, hL, hLamp, -⟩, -⟩ := MMP.Foundations.IsProjective.exists_isRelativelyAmple hz
  letI := hL
  have hLamp' : Mori.IsRelativelyAmple z L :=
    (Stacks.RelativeAmpleLocalOnBase.isRelativelyAmple_iff_exists_affine_isAmple_cover z L
      inferInstance).mp hLamp
  obtain ⟨A, hAc, ⟨eA⟩⟩ := Mori.exists_isCartier_divisorialSheaf_iso L
  obtain ⟨m, hm, hmC⟩ := hX.2 (Mori.RationalMap.transformDivisor (X := Z) z.toRationalMap A)
  obtain ⟨D', hD'⟩ := hmC.exists_isPullback
    (MMP.Fourfold.map_componentGenericPoint_notMem_supp_of_isDominant z _)
  have hD'c : D'.IsCartier := hD'.isCartier hmC
  have hEq : D' = (m : ℤ) • A := by
    refine Finsupp.ext fun E => ?_
    obtain ⟨Q, hQ⟩ := hP E
    obtain ⟨hiso, hcoef⟩ := isIso_stalkMap_and_transformDivisor_apply hX.1 hZ hzb E Q hQ A
    haveI := hiso
    have h1 := MMP.Positivity.coeff_eq_of_isPullback E Q hQ.symm hmC hD'
    change Mori.DivisorWithCoeffs.coeff D' E = _
    rw [h1]
    change (((m : ℤ) • Mori.RationalMap.transformDivisor (X := Z) z.toRationalMap A) Q) =
      ((m : ℤ) • A) E
    simp only [Finsupp.smul_apply, hcoef]
  have hO : ∀ C : Mori.ProperCurve (z ≫ sX), C.IsContractedBy z → z C.point ∉ (⊤ : X.Opens) := by
    intro C hC _
    haveI : QuasiCompact sX := hX.1.1.toQuasiCompact
    haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
    haveI := hAc.isInvertibleModule_divisorialSheaf
    have hN := hmC.isInvertibleModule_divisorialSheaf
    have hdeg0 : D'.degreeOn k (z ≫ sX) C.ι C.dim_le hD'c = 0 :=
      Mori.Divisor.degreeOn_eq_zero_of_iso_pullback hD'c _
        (hD'.divisorialSheafIso (hBc := hmC)) C hC
    have hpos : 0 < A.degreeOn k (z ≫ sX) C.ι C.dim_le hAc := by
      have := MMP.Threefold.Resolution.degreeOn_pos_of_isRelativelyAmple_of_isContractedBy
        z L hLamp' C hC
      rw [Mori.Divisor.degreeOn, Mori.degreeOn_eq_of_iso k (z ≫ sX) C.ι C.dim_le eA]
      exact this
    have hnsmul : D' = m • A := by rw [hEq, natCast_zsmul]
    rw [Mori.Divisor.degreeOn_congr hnsmul hD'c (hAc.nsmul m),
      Mori.Divisor.degreeOn_nsmul' k (z ≫ sX) C.ι C.dim_le A hAc m] at hdeg0
    have : (0 : ℤ) < m * A.degreeOn k (z ≫ sX) C.ι C.dim_le hAc :=
      mul_pos (by exact_mod_cast hm) hpos
    omega
  have hiso := MMP.Mori.isIso_morphismRestrict_of_forall_isContractedBy hZv hX.1 z rfl hzb ⊤ hO
  exact (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme)
    (f := z) (fun _ : Unit => (⊤ : X.Opens)) (by simp)).mpr (fun _ => hiso)

end MMP.Fourfold
