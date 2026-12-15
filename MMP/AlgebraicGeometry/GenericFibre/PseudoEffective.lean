module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.RestrictAlongDominant
public import MMP.AlgebraicGeometry.GenericFibre.GeometricGenericFibre
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.GenericFibre.GeometricAmple
public import MMP.AlgebraicGeometry.GenericFibre.Big
public import MMP.AlgebraicGeometry.GenericFibre.ProjectiveVariety
public import MMP.AlgebraicGeometry.Positivity.Big.BigAmplePlusEffectiveAbsolute
public import MMP.AlgebraicGeometry.Positivity.Big.AmplePlusEffectiveBigAbsolute
public import MMP.Analysis.Complex.CauchyTransformRungeMontel
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleBasics

/-!
# Pseudo-effectivity restricts to the geometric generic fibre

Let `π : X ⟶ U` be a surjective projective morphism of normal projective varieties over `ℂ`,
and let `ι : π.steinField →+* ℂ` be a ring homomorphism from the Stein field of `π` with `ℂ`
algebraic over its image. The geometric generic fibre `Y = π.geometricGenericFibre ι` is the
base change of the generic fibre `π.fiber (genericPoint U)` along `ι`. If `D` is an `ℝ`-divisor
on `X` pseudo-effective over `U`, then its restriction to `Y`, along the inclusion
`π.fiberι (genericPoint U)` of the generic fibre and then along the projection `pullback.fst`, is
pseudo-effective on `Y`.

## Main results

* `Mori.RDivisor.IsPseudoEffectiveOver.restrictAlong_geometricGenericFibre`: if `D` is
  `π`-pseudo-effective, then its restriction to the geometric generic fibre is pseudo-effective.

## Implementation notes

Varieties over `ℂ` live in `Scheme.{0}`, with structure morphisms `sX` and `sU`, and `π` is a
morphism over `ℂ` (`π ≫ sU = sX`). Projectivity of `π` is part of `π`-pseudo-effectivity
`Mori.RDivisor.IsPseudoEffectiveOver`, so it is not a separate hypothesis. Pseudo-effectivity on
`Y` is `IsPseudoEffectiveOver` along the structure morphism `pullback.snd` of `Y` over `Spec ℂ`.

The restriction to `Y` is `Mori.DivisorWithCoeffs.restrictAlong` along `pullback.fst` applied
to the restriction along `π.fiberι (genericPoint U)`. The facts that the generic fibre and
`Y` are irreducible Noetherian schemes, that `Y` is normal, and that both morphisms are dominant,
which the restrictions and pseudo-effectivity on `Y` require in order to be stated, are taken as
instance hypotheses.

The divisor `D` is an arbitrary `ℝ`-divisor on `X`, not assumed `ℝ`-Cartier.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MMP.Mori.RDivisor

section aux

variable {Y Z : Scheme.{0}} [TopologicalSpace.NoetherianSpace Y] [IrreducibleSpace Y]
  (q : Y ⟶ Z) [IsDominant q]

open scoped Classical in
private theorem coeff_restrictAlong_pe {R : Type*} [Zero R] (D : DivisorWithCoeffs R Z)
    (Q : PrimeDivisor Y) :
    (D.restrictAlong q).coeff Q =
      if hQ : Order.coheight (q Q.genericPoint) = 1 then
        D.coeff (AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ hQ) else 0 := by
  rw [DivisorWithCoeffs.restrictAlong, DivisorWithCoeffs.coeff, Finsupp.ofSupportFinite_coe]

private theorem restrictAlong_add_pe (D D' : RDivisor Z) :
    (D + D').restrictAlong q = D.restrictAlong q + D'.restrictAlong q := by
  ext Q
  rw [DivisorWithCoeffs.coeff_add, coeff_restrictAlong_pe, coeff_restrictAlong_pe,
    coeff_restrictAlong_pe]
  split_ifs <;> simp

private theorem restrictAlong_smul_pe (r : ℝ) (D : RDivisor Z) :
    (r • D).restrictAlong q = r • D.restrictAlong q := by
  ext Q
  rw [DivisorWithCoeffs.coeff_smul, coeff_restrictAlong_pe, coeff_restrictAlong_pe]
  split_ifs <;> simp

private theorem restrictAlong_toRDivisor_pe (L : Divisor Z) :
    (Divisor.toRDivisor L).restrictAlong q = Divisor.toRDivisor (L.restrictAlong q) := by
  ext Q
  rw [Divisor.coeff_toRDivisor, coeff_restrictAlong_pe, coeff_restrictAlong_pe]
  split_ifs <;> simp

end aux

section ample

variable {Y Z : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] {g : Y ⟶ Z}

private theorem isRelativelyAmple_add_pe {A A' : RDivisor Y}
    (hA : MMP.Flips.IsRelativelyAmple g A) (hA' : MMP.Flips.IsRelativelyAmple g A') :
    MMP.Flips.IsRelativelyAmple g (A + A') := by
  obtain ⟨m, r, L, hm, hr, hL, rfl⟩ := hA
  obtain ⟨m', r', L', hm', hr', hL', rfl⟩ := hA'
  refine ⟨m + m', Fin.append r r', Fin.append L L', by omega, ?_, ?_, ?_⟩
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [hr, hr']
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [hL, hL']
  · rw [Fin.sum_univ_add]
    simp

private theorem isRelativelyAmple_smul_pe {A : RDivisor Y} {c : ℝ} (hc : 0 < c)
    (hA : MMP.Flips.IsRelativelyAmple g A) : MMP.Flips.IsRelativelyAmple g (c • A) := by
  obtain ⟨m, r, L, hm, hr, hL, rfl⟩ := hA
  refine ⟨m, fun j => c * r j, L, hm, fun j => mul_pos hc (hr j), hL, ?_⟩
  rw [Finset.smul_sum]
  simp [mul_smul]

private theorem isRelativelyAmple_smul_toRDivisor_pe {H : Divisor Y} {c : ℝ} (hc : 0 < c)
    (hH : MMP.Flips.IsRelativelyAmpleCartier g H) :
    MMP.Flips.IsRelativelyAmple g (c • Divisor.toRDivisor H) :=
  ⟨1, fun _ => c, fun _ => H, le_rfl, fun _ => hc, fun _ => hH, by simp⟩

private theorem isCartierCombination_of_isRelativelyAmple_pe {A : RDivisor Y}
    (hA : MMP.Flips.IsRelativelyAmple g A) : MMP.Flips.IsCartierCombination A := by
  obtain ⟨m, r, L, -, -, hL, rfl⟩ := hA
  exact ⟨m, r, L, fun j => (hL j).1, by simp [MMP.Flips.toRDivisor_eq_mapCoeffs]⟩

end ample

/-- **Pseudo-effectivity restricts to the geometric generic fibre.** Let `π : X ⟶ U` be a
surjective morphism of normal projective varieties over `ℂ`, `ι` a ring homomorphism from the
Stein field of `π` to `ℂ` with `ℂ` algebraic over its image, and `Y = π.geometricGenericFibre ι`.
If an `ℝ`-divisor `D` on `X` is pseudo-effective over `U` along `π`, then its restriction to `Y`,
along `π.fiberι (genericPoint U)` and then along `pullback.fst`, is pseudo-effective, that is,
pseudo-effective over `Spec ℂ` along the structure morphism of `Y`. -/
@[mmp "lem_bfd_geometric_generic_fibre_pseff"]
public theorem IsPseudoEffectiveOver.restrictAlong_geometricGenericFibre
    {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [IsIntegral U] [IsNormal U]
    (hX : Mori.IsProjectiveVariety ℂ sX) (hU : Mori.IsProjectiveVariety ℂ sU)
    {π : X ⟶ U} [Surjective π] (hπs : π ≫ sU = sX)
    [TopologicalSpace.NoetherianSpace (π.fiber (genericPoint U))]
    [IrreducibleSpace (π.fiber (genericPoint U))] [IsDominant (π.fiberι (genericPoint U))]
    (ι : π.steinField →+* ℂ) (hι : Algebra.IsAlgebraic ι.range ℂ)
    [TopologicalSpace.NoetherianSpace (π.geometricGenericFibre ι)]
    [IrreducibleSpace (π.geometricGenericFibre ι)]
    [IsLocallyNoetherian (π.geometricGenericFibre ι)] [IsNormal (π.geometricGenericFibre ι)]
    [IsDominant (pullback.fst (π.fiber (genericPoint U)).toSpecΓ
      (Spec.map (CommRingCat.ofHom ι)))]
    {D : RDivisor X} (hD : D.IsPseudoEffectiveOver π) :
    IsPseudoEffectiveOver
      (pullback.snd (π.fiber (genericPoint U)).toSpecΓ (Spec.map (CommRingCat.ofHom ι)) :
        π.geometricGenericFibre ι ⟶ Spec (.of ℂ))
      (DivisorWithCoeffs.restrictAlong
        (pullback.fst (π.fiber (genericPoint U)).toSpecΓ (Spec.map (CommRingCat.ofHom ι)))
        (DivisorWithCoeffs.restrictAlong (π.fiberι (genericPoint U)) D)) := by
  classical
  obtain ⟨hVX, -⟩ := (isProjectiveVariety_iff ℂ sX).1 hX
  obtain ⟨hVU, -⟩ := (isProjectiveVariety_iff ℂ sU).1 hU
  have hproj : IsGrothendieckProjective π := hD.1
  haveI : IsDominant π := inferInstance
  haveI : IsProper π := AlgebraicGeometry.IsProjective.isProper hproj
  haveI : UniversallyClosed π := inferInstance
  haveI : LocallyOfFiniteType π := inferInstance
  haveI : QuasiCompact sX := hVX.toQuasiCompact
  haveI : LocallyOfFiniteType sU := hVU.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian sU
  haveI : IsIntegral (π.fiber (genericPoint U)) := MMP.Scheme.Hom.isIntegral_fiber_genericPoint π
  haveI : IsNormal (π.fiber (genericPoint U)) := MMP.Scheme.Hom.isNormal_fiber_genericPoint π
  haveI : IsLocallyNoetherian (π.fiber (genericPoint U)) := by
    have hsq : IsPullback (π.fiberι (genericPoint U)) (π.fiberToSpecResidueField (genericPoint U))
        π (U.fromSpecResidueField (genericPoint U)) := IsPullback.of_hasPullback _ _
    haveI : LocallyOfFiniteType (π.fiberToSpecResidueField (genericPoint U)) :=
      MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) hsq ‹_›
    exact LocallyOfFiniteType.isLocallyNoetherian (π.fiberToSpecResidueField (genericPoint U))
  have hK : IsField π.steinField := (MMP.Scheme.Hom.isField_steinField_and_finite π).1
  letI : Field π.steinField := hK.toField
  haveI : CharZero π.steinField := ι.charZero
  letI : Algebra π.steinField ℂ := ι.toAlgebra
  haveI : Algebra.IsAlgebraic π.steinField ℂ :=
    Algebra.IsAlgebraic.of_ringHom_of_comp_eq (R := π.steinField) (S := ι.range) (A := ℂ)
      (B := ℂ) (f := ι.rangeRestrict) (g := RingHom.id ℂ) ι.rangeRestrict_surjective
      Function.injective_id rfl
  have hPV := MMP.Scheme.Hom.isProjectiveVariety_geometricGenericFibre (k := ℂ) sU π hproj ι
  obtain ⟨hVY, -⟩ := (isProjectiveVariety_iff _ _).1 hPV
  haveI : IsIntegral (π.geometricGenericFibre ι) := hVY.toIsIntegral
  haveI : CompactSpace (π.geometricGenericFibre ι) :=
    QuasiCompact.compactSpace_of_compactSpace
      (pullback.snd (π.fiber (genericPoint U)).toSpecΓ (Spec.map (CommRingCat.ofHom ι)))
  have hsnd : IsGrothendieckProjective
      (pullback.snd (π.fiber (genericPoint U)).toSpecΓ (Spec.map (CommRingCat.ofHom ι))) :=
    (isProjectiveVariety_iff_isProjective ℂ _).1 hPV
  refine ⟨hsnd, fun A' hA' ε hε => ?_⟩
  let rY : RDivisor X → RDivisor (π.geometricGenericFibre ι) := fun E =>
    DivisorWithCoeffs.restrictAlong
      (pullback.fst (π.fiber (genericPoint U)).toSpecΓ (Spec.map (CommRingCat.ofHom ι)))
      (DivisorWithCoeffs.restrictAlong (π.fiberι (genericPoint U)) E)
  have rY_add : ∀ E F, rY (E + F) = rY E + rY F := fun E F => by
    simp only [rY]
    rw [restrictAlong_add_pe (π.fiberι (genericPoint U)), restrictAlong_add_pe]
  have rY_smul : ∀ (c : ℝ) E, rY (c • E) = c • rY E := fun c E => by
    simp only [rY]
    rw [restrictAlong_smul_pe (π.fiberι (genericPoint U)), restrictAlong_smul_pe]
  have hXn : MMP.Mori.IsNormalVariety ℂ sX := ⟨hVX, inferInstance⟩
  have hUn : MMP.Mori.IsNormalVariety ℂ sU := ⟨hVU, inferInstance⟩
  obtain ⟨H, hH⟩ : ∃ L : Divisor X, MMP.Flips.IsRelativelyAmpleCartier π L :=
    (MMP.Flips.relativelyAmple_basics sX sU hXn hUn π hπs).1 hproj
  have hHamp : MMP.Flips.IsRelativelyAmple π (Divisor.toRDivisor H) := by
    simpa using isRelativelyAmple_smul_toRDivisor_pe (g := π) (c := 1) one_pos hH
  have hHY : MMP.Flips.IsRelativelyAmple
      (pullback.snd (π.fiber (genericPoint U)).toSpecΓ (Spec.map (CommRingCat.ofHom ι)))
      (rY (Divisor.toRDivisor H)) :=
    Flips.IsRelativelyAmple.restrictAlong_geometricGenericFibre ι hHamp
  have hHYc := isCartierCombination_of_isRelativelyAmple_pe hHY
  haveI : IsProper
      (pullback.snd (π.fiber (genericPoint U)).toSpecΓ (Spec.map (CommRingCat.ofHom ι))) :=
    hsnd.isProper
  haveI : IsNormal (Spec (CommRingCat.of ℂ)) := AlgebraicGeometry.isNormal_spec_of_isIntegrallyClosed ℂ
  have hpt : MMP.Mori.IsNormalVariety ℂ (𝟙 (Spec (CommRingCat.of ℂ))) :=
    ⟨{ toIsIntegral := inferInstance, toIsSeparated := inferInstance,
       toLocallyOfFiniteType := inferInstance, toQuasiCompact := inferInstance }, inferInstance⟩
  have hYn : MMP.Mori.IsNormalVariety ℂ
      (pullback.snd (π.fiber (genericPoint U)).toSpecΓ (Spec.map (CommRingCat.ofHom ι))) :=
    ⟨hVY, inferInstance⟩
  obtain ⟨δ, hδ, hpert⟩ := MMP.Flips.exists_pos_isRelativelyAmple_add_sum_smul ℂ
    (pullback.snd (π.fiber (genericPoint U)).toSpecΓ (Spec.map (CommRingCat.ofHom ι)))
    (𝟙 (Spec (CommRingCat.of ℂ))) hYn hpt _ (Category.comp_id _)
    (isRelativelyAmple_smul_pe hε hA') (fun _ : Unit => rY (Divisor.toRDivisor H))
    (fun _ => hHYc)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  set c : ℝ := 1 / ((n : ℝ) + 1) with hc
  have hc0 : 0 < c := by positivity
  have hamp1 : MMP.Flips.IsRelativelyAmple
      (pullback.snd (π.fiber (genericPoint U)).toSpecΓ (Spec.map (CommRingCat.ofHom ι)))
      (ε • A' + (-c) • rY (Divisor.toRDivisor H)) := by
    have := hpert (fun _ => -c) (fun _ => by rw [abs_neg, abs_of_pos hc0]; exact hn)
    simpa using this
  have hDbig : IsBigOver π (D + c • Divisor.toRDivisor H) := hD.2 _ hHamp c hc0
  haveI : IrreducibleSpace X := inferInstance
  haveI : IrreducibleSpace U := inferInstance
  have hQP : MMP.Mori.IsQuasiProjectiveVariety ℂ sU :=
    (isQuasiProjectiveVariety_iff ℂ sU).2 ⟨hVU, by
      haveI : IsProjectiveVariety ℂ sU := hU
      exact (isProjectiveVariety_iff ℂ sU).1 hU |>.2.isQuasiProjective⟩
  have hbig : IsBigOver
      (pullback.snd (π.fiber (genericPoint U)).toSpecΓ (Spec.map (CommRingCat.ofHom ι)))
      (rY (D + c • Divisor.toRDivisor H)) :=
    IsBigOver.restrictAlong_pullbackFst_restrictAlong_fiberι (L := ℂ) hVX hQP hπs hDbig
  rw [rY_add, rY_smul] at hbig
  obtain ⟨ε', hε', H', hH', B, hB, hlin⟩ :=
    hbig.exists_rLinearlyEquivalent_smul_add_nonneg hVY
  have hampsum : MMP.Flips.IsRelativelyAmple
      (pullback.snd (π.fiber (genericPoint U)).toSpecΓ (Spec.map (CommRingCat.ofHom ι)))
      ((ε' : ℝ) • Divisor.toRDivisor H' + (ε • A' + (-c) • rY (Divisor.toRDivisor H))) :=
    isRelativelyAmple_add_pe (isRelativelyAmple_smul_toRDivisor_pe (by exact_mod_cast hε') hH') hamp1
  refine isBigOver_of_rLinearlyEquivalent_add _ hsnd hampsum hB ?_
  obtain ⟨k, r, φ, h⟩ := hlin
  refine ⟨k, r, φ, ?_⟩
  rw [← h]
  module

end MMP.Mori.RDivisor
