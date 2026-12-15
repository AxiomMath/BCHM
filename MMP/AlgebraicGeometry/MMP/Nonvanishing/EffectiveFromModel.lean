module
public import MMP.AlgebraicGeometry.MMP.Contraction.NonPositiveContraction
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalence
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackPushforward
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackLinear
public import MMP.AlgebraicGeometry.Divisor.PrincipalDivisorPullbackDominant
public import MMP.AlgebraicGeometry.MMP.Fourfold.FixedParts

/-!
# Effectivity up to `ℝ`-linear equivalence along a non-positive birational contraction

Let `φ : X ⤏ Y` be a birational contraction of normal varieties over `U` and `D` an `ℝ`-Cartier
divisor on `X` such that `φ_* D` is `ℝ`-Cartier and `φ` is `D`-non-positive. If `φ_* D ∼_ℝ G` for
some `ℝ`-divisor `G ≥ 0` on `Y`, then `D ∼_ℝ D'` for some `ℝ`-divisor `D' ≥ 0` on `X`.

## Main results

* `RationalMap.IsNonPositive.exists_nonneg_rLinearlyEquivalent`: if `φ` is `D`-non-positive and
  `φ_* D` is `ℝ`-linearly equivalent to an effective divisor, then so is `D`.

## Implementation notes

[BCHM] works over `Spec ℂ` with `X` and `Y` projective, whereas
`RationalMap.IsNonPositive.exists_nonneg_rLinearlyEquivalent` is stated for normal varieties
`sX : X ⟶ Spec k`, `sY : Y ⟶ Spec k` over an arbitrary field `k`, together with morphisms
`π : X ⟶ U`, `πY : Y ⟶ U` to an arbitrary scheme `U`; taking `k = ℂ`, `U = Spec ℂ`, `π = sX` and
`πY = sY` recovers the setting of [BCHM]. The projectivity of `X` and `Y` over `U` is part of
`RationalMap.IsNonPositive` (through `RationalMap.IsBirationalContractionOver`), and so is the
`ℝ`-Cartier property of `D` and `φ_* D` (through their pull-backs to a common resolution).

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori

section Aux

variable {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
  [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]

/-- The ring homomorphism `K(X) →+* K(Y)` of rational functions induced by a dominant `π`. -/
private noncomputable def pullbackRingHom (π : Y ⟶ X) [IsDominant π] :
    RationalFunctions X →+* RationalFunctions Y :=
  (rationalFunctionsEquivFunctionField Y).symm.toRingHom.comp
    ((functionFieldMap π).comp (rationalFunctionsEquivFunctionField X).toRingHom)

private noncomputable def pullbackUnit (π : Y ⟶ X) [IsDominant π] (φ : (RationalFunctions X)ˣ) :
    (RationalFunctions Y)ˣ :=
  Units.map (pullbackRingHom π).toMonoidHom φ

private theorem pullbackUnit_surjective (π : Y ⟶ X) [IsDominant π] (hπ : IsBirationalMorphism π) :
    Function.Surjective (pullbackUnit π) := by
  have hb := hπ.functionFieldMap_bijective
  have hg : Function.Bijective (pullbackRingHom π) :=
    (rationalFunctionsEquivFunctionField Y).symm.bijective.comp
      (hb.comp (rationalFunctionsEquivFunctionField X).bijective)
  let e := RingEquiv.ofBijective _ hg
  intro χ
  exact ⟨(Units.mapEquiv e.toMulEquiv).symm χ, (Units.mapEquiv e.toMulEquiv).apply_symm_apply χ⟩

private theorem isRCartierPullback_principal (π : Y ⟶ X) [IsDominant π]
    (φ : (RationalFunctions X)ˣ) :
    MMP.Flips.IsRCartierPullback π (Divisor.toRDivisor (principalDivisor φ))
      (Divisor.toRDivisor (principalDivisor (pullbackUnit π φ))) := by
  have hp : (principalDivisor φ).IsPullback π
      (MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant π _)
      (principalDivisor (pullbackUnit π φ)) :=
    Divisor.isPullback_principalDivisor_functionFieldMap π φ
  exact ⟨1, fun _ => 1, fun _ => principalDivisor φ,
    fun _ => principalDivisor (pullbackUnit π φ), fun _ => Divisor.isCartier_principalDivisor φ,
    by simp, fun _ => ⟨_, hp⟩, by simp⟩

private theorem isRCartierPullback_add_sum_principal (π : Y ⟶ X) [IsDominant π] {D : RDivisor X}
    {P : RDivisor Y} (hP : MMP.Flips.IsRCartierPullback π D P) {n : ℕ} (q : Fin n → ℝ)
    (φ : Fin n → (RationalFunctions X)ˣ) (s : Finset (Fin n)) :
    MMP.Flips.IsRCartierPullback π
      (D + ∑ i ∈ s, q i • Divisor.toRDivisor (principalDivisor (φ i)))
      (P + ∑ i ∈ s, q i • Divisor.toRDivisor (principalDivisor (pullbackUnit π (φ i)))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hP
  | insert j s hj ih =>
    have := MMP.Flips.IsRCartierPullback.smul_add_smul ih
      (isRCartierPullback_principal π (φ j)) 1 (q j)
    simp only [Finset.sum_insert hj, one_smul, add_assoc, add_comm, add_left_comm] at this ⊢
    exact this

private theorem isRCartier_of_isRCartierPullback {π : Y ⟶ X} {D : RDivisor X} {P : RDivisor Y}
    (h : MMP.Flips.IsRCartierPullback π D P) : MMP.Fourfold.RDivisor.IsRCartier D := by
  obtain ⟨m, r, L, L', hL, hD, -, -⟩ := h
  exact ⟨m, r, L, hL, fun Γ => by rw [hD, MMP.Fourfold.coeff_sum_smul_toRDivisor]⟩

end Aux

private theorem transformDivisor_mapCoeffsAddMonoidHom_aux {X' Y' : Scheme.{u}} {R S : Type*}
    [AddCommGroup R] [AddCommGroup S] (f : R →+ S) (φ : X'.RationalMap Y')
    (D : DivisorWithCoeffs R X') :
    Mori.RationalMap.transformDivisor φ (DivisorWithCoeffs.mapCoeffsAddMonoidHom f D) =
      DivisorWithCoeffs.mapCoeffsAddMonoidHom f (Mori.RationalMap.transformDivisor φ D) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D D' h h' => simp only [map_add, h, h']
  | single P r =>
    have h1 : ∀ (Z : Scheme.{u}) (Q : Mori.PrimeDivisor Z),
        DivisorWithCoeffs.mapCoeffsAddMonoidHom f (Finsupp.single Q r) =
          Finsupp.single Q (f r) := fun Z Q => by
      rw [DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
      exact Finsupp.mapRange_single
    rw [h1, Mori.RationalMap.transformDivisor_single, Mori.RationalMap.transformDivisor_single]
    rcases Mori.RationalMap.transformPrimeDivisor φ P with _ | Q
    · exact (map_zero (DivisorWithCoeffs.mapCoeffsAddMonoidHom f)).symm
    · exact (h1 Y' Q).symm

private theorem transformDivisor_toRDivisor_aux {X' Y' : Scheme.{u}} (φ : X'.RationalMap Y')
    (D : Divisor X') :
    Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor D) =
      Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ D) :=
  transformDivisor_mapCoeffsAddMonoidHom_aux _ φ D

section Push

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
  [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y]

private theorem transformDivisor_nonneg (hX : IsNormalVariety k sX) {π : Y ⟶ X}
    (hY : IsNormalVariety k (π ≫ sX)) [IsProper π] (hπ : IsBirationalMorphism π)
    {E : RDivisor Y} (hE : 0 ≤ E) :
    0 ≤ Mori.RationalMap.transformDivisor (X := Y) π.toRationalMap E := by
  rw [Finsupp.le_def]
  intro P
  obtain ⟨E', -, -, htr⟩ := MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply
    hX hY hπ P
  rw [htr]
  exact (Finsupp.le_def.1 hE) E'

private theorem transformDivisor_sum_principal (hX : IsNormalVariety k sX) {π : Y ⟶ X}
    (hY : IsNormalVariety k (π ≫ sX)) [IsProper π] (hπ : IsBirationalMorphism π)
    [IsIntegral X] [IsIntegral Y] [IsDominant π] {n : ℕ} (q : Fin n → ℝ)
    (φ : Fin n → (RationalFunctions X)ˣ) :
    Mori.RationalMap.transformDivisor (X := Y) π.toRationalMap
      (∑ i, q i • Divisor.toRDivisor (principalDivisor (pullbackUnit π (φ i)))) =
      ∑ i, q i • Divisor.toRDivisor (principalDivisor (φ i)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : ∀ (c : ℝ) (D : RDivisor Y), Mori.RationalMap.transformDivisor π.toRationalMap (c • D) =
      c • Mori.RationalMap.transformDivisor π.toRationalMap D := fun c D =>
    (Mori.RationalMap.transformDivisorₗ ℝ π.toRationalMap).map_smul c D
  have h : Mori.RationalMap.transformDivisor (X := Y) π.toRationalMap
      (principalDivisor (pullbackUnit π (φ i))) = principalDivisor (φ i) :=
    MMP.Positivity.transformDivisor_of_isPullback_divisor hX hY hπ
      (Divisor.isCartier_principalDivisor _)
      (Divisor.isPullback_principalDivisor_functionFieldMap π (φ i))
  rw [hs, transformDivisor_toRDivisor_aux, h]

end Push

/-- Let `φ : X ⤏ Y` be a `D`-non-positive birational contraction over `U` of normal varieties over
`k`, for an `ℝ`-divisor `D` on `X`. If `φ_* D ∼_ℝ G` for an `ℝ`-divisor `G ≥ 0` on `Y`, then there
is an `ℝ`-divisor `D' ≥ 0` on `X` with `D ∼_ℝ D'`. -/
@[mmp "lem_bnv_nonvanishing_from_model"]
public theorem IsNonPositive.exists_nonneg_rLinearlyEquivalent {k : Type u} [Field k]
    {X Y U : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y]
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (hX : IsNormalVariety k sX) (hY : IsNormalVariety k sY)
    {π : X ⟶ U} {πY : Y ⟶ U} {φ : X.RationalMap Y} {D : RDivisor X}
    (hφ : IsNonPositive sX sY π πY φ D) {G : RDivisor Y} (hG : 0 ≤ G)
    (hDG : RDivisor.RLinearlyEquivalent (Mori.RationalMap.transformDivisor φ D) G) :
    ∃ D' : RDivisor X, 0 ≤ D' ∧ D.RLinearlyEquivalent D' := by
  classical
  obtain ⟨-, W, p, q, hres, hLN, hNW, pD, qD', hpD, hqD, hE, -⟩ := hφ
  have hWp : IsNormalVariety k (p ≫ sX) := hres.isNormalVariety
  haveI := hLN
  haveI := hNW
  haveI : IsIntegral W := hWp.1.toIsIntegral
  haveI : IsIntegral X := hX.1.toIsIntegral
  haveI : IsIntegral Y := hY.1.toIsIntegral
  haveI : QuasiCompact (p ≫ sX) := hWp.1.toQuasiCompact
  haveI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace (p ≫ sX)
  haveI : IsProper p := hres.isGrothendieckProjective_fst.isProper
  haveI : IsDominant p := hres.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hres.isBirationalMorphism_snd.isDominant
  obtain ⟨n, r, χ, hχ⟩ := hDG
  have hqG : MMP.Flips.IsRCartierPullback q G
      (qD' + ∑ i, (-r i) • Divisor.toRDivisor (principalDivisor (pullbackUnit q (χ i)))) := by
    have := isRCartierPullback_add_sum_principal q hqD (fun i => - r i) χ Finset.univ
    have e : Mori.RationalMap.transformDivisor φ D +
        ∑ i, (-r i) • Divisor.toRDivisor (principalDivisor (χ i)) = G := by
      simp only [neg_smul, Finset.sum_neg_distrib]
      rw [← sub_eq_add_neg, ← hχ]; abel
    rwa [e] at this
  have hqG0 : 0 ≤ qD' + ∑ i, (-r i) • Divisor.toRDivisor (principalDivisor (pullbackUnit q (χ i))) :=
    (MMP.Fourfold.isEffective_of_isRCartierPullback q (isRCartier_of_isRCartierPullback hqG)
      hG).2 _ hqG
  choose ψ hψ using fun i =>
    pullbackUnit_surjective p hres.isBirationalMorphism_fst (pullbackUnit q (χ i))
  have hS : ∑ i, (-r i) • Divisor.toRDivisor (principalDivisor (pullbackUnit q (χ i))) =
      - ∑ i, r i • Divisor.toRDivisor (principalDivisor (pullbackUnit p (ψ i))) := by
    simp only [hψ, neg_smul, Finset.sum_neg_distrib]
  have hpD' : pD = (qD' + ∑ i, (-r i) •
        Divisor.toRDivisor (principalDivisor (pullbackUnit q (χ i))) + (pD - qD')) +
      ∑ i, r i • Divisor.toRDivisor (principalDivisor (pullbackUnit p (ψ i))) := by
    rw [hS]; abel
  have hpush : Mori.RationalMap.transformDivisor (X := W) p.toRationalMap pD = D :=
    MMP.Flips.transformDivisor_of_isRCartierPullback hX hWp hres.isBirationalMorphism_fst hpD
  refine ⟨Mori.RationalMap.transformDivisor (X := W) p.toRationalMap
    (qD' + ∑ i, (-r i) • Divisor.toRDivisor (principalDivisor (pullbackUnit q (χ i))) +
      (pD - qD')), transformDivisor_nonneg hX hWp hres.isBirationalMorphism_fst
      (add_nonneg hqG0 hE), n, r, ψ, ?_⟩
  rw [hpD', map_add, transformDivisor_sum_principal hX hWp hres.isBirationalMorphism_fst r ψ]
    at hpush
  rw [← hpush]
  abel

end MMP.BCHM.RationalMap
