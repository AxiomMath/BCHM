module
public import MMP.AlgebraicGeometry.MMP.Induction.ExistenceOfLogTerminalModels
public import MMP.AlgebraicGeometry.Singularities.KltCrepantCoefficients
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
public import MMP.AlgebraicGeometry.Singularities.KltOneResolution
public import MMP.AlgebraicGeometry.Positivity.BigOverBirational
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakLcModelCrepantOverOpen
public import MMP.AlgebraicGeometry.Positivity.EffectiveOverBirational
public import MMP.AlgebraicGeometry.Singularities.KltNonPositiveContraction
public import MMP.AlgebraicGeometry.MMP.MinimalModel.KltCompactification
public import MMP.AlgebraicGeometry.Morphisms.Birational.FromFunctionFieldComp
public import MMP.AlgebraicGeometry.Singularities.Snc.OpenImmersion

/-!
# A `ℚ`-factorial model which is small and crepant over a klt open subset

Suppose that log terminal models exist in dimension `n` (`BCHM.ExistenceOfLogTerminalModels n`).
Let `X̄` be a normal projective complex variety of dimension `n`, `K_X̄` a canonical divisor of
`X̄`, `X ⊆ X̄` a nonempty open subset and `Δ̄` an `ℝ`-divisor on `X̄` every component of which
meets `X`, such that `(X, Δ̄|_X)` is klt (with canonical divisor `K_X = K_X̄|_X`). Then there are a
`ℚ`-factorial normal projective variety `Ỹ`, a projective birational morphism `y : Ỹ ⟶ X̄`, a
canonical divisor `K_Ỹ` with `y_* K_Ỹ = K_X̄`, and the strict transform `Γ̃ = y⁻¹_* Δ̄`, such that
`(Ỹ, Γ̃)` is klt, `K_Ỹ + Γ̃` is nef over `X̄`, every prime divisor of `Ỹ` meeting `Ỹ_X = y⁻¹(X)`
maps onto a prime divisor of `X̄`, and `(K_Ỹ + Γ̃)|_{Ỹ_X} = y_X^*(K_X + Δ̄|_X)` for the restriction
`y_X : Ỹ_X ⟶ X` of `y`.

## Main results

* `BCHM.ExistenceOfLogTerminalModels.exists_isQFactorial_crepant_model`: the existence of a
  `ℚ`-factorial klt model `(Ỹ, Γ̃)` over `X̄` with `K_Ỹ + Γ̃` nef over `X̄`, small over `X` and
  crepant over `X`.

## Implementation notes

Varieties are schemes in `Scheme.{0}` with a structure morphism to `Spec ℂ`, the convention of the
predicate `BCHM.ExistenceOfLogTerminalModels`. The open subset is `U : X̄.Opens`, a variety through
`U.ι ≫ s_X̄`; restrictions of divisors to open subsets are `Mori.DivisorWithCoeffs.restrictOpen`,
`Ỹ_X` is `y ⁻¹ᵁ U` and `y_X` is `y ∣_ U`. The push-forward `y_* K_Ỹ` is the birational transform
`Mori.RationalMap.transformDivisor` along `y`, the strict transform `y⁻¹_* Δ̄` is
`Flips.birationalInverseTransform`, and the pull-back of the `ℝ`-Cartier divisor `K_X + Δ̄|_X` is
`Flips.IsRCartierPullback`.

A prime divisor `Q` of `Ỹ` meets the open `Ỹ_X` exactly when its generic point lies in it, and
the closed irreducible image `y(Q)` is a prime divisor exactly when its generic point `y(η_Q)` is
the generic point of a prime divisor of `X̄`. A component of `Δ̄` meets `X` exactly when its
generic point lies in `U`.

The effectivity `Δ̄ ≥ 0` is not a hypothesis: it follows from the effectivity of `Δ̄|_X`, part of
the klt hypothesis, because every component of `Δ̄` meets `X`. The klt predicate
`Flips.IsKawamataLogTerminal` contains that the boundary is effective, that the variety is normal
and that the divisor is canonical of dimension `n`, so the conclusions `Γ̃ ≥ 0` and "`K_Ỹ` is a
canonical divisor" are part of the klt conclusion, and the dimension of `X̄` is part of `K_X̄`
being canonical for dimension `n`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §2.4
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.ExistenceOfLogTerminalModels

open MMP.Mori MMP.Flips

/-- Derive the standard instances from a normal variety. -/
local macro "var_inst " hX:ident sX:term:max : tactic =>
  `(tactic| (
    haveI := ($hX).1.toIsIntegral
    haveI := ($hX).2
    haveI := ($hX).1.toLocallyOfFiniteType
    haveI := ($hX).1.toQuasiCompact
    haveI := LocallyOfFiniteType.isLocallyNoetherian $sX
    haveI := QuasiCompact.compactSpace_of_compactSpace $sX
    haveI := ($hX).1.toIsSeparated
    haveI := ($hX).isSeparated))

/-- A prime divisor `Q` of `Z` over the prime divisor `P` of `X` under a proper birational
morphism: the push-forward of `D` has at `P` the coefficient of `D` at `Q`. -/
private theorem coeff_transformDivisor_of_map_eq {X Z : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    (hX : IsNormalVariety ℂ sX) {f : Z ⟶ X} (hZ : IsNormalVariety ℂ (f ≫ sX)) [IsProper f]
    (hf : IsBirationalMorphism f) {Q : Mori.PrimeDivisor Z} {P : Mori.PrimeDivisor X}
    (h : f Q.genericPoint = P.genericPoint) {R : Type*} [AddCommMonoid R]
    (D : DivisorWithCoeffs R Z) :
    (RationalMap.transformDivisor f.toRationalMap D) P = D Q := by
  var_inst hX sX
  var_inst hZ (f ≫ sX)
  haveI : IsSeparated f := IsSeparated.of_comp f sX
  haveI : IsDominant f := hf.isDominant
  have hbij := hf.functionFieldMap_bijective
  have := P.isDiscreteValuationRing_localRing
  haveI : ValuationRing (X.presheaf.stalk (f Q.genericPoint)) := by
    rw [h]; infer_instance
  haveI : IsIso (f.stalkMap Q.genericPoint) :=
    MMP.Positivity.isIso_stalkMap_of_valuationRing f hbij _
  refine MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq
    ((MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff f Q P).2 h)
    (fun E' hE' => ?_) D
  have h' := (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff f E' P).1 hE'
  haveI : ValuationRing (X.presheaf.stalk (f E'.genericPoint)) := by
    rw [h']; infer_instance
  haveI : IsIso (f.stalkMap E'.genericPoint) :=
    MMP.Positivity.isIso_stalkMap_of_valuationRing f hbij _
  exact AlgebraicGeometry.PrimeDivisor.genericPoint_injective
    (MMP.Positivity.eq_of_isIso_stalkMap f hbij (h.trans h'.symm))

private theorem mapPrimeDivisors_apply_eq_zero {X Y : Scheme.{0}} {R : Type*} [AddCommMonoid R]
    {φ : Mori.PrimeDivisor X → Option (Mori.PrimeDivisor Y)} {Q : Mori.PrimeDivisor Y}
    (h : ∀ E, φ E ≠ some Q) (D : DivisorWithCoeffs R X) :
    (DivisorWithCoeffs.mapPrimeDivisors φ D) Q = 0 := by
  classical
  simp only [DivisorWithCoeffs.mapPrimeDivisors, Finsupp.liftAddHom_apply, Finsupp.sum,
    Finsupp.finset_sum_apply]
  refine Finset.sum_eq_zero fun E _ => ?_
  rcases hφ : φ E with _ | Q'
  · simp
  · have hne : Q' ≠ Q := fun hQ => h E (hφ.trans (congrArg some hQ))
    simp [Finsupp.single_apply, hne]

/-- A prime divisor that is not exceptional lies over a prime divisor. -/
private theorem exists_map_eq_of_not_isExceptional {X Z : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    (hX : IsNormalVariety ℂ sX) {f : Z ⟶ X} (hZ : IsNormalVariety ℂ (f ≫ sX)) [IsProper f]
    (hf : IsBirationalMorphism f) {Q : Mori.PrimeDivisor Z}
    (hQ : ¬ IsExceptionalPrimeDivisor sX f Q) :
    ∃ P : Mori.PrimeDivisor X, f Q.genericPoint = P.genericPoint := by
  var_inst hX sX
  obtain ⟨n, hn⟩ := Helpers_lem_bqp_exceptional_contracted.exists_nat_topologicalKrullDim sX
  obtain ⟨P, hP, -⟩ := exists_primeDivisor_of_not_isExceptionalPrimeDivisor hX hn f hZ hf hQ
  exact ⟨P, hP⟩

/-- A prime divisor over a prime divisor is not exceptional. -/
private theorem not_isExceptional_of_map_eq {X Z : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    (hX : IsNormalVariety ℂ sX) {f : Z ⟶ X} (hZ : IsNormalVariety ℂ (f ≫ sX)) [IsProper f]
    (hf : IsBirationalMorphism f) {Q : Mori.PrimeDivisor Z} {P : Mori.PrimeDivisor X}
    (h : f Q.genericPoint = P.genericPoint) : ¬ IsExceptionalPrimeDivisor sX f Q := by
  var_inst hX sX
  rw [Helpers_lem_bqp_exceptional_contracted.isExceptionalPrimeDivisor_iff_two_le_coheight hX hZ
    hf Q, h, P.coheight_genericPoint]
  norm_num

/-- Every prime divisor of the target has a prime divisor lying over it. -/
private theorem exists_map_eq {X Z : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    (hX : IsNormalVariety ℂ sX) {f : Z ⟶ X} (hZ : IsNormalVariety ℂ (f ≫ sX)) [IsProper f]
    (hf : IsBirationalMorphism f) (P : Mori.PrimeDivisor X) :
    ∃ Q : Mori.PrimeDivisor Z, f Q.genericPoint = P.genericPoint := by
  var_inst hX sX
  var_inst hZ (f ≫ sX)
  obtain ⟨E, hE, -, -⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{0, 0} hX hZ hf P
  exact ⟨E, hE⟩

/-- A prime divisor lying over a prime divisor is a strict transform. -/
private theorem coeff_birationalInverseTransform_of_map_eq {X Z : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} (hX : IsNormalVariety ℂ sX) {f : Z ⟶ X}
    (hZ : IsNormalVariety ℂ (f ≫ sX)) [IsProper f] (hf : IsBirationalMorphism f)
    {Q : Mori.PrimeDivisor Z} {P : Mori.PrimeDivisor X}
    (h : f Q.genericPoint = P.genericPoint) {R : Type*} [AddCommMonoid R]
    (D : DivisorWithCoeffs R X) :
    (birationalInverseTransform f hf D) Q = D P := by
  var_inst hX sX
  haveI := hZ.1.toIsIntegral
  haveI := hZ.1.toIsSeparated
  haveI : IsSeparated (Z ↘ ⊤_ Scheme) := hZ.isSeparated.1
  have h1 := transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hZ.1 hf h
  refine MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq h1 (fun Q' hQ' => ?_) D
  exact AlgebraicGeometry.PrimeDivisor.genericPoint_injective
    ((map_genericPoint_eq_of_transformPrimeDivisor_inverse hf hQ').symm.trans
      (map_genericPoint_eq_of_transformPrimeDivisor_inverse hf h1))

/-- A prime divisor not lying over a prime divisor has no coefficient in a strict transform. -/
private theorem coeff_birationalInverseTransform_of_forall_ne {X Z : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} (hX : IsNormalVariety ℂ sX) {f : Z ⟶ X}
    (hZ : IsNormalVariety ℂ (f ≫ sX)) [IsProper f] (hf : IsBirationalMorphism f)
    {Q : Mori.PrimeDivisor Z} (h : ∀ P : Mori.PrimeDivisor X, f Q.genericPoint ≠ P.genericPoint)
    {R : Type*} [AddCommMonoid R] (D : DivisorWithCoeffs R X) :
    (birationalInverseTransform f hf D) Q = 0 := by
  var_inst hX sX
  haveI := hZ.1.toIsIntegral
  haveI := hZ.1.toIsSeparated
  haveI : IsSeparated (Z ↘ ⊤_ Scheme) := hZ.isSeparated.1
  refine mapPrimeDivisors_apply_eq_zero (fun P hP => h P ?_) D
  exact map_genericPoint_eq_of_transformPrimeDivisor_inverse hf hP

/-- The push-forward of divisors commutes with the change of coefficients `ℤ → ℝ`. -/
private theorem transformDivisor_toRDivisor_aux {X' Y' : Scheme.{0}} (φ : X'.RationalMap Y')
    (D : Divisor X') :
    Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor D) =
      Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ D) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D D' h h' => simp only [map_add, h, h']
  | single P r =>
    have h1 : ∀ (Z : Scheme.{0}) (Q : Mori.PrimeDivisor Z),
        Divisor.toRDivisor (Finsupp.single Q r) = Finsupp.single Q (r : ℝ) := fun Z Q => by
      rw [Divisor.toRDivisor]
      rw [DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
      exact Finsupp.mapRange_single
    rw [h1, Mori.RationalMap.transformDivisor_single, Mori.RationalMap.transformDivisor_single]
    rcases Mori.RationalMap.transformPrimeDivisor φ P with _ | Q
    · exact (map_zero Divisor.toRDivisor).symm
    · exact (h1 Y' Q).symm

/-- A prime divisor of the source of `y ∣_ U` whose image is a prime divisor of `U` gives a prime
divisor of the base. -/
private theorem exists_primeDivisor_genericPoint_eq_of_image {Xb Yt : Scheme.{0}} (U : Xb.Opens)
    (y : Yt ⟶ Xb) [IsProper y]
    (H : ∀ Q : Mori.PrimeDivisor (y ⁻¹ᵁ U).toScheme, ∃ P : Mori.PrimeDivisor U.toScheme,
      (y ∣_ U) '' Q.support = P.support)
    (Q : Mori.PrimeDivisor Yt) (hQ : y Q.genericPoint ∈ U) :
    ∃ P : Mori.PrimeDivisor Xb, P.genericPoint = y Q.genericPoint := by
  have hmem : Q.genericPoint ∈ y ⁻¹ᵁ U := hQ
  obtain ⟨Q₀, hQ₀⟩ := MMP.Threefold.Resolution.exists_primeDivisorMap_eq (y ⁻¹ᵁ U) Q hmem
  have hQ₀gen : (y ⁻¹ᵁ U).ι Q₀.genericPoint = Q.genericPoint := by
    rw [← hQ₀]; exact (OpenWeilRestriction.genericPoint_primeDivisorMap _ Q₀).symm
  obtain ⟨P₀, hP₀⟩ := H Q₀
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure,
    AlgebraicGeometry.PrimeDivisor.support_eq_closure,
    ← (y ∣_ U).isClosedMap.closure_image_eq_of_continuous (y ∣_ U).continuous,
    Set.image_singleton] at hP₀
  have hpt : (y ∣_ U) Q₀.genericPoint = P₀.genericPoint :=
    (inseparable_iff_closure_eq.mpr hP₀).eq
  refine ⟨OpenWeilRestriction.primeDivisorMap U.ι P₀,
    (OpenWeilRestriction.genericPoint_primeDivisorMap U.ι P₀).trans ?_⟩
  have h1 : U.ι ((y ∣_ U) Q₀.genericPoint) = y ((y ⁻¹ᵁ U).ι Q₀.genericPoint) := by
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
  rw [hQ₀gen] at h1
  exact (congrArg U.ι hpt).symm.trans h1

/-- On a smooth scheme every `ℝ`-divisor is a real combination of Cartier divisors. -/
private theorem isCartierCombination_of_isSmoothScheme' {Y : Scheme.{0}}
    {sY : Y ⟶ Spec (.of ℂ)} [IsLocallyNoetherian Y] [IsNormal Y] (hsm : IsSmoothScheme sY)
    (D : RDivisor Y) : IsCartierCombination D := by
  classical
  have hc := MMP.Fourfold.isCartier_of_isSmoothScheme hsm
  let e := D.support.equivFin
  refine ⟨D.support.card, fun j => D (e.symm j),
    fun j => Finsupp.single (e.symm j : Mori.PrimeDivisor Y) (1 : ℤ), fun j => hc _, ?_⟩
  rw [Equiv.sum_comp e.symm (fun p : D.support => D p • DivisorWithCoeffs.mapCoeffs
    (Int.cast : ℤ → ℝ) Int.cast_zero (Finsupp.single (p : Mori.PrimeDivisor Y) (1 : ℤ))),
    Finset.sum_coe_sort D.support (fun p => D p • DivisorWithCoeffs.mapCoeffs
    (Int.cast : ℤ → ℝ) Int.cast_zero (Finsupp.single p (1 : ℤ)))]
  conv_lhs => rw [← Finsupp.sum_single D]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [DivisorWithCoeffs.mapCoeffs, Finsupp.mapRange_single, Finsupp.smul_single]

/-- A boundary with coefficients `< 1` supported in an snc divisor of a smooth variety is klt. -/
private theorem isKawamataLogTerminal_of_isSNCDivisor {Y : Scheme.{0}} {s : Y ⟶ Spec (.of ℂ)}
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType s]
    (hY : IsNormalVariety ℂ s) (hsm : IsSmoothScheme s) {n : ℕ} {K : Divisor Y}
    (hK : K.IsCanonicalDivisor s n) {Γ : RDivisor Y} {G0 : Divisor Y}
    (hG0 : IsSNCDivisor s G0) (hG0supp : ∀ P, Γ.coeff P ≠ 0 → G0.coeff P = 1)
    (hbd : ∀ P, 0 ≤ Γ.coeff P ∧ Γ.coeff P < 1) : IsKawamataLogTerminal s n K Γ := by
  classical
  have hY1 : IsNormalVariety ℂ (𝟙 Y ≫ s) := by rw [Category.id_comp]; exact hY
  have hsm1 : IsSmoothScheme (𝟙 Y ≫ s) := by rw [Category.id_comp]; exact hsm
  have hb : IsBirationalMorphism (𝟙 Y) := isBirationalMorphism_of_isIso (𝟙 Y)
  have hcart : IsCartierCombination (Divisor.toRDivisor K + Γ) :=
    isCartierCombination_of_isSmoothScheme' hsm _
  let G' : Divisor Y := Finsupp.onFinset G0.support (fun P => if Γ.coeff P ≠ 0 then 1 else 0)
    (fun P hP => by
      rw [Finsupp.mem_support_iff]
      by_cases h : Γ.coeff P ≠ 0
      · have h1 : G0.coeff P = 1 := hG0supp P h
        rw [DivisorWithCoeffs.coeff_apply] at h1
        rw [h1]; exact one_ne_zero
      · simp [h] at hP)
  have hG'coeff : ∀ P, G'.coeff P = if Γ.coeff P ≠ 0 then 1 else 0 := fun P => rfl
  have hlog : Flips.IsLogResolution s Γ (𝟙 Y) := by
    refine ⟨⟨hY, fun P => ⟨(hbd P).1, (hbd P).2.le⟩⟩, ?_, hsm1, inferInstance, hb, G', ?_, ?_, ?_⟩
    · rw [Category.id_comp]; exact hY.1
    · intro P; rw [hG'coeff]; by_cases h : Γ.coeff P ≠ 0 <;> simp [h]
    · intro P
      have hs : (birationalInverseTransform (𝟙 Y) hb Γ).coeff P = Γ.coeff P :=
        coeff_birationalInverseTransform_of_map_eq hY hY1 hb (P := P) rfl Γ
      have hne : ¬ IsExceptionalPrimeDivisor s (𝟙 Y) P :=
        not_isExceptional_of_map_eq hY hY1 hb (P := P) rfl
      rw [hG'coeff, hs]
      by_cases h : Γ.coeff P ≠ 0 <;> simp [h, hne]
    · refine hG0.of_support_subset ?_ ?_
      · intro P; rw [hG'coeff]; by_cases h : Γ.coeff P ≠ 0 <;> simp [h]
      · exact Finsupp.support_onFinset_subset
  have hK1 : K.IsCanonicalDivisor (𝟙 Y ≫ s) n := by rw [Category.id_comp]; exact hK
  have hpush : Mori.RationalMap.transformDivisor (Scheme.Hom.toRationalMap (𝟙 Y)) K = K :=
    Finsupp.ext fun P =>
      coeff_transformDivisor_of_map_eq hY hY1 hb (P := P) (Q := P) rfl K
  have hpb : IsRCartierPullback (𝟙 Y) (Divisor.toRDivisor K + Γ) (Divisor.toRDivisor K + Γ) := by
    obtain ⟨G, hG, -⟩ := existsUnique_isRCartierPullback (𝟙 Y) hcart
    have : G = Divisor.toRDivisor K + Γ := Finsupp.ext fun E =>
      MMP.Fourfold.coeff_eq_of_isRCartierPullback E E rfl hG
    rwa [this] at hG
  exact IsLogResolution.isKawamataLogTerminal_of_forall_coeff_lt_one hlog hK hcart hK1 hpush hpb
    fun P => (hbd P).2

/-- A prime divisor of an open subscheme `g⁻¹ U` is exceptional over `U` exactly when its image
in `Y` is exceptional over `X`. -/
private theorem isExceptionalPrimeDivisor_restrict_iff {Xb Y0 : Scheme.{0}}
    {sX : Xb ⟶ Spec (.of ℂ)} (hX : IsNormalVariety ℂ sX) {g : Y0 ⟶ Xb}
    (hY : IsNormalVariety ℂ (g ≫ sX)) [IsProper g] (hgb : IsBirationalMorphism g)
    (U : Xb.Opens) [Nonempty U] (hU : IsNormalVariety ℂ (U.ι ≫ sX))
    (hV : IsNormalVariety ℂ ((g ∣_ U) ≫ U.ι ≫ sX))
    (E : Mori.PrimeDivisor (g ⁻¹ᵁ U).toScheme) :
    IsExceptionalPrimeDivisor (U.ι ≫ sX) (g ∣_ U) E ↔
      IsExceptionalPrimeDivisor sX g (OpenWeilRestriction.primeDivisorMap (g ⁻¹ᵁ U).ι E) := by
  haveI : Nonempty (g ⁻¹ᵁ U) := ⟨E.genericPoint⟩
  var_inst hX sX
  var_inst hY (g ≫ sX)
  var_inst hU (U.ι ≫ sX)
  var_inst hV ((g ∣_ U) ≫ U.ι ≫ sX)
  rw [Helpers_lem_bqp_exceptional_contracted.isExceptionalPrimeDivisor_iff_two_le_coheight hU hV
    (isBirationalMorphism_morphismRestrict hgb U) E,
    Helpers_lem_bqp_exceptional_contracted.isExceptionalPrimeDivisor_iff_two_le_coheight hX hY hgb]
  have hpt : g (Mori.PrimeDivisor.genericPoint
      (OpenWeilRestriction.primeDivisorMap (g ⁻¹ᵁ U).ι E)) =
      U.ι ((g ∣_ U) E.genericPoint) := by
    have h1 : (OpenWeilRestriction.primeDivisorMap (g ⁻¹ᵁ U).ι E).genericPoint =
        (g ⁻¹ᵁ U).ι E.genericPoint := OpenWeilRestriction.genericPoint_primeDivisorMap _ E
    refine (congrArg g h1).trans ?_
    rw [← Scheme.Hom.comp_apply, ← morphismRestrict_ι, Scheme.Hom.comp_apply]
  rw [hpt, Helpers_lem_bqp_exceptional_contracted.coheight_openι U]

/-- **The crepant boundary of a klt pair along a proper birational morphism.** The boundary
`Δ_Z` with `K_Z + Δ_Z = f^*(K + Δ)` has coefficients `< 1`, and along a prime divisor `E` lying
over a prime divisor `R` of `X` it has the coefficient of `Δ` along `R`. -/
private theorem exists_crepantBoundary_of_klt {X Z : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {n : ℕ} {K : Divisor X} {Δ : RDivisor X} (hklt : IsKawamataLogTerminal sX n K Δ)
    [IsLocallyNoetherian Z] [IsNormal Z]
    {f : Z ⟶ X} [IsProper f] (hZ : IsNormalVariety ℂ (f ≫ sX)) (hf : IsBirationalMorphism f)
    {KZ : Divisor Z} (hKZ : KZ.IsCanonicalDivisor (f ≫ sX) n)
    (hpush : Mori.RationalMap.transformDivisor f.toRationalMap KZ = K) :
    ∃ ΔZ : RDivisor Z,
      IsRCartierPullback f (Divisor.toRDivisor K + Δ) (Divisor.toRDivisor KZ + ΔZ) ∧
      (∀ E : Mori.PrimeDivisor Z, ΔZ.coeff E < 1) ∧
      ∀ (E : Mori.PrimeDivisor Z) (R : Mori.PrimeDivisor X),
        f E.genericPoint = R.genericPoint → ΔZ.coeff E = Δ.coeff R := by
  classical
  have hX : IsNormalVariety ℂ sX := hklt.1.isNormalVariety
  var_inst hZ (f ≫ sX)
  haveI : IsDominant f := hf.isDominant
  obtain ⟨G, hG, -⟩ := existsUnique_isRCartierPullback f hklt.2.2.1
  have hpb : IsRCartierPullback f (Divisor.toRDivisor K + Δ)
      (Divisor.toRDivisor KZ + (G - Divisor.toRDivisor KZ)) := by
    rwa [add_sub_cancel]
  refine ⟨G - Divisor.toRDivisor KZ, hpb, fun E =>
    hklt.coeff_lt_one_of_isRCartierPullback f hZ hf hKZ hpush hpb E, fun E R h => ?_⟩
  have hbij := hf.functionFieldMap_bijective
  have := R.isDiscreteValuationRing_localRing
  haveI : ValuationRing (X.presheaf.stalk (f E.genericPoint)) := by
    rw [h]; infer_instance
  haveI : IsIso (f.stalkMap E.genericPoint) :=
    MMP.Positivity.isIso_stalkMap_of_valuationRing f hbij _
  have h1 := MMP.Fourfold.coeff_eq_of_isRCartierPullback E R h hpb
  have h2 := coeff_transformDivisor_of_map_eq hX hZ hf h KZ
  rw [hpush] at h2
  simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor] at h1
  have h2' : (K.coeff R : ℝ) = KZ.coeff E := by
    have := congrArg (fun z : ℤ => (z : ℝ)) h2
    simpa [DivisorWithCoeffs.coeff_apply] using this
  linarith

/-- The push-forward along the restriction `g ∣_ U` of the restriction to `g⁻¹ U` of a divisor is
the restriction of the push-forward. -/
private theorem transformDivisor_restrictOpen_eq {X Z : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    (hX : IsNormalVariety ℂ sX) {g : Z ⟶ X} (hZ : IsNormalVariety ℂ (g ≫ sX)) [IsProper g]
    (hgb : IsBirationalMorphism g) (U : X.Opens) [Nonempty U] [Nonempty (g ⁻¹ᵁ U)]
    (hU : IsNormalVariety ℂ (U.ι ≫ sX)) (hV : IsNormalVariety ℂ ((g ∣_ U) ≫ U.ι ≫ sX))
    {R : Type*} [AddCommMonoid R] (D : DivisorWithCoeffs R Z) :
    Mori.RationalMap.transformDivisor (g ∣_ U).toRationalMap
        (DivisorWithCoeffs.restrictOpen (g ⁻¹ᵁ U) D) =
      DivisorWithCoeffs.restrictOpen U (Mori.RationalMap.transformDivisor g.toRationalMap D) := by
  var_inst hX sX
  var_inst hZ (g ≫ sX)
  var_inst hU (U.ι ≫ sX)
  var_inst hV ((g ∣_ U) ≫ U.ι ≫ sX)
  refine Finsupp.ext fun P' => ?_
  obtain ⟨Q', hQ'⟩ := exists_map_eq hU hV (isBirationalMorphism_morphismRestrict hgb U) P'
  rw [coeff_transformDivisor_of_map_eq hU hV (isBirationalMorphism_morphismRestrict hgb U) hQ']
  change _ = (DivisorWithCoeffs.restrictOpen U _).coeff P'
  rw [DivisorWithCoeffs.coeff_restrictOpen]
  change (DivisorWithCoeffs.restrictOpen (g ⁻¹ᵁ U) D).coeff Q' = _
  rw [DivisorWithCoeffs.coeff_restrictOpen]
  have h1 : (OpenWeilRestriction.primeDivisorMap (g ⁻¹ᵁ U).ι Q').genericPoint =
      (g ⁻¹ᵁ U).ι Q'.genericPoint := OpenWeilRestriction.genericPoint_primeDivisorMap _ Q'
  have h2 : (OpenWeilRestriction.primeDivisorMap U.ι P').genericPoint =
      U.ι P'.genericPoint := OpenWeilRestriction.genericPoint_primeDivisorMap _ P'
  have h3 : g ((OpenWeilRestriction.primeDivisorMap (g ⁻¹ᵁ U).ι Q').genericPoint) =
      (OpenWeilRestriction.primeDivisorMap U.ι P').genericPoint := by
    refine (congrArg g h1).trans (Eq.trans ?_ h2.symm)
    rw [← Scheme.Hom.comp_apply, ← morphismRestrict_ι, Scheme.Hom.comp_apply, hQ']
  exact (coeff_transformDivisor_of_map_eq hX hZ hgb h3 D).symm

/-- A real number `0 < δ < 1` below `1 - Δ_V.coeff E` for all the prime divisors `E` of `g⁻¹ U`
lying over finitely many given prime divisors of `Y`. -/
private theorem exists_delta {Y0 X : Scheme.{0}} (g : Y0 ⟶ X) (U : X.Opens)
    (ΔV : RDivisor (g ⁻¹ᵁ U).toScheme) (hlt : ∀ E, ΔV.coeff E < 1)
    (s : Finset (Mori.PrimeDivisor Y0)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ Q ∈ s, ∀ E : Mori.PrimeDivisor (g ⁻¹ᵁ U).toScheme,
      OpenWeilRestriction.primeDivisorMap (g ⁻¹ᵁ U).ι E = Q → δ < 1 - ΔV.coeff E := by
  classical
  let aQ : Mori.PrimeDivisor Y0 → ℝ := fun Q =>
    if h : ∃ E, OpenWeilRestriction.primeDivisorMap (g ⁻¹ᵁ U).ι E = Q then
      1 - ΔV.coeff h.choose
    else 1
  have haQ : ∀ (Q : Mori.PrimeDivisor Y0) (E : Mori.PrimeDivisor (g ⁻¹ᵁ U).toScheme),
      OpenWeilRestriction.primeDivisorMap (g ⁻¹ᵁ U).ι E = Q → aQ Q = 1 - ΔV.coeff E := by
    intro Q E hE
    have h : ∃ E, OpenWeilRestriction.primeDivisorMap (g ⁻¹ᵁ U).ι E = Q := ⟨E, hE⟩
    simp only [aQ, dif_pos h]
    have hEE := OpenWeilRestriction.primeDivisorMap_injective (g ⁻¹ᵁ U).ι (h.choose_spec.trans hE.symm)
    exact congrArg (fun E' => 1 - ΔV.coeff E') hEE
  have haQ_pos : ∀ Q, 0 < aQ Q := by
    intro Q
    by_cases h : ∃ E, OpenWeilRestriction.primeDivisorMap (g ⁻¹ᵁ U).ι E = Q
    · obtain ⟨E, hE⟩ := h
      rw [haQ Q E hE]; linarith [hlt E]
    · have h1 : aQ Q = 1 := dif_neg h
      rw [h1]
      exact one_pos
  obtain ⟨δ, hδ0, hδlt⟩ := Finset.exists_between' {0} (insert 1 (s.image aQ)) (by
    simp only [Finset.mem_singleton, Finset.mem_insert, Finset.mem_image]
    rintro _ rfl _ (rfl | ⟨Q, -, rfl⟩)
    exacts [one_pos, haQ_pos Q])
  refine ⟨δ, hδ0 0 (Finset.mem_singleton_self 0), hδlt 1 (Finset.mem_insert_self 1 _),
    fun Q hQ E hE => ?_⟩
  rw [← haQ Q E hE]
  exact hδlt _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem aQ hQ))

/-- A prime divisor with coefficient `1` in an integral divisor lies in its support. -/
private theorem mem_support_of_coeff_eq_one {Y : Scheme.{0}} {G : Divisor Y}
    {Q : Mori.PrimeDivisor Y} (h : G.coeff Q = 1) : Q ∈ G.support := by
  rw [Finsupp.mem_support_iff]
  rw [DivisorWithCoeffs.coeff_apply] at h
  rw [h]
  exact one_ne_zero

/-- If the restriction `Δ_V` of a crepant boundary has coefficients `< 1` and every component of
`Δ̄` meets `U`, then `Δ̄` has coefficients `< 1`. -/
private theorem coeff_lt_one_of_forall_map_eq {X Z : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    {g : Z ⟶ X} [IsProper g] (U : X.Opens) (hUv : IsNormalVariety ℂ (U.ι ≫ sX))
    (hVv : IsNormalVariety ℂ ((g ∣_ U) ≫ U.ι ≫ sX)) (hgUb : IsBirationalMorphism (g ∣_ U))
    (Δbar : RDivisor X) (hΔU : ∀ P : Mori.PrimeDivisor X, Δbar.coeff P ≠ 0 → P.genericPoint ∈ U)
    (ΔV : RDivisor (g ⁻¹ᵁ U).toScheme) (hlt1 : ∀ E, ΔV.coeff E < 1)
    (hcoeffV : ∀ (E : Mori.PrimeDivisor (g ⁻¹ᵁ U).toScheme) (R : Mori.PrimeDivisor U.toScheme),
      (g ∣_ U) E.genericPoint = R.genericPoint →
        ΔV.coeff E = (Δbar.restrictOpen U).coeff R) :
    ∀ R : Mori.PrimeDivisor X, Δbar.coeff R < 1 := by
  var_inst hUv (U.ι ≫ sX)
  var_inst hVv ((g ∣_ U) ≫ U.ι ≫ sX)
  intro R
  by_cases hz : Δbar.coeff R = 0
  · rw [hz]
    exact one_pos
  · obtain ⟨RU, hRU'⟩ := MMP.Threefold.Resolution.exists_primeDivisorMap_eq U R (hΔU R hz)
    obtain ⟨E, hE⟩ := exists_map_eq hUv hVv hgUb RU
    have h2 : (Δbar.restrictOpen U).coeff RU = Δbar.coeff R := by
      rw [DivisorWithCoeffs.coeff_restrictOpen, hRU']
    rw [← h2, ← hcoeffV E RU hE]
    exact hlt1 E

open Classical in
/-- The boundary `Γ₀ = g⁻¹_* Δ̄ + (1 - δ) ∑ P_i`, with `P_i` the `g`-exceptional prime divisors
meeting `g⁻¹ U`, is supported in the snc divisor `G0` and has coefficients in `[0, 1)`. -/
private theorem exists_boundary_exceptional_add_strictTransform {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} (hX : IsNormalVariety ℂ sX) {g : Y ⟶ X}
    (hY : IsNormalVariety ℂ (g ≫ sX)) [IsProper g] (hgb : IsBirationalMorphism g)
    (U : X.Opens) (Δbar : RDivisor X) (hbd : IsBoundary Δbar)
    (hΔlt : ∀ R : Mori.PrimeDivisor X, Δbar.coeff R < 1) (G0 : Divisor Y)
    (hGiff : ∀ P : Mori.PrimeDivisor Y, G0.coeff P = 1 ↔
      (birationalInverseTransform g hgb Δbar).coeff P ≠ 0 ∨ IsExceptionalPrimeDivisor sX g P)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ Γ0 : RDivisor Y, (∀ Q, Γ0.coeff Q ≠ 0 → G0.coeff Q = 1) ∧
      (∀ Q, 0 ≤ Γ0.coeff Q ∧ Γ0.coeff Q < 1) ∧
      ∀ Q : Mori.PrimeDivisor Y, Γ0.coeff Q =
        if IsExceptionalPrimeDivisor sX g Q ∧ Q.genericPoint ∈ g ⁻¹ᵁ U then 1 - δ
        else (birationalInverseTransform g hgb Δbar).coeff Q := by
  let fΓ : Mori.PrimeDivisor Y → ℝ := fun Q =>
    if IsExceptionalPrimeDivisor sX g Q ∧ Q.genericPoint ∈ g ⁻¹ᵁ U then 1 - δ
    else (birationalInverseTransform g hgb Δbar).coeff Q
  have hG0one : ∀ Q, fΓ Q ≠ 0 → G0.coeff Q = 1 := by
    intro Q hQ
    by_cases h : IsExceptionalPrimeDivisor sX g Q ∧ Q.genericPoint ∈ g ⁻¹ᵁ U
    · exact (hGiff Q).2 (Or.inr h.1)
    · refine (hGiff Q).2 (Or.inl ?_)
      simpa only [fΓ, if_neg h] using hQ
  let Γ0 : RDivisor Y := Finsupp.onFinset G0.support fΓ fun Q hQ =>
    mem_support_of_coeff_eq_one (hG0one Q hQ)
  have hΓcoeff : ∀ Q, Γ0.coeff Q = fΓ Q := fun Q => rfl
  refine ⟨Γ0, fun Q hQ => hG0one Q (by rwa [← hΓcoeff]), fun Q => ?_, hΓcoeff⟩
  rw [hΓcoeff]
  by_cases hQ : IsExceptionalPrimeDivisor sX g Q ∧ Q.genericPoint ∈ g ⁻¹ᵁ U
  · simp only [fΓ, if_pos hQ]
    constructor <;> linarith
  · simp only [fΓ, if_neg hQ]
    by_cases hex : ∃ R : Mori.PrimeDivisor X, g Q.genericPoint = R.genericPoint
    · obtain ⟨R, hR⟩ := hex
      have hs : (birationalInverseTransform g hgb Δbar).coeff Q = Δbar.coeff R :=
        coeff_birationalInverseTransform_of_map_eq hX hY hgb hR Δbar
      rw [hs]
      exact ⟨(hbd R).1, hΔlt R⟩
    · push Not at hex
      have hs : (birationalInverseTransform g hgb Δbar).coeff Q = 0 :=
        coeff_birationalInverseTransform_of_forall_ne hX hY hgb hex Δbar
      rw [hs]
      exact ⟨le_rfl, one_pos⟩

open Classical in
/-- On `g⁻¹ U`, the divisor `Γ₀|_{g⁻¹ U} - Δ_V` has positive coefficient along the prime divisors
exceptional over `U` and vanishes along the others. -/
private theorem coeff_restrictOpen_sub_eq_of_isExceptional {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} (hX : IsNormalVariety ℂ sX) {g : Y ⟶ X}
    (hY : IsNormalVariety ℂ (g ≫ sX)) [IsProper g] (hgb : IsBirationalMorphism g)
    (U : X.Opens) [Nonempty U] [Nonempty (g ⁻¹ᵁ U)] (hU : IsNormalVariety ℂ (U.ι ≫ sX))
    (hV : IsNormalVariety ℂ ((g ∣_ U) ≫ U.ι ≫ sX)) (Δbar : RDivisor X)
    (ΔV : RDivisor (g ⁻¹ᵁ U).toScheme)
    (hcoeffV : ∀ (E : Mori.PrimeDivisor (g ⁻¹ᵁ U).toScheme) (R : Mori.PrimeDivisor U.toScheme),
      (g ∣_ U) E.genericPoint = R.genericPoint → ΔV.coeff E = (Δbar.restrictOpen U).coeff R)
    (G0 : Divisor Y)
    (hGiff : ∀ P : Mori.PrimeDivisor Y, G0.coeff P = 1 ↔
      (birationalInverseTransform g hgb Δbar).coeff P ≠ 0 ∨ IsExceptionalPrimeDivisor sX g P)
    {δ : ℝ}
    (hδlt : ∀ Q ∈ G0.support, ∀ E : Mori.PrimeDivisor (g ⁻¹ᵁ U).toScheme,
      OpenWeilRestriction.primeDivisorMap (g ⁻¹ᵁ U).ι E = Q → δ < 1 - ΔV.coeff E)
    (Γ0 : RDivisor Y)
    (hΓcoeff : ∀ Q : Mori.PrimeDivisor Y, Γ0.coeff Q =
      if IsExceptionalPrimeDivisor sX g Q ∧ Q.genericPoint ∈ g ⁻¹ᵁ U then 1 - δ
      else (birationalInverseTransform g hgb Δbar).coeff Q)
    (E : Mori.PrimeDivisor (g ⁻¹ᵁ U).toScheme) :
    (IsExceptionalPrimeDivisor (U.ι ≫ sX) (g ∣_ U) E →
      0 < (DivisorWithCoeffs.restrictOpen (g ⁻¹ᵁ U) Γ0 - ΔV).coeff E) ∧
    (¬ IsExceptionalPrimeDivisor (U.ι ≫ sX) (g ∣_ U) E →
      (DivisorWithCoeffs.restrictOpen (g ⁻¹ᵁ U) Γ0 - ΔV).coeff E = 0) := by
  var_inst hX sX
  var_inst hY (g ≫ sX)
  have hgUb := isBirationalMorphism_morphismRestrict hgb U
  var_inst hU (U.ι ≫ sX)
  var_inst hV ((g ∣_ U) ≫ U.ι ≫ sX)
  have hFE : (DivisorWithCoeffs.restrictOpen (g ⁻¹ᵁ U) Γ0 - ΔV).coeff E =
      Γ0.coeff (OpenWeilRestriction.primeDivisorMap (g ⁻¹ᵁ U).ι E) - ΔV.coeff E := by
    simp only [DivisorWithCoeffs.coeff_sub, DivisorWithCoeffs.coeff_restrictOpen]
  have hiff := isExceptionalPrimeDivisor_restrict_iff hX hY hgb U hU hV E
  have hgenV : (OpenWeilRestriction.primeDivisorMap (g ⁻¹ᵁ U).ι E).genericPoint =
      (g ⁻¹ᵁ U).ι E.genericPoint := OpenWeilRestriction.genericPoint_primeDivisorMap _ E
  set Q := OpenWeilRestriction.primeDivisorMap (g ⁻¹ᵁ U).ι E with hQ
  refine ⟨fun hE => ?_, fun hE => ?_⟩
  · have hexcQ := hiff.1 hE
    have hmem : Q.genericPoint ∈ g ⁻¹ᵁ U := by
      rw [hgenV]
      change (g ⁻¹ᵁ U).ι E.genericPoint ∈ ((g ⁻¹ᵁ U : Y.Opens) : Set Y)
      rw [← Scheme.Opens.range_ι]
      exact Set.mem_range_self _
    have h1 : Γ0.coeff Q = 1 - δ := (hΓcoeff Q).trans (if_pos ⟨hexcQ, hmem⟩)
    have h2 := hδlt Q (mem_support_of_coeff_eq_one ((hGiff Q).2 (Or.inr hexcQ))) E hQ.symm
    rw [hFE, h1]
    linarith
  · obtain ⟨R, hR⟩ := exists_map_eq_of_not_isExceptional hU hV hgUb hE
    have hnP : ¬ (IsExceptionalPrimeDivisor sX g Q ∧ Q.genericPoint ∈ g ⁻¹ᵁ U) := fun h =>
      hE (hiff.2 h.1)
    have hcomm : ∀ x : (g ⁻¹ᵁ U).toScheme, g ((g ⁻¹ᵁ U).ι x) = U.ι ((g ∣_ U) x) := fun x => by
      rw [← Scheme.Hom.comp_apply, ← morphismRestrict_ι, Scheme.Hom.comp_apply]
    have hgQ : g Q.genericPoint = (OpenWeilRestriction.primeDivisorMap U.ι R).genericPoint := by
      have h2 : (OpenWeilRestriction.primeDivisorMap U.ι R).genericPoint = U.ι R.genericPoint :=
        OpenWeilRestriction.genericPoint_primeDivisorMap _ R
      rw [hgenV, h2, hcomm, hR]
    have h3 := (hΓcoeff Q).trans (if_neg hnP)
    have h4 := coeff_birationalInverseTransform_of_map_eq hX hY hgb hgQ Δbar
    have h5 := hcoeffV E R hR
    rw [DivisorWithCoeffs.coeff_restrictOpen] at h5
    rw [hFE, h3]
    change (birationalInverseTransform g hgb Δbar) Q - _ = 0
    rw [h4, h5]
    exact sub_self _

/-- Given a log resolution `g` of `(X̄, Δ̄)` with snc divisor `G0`, the boundary
`Γ₀ = g⁻¹_* Δ̄ + (1 - δ) ∑ P_i` is klt and its restriction over `U` is `g^*(K_U + Δ̄|_U)` plus an
effective divisor supported exactly on the divisors exceptional over `U`. -/
private theorem exists_kltBoundary_of_logResolution {n : ℕ}
    {Xbar : Scheme.{0}} {sXbar : Xbar ⟶ Spec (.of ℂ)} [IsIntegral Xbar] [IsLocallyNoetherian Xbar]
    [IsNormal Xbar] [CompactSpace Xbar] [LocallyOfFiniteType sXbar]
    (hXn : IsNormalVariety ℂ sXbar)
    {Y0 : Scheme.{0}} [IsIntegral Y0] [IsLocallyNoetherian Y0] [IsNormal Y0] [CompactSpace Y0]
    {g : Y0 ⟶ Xbar} [LocallyOfFiniteType (g ≫ sXbar)] [IsProper g]
    (hY0 : IsNormalVariety ℂ (g ≫ sXbar)) (hsm : IsSmoothScheme (g ≫ sXbar))
    (hgb : IsBirationalMorphism g) (U : Xbar.Opens) [Nonempty U] [CompactSpace U]
    [Nonempty (g ⁻¹ᵁ U)] (hUv : IsNormalVariety ℂ (U.ι ≫ sXbar))
    (hVv : IsNormalVariety ℂ ((g ∣_ U) ≫ U.ι ≫ sXbar)) (K : Divisor Xbar) (Δbar : RDivisor Xbar)
    (hΔU : ∀ P : Mori.PrimeDivisor Xbar, Δbar.coeff P ≠ 0 → P.genericPoint ∈ U)
    (hklt : IsKawamataLogTerminal (U.ι ≫ sXbar) n (K.restrictOpen U) (Δbar.restrictOpen U))
    (hbd : IsBoundary Δbar) (G0 : Divisor Y0)
    (hGiff : ∀ P : Mori.PrimeDivisor Y0, G0.coeff P = 1 ↔
      (birationalInverseTransform g hgb Δbar).coeff P ≠ 0 ∨ IsExceptionalPrimeDivisor sXbar g P)
    (hG0snc : IsSNCDivisor (g ≫ sXbar) G0) {KY0 : Divisor Y0}
    (hKYc : KY0.IsCanonicalDivisor (g ≫ sXbar) n)
    (hKVc : Divisor.IsCanonicalDivisor ((g ∣_ U) ≫ U.ι ≫ sXbar) n (KY0.restrictOpen (g ⁻¹ᵁ U)))
    (hKVpush : Mori.RationalMap.transformDivisor (g ∣_ U).toRationalMap
      (KY0.restrictOpen (g ⁻¹ᵁ U)) = K.restrictOpen U) :
    ∃ (Γ0 : RDivisor Y0) (G F : RDivisor (g ⁻¹ᵁ U).toScheme),
      IsKawamataLogTerminal (g ≫ sXbar) n KY0 Γ0 ∧
      (∀ Q : Mori.PrimeDivisor Y0,
        ¬ (IsExceptionalPrimeDivisor sXbar g Q ∧ Q.genericPoint ∈ g ⁻¹ᵁ U) →
          Γ0.coeff Q = (birationalInverseTransform g hgb Δbar).coeff Q) ∧
      IsRCartierPullback (g ∣_ U)
        (Divisor.toRDivisor (K.restrictOpen U) + Δbar.restrictOpen U) G ∧
      DivisorWithCoeffs.restrictOpen (g ⁻¹ᵁ U) (Divisor.toRDivisor KY0 + Γ0) = G + F ∧
      0 ≤ F ∧
      ∀ P : Mori.PrimeDivisor (g ⁻¹ᵁ U).toScheme,
        F.coeff P ≠ 0 ↔ IsExceptionalPrimeDivisor (U.ι ≫ sXbar) (g ∣_ U) P := by
  classical
  var_inst hXn sXbar
  var_inst hY0 (g ≫ sXbar)
  have hgUb := isBirationalMorphism_morphismRestrict hgb U
  var_inst hUv (U.ι ≫ sXbar)
  var_inst hVv ((g ∣_ U) ≫ U.ι ≫ sXbar)
  obtain ⟨ΔV, hpbV, hlt1, hcoeffV⟩ :=
    exists_crepantBoundary_of_klt hklt hVv hgUb hKVc hKVpush
  obtain ⟨δ, hδ0, hδ1, hδlt⟩ := exists_delta g U ΔV hlt1 G0.support
  have hΔlt := coeff_lt_one_of_forall_map_eq U hUv hVv hgUb Δbar hΔU ΔV hlt1 hcoeffV
  obtain ⟨Γ0, hG0Γ, hΓbd, hΓcoeff⟩ :=
    exists_boundary_exceptional_add_strictTransform hXn hY0 hgb U Δbar hbd hΔlt G0 hGiff hδ0 hδ1
  have hA := fun E => coeff_restrictOpen_sub_eq_of_isExceptional hXn hY0 hgb U hUv hVv Δbar ΔV
    hcoeffV G0 hGiff hδlt Γ0 hΓcoeff E
  refine ⟨Γ0, Divisor.toRDivisor (DivisorWithCoeffs.restrictOpen (g ⁻¹ᵁ U) KY0) + ΔV,
    DivisorWithCoeffs.restrictOpen (g ⁻¹ᵁ U) Γ0 - ΔV,
    isKawamataLogTerminal_of_isSNCDivisor hY0 hsm hKYc hG0snc hG0Γ hΓbd,
    fun Q h => (hΓcoeff Q).trans (if_neg h), hpbV, ?_, ?_, ?_⟩
  · refine Finsupp.ext fun E => ?_
    change (DivisorWithCoeffs.restrictOpen (g ⁻¹ᵁ U) (Divisor.toRDivisor KY0 + Γ0)).coeff E =
      (Divisor.toRDivisor (DivisorWithCoeffs.restrictOpen (g ⁻¹ᵁ U) KY0) + ΔV +
        (DivisorWithCoeffs.restrictOpen (g ⁻¹ᵁ U) Γ0 - ΔV)).coeff E
    simp only [DivisorWithCoeffs.coeff_restrictOpen, DivisorWithCoeffs.coeff_add,
      DivisorWithCoeffs.coeff_sub, Divisor.coeff_toRDivisor]
    ring
  · intro E
    by_cases hE : IsExceptionalPrimeDivisor (U.ι ≫ sXbar) (g ∣_ U) E
    · exact ((hA E).1 hE).le
    · exact ((hA E).2 hE).ge
  · exact fun E => ⟨not_imp_comm.1 (hA E).2, fun hE => ((hA E).1 hE).ne'⟩

/-- **The resolution step.** A log resolution `g` of `(X̄, Δ̄)`, with the klt boundary
`Γ = g⁻¹_* Δ̄ + (1 - δ) ∑ P_i`, `P_i` the `g`-exceptional prime divisors meeting `g⁻¹ U`, whose
restriction over `U` is `g^*(K_U + Δ̄|_U)` plus an effective divisor supported exactly on the
divisors exceptional over `U`. -/
private theorem exists_resolution_data {n : ℕ}
    {Xbar : Scheme.{0}} (sXbar : Xbar ⟶ Spec (.of ℂ)) [IsIntegral Xbar] [IsLocallyNoetherian Xbar]
    [IsNormal Xbar] [CompactSpace Xbar] [LocallyOfFiniteType sXbar]
    (hXbar : Mori.IsProjectiveVariety ℂ sXbar)
    (U : Xbar.Opens) [Nonempty U] [CompactSpace U] (K : Divisor Xbar)
    (hK : K.IsCanonicalDivisor sXbar n) (Δbar : RDivisor Xbar)
    (hΔU : ∀ P : Mori.PrimeDivisor Xbar, Δbar.coeff P ≠ 0 → P.genericPoint ∈ U)
    (hklt : IsKawamataLogTerminal (U.ι ≫ sXbar) n (K.restrictOpen U) (Δbar.restrictOpen U)) :
    ∃ (Y0 : Scheme.{0}) (_ : IsIntegral Y0) (_ : IsLocallyNoetherian Y0) (_ : IsNormal Y0)
      (_ : CompactSpace Y0) (g : Y0 ⟶ Xbar) (_ : LocallyOfFiniteType (g ≫ sXbar))
      (_ : IsGrothendieckProjective g) (hgb : IsBirationalMorphism g)
      (KY0 : Divisor Y0) (Γ0 : RDivisor Y0) (G F : RDivisor (g ⁻¹ᵁ U).toScheme),
      Mori.RationalMap.transformDivisor g.toRationalMap KY0 = K ∧
      IsKawamataLogTerminal (g ≫ sXbar) n KY0 Γ0 ∧
      (∀ Q : Mori.PrimeDivisor Y0,
        ¬ (IsExceptionalPrimeDivisor sXbar g Q ∧ Q.genericPoint ∈ g ⁻¹ᵁ U) →
          Γ0.coeff Q = (birationalInverseTransform g hgb Δbar).coeff Q) ∧
      IsRCartierPullback (g ∣_ U)
        (Divisor.toRDivisor (K.restrictOpen U) + Δbar.restrictOpen U) G ∧
      DivisorWithCoeffs.restrictOpen (g ⁻¹ᵁ U) (Divisor.toRDivisor KY0 + Γ0) = G + F ∧
      0 ≤ F ∧
      ∀ P : Mori.PrimeDivisor (g ⁻¹ᵁ U).toScheme,
        F.coeff P ≠ 0 ↔ IsExceptionalPrimeDivisor (U.ι ≫ sXbar) (g ∣_ U) P := by
  classical
  have hXn : IsNormalVariety ℂ sXbar :=
    ⟨((Mori.isProjectiveVariety_iff ℂ sXbar).1 hXbar).1, inferInstance⟩
  have hlvU := hklt.1
  have hbd : IsBoundary Δbar := by
    intro P
    by_cases h : Δbar.coeff P = 0
    · rw [h]; exact ⟨le_rfl, zero_le_one⟩
    · obtain ⟨PU, hPU⟩ := MMP.Threefold.Resolution.exists_primeDivisorMap_eq U P (hΔU P h)
      have := hlvU.isBoundary PU
      rwa [DivisorWithCoeffs.coeff_restrictOpen, hPU] at this
  obtain ⟨Y0, g, hres, hproj⟩ :=
    Flips.exists_isLogResolution_isProjectiveMorphism sXbar hXn Δbar hbd
  obtain ⟨-, hYvar, hsm, hprop, hgb, G0, hG01, hGiff, hG0snc⟩ := hres
  haveI : IsIntegral Y0 := hYvar.toIsIntegral
  haveI : LocallyOfFiniteType (g ≫ sXbar) := hYvar.toLocallyOfFiniteType
  haveI : QuasiCompact (g ≫ sXbar) := hYvar.toQuasiCompact
  haveI : CompactSpace Y0 := QuasiCompact.compactSpace_of_compactSpace (g ≫ sXbar)
  haveI : IsLocallyNoetherian Y0 := LocallyOfFiniteType.isLocallyNoetherian (g ≫ sXbar)
  have hN : IsNormal Y0 :=
    isNormal_of_isRegular Y0 (MMP.Threefold.Resolution.isRegular_of_isSmoothScheme hsm)
  haveI := hN
  have hY0 : IsNormalVariety ℂ (g ≫ sXbar) := ⟨hYvar, hN⟩
  haveI : IsProper g := hprop
  haveI : IsDominant g := hgb.isDominant
  obtain ⟨ω, hω0, hω⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hXn hK
  have hKω : divisorOfForm ω = K := Finsupp.ext hω
  have hKc : (divisorOfForm ω).IsCanonicalDivisor sXbar n := hKω ▸ hK
  obtain ⟨hKYc, hKYpush⟩ :=
    Helpers_lem_bcv_add_divisor_avoiding_centres_same.isCanonicalDivisor_divisorOfForm_pullback_and_transformDivisor_eq
      hXn hω0 hKc g hY0 hgb
  set KY0 : Divisor Y0 := divisorOfForm (pullbackRationalPluriForms sXbar g ω) with hKY0def
  have hKY0 : Mori.RationalMap.transformDivisor g.toRationalMap KY0 = K := hKYpush.trans hKω
  have hsurj : Function.Surjective g := by
    have h1 : Set.range g = Set.univ :=
      (g.isClosedMap.isClosed_range.closure_eq).symm.trans
        (DenseRange.closure_range (IsDominant.denseRange (f := g)))
    exact Set.range_eq_univ.mp h1
  obtain ⟨x0⟩ := (inferInstance : Nonempty U)
  obtain ⟨z0, hz0⟩ := hsurj x0.1
  haveI : Nonempty (g ⁻¹ᵁ U) := ⟨⟨z0, by change g z0 ∈ U; rw [hz0]; exact x0.2⟩⟩
  have hUv : IsNormalVariety ℂ (U.ι ≫ sXbar) := hXn.restrictOpen U
  have hVv : IsNormalVariety ℂ ((g ∣_ U) ≫ U.ι ≫ sXbar) := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
    exact hY0.restrictOpen (g ⁻¹ᵁ U)
  have hgUb := isBirationalMorphism_morphismRestrict hgb U
  have hKVc : Divisor.IsCanonicalDivisor ((g ∣_ U) ≫ U.ι ≫ sXbar) n
      (KY0.restrictOpen (g ⁻¹ᵁ U)) := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
    exact hKYc.restrictOpen hY0 _
  have hKVpush := transformDivisor_restrictOpen_eq hXn hY0 hgb U hUv hVv KY0
  rw [hKY0] at hKVpush
  obtain ⟨Γ0, G, F, hklt0, hΓstrict, hpb, hFeq, hF0, hFsupp⟩ :=
    exists_kltBoundary_of_logResolution hXn hY0 hsm hgb U hUv hVv K Δbar hΔU hklt hbd G0 hGiff
      hG0snc hKYc hKVc hKVpush
  exact ⟨Y0, inferInstance, inferInstance, inferInstance, inferInstance, g, inferInstance,
    hproj.isProjective, hgb, KY0, Γ0, G, F, hKY0, hklt0, hΓstrict, hpb, hFeq, hF0, hFsupp⟩

/-- **The model step.** Given a resolution `g : Y₀ ⟶ X̄` with the klt boundary `Γ` whose
restriction over `U` is crepant up to an effective divisor supported on the exceptional divisors,
the existence of log terminal models in dimension `n` gives the required model. -/
private theorem exists_model_of_data {n : ℕ} (hC : ExistenceOfLogTerminalModels n)
    {Xbar : Scheme.{0}} (sXbar : Xbar ⟶ Spec (.of ℂ)) [IsIntegral Xbar] [IsLocallyNoetherian Xbar]
    [IsNormal Xbar] [CompactSpace Xbar] [LocallyOfFiniteType sXbar]
    (hXbar : Mori.IsProjectiveVariety ℂ sXbar)
    (U : Xbar.Opens) [Nonempty U] (K : Divisor Xbar) (Δbar : RDivisor Xbar)
    (hΔ : IsLogPair (U.ι ≫ sXbar) (Δbar.restrictOpen U))
    {Y0 : Scheme.{0}} [IsIntegral Y0] [IsLocallyNoetherian Y0] [IsNormal Y0] [CompactSpace Y0]
    (g : Y0 ⟶ Xbar) [LocallyOfFiniteType (g ≫ sXbar)]
    (hgp : IsGrothendieckProjective g) (hgb : IsBirationalMorphism g)
    (KY0 : Divisor Y0) (Γ0 : RDivisor Y0)
    (hKY0 : Mori.RationalMap.transformDivisor g.toRationalMap KY0 = K)
    (hkltY : IsKawamataLogTerminal (g ≫ sXbar) n KY0 Γ0)
    (hΓ0 : ∀ Q : Mori.PrimeDivisor Y0,
      ¬ (IsExceptionalPrimeDivisor sXbar g Q ∧ Q.genericPoint ∈ g ⁻¹ᵁ U) →
        Γ0.coeff Q = (birationalInverseTransform g hgb Δbar).coeff Q)
    {G F : RDivisor (g ⁻¹ᵁ U).toScheme}
    (hG : IsRCartierPullback (g ∣_ U)
      (Divisor.toRDivisor (K.restrictOpen U) + Δbar.restrictOpen U) G)
    (hF : DivisorWithCoeffs.restrictOpen (g ⁻¹ᵁ U) (Divisor.toRDivisor KY0 + Γ0) = G + F)
    (hF0 : 0 ≤ F)
    (hFsupp : ∀ P : Mori.PrimeDivisor (g ⁻¹ᵁ U).toScheme,
      F.coeff P ≠ 0 ↔ IsExceptionalPrimeDivisor (U.ι ≫ sXbar) (g ∣_ U) P) :
    ∃ (Y : Scheme.{0}) (_ : IsIntegral Y) (_ : IsLocallyNoetherian Y) (_ : IsNormal Y)
      (_ : CompactSpace Y) (sY : Y ⟶ Spec (.of ℂ)) (_ : LocallyOfFiniteType sY) (y : Y ⟶ Xbar),
      y ≫ sXbar = sY ∧ Mori.IsProjectiveVariety ℂ sY ∧ Fourfold.IsQFactorial sY ∧
      IsGrothendieckProjective y ∧ ∃ hy : IsBirationalMorphism y,
      ∃ (KY : Divisor Y) (Γ : RDivisor Y),
        Mori.RationalMap.transformDivisor y.toRationalMap KY = K ∧
        IsKawamataLogTerminal sY n KY Γ ∧
        IsRelativelyNef ℂ sY y (Divisor.toRDivisor KY + Γ) ∧
        Γ = birationalInverseTransform y hy Δbar ∧
        (∀ Q : Mori.PrimeDivisor Y, y Q.genericPoint ∈ U →
          ∃ P : Mori.PrimeDivisor Xbar, P.genericPoint = y Q.genericPoint) ∧
        IsRCartierPullback (y ∣_ U)
          (Divisor.toRDivisor (K.restrictOpen U) + Δbar.restrictOpen U)
          ((Divisor.toRDivisor KY + Γ).restrictOpen (y ⁻¹ᵁ U)) := by
  classical
  have hXn : IsNormalVariety ℂ sXbar :=
    ⟨((Mori.isProjectiveVariety_iff ℂ sXbar).1 hXbar).1, inferInstance⟩
  have hXq : Mori.IsQuasiProjectiveVariety ℂ sXbar :=
    IsProjectiveVariety.isQuasiProjectiveVariety ℂ sXbar
  have hXproj : IsGrothendieckProjective sXbar :=
    (isProjective_iff_isProjectiveMorphism_of_isAffine sXbar).2 hXbar.isProjective
  have hY0 : IsNormalVariety ℂ (g ≫ sXbar) := hkltY.1.isNormalVariety
  haveI : IsProper g := hgp.isProper
  haveI : IsSeparated (Xbar ↘ ⊤_ Scheme) := hXn.isSeparated.1
  have hbig : Γ0.IsBigOver g :=
    RDivisor.isBigOver_of_isBirationalMorphism (sX := sXbar) hgp hgb Γ0
  obtain ⟨D, hD0, hDeq⟩ :=
    RDivisor.exists_nonneg_rLinearlyEquivalentOver_of_isBirationalMorphism hXproj hY0 hgp hgb
      hkltY.2.2.1
  obtain ⟨Yt, hYtlN, hYtN, sYt, y, φ, hys, hmodel⟩ :=
    hC Xbar sXbar hXbar Y0 (g ≫ sXbar) g rfl KY0 Γ0 hkltY hbig D hD0 hDeq
  haveI := hYtlN
  haveI := hYtN
  have hYq : Mori.IsQuasiProjectiveVariety ℂ sYt := hmodel.isQuasiProjectiveVariety_target
  have hYvar : AlgebraicGeometry.IsVariety ℂ sYt := ((isQuasiProjectiveVariety_iff ℂ sYt).1 hYq).1
  haveI : IsIntegral Yt := hYvar.toIsIntegral
  haveI : LocallyOfFiniteType sYt := hYvar.toLocallyOfFiniteType
  haveI : QuasiCompact sYt := hYvar.toQuasiCompact
  haveI : CompactSpace Yt := QuasiCompact.compactSpace_of_compactSpace sYt
  have hYtv : IsNormalVariety ℂ sYt := ⟨hYvar, hYtN⟩
  have hcontr := hmodel.isNegative.isBirationalContractionOver
  have hyp : IsGrothendieckProjective y := hcontr.isGrothendieckProjective_target
  haveI : IsProper y := hyp.isProper
  have hyb : IsBirationalMorphism y :=
    Fourfold.isBirationalMorphism_of_isOver g y hgb hcontr.isBirational hcontr.isOver
  have hY' : IsNormalVariety ℂ (y ≫ sXbar) := by rw [hys]; exact hYtv
  have hnp : BCHM.RationalMap.IsNonPositive (g ≫ sXbar) sYt g y φ
      (Divisor.toRDivisor KY0 + Γ0) := by
    refine ⟨hcontr, ?_⟩
    obtain ⟨W, p, q, hres, hl, hn, pD, qD, h1, h2, h3, h4, -⟩ :=
      hmodel.isNegative.exists_commonResolution
    exact ⟨W, p, q, hres, hl, hn, pD, qD, h1, h2, h3, h4⟩
  have hlc : IsLogCanonical (g ≫ sXbar) n KY0 Γ0 :=
    (isLogCanonical_iff_logDiscrepancy (g ≫ sXbar) n KY0 Γ0).2
      ⟨hkltY.1, hkltY.2.1, hkltY.2.2.1, fun F hF b hb => (hkltY.2.2.2 F hF b hb).le⟩
  have hweak : BCHM.RationalMap.IsWeakLogCanonicalModel (g ≫ sXbar) sYt g y n KY0 Γ0 φ :=
    ⟨hlc, hYq, hnp, hmodel.isRelativelyNef⟩
  have hKconv : DivisorWithCoeffs.restrictOpen U
      (Mori.RationalMap.transformDivisor g.toRationalMap (Divisor.toRDivisor KY0)) =
      Divisor.toRDivisor (DivisorWithCoeffs.restrictOpen U K) := by
    rw [transformDivisor_toRDivisor_aux, hKY0, DivisorWithCoeffs.restrictOpen_toRDivisor]
  have hG' : IsRCartierPullback (g ∣_ U)
      (DivisorWithCoeffs.restrictOpen U
        (Mori.RationalMap.transformDivisor g.toRationalMap (Divisor.toRDivisor KY0)) +
          Δbar.restrictOpen U) G := by
    rw [hKconv]; exact hG
  have hnone : ∀ P : Mori.PrimeDivisor Y0, IsExceptionalPrimeDivisor sXbar g P →
      P.genericPoint ∈ g ⁻¹ᵁ U → Mori.RationalMap.transformPrimeDivisor φ P = none := by
    intro P hexc hmem
    haveI : Nonempty (g ⁻¹ᵁ U) := ⟨⟨P.genericPoint, hmem⟩⟩
    refine BCHM.RationalMap.IsWeakLogCanonicalModel.transformPrimeDivisor_eq_none_of_isExceptional
      hXq U rfl hgp hgb hΔ hG' hF0 hFsupp hF hweak ?_ hexc
    refine ⟨P.genericPoint, ?_, hmem⟩
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl
  have hcr := BCHM.RationalMap.IsWeakLogCanonicalModel.image_primeDivisor_and_isRCartierPullback_restrictOpen
    hXq U hgp hgb rfl hKY0 hΔ hG hF hF0 hFsupp hys hweak
  have hsurj : ∀ Q : Mori.PrimeDivisor Yt, ∃ P : Mori.PrimeDivisor Y0,
      Mori.RationalMap.transformPrimeDivisor φ P = some Q := fun Q => by
    by_contra h
    exact hcontr.not_isInverseExceptional Q (fun P hP => h ⟨P, hP⟩)
  haveI : IsDominant g := hgb.isDominant
  haveI : IsDominant y := hyb.isDominant
  haveI : IsSeparated (Yt ↘ ⊤_ Scheme) := hYtv.isSeparated.1
  haveI : IsSeparated (g ≫ sXbar) := hY0.1.toIsSeparated
  have hgy : ∀ (P : Mori.PrimeDivisor Y0) (Q : Mori.PrimeDivisor Yt),
      Mori.RationalMap.transformPrimeDivisor φ P = some Q →
        g P.genericPoint = y Q.genericPoint := fun P Q h =>
    (Fourfold.map_genericPoint_eq_and_divisorialValuation_eq g y hcontr.isBirational
      hcontr.isOver h).1
  have hcoefZ : ∀ (P : Mori.PrimeDivisor Y0) (Q : Mori.PrimeDivisor Yt),
      Mori.RationalMap.transformPrimeDivisor φ P = some Q → ∀ D : Divisor Y0,
        (Mori.RationalMap.transformDivisor φ D) Q = D P := fun P Q h D =>
    Fourfold.transformDivisor_apply_eq (g ≫ sXbar) g y hgb.functionFieldMap_bijective
      hcontr.isBirational hcontr.isOver h D
  have hcoefR : ∀ (P : Mori.PrimeDivisor Y0) (Q : Mori.PrimeDivisor Yt),
      Mori.RationalMap.transformPrimeDivisor φ P = some Q → ∀ D : RDivisor Y0,
        (Mori.RationalMap.transformDivisor φ D) Q = D P := fun P Q h D =>
    Fourfold.transformDivisor_apply_eq (g ≫ sXbar) g y hgb.functionFieldMap_bijective
      hcontr.isBirational hcontr.isOver h D
  have hKYt : Mori.RationalMap.transformDivisor y.toRationalMap
      (Mori.RationalMap.transformDivisor φ KY0) = K := by
    refine Finsupp.ext fun R => ?_
    obtain ⟨Q', hQ'⟩ := exists_map_eq hXn hY' hyb R
    obtain ⟨P, hP⟩ := hsurj Q'
    have h1 := coeff_transformDivisor_of_map_eq hXn hY' hyb hQ'
      (Mori.RationalMap.transformDivisor φ KY0)
    have h2 := hcoefZ P Q' hP KY0
    have hgP : g P.genericPoint = R.genericPoint := (hgy P Q' hP).trans hQ'
    have h3 := coeff_transformDivisor_of_map_eq hXn hY0 hgb hgP KY0
    rw [hKY0] at h3
    exact h1.trans (h2.trans h3.symm)
  have hΓt : Mori.RationalMap.transformDivisor φ Γ0 = birationalInverseTransform y hyb Δbar := by
    refine Finsupp.ext fun Q' => ?_
    obtain ⟨P, hP⟩ := hsurj Q'
    have h2 := hcoefR P Q' hP Γ0
    have hgP := hgy P Q' hP
    have hnc : ¬ (IsExceptionalPrimeDivisor sXbar g P ∧ P.genericPoint ∈ g ⁻¹ᵁ U) :=
      fun ⟨h1, h2'⟩ => by
        have := hnone P h1 h2'
        rw [hP] at this
        exact absurd this (by simp)
    have h3 := hΓ0 P hnc
    change (Mori.RationalMap.transformDivisor φ Γ0) Q' = _
    rw [h2]
    change Γ0 P = _ at h3 ⊢
    by_cases hex : ∃ R : Mori.PrimeDivisor Xbar, y Q'.genericPoint = R.genericPoint
    · obtain ⟨R, hR⟩ := hex
      rw [coeff_birationalInverseTransform_of_map_eq hXn hY' hyb hR]
      have := coeff_birationalInverseTransform_of_map_eq hXn hY0 hgb (hgP.trans hR) Δbar
      rw [← this]
      exact h3
    · push Not at hex
      rw [coeff_birationalInverseTransform_of_forall_ne hXn hY' hyb hex]
      have := coeff_birationalInverseTransform_of_forall_ne hXn hY0 hgb
        (fun R hR => hex R (hgP.symm.trans hR)) Δbar
      rw [← this]
      exact h3
  have hkltYt := hnp.isKawamataLogTerminal_transformDivisor hkltY hYtv
  have hsum : Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor KY0 + Γ0) =
      Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ KY0) +
        Mori.RationalMap.transformDivisor φ Γ0 := by
    rw [map_add, transformDivisor_toRDivisor_aux]
  have hnef : IsRelativelyNef ℂ sYt y (Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ KY0) +
      Mori.RationalMap.transformDivisor φ Γ0) := by
    have := hmodel.isRelativelyNef
    rw [hsum] at this
    exact this
  refine ⟨Yt, inferInstance, hYtlN, hYtN, inferInstance, sYt, inferInstance, y, hys,
    Mori.IsProjectiveVariety.of_isProjective hXbar hyp hys, hmodel.isQFactorial_target, hyp, hyb,
    Mori.RationalMap.transformDivisor φ KY0, Mori.RationalMap.transformDivisor φ Γ0, hKYt,
    hkltYt, hnef, hΓt,
    fun Q hQ => exists_primeDivisor_genericPoint_eq_of_image U y hcr.1 Q hQ, ?_⟩
  rw [← hsum]
  exact hcr.2

/-- **A `ℚ`-factorial model which is small and crepant over a klt open subset.** Assume that
log terminal models exist in dimension `n`. Let `X̄` be a normal projective complex variety with
a canonical divisor `K` of dimension `n`, `U ⊆ X̄` a nonempty open subset and `Δ̄` an `ℝ`-divisor
on `X̄` whose components all meet `U`, with `(U, Δ̄|_U)` klt for the canonical divisor `K|_U`.
Then there are a `ℚ`-factorial normal projective variety `Y`, a projective birational morphism
`y : Y ⟶ X̄` over `ℂ`, a divisor `K_Y` with `y_* K_Y = K` and `Γ = y⁻¹_* Δ̄` such that `(Y, Γ)`
is klt with canonical divisor `K_Y`, `K_Y + Γ` is nef over `X̄`, every prime divisor of `Y`
meeting `y⁻¹(U)` maps onto a prime divisor of `X̄`, and `(K_Y + Γ)|_{y⁻¹(U)}` is the pull-back
of `K|_U + Δ̄|_U` along `y ∣_ U`. -/
@[mmp "lem_bqp_qfactorial_crepant_model"]
public theorem exists_isQFactorial_crepant_model {n : ℕ} (hC : ExistenceOfLogTerminalModels n)
    {Xbar : Scheme.{0}} (sXbar : Xbar ⟶ Spec (.of ℂ)) [IsIntegral Xbar] [IsLocallyNoetherian Xbar]
    [IsNormal Xbar] [CompactSpace Xbar] [LocallyOfFiniteType sXbar]
    (hXbar : Mori.IsProjectiveVariety ℂ sXbar)
    (U : Xbar.Opens) [Nonempty U] (K : Divisor Xbar) (hK : K.IsCanonicalDivisor sXbar n)
    (Δbar : RDivisor Xbar)
    (hΔU : ∀ P : Mori.PrimeDivisor Xbar, Δbar.coeff P ≠ 0 → P.genericPoint ∈ U)
    (hklt :
      haveI : IsNoetherian Xbar := {}
      haveI : CompactSpace U :=
        isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
      IsKawamataLogTerminal (U.ι ≫ sXbar) n (K.restrictOpen U) (Δbar.restrictOpen U)) :
    ∃ (Y : Scheme.{0}) (_ : IsIntegral Y) (_ : IsLocallyNoetherian Y) (_ : IsNormal Y)
      (_ : CompactSpace Y) (sY : Y ⟶ Spec (.of ℂ)) (_ : LocallyOfFiniteType sY) (y : Y ⟶ Xbar),
      y ≫ sXbar = sY ∧ Mori.IsProjectiveVariety ℂ sY ∧ Fourfold.IsQFactorial sY ∧
      IsGrothendieckProjective y ∧ ∃ hy : IsBirationalMorphism y,
      ∃ (KY : Divisor Y) (Γ : RDivisor Y),
        Mori.RationalMap.transformDivisor y.toRationalMap KY = K ∧
        IsKawamataLogTerminal sY n KY Γ ∧
        IsRelativelyNef ℂ sY y (Divisor.toRDivisor KY + Γ) ∧
        Γ = birationalInverseTransform y hy Δbar ∧
        (∀ Q : Mori.PrimeDivisor Y, y Q.genericPoint ∈ U →
          ∃ P : Mori.PrimeDivisor Xbar, P.genericPoint = y Q.genericPoint) ∧
        IsRCartierPullback (y ∣_ U)
          (Divisor.toRDivisor (K.restrictOpen U) + Δbar.restrictOpen U)
          ((Divisor.toRDivisor KY + Γ).restrictOpen (y ⁻¹ᵁ U)) := by
  classical
  haveI : IsNoetherian Xbar := {}
  haveI : CompactSpace U :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  obtain ⟨Y0, hI, hLN, hN, hC0, g, hLF, hgp, hgb, KY0, Γ0, G, F, hKY0, hkltY, hΓ0, hG, hF, hF0,
    hFsupp⟩ := exists_resolution_data sXbar hXbar U K hK Δbar hΔU hklt
  haveI := hI
  haveI := hLN
  haveI := hN
  haveI := hC0
  haveI := hLF
  have hΔ : IsLogPair (U.ι ≫ sXbar) (Δbar.restrictOpen U) :=
    ⟨hklt.1.isNormalVariety, fun E => (hklt.1.isBoundary E).1, n, K.restrictOpen U, hklt.2.1,
      hklt.2.2.1⟩
  exact exists_model_of_data hC sXbar hXbar U K Δbar hΔ g hgp hgb KY0 Γ0 hKY0 hkltY hΓ0 hG hF hF0
    hFsupp

end MMP.BCHM.ExistenceOfLogTerminalModels
