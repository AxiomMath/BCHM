module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.CrepantBoundary.Defs
public import MMP.AlgebraicGeometry.Singularities.Adjunction.DifferentWithForms
public import MMP.AlgebraicGeometry.Singularities.Adjunction.FormIndependentDifferent
public import MMP.AlgebraicGeometry.Singularities.Adjunction.TopFormResidue
public import MMP.AlgebraicGeometry.MMP.Termination.AdaptedResolution
public import MMP.AlgebraicGeometry.MMP.Termination.RestrictionSetting
public import MMP.AlgebraicGeometry.MMP.MinimalModel.NonPositiveOfEffectivePushforward
public import MMP.AlgebraicGeometry.Divisor.Birational.CanonicalPushforward
public import MMP.AlgebraicGeometry.MMP.MinimalModel.NonPositiveCommonResolution
public import MMP.AlgebraicGeometry.Morphisms.Birational.DivisorLocalRingImage
public import MMP.AlgebraicGeometry.Divisor.QFactorialRCartier
public import MMP.AlgebraicGeometry.Singularities.Adjunction.DifferentPushforward
public import MMP.AlgebraicGeometry.Singularities.CrepantBoundary.FormIndependence
public import MMP.AlgebraicGeometry.Singularities.CrepantBoundary.StrictTransform
public import MMP.AlgebraicGeometry.Singularities.Adjunction.DifferentChoiceFree
public import MMP.AlgebraicGeometry.Singularities.Adjunction.DifferentSmooth
public import MMP.AlgebraicGeometry.DeRham.RationalForms.FormChangeRCartier
public import MMP.AlgebraicGeometry.Singularities.Adjunction.TopFormResidueExists
public import MMP.AlgebraicGeometry.Singularities.Adjunction.TopFormResiduePoleOrder
public import MMP.AlgebraicGeometry.Singularities.Adjunction.TopFormResiduePullback
public import MMP.AlgebraicGeometry.Divisor.Restriction.ExistsUnique
public import MMP.AlgebraicGeometry.Divisor.Restriction.StrictTransformPullback
public import MMP.AlgebraicGeometry.Divisor.Restriction.Linearity
public import MMP.AlgebraicGeometry.Divisor.Canonical.ExistsDivisorOfForm
public import MMP.AlgebraicGeometry.Morphisms.Birational.NearDivisor.SmoothCommonResolution
public import MMP.AlgebraicGeometry.Singularities.Adjunction.RestrictionEffective
public import MMP.AlgebraicGeometry.Divisor.Canonical.OrdFormBijective
import MMP.AlgebraicGeometry.Morphisms.Birational.GenericStalkMap
import MMP.AlgebraicGeometry.Morphisms.Birational.FunctionFieldBijection

/-!
# Existence of adapted resolutions

Let `(π, π_Y, Δ, φ)` be a restriction setting over `U` (`BCHM.IsRestrictionSetting`), with
`S = ⌊Δ⌋` and `T = φ_* S`. If `T` is normal, then the restriction setting has an adapted resolution
(`BCHM.IsAdaptedResolution`): a smooth common resolution `(W, p, q)` of `φ` on which the strict
transform `R` of `S` and of `T` is smooth, together with boundaries `Ψ_R ≤ Θ_R` on `R` crepant over
`(S, (Δ - S)|_S)` and over `T` with the different of `φ_* Δ - T` on `T`
(`Mori.RDivisor.IsDifferent`), computed with compatible residues of one top form `σ` on `X`.

The resolution comes from a log resolution of `φ` on which the strict transform `R` of `S` is
smooth, with morphisms `f : R → S` and `g : R → T` satisfying `g = φ_S ∘ f`, where
`φ_S : S ⇢ T` is the map induced by `φ`. The boundaries `Θ_R` and `Ψ_R` are the restrictions to
`R` of the crepant boundaries of `Δ` along `p` and of `φ_* Δ` along `q`, computed with `σ`; the
inequality `Ψ_R ≤ Θ_R` follows from the negativity lemma for the birational morphism `q`.

## Main results

* `BCHM.IsRestrictionSetting.exists_isAdaptedResolution`: a restriction setting with `φ_* S` normal
  has an adapted resolution.

## Implementation notes

The varieties are schemes over `ℂ` in `Scheme.{0}`. The dimension of `X` is written `n + 1`, so
that top forms on `X` and `Y` have degree `n + 1` and those on `S`, `T` and `R` degree `n`. The
prime divisors `S` and `T` are given with `⌊Δ⌋ = S` and `T = φ_* S`
(`Mori.RationalMap.transformPrimeDivisor φ S = some T`); the normality of `T` and of `S` (the
latter a consequence of the log smoothness of `(X, Δ)`) are instance arguments on their reduced
closed subschemes. `Y` is separated, which the induced map `φ_S : S ⇢ T` requires.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

attribute [local instance] AlgebraicGeometry.PrimeDivisor.integral

universe u

namespace MMP.BCHM.IsRestrictionSetting

open MMP.Mori

section Aux

/-- **Residues descend along a strict transform.** Let `f : Y → X` be birational, `Q` the strict
transform of the prime divisor `P`, and `g : T → S` a birational map between normalizations of
`Q` and `P` compatible with `f`. If `g^* ρ = Res_T (f^* σ)`, then `ρ = Res_S σ`. -/
private theorem isTopFormResidue_of_pullback_strictTransform {k : Type u} [Field k]
    {X Y S T : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsIntegral S] [IsIntegral T]
    {sX : X ⟶ Spec (.of k)} (hX : IsNormalVariety k sX) {f : Y ⟶ X}
    (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f)
    {P : Mori.PrimeDivisor X} {Q : Mori.PrimeDivisor Y}
    (hQ : Flips.birationalInverseTransform f hf (Finsupp.single P (1 : ℤ)) = Finsupp.single Q 1)
    {jS : S ⟶ X} (hjS : jS (genericPoint S) = P.genericPoint)
    {jT : T ⟶ Y} (hjT : jT (genericPoint T) = Q.genericPoint)
    {g : T ⟶ S} [IsDominant g] (hg : g ≫ jS = jT ≫ f)
    (hgb : Function.Bijective (functionFieldMap g))
    {n : ℕ} {σ : RationalTopForms sX (n + 1)} {ρ : RationalTopForms (jS ≫ sX) n}
    (h : haveI : IsDominant f := hf.isDominant
      letI := functionFieldAlgebra sX
      letI := functionFieldAlgebra (f ≫ sX)
      letI := functionFieldMapAlgebra f
      haveI := isScalarTower_functionFieldMap sX f
      letI := functionFieldAlgebra (jS ≫ sX)
      letI := functionFieldAlgebra (jT ≫ f ≫ sX)
      letI := functionFieldMapAlgebra g
      haveI : IsScalarTower k S.functionField T.functionField := by
        have h := isScalarTower_functionFieldMap (jS ≫ sX) g
        rwa [← Category.assoc, hg, Category.assoc] at h
      IsTopFormResidue (f ≫ sX) jT (topFormsMap k X.functionField Y.functionField (n + 1) σ)
        (topFormsMap k S.functionField T.functionField n ρ)) :
    IsTopFormResidue sX jS σ ρ := by
  haveI hdom : IsDominant f := hf.isDominant
  have hgη : g (genericPoint T) = genericPoint S := map_genericPoint_of_isDominant g
  have hfy : f (jT (genericPoint T)) = jS (genericPoint S) := by
    have := congrArg (fun m => m (genericPoint T)) hg
    simpa [hgη] using this.symm
  haveI : IsIntegral X := hX.1.toIsIntegral
  haveI : IsNormal X := hX.2
  haveI : LocallyOfFiniteType sX := hX.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  have hfP : f (jT (genericPoint T)) = P.genericPoint := hfy.trans hjS
  have hsp : f (jT (genericPoint T)) ⤳ jS (genericPoint S) := hfy ▸ specializes_rfl
  haveI : ValuationRing (X.presheaf.stalk (f (jT (genericPoint T)))) := by
    have := P.isDiscreteValuationRing_localRing
    rw [hfP]
    infer_instance
  haveI : IsIso (f.stalkMap (jT (genericPoint T))) :=
    MMP.Positivity.isIso_stalkMap_of_valuationRing f hf.functionFieldMap_bijective _
  letI := functionFieldAlgebra sX
  letI := functionFieldAlgebra (f ≫ sX)
  letI := functionFieldMapAlgebra f
  haveI := isScalarTower_functionFieldMap sX f
  letI := functionFieldAlgebra (jS ≫ sX)
  letI := functionFieldAlgebra (jT ≫ f ≫ sX)
  letI := functionFieldMapAlgebra g
  letI := stalkAlgebra sX (jS (genericPoint S))
  letI := stalkAlgebra (f ≫ sX) (jT (genericPoint T))
  haveI : IsIso (X.presheaf.stalkSpecializes hsp) :=
    MMP.Positivity.isIso_stalkSpecializes_of_eq hfy hsp
  let φ : X.presheaf.stalk (jS (genericPoint S)) ⟶ Y.presheaf.stalk (jT (genericPoint T)) :=
    X.presheaf.stalkSpecializes hsp ≫ f.stalkMap (jT (genericPoint T))
  haveI : IsIso φ := inferInstance
  let eφ := (asIso φ).commRingCatIsoToRingEquiv
  have hφk : ∀ c : k, φ.hom (algebraMap k _ c) = algebraMap k _ c := by
    intro c
    have h : (Scheme.ΓSpecIso (.of k)).inv ≫ (f ≫ sX).appTop ≫
          Y.presheaf.germ ⊤ (jT (genericPoint T)) (TopologicalSpace.Opens.mem_top _) =
        ((Scheme.ΓSpecIso (.of k)).inv ≫ sX.appTop ≫
          X.presheaf.germ ⊤ (jS (genericPoint S)) (TopologicalSpace.Opens.mem_top _)) ≫ φ := by
      simp only [φ, Scheme.Hom.comp_appTop, Category.assoc,
        TopCat.Presheaf.germ_stalkSpecializes_assoc, Scheme.Hom.germ_stalkMap]
      rfl
    exact (congrArg (fun r => r.hom c) h).symm
  let e : X.presheaf.stalk (jS (genericPoint S)) ≃ₐ[k] Y.presheaf.stalk (jT (genericPoint T)) :=
    AlgEquiv.ofRingEquiv (f := eφ) hφk
  haveI : IsScalarTower k S.functionField T.functionField := by
    have h := isScalarTower_functionFieldMap (jS ≫ sX) g
    rwa [← Category.assoc, hg, Category.assoc] at h
  have hes : ∀ a, e.symm a = eφ.symm a := fun a => rfl
  have hKx : ∀ a : X.presheaf.stalk (jS (genericPoint S)),
      algebraMap X.functionField Y.functionField (algebraMap _ X.functionField a) =
        algebraMap _ Y.functionField (φ.hom a) :=
    fun a => by
      rw [← MMP.Mori.algebraMap_stalkSpecializes hsp a]
      exact functionFieldMap_algebraMap_stalk f _ _
  have hKs : ∀ a : X.presheaf.stalk (jS (genericPoint S)),
      algebraMap S.functionField T.functionField ((jS.stalkMap (genericPoint S)).hom a) =
        (jT.stalkMap (genericPoint T)).hom (φ.hom a) := by
    intro a
    have hs : (g ≫ jS) (genericPoint T) ⤳ jS (genericPoint S) := by
      have : (g ≫ jS) (genericPoint T) = jS (genericPoint S) := by simp [hgη]
      exact this ▸ specializes_rfl
    change functionFieldMap g _ = _
    rw [functionFieldMap_stalkMap_genericPoint g jS hs a,
      Scheme.Hom.stalkMap_stalkSpecializes_congr hg _ hs hsp a, Scheme.Hom.stalkMap_comp]
    rfl
  have hφs : ∀ a, φ.hom (eφ.symm a) = a := fun a => eφ.apply_symm_apply a
  have hinjσ : Function.Injective (topFormsMap k X.functionField Y.functionField (n + 1)) :=
    MMP.Mori.topFormsMap_injective_of_bijective
      (K := X.functionField) (L := Y.functionField) hf.functionFieldMap_bijective (n + 1)
  have hinjρ : Function.Injective (topFormsMap k S.functionField T.functionField n) :=
    MMP.Mori.topFormsMap_injective_of_bijective
      (K := S.functionField) (L := T.functionField) hgb n
  obtain ⟨t, u, xs, hmax, hu, hli, hspan, hσ, hρ⟩ := h
  unfold IsTopFormResidue
  have hv : (fun i : Fin (n + 1) => KaehlerDifferential.D k _
      ((Fin.cons t xs : Fin (n + 1) → Y.presheaf.stalk (jT (genericPoint T))) i)) =
      (Fin.cons (KaehlerDifferential.D k _ t) fun i => KaehlerDifferential.D k _ (xs i) :
        Fin (n + 1) → Ω[(Y.presheaf.stalk (jT (genericPoint T)))⁄k]) := by
    funext i; refine Fin.cases ?_ ?_ i <;> simp
  have hv' : (fun i : Fin (n + 1) => KaehlerDifferential.D k _
      (e.symm ((Fin.cons t xs : Fin (n + 1) → Y.presheaf.stalk (jT (genericPoint T))) i))) =
      (Fin.cons (KaehlerDifferential.D k _ (eφ.symm t))
        fun i => KaehlerDifferential.D k _ (eφ.symm (xs i)) :
        Fin (n + 1) → Ω[(X.presheaf.stalk (jS (genericPoint S)))⁄k]) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero, hes]
    · simp only [Fin.cons_succ, hes]
  refine ⟨eφ.symm t, eφ.symm u, fun i => eφ.symm (xs i), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := congrArg (Ideal.map eφ.symm) hmax
    rw [Ideal.map_span, Set.image_singleton, IsLocalRing.map_ringEquiv_maximalIdeal] at h1
    exact h1
  · exact hu.map eφ.symm
  · rw [← hv']
    exact KaehlerDifferential.linearIndependent_D_algEquiv e.symm (by rwa [hv])
  · rw [← hv']
    exact KaehlerDifferential.span_range_D_algEquiv_eq_top e.symm (by rwa [hv])
  · apply hinjσ
    rw [hσ]
    symm
    rw [map_smul, topFormsMap_ιMulti, ← algebraMap_smul Y.functionField]
    congr 1
    · rw [map_mul, map_inv₀, hKx, hKx, hφs, hφs]
    · congr 1
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero, KaehlerDifferential.map_D, hKx, hφs]
      · simp only [Fin.cons_succ, KaehlerDifferential.map_D, hKx, hφs]
  · apply hinjρ
    rw [hρ]
    symm
    rw [map_smul, topFormsMap_ιMulti, ← algebraMap_smul T.functionField]
    congr 1
    · rw [hKs, hφs]
    · congr 1
      funext i
      simp only [KaehlerDifferential.map_D, hKs, hφs]

/-- **Residues descend along a strict transform**, with the structure morphism of the strict
transform's ambient scheme given separately. -/
private theorem isTopFormResidue_of_pullback_strictTransform_sW {k : Type u} [Field k]
    {X Y S T : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsIntegral S] [IsIntegral T]
    {sX : X ⟶ Spec (.of k)} (hX : IsNormalVariety k sX) {f : Y ⟶ X}
    {sW : Y ⟶ Spec (.of k)} (hsW : f ≫ sX = sW)
    (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f)
    {P : Mori.PrimeDivisor X} {Q : Mori.PrimeDivisor Y}
    (hQ : Flips.birationalInverseTransform f hf (Finsupp.single P (1 : ℤ)) = Finsupp.single Q 1)
    {jS : S ⟶ X} (hjS : jS (genericPoint S) = P.genericPoint)
    {jT : T ⟶ Y} (hjT : jT (genericPoint T) = Q.genericPoint)
    {g : T ⟶ S} [IsDominant g] (hg : g ≫ jS = jT ≫ f)
    (hgb : Function.Bijective (functionFieldMap g))
    {n : ℕ} {σ : RationalTopForms sX (n + 1)} {ρ : RationalTopForms (jS ≫ sX) n}
    (h : haveI : IsDominant f := hf.isDominant
      letI := functionFieldAlgebra sX
      letI := functionFieldAlgebra sW
      letI := functionFieldMapAlgebra f
      haveI : IsScalarTower k X.functionField Y.functionField := by
        subst hsW; exact isScalarTower_functionFieldMap sX f
      letI := functionFieldAlgebra (jS ≫ sX)
      letI := functionFieldAlgebra (jT ≫ sW)
      letI := functionFieldMapAlgebra g
      haveI : IsScalarTower k S.functionField T.functionField := by
        have h := isScalarTower_functionFieldMap (jS ≫ sX) g
        rwa [← Category.assoc, hg, Category.assoc, hsW] at h
      IsTopFormResidue sW jT (topFormsMap k X.functionField Y.functionField (n + 1) σ)
        (topFormsMap k S.functionField T.functionField n ρ)) :
    IsTopFormResidue sX jS σ ρ := by
  subst hsW
  exact isTopFormResidue_of_pullback_strictTransform hX hY hf hQ hjS hjT hg hgb h

/-- The coefficient of a divisor with a restriction along the divisor `P` vanishes. -/
private theorem coeff_eq_zero_of_isRestriction_r {X S : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [IsLocallyNoetherian S] [IsNormal S] {j : S ⟶ X} {P : Mori.PrimeDivisor X}
    {D : RDivisor X} {G : RDivisor S} (h : D.IsRestriction j P G) : D.coeff P = 0 := by
  obtain ⟨m, r, L, L', -, hLP, hD, -, -⟩ := h
  rw [hD, DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finsupp.smul_apply, ← DivisorWithCoeffs.coeff_apply, Divisor.coeff_toRDivisor, hLP i]
  simp

/-- A closed immersion whose image is a prime divisor sends the generic point to that of the
divisor. -/
private theorem map_genericPoint_eq_of_range_r {X S : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [IsIntegral S] (j : S ⟶ X) (P : Mori.PrimeDivisor X)
    (hP : Set.range j.base = (P.support : Set X)) : j (genericPoint S) = P.genericPoint := by
  have hξ : P.genericPoint ∈ Set.range j.base := by
    rw [hP, AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl
  obtain ⟨s, hs⟩ := hξ
  have h1 : j (genericPoint S) ⤳ P.genericPoint := by
    rw [← hs]
    exact j.base.hom.map_specializes ((genericPoint_spec S).specializes (Set.mem_univ s))
  have h2 : j (genericPoint S) ∈ Set.range j.base := ⟨_, rfl⟩
  rw [hP, AlgebraicGeometry.PrimeDivisor.support_eq_closure,
    ← specializes_iff_mem_closure] at h2
  exact (h1.antisymm h2).eq

/-- **The strict transform has the same function field.** -/
private theorem functionFieldMap_bijective_of_strictTransform_r {k : Type u} [Field k]
    {X Y S T : Scheme.{u}} {sX : X ⟶ Spec (.of k)} (hX : IsNormalVariety k sX) {f : Y ⟶ X}
    [IsProper f] (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f)
    {P : Mori.PrimeDivisor X} {Q : Mori.PrimeDivisor Y}
    (hQ : Flips.birationalInverseTransform f hf (Finsupp.single P (1 : ℤ)) = Finsupp.single Q 1)
    {jS : S ⟶ X} [IsClosedImmersion jS] [IsIntegral S]
    (hjS : jS (genericPoint S) = P.genericPoint)
    {jT : T ⟶ Y} [IsClosedImmersion jT] [IsIntegral T]
    (hjT : jT (genericPoint T) = Q.genericPoint)
    {g : T ⟶ S} [IsDominant g] (hg : g ≫ jS = jT ≫ f) :
    Function.Bijective (functionFieldMap g) := by
  haveI : IsIntegral X := hX.1.toIsIntegral
  haveI : IsIntegral Y := hY.1.toIsIntegral
  haveI : IsNormal X := hX.2
  haveI : IsNormal Y := hY.2
  haveI : LocallyOfFiniteType sX := hX.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  haveI : LocallyOfFiniteType (f ≫ sX) := hY.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (f ≫ sX)
  haveI : IsDominant f := hf.isDominant
  obtain ⟨-, hiso⟩ :=
    Flips.map_genericPoint_eq_and_isIso_stalkMap_of_birationalInverseTransform_single_eq_single
      hX f hY hf hQ
  have hgη : g (genericPoint T) = genericPoint S := map_genericPoint_of_isDominant g
  have hfy : f (jT (genericPoint T)) = jS (genericPoint S) := by
    have := congrArg (fun m => m (genericPoint T)) hg
    simpa [hgη] using this.symm
  have hsp : f (jT (genericPoint T)) ⤳ jS (genericPoint S) := hfy ▸ specializes_rfl
  haveI : IsIso (f.stalkMap (jT (genericPoint T))) := by rw [hjT]; exact hiso
  haveI : IsIso (X.presheaf.stalkSpecializes hsp) :=
    MMP.Positivity.isIso_stalkSpecializes_of_eq hfy hsp
  let φ : X.presheaf.stalk (jS (genericPoint S)) ⟶ Y.presheaf.stalk (jT (genericPoint T)) :=
    X.presheaf.stalkSpecializes hsp ≫ f.stalkMap (jT (genericPoint T))
  haveI : IsIso φ := inferInstance
  have hKs : ∀ a : X.presheaf.stalk (jS (genericPoint S)),
      functionFieldMap g ((jS.stalkMap (genericPoint S)).hom a) =
        (jT.stalkMap (genericPoint T)).hom (φ.hom a) := by
    intro a
    have hs : (g ≫ jS) (genericPoint T) ⤳ jS (genericPoint S) := by
      have : (g ≫ jS) (genericPoint T) = jS (genericPoint S) := by simp [hgη]
      exact this ▸ specializes_rfl
    rw [functionFieldMap_stalkMap_genericPoint g jS hs a,
      Scheme.Hom.stalkMap_stalkSpecializes_congr hg _ hs hsp a, Scheme.Hom.stalkMap_comp]
    rfl
  refine ⟨(functionFieldMap g).injective, fun b => ?_⟩
  obtain ⟨y, hy⟩ := jT.stalkMap_surjective (genericPoint T) b
  obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso φ).2 y
  exact ⟨(jS.stalkMap (genericPoint S)).hom a, by rw [hKs, ha, hy]⟩

/-- On a smooth scheme every `ℝ`-divisor is a real combination of Cartier divisors. -/
private theorem isCartierCombination_of_isSmoothScheme_r {k : Type u} [Field k] {Y : Scheme.{u}}
    {sY : Y ⟶ Spec (.of k)} [IsLocallyNoetherian Y] [IsNormal Y] (hsm : IsSmoothScheme sY)
    (D : RDivisor Y) : Flips.IsCartierCombination D := by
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

/-- A crepant boundary exists as soon as `div_X(σ) + Δ` is `ℝ`-Cartier. -/
private theorem exists_isCrepantBoundaryWith_r {k : Type u} [Field k] {X Y : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    (f : Y ⟶ X) [IsDominant f] [LocallyOfFiniteType (f ≫ sX)] {n : ℕ}
    {σ : RationalTopForms sX n} (hn : topologicalKrullDim X = n) (hσ : σ ≠ 0) {Δ : RDivisor X}
    (hΔ : Flips.IsCartierCombination (Divisor.toRDivisor (formDivisor sX σ) + Δ)) :
    ∃ ΔY : RDivisor Y, Flips.IsCrepantBoundaryWith sX f σ Δ ΔY := by
  classical
  obtain ⟨m, r, L, hL, hD⟩ := hΔ
  have hgen : ∀ i (Z : irreducibleComponents Y), f (componentGenericPoint Y Z) ∉ (L i).supp :=
    fun i Z => Flips.map_componentGenericPoint_notMem_supp_of_isDominant f (L i) Z
  choose L' hL' using fun i => (hL i).exists_isPullback (f := f) (hgen i)
  refine ⟨∑ i, r i • Divisor.toRDivisor (L' i) -
    Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f (σ.toPluriForms sX))),
    hn, hσ, ?_⟩
  rw [add_sub_cancel]
  exact ⟨m, r, L, L', hL, hD, fun i => ⟨hgen i, hL' i⟩, rfl⟩

/-- **The divisor of a pulled-back top form.** -/
private theorem divisorOfForm_pullback_eq_formDivisor_r {k : Type u} [Field k] [PerfectField k]
    {Z W : Scheme.{u}} [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z]
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]
    (sZ : Z ⟶ Spec (.of k)) [LocallyOfFiniteType sZ]
    (μ : W ⟶ Z) [IsDominant μ] [LocallyOfFiniteType (μ ≫ sZ)] {n : ℕ}
    (hZ : topologicalKrullDim Z = n) (hW : topologicalKrullDim W = n)
    (σ : RationalTopForms sZ n) (hσ : σ ≠ 0)
    (hb : Function.Bijective (functionFieldMap μ)) :
    letI := functionFieldAlgebra sZ
    letI := functionFieldAlgebra (μ ≫ sZ)
    letI := functionFieldMapAlgebra μ
    haveI : IsScalarTower k Z.functionField W.functionField := isScalarTower_functionFieldMap sZ μ
    divisorOfForm (pullbackRationalPluriForms sZ μ (σ.toPluriForms sZ)) =
      formDivisor (μ ≫ sZ) (topFormsMap k Z.functionField W.functionField n σ) := by
  letI := functionFieldAlgebra sZ
  letI := functionFieldAlgebra (μ ≫ sZ)
  letI := functionFieldMapAlgebra μ
  haveI := isScalarTower_functionFieldMap sZ μ
  have hne : topFormsMap k Z.functionField W.functionField n σ ≠ 0 := fun h =>
    hσ (MMP.Mori.topFormsMap_injective_of_bijective
      (K := Z.functionField) (L := W.functionField) hb n (h.trans (map_zero _).symm))
  have := MMP.ProgramBaseChange.pullbackRationalPluriForms_toPluriForms_eq sZ μ hZ hW σ
    (topFormsMap k Z.functionField W.functionField n σ) rfl hne
  change divisorOfForm _ = divisorOfForm _
  rw [this]

/-- **A form on `X` regarded on `Y`.** On a common resolution `(W, p, q)` of a birational
contraction `φ : X ⤏ Y`, every rational form `ω` on `X` is the form `ω_Y` on `Y` with
`p^* ω = q^* ω_Y`, and `φ_* div_X(ω) = div_Y(ω_Y)`. -/
private theorem exists_form_on_target {k : Type u} [Field k] {X Y U W : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} {π : X ⟶ U} {πY : Y ⟶ U}
    {φ : X.RationalMap Y} [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X]
    [LocallyOfFiniteType sX] [IsIntegral Y] [IsLocallyNoetherian Y] [CompactSpace Y]
    [LocallyOfFiniteType sY] (hX : IsNormalVariety k sX) (hY : IsNormalVariety k sY)
    (hφ : MMP.BCHM.RationalMap.IsBirationalContractionOver π πY φ)
    {p : W ⟶ X} {q : W ⟶ Y} (hpq : IsCommonResolution sX sY φ p q) {n : ℕ}
    (ω : RationalTopForms sX n) :
    ∃ ωY : RationalTopForms sY n,
      (haveI : IsIntegral W := hpq.isNormalVariety.1.toIsIntegral
       haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
       haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
       letI := functionFieldAlgebra sX
       letI := functionFieldAlgebra sY
       letI := functionFieldAlgebra (p ≫ sX)
       letI := functionFieldMapAlgebra p
       letI := functionFieldMapAlgebra q
       haveI := isScalarTower_functionFieldMap sX p
       haveI : IsScalarTower k Y.functionField W.functionField := by
         have h := isScalarTower_functionFieldMap sY q
         rwa [hpq.comp_eq_comp] at h
       topFormsMap k X.functionField W.functionField n ω =
         topFormsMap k Y.functionField W.functionField n ωY) ∧
      Mori.RationalMap.transformDivisor φ (formDivisor sX ω) = formDivisor sY ωY := by
  classical
  haveI : IsIntegral W := hpq.isNormalVariety.1.toIsIntegral
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  obtain ⟨h, hinv, hcomp⟩ := hpq.exists_isInverse_compHom
  have hp := hpq.isBirationalMorphism_fst.functionFieldMap_bijective
  have hq := hpq.isBirationalMorphism_snd.functionFieldMap_bijective
  obtain ⟨θ, hθb, hθ', hθ⟩ :=
    exists_functionField_ringHom_of_spec_comp_eq φ.fromFunctionField p q hp hq
    (Helpers_lem_voc_sections_non_positive.specMap_functionFieldMap_fromFunctionField_of_isInverse'
      φ p q h hinv hcomp)
  letI := functionFieldAlgebra sX
  letI := functionFieldAlgebra sY
  letI := functionFieldAlgebra (p ≫ sX)
  letI := functionFieldMapAlgebra p
  letI := functionFieldMapAlgebra q
  haveI hTp := isScalarTower_functionFieldMap sX p
  haveI hTq : IsScalarTower k Y.functionField W.functionField := by
    have h := isScalarTower_functionFieldMap sY q
    rwa [hpq.comp_eq_comp] at h
  have hθk : θ.comp (algebraMap k Y.functionField) = algebraMap k X.functionField := by
    apply RingHom.ext
    intro c
    apply hp.1
    change functionFieldMap p (θ (algebraMap k Y.functionField c)) =
      functionFieldMap p (algebraMap k X.functionField c)
    have h1 : functionFieldMap p (θ (algebraMap k Y.functionField c)) =
        algebraMap k W.functionField c := by
      have := congrArg (fun r => r (algebraMap k Y.functionField c)) hθ'
      simp only [RingHom.comp_apply] at this
      rw [this]
      exact (IsScalarTower.algebraMap_apply k Y.functionField W.functionField c).symm
    have h2 : functionFieldMap p (algebraMap k X.functionField c) =
        algebraMap k W.functionField c :=
      (IsScalarTower.algebraMap_apply k X.functionField W.functionField c).symm
    rw [h1, h2]
  letI : Algebra Y.functionField X.functionField := θ.toAlgebra
  haveI hTθ : IsScalarTower k Y.functionField X.functionField := .of_algebraMap_eq' hθk.symm
  haveI hTθ' : IsScalarTower Y.functionField X.functionField W.functionField :=
    IsScalarTower.of_algebraMap_eq fun c =>
      (congrArg (fun r => r c) hθ').symm
  obtain ⟨ωY, hωY⟩ := topFormsMap_surjective_of_bijective (k := k) (K := Y.functionField)
    (L := X.functionField) hθb n ω
  refine ⟨ωY, ?_, ?_⟩
  · rw [← hωY, MMP.Threefold.Mori.Helpers.topFormsMap_comp]
  · exact MMP.BCHM.RationalMap.IsBirationalContractionOver.transformDivisor_formDivisor hX hY hφ
      θ hθ hθk ω ωY hωY

/-- **The divisor of a pulled-back top form, with the structure morphism of the source of the
pull-back given separately.** -/
private theorem divisorOfForm_pullback_eq_formDivisor_sW {k : Type u} [Field k] [PerfectField k]
    {Z W : Scheme.{u}} [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z]
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]
    (sZ : Z ⟶ Spec (.of k)) [LocallyOfFiniteType sZ]
    (μ : W ⟶ Z) [IsDominant μ] [LocallyOfFiniteType (μ ≫ sZ)] {sW : W ⟶ Spec (.of k)}
    [LocallyOfFiniteType sW] (hsW : μ ≫ sZ = sW) {n : ℕ}
    (hZ : topologicalKrullDim Z = n) (hW : topologicalKrullDim W = n)
    (σ : RationalTopForms sZ n) (hσ : σ ≠ 0)
    (hb : Function.Bijective (functionFieldMap μ)) :
    letI := functionFieldAlgebra sZ
    letI := functionFieldAlgebra sW
    letI := functionFieldMapAlgebra μ
    haveI : IsScalarTower k Z.functionField W.functionField := by
      subst hsW; exact isScalarTower_functionFieldMap sZ μ
    divisorOfForm (pullbackRationalPluriForms sZ μ (σ.toPluriForms sZ)) =
      formDivisor sW (topFormsMap k Z.functionField W.functionField n σ) := by
  subst hsW
  exact divisorOfForm_pullback_eq_formDivisor_r sZ μ hZ hW σ hσ hb

/-- **A canonical divisor is the divisor of a rational top form.** -/
private theorem exists_topForm_of_isCanonicalDivisor {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    {sX : X ⟶ Spec (.of k)} [LocallyOfFiniteType sX] (hX : IsNormalVariety k sX) {n : ℕ}
    {K : Divisor X} (hK : K.IsCanonicalDivisor sX n) :
    ∃ ω : RationalTopForms sX n, ω ≠ 0 ∧ formDivisor sX ω = K := by
  obtain ⟨ω', hω'0, hω'⟩ := Divisor.IsCanonicalDivisor.exists_divisorOfForm_eq hX hK
  letI := functionFieldAlgebra sX
  have hex : ∃ ω : RationalTopForms sX n, ω.toPluriForms sX = ω' := by
    refine ⟨PiTensorProduct.subsingletonEquiv (0 : Fin 1) ω', ?_⟩
    change PiTensorProduct.tprod X.functionField
      (fun _ : Fin 1 => PiTensorProduct.subsingletonEquiv (0 : Fin 1) ω') = ω'
    have := (PiTensorProduct.subsingletonEquiv (R := X.functionField)
      (s := fun _ : Fin 1 => ⋀[X.functionField]^n Ω[X.functionField⁄k])
      (0 : Fin 1)).symm_apply_apply ω'
    rw [← this]
    simp
  obtain ⟨ω, hω⟩ := hex
  refine ⟨ω, ?_, ?_⟩
  · rintro rfl
    apply hω'0
    rw [← hω]
    change PiTensorProduct.tprod X.functionField (fun _ : Fin 1 => (0 : ⋀[X.functionField]^n
      Ω[X.functionField⁄k])) = 0
    exact (PiTensorProduct.tprod X.functionField).map_coord_zero (0 : Fin 1) rfl
  · change divisorOfForm (ω.toPluriForms sX) = K
    rw [hω]; exact hω'

/-- The push-forward of divisors commutes with the change of coefficients `ℤ → ℝ`. -/
private theorem transformDivisor_toRDivisor_r {X' Y' : Scheme.{u}} (φ : X'.RationalMap Y')
    (D : Divisor X') :
    Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor D) =
      Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ D) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D D' h h' => simp only [map_add, h, h']
  | single P r =>
    have h1 : ∀ (Z : Scheme.{u}) (Q : Mori.PrimeDivisor Z),
        Divisor.toRDivisor (Finsupp.single Q r) = Finsupp.single Q (r : ℝ) := fun Z Q => by
      rw [Divisor.toRDivisor]
      rw [DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
      exact Finsupp.mapRange_single
    rw [h1, Mori.RationalMap.transformDivisor_single, Mori.RationalMap.transformDivisor_single]
    rcases Mori.RationalMap.transformPrimeDivisor φ P with _ | Q
    · exact (map_zero Divisor.toRDivisor).symm
    · exact (h1 Y' Q).symm

end Aux

section NonNeg

/-- **The difference of the crepant boundaries is effective.** Let `(π, π_Y, Δ, φ)` be a
restriction setting and `(W, p, q)` a common resolution of `φ`. If `Ω_X` is the crepant boundary of
`Δ` along `p` and `Ω_Y` that of `φ_* Δ` along `q`, computed with nonzero top forms, then
`Ω_X - Ω_Y ≥ 0`. -/
private theorem omega_diff_nonneg
    {X Y U W : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    [Y.IsSeparated]
    {π : X ⟶ U} {πY : Y ⟶ U} {n : ℕ} {K : Divisor X} {Δ : RDivisor X} {φ : X.RationalMap Y}
    (h : IsRestrictionSetting sX sY sU π πY (n + 1) K Δ φ)
    {p : W ⟶ X} {q : W ⟶ Y} (hpq : IsCommonResolution sX sY φ p q)
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]
    [IsDominant p] [IsDominant q] [LocallyOfFiniteType (p ≫ sX)] [LocallyOfFiniteType (q ≫ sY)]
    {σ : RationalTopForms sX (n + 1)} (hσ : σ ≠ 0) {σY : RationalTopForms sY (n + 1)}
    (hσY : σY ≠ 0) {ΩX ΩY : RDivisor W}
    (hΩX : Flips.IsCrepantBoundaryWith sX p σ Δ ΩX)
    (hΩY : Flips.IsCrepantBoundaryWith sY q σY (Mori.RationalMap.transformDivisor φ Δ) ΩY) :
    0 ≤ ΩX - ΩY := by
  classical
  have hX : IsNormalVariety ℂ sX := h.isLogSmooth.isLogPair.isNormalVariety
  have hYv : IsNormalVariety ℂ sY :=
    ⟨h.isWeakLogCanonicalModel.isQuasiProjectiveVariety_target.toIsVariety, inferInstance⟩
  have hφ := h.isWeakLogCanonicalModel.isNonPositive.isBirationalContractionOver
  have hW : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  have hWq : IsNormalVariety ℂ (q ≫ sY) := by rw [hpq.comp_eq_comp]; exact hW
  have hK := h.isWeakLogCanonicalModel.isLogCanonical.2.1
  obtain ⟨ωK, hωK0, hωK⟩ := exists_topForm_of_isCanonicalDivisor hX hK
  obtain ⟨ωKY, heq, hdiv⟩ := exists_form_on_target hX hYv hφ hpq ωK
  haveI : IsIntegral W := hW.1.toIsIntegral
  letI := functionFieldAlgebra sX
  letI := functionFieldAlgebra sY
  letI := functionFieldAlgebra (p ≫ sX)
  letI := functionFieldMapAlgebra p
  letI := functionFieldMapAlgebra q
  haveI hTp := isScalarTower_functionFieldMap sX p
  haveI hTq : IsScalarTower ℂ Y.functionField W.functionField := by
    have h := isScalarTower_functionFieldMap sY q
    rwa [hpq.comp_eq_comp] at h
  have heq' : topFormsMap ℂ X.functionField W.functionField (n + 1) ωK =
      topFormsMap ℂ Y.functionField W.functionField (n + 1) ωKY := heq
  have hpbir := hpq.isBirationalMorphism_fst
  have hqbir := hpq.isBirationalMorphism_snd
  have hωKY0 : ωKY ≠ 0 := by
    rintro rfl
    have h2 : topFormsMap ℂ X.functionField W.functionField (n + 1) ωK = 0 :=
      heq'.trans (map_zero _)
    exact hωK0
      (MMP.Mori.topFormsMap_injective_of_bijective
        (K := X.functionField) (L := W.functionField) hpbir.functionFieldMap_bijective (n + 1)
        (h2.trans (map_zero _).symm))
  have hΩX' := (Flips.isCrepantBoundaryWith_iff_of_ne_zero hX hW hpbir hσ hωK0).mp hΩX
  have hΩY' := (Flips.isCrepantBoundaryWith_iff_of_ne_zero hYv hWq hqbir hσY hωKY0).mp hΩY
  have hpD : Flips.IsRCartierPullback p (Divisor.toRDivisor K + Δ)
      (Divisor.toRDivisor (divisorOfForm
        (pullbackRationalPluriForms sX p (ωK.toPluriForms sX))) + ΩX) := by
    have := hΩX'.2.2
    rwa [hωK] at this
  have hqD : Flips.IsRCartierPullback q
      (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ))
      (Divisor.toRDivisor (divisorOfForm
        (pullbackRationalPluriForms sY q (ωKY.toPluriForms sY))) + ΩY) := by
    have := hΩY'.2.2
    have e : Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ) =
        Divisor.toRDivisor (formDivisor sY ωKY) + Mori.RationalMap.transformDivisor φ Δ := by
      rw [map_add, transformDivisor_toRDivisor_r, ← hωK, hdiv]
    rw [e]; exact this
  have hdimX : topologicalKrullDim X = ((n + 1 : ℕ) : WithBot ℕ∞) := hK.topologicalKrullDim_eq
  have hdimW : topologicalKrullDim W = ((n + 1 : ℕ) : WithBot ℕ∞) :=
    (topologicalKrullDim_eq_of_functionFieldMap_bijective sX p
      hpbir.functionFieldMap_bijective).trans hdimX
  have hdimY : topologicalKrullDim Y = ((n + 1 : ℕ) : WithBot ℕ∞) :=
    (topologicalKrullDim_eq_of_functionFieldMap_bijective sY q
      hqbir.functionFieldMap_bijective).symm.trans hdimW
  have hdivp : divisorOfForm (pullbackRationalPluriForms sX p (ωK.toPluriForms sX)) =
      formDivisor (p ≫ sX) (topFormsMap ℂ X.functionField W.functionField (n + 1) ωK) :=
    divisorOfForm_pullback_eq_formDivisor_r sX p hdimX hdimW ωK hωK0
      hpbir.functionFieldMap_bijective
  have hdivq : divisorOfForm (pullbackRationalPluriForms sY q (ωKY.toPluriForms sY)) =
      formDivisor (p ≫ sX) (topFormsMap ℂ Y.functionField W.functionField (n + 1) ωKY) :=
    divisorOfForm_pullback_eq_formDivisor_sW sY q hpq.comp_eq_comp hdimY hdimW ωKY hωKY0
      hqbir.functionFieldMap_bijective
  haveI := h.isProjectiveVariety_base
  haveI : Mori.IsQuasiProjectiveVariety ℂ sU :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sU
  have hUv : AlgebraicGeometry.IsVariety ℂ sU :=
    ((isQuasiProjectiveVariety_iff ℂ sU).1 inferInstance).1
  haveI : U.IsSeparated := ⟨by rw [← Limits.terminal.comp_from sU]; infer_instance⟩
  haveI : QuasiCompact sU := hUv.toQuasiCompact
  haveI : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace sU
  have hXq : Mori.IsQuasiProjectiveVariety ℂ sX := by
    refine (isQuasiProjectiveVariety_iff ℂ sX).2 ⟨hX.1, ?_⟩
    have := IsQuasiProjective.comp π sU
      (isQuasiProjective_of_isProjective h.isGrothendieckProjective)
      ((isQuasiProjectiveVariety_iff ℂ sU).1 inferInstance).2
    rwa [h.comp_eq] at this
  have hYq := h.isWeakLogCanonicalModel.isQuasiProjectiveVariety_target
  haveI : QuasiCompact sY := hYq.toIsVariety.toQuasiCompact
  have hpush := MMP.BCHM.RationalMap.IsNonPositive.transformDivisor_sub_nonneg hXq hYq hK
    h.isLogSmooth.isLogPair h.isWeakLogCanonicalModel.isNonPositive hpq hpD hqD
  have hmain :=
    MMP.BCHM.RationalMap.IsBirationalContractionOver.isNonPositive_of_transformDivisor_nonneg
    hX hXq hYv hYq hφ hpq hpD hqD h.isWeakLogCanonicalModel.isRelativelyNef hpush
  have h0 := hmain.2.1
  have e : (Divisor.toRDivisor (divisorOfForm
        (pullbackRationalPluriForms sX p (ωK.toPluriForms sX))) + ΩX) -
      (Divisor.toRDivisor (divisorOfForm
        (pullbackRationalPluriForms sY q (ωKY.toPluriForms sY))) + ΩY) = ΩX - ΩY := by
    rw [hdivp, hdivq, heq']; abel
  rwa [e] at h0

end NonNeg

section Side

/-- **Adjunction along a strict transform.** Let `f : W ⟶ Z` be a proper birational morphism of
normal varieties with `W` smooth, `P` a prime divisor of `Z` with strict transform `Q`, `R = Q`
smooth, `g = f|_R : R ⟶ S`, and `(σ, ρ)` a residue pair on `(Z, S)`. For an `ℝ`-divisor `B` with
`coeff_P B = 0` and `div σ + P + B` `ℝ`-Cartier, there are the crepant boundary `Ω` of `P + B`
along `f` and the restriction `Θ_R = (Ω - Q)|_R`, which is the different `Diff_R(Ω - Q)`, such that
`g_* Θ_R = Diff_P(B)` and `K_R + Θ_R = g^*(K_S + g_* Θ_R)`. -/
private theorem side_lemma {k : Type u} [Field k] [CharZero k] {Z W S R : Scheme.{u}}
    {sZ : Z ⟶ Spec (.of k)} {sW : W ⟶ Spec (.of k)}
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z] [LocallyOfFiniteType sZ]
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]
    [IsIntegral S] [IsLocallyNoetherian S] [IsNormal S] [CompactSpace S]
    [IsIntegral R] [IsLocallyNoetherian R] [IsNormal R] [CompactSpace R]
    (hZ : IsNormalVariety k sZ) {f : W ⟶ Z} [IsProper f] [IsDominant f]
    [LocallyOfFiniteType (f ≫ sZ)] (hsW : f ≫ sZ = sW)
    (hW : IsNormalVariety k sW) (hf : IsBirationalMorphism f) [Smooth sW]
    {P : Mori.PrimeDivisor Z} {Q : Mori.PrimeDivisor W}
    (hPQ : Mori.RationalMap.transformPrimeDivisor (Mori.RationalMap.IsBirational.inverse hf) P =
      some Q)
    {jS : S ⟶ Z} [IsClosedImmersion jS] (hjS : Set.range jS.base = (P.support : Set Z))
    [LocallyOfFiniteType (jS ≫ sZ)]
    {jR : R ⟶ W} [IsClosedImmersion jR] (hjR : Set.range jR.base = (Q.support : Set W))
    [LocallyOfFiniteType (jR ≫ sW)] [Smooth (jR ≫ sW)]
    {g : R ⟶ S} [IsDominant g] (hg : g ≫ jS = jR ≫ f) {n : ℕ}
    (hdim : topologicalKrullDim Z = ((n + 1 : ℕ) : WithBot ℕ∞))
    {σ : RationalTopForms sZ (n + 1)} {ρ : RationalTopForms (jS ≫ sZ) n}
    (hσ : σ ≠ 0) (hρ : ρ ≠ 0) (hres : IsTopFormResidue sZ jS σ ρ)
    {B : RDivisor Z} (hB : B.coeff P = 0)
    (hD : Flips.IsCartierCombination
      (Divisor.toRDivisor (formDivisor sZ σ) + Finsupp.single P 1 + B)) :
    ∃ (Ω : RDivisor W) (Θ_R : RDivisor R),
      Flips.IsCrepantBoundaryWith sZ f σ (Finsupp.single P 1 + B) Ω ∧
      RDivisor.IsRestriction jR Q (Ω - Finsupp.single Q 1) Θ_R ∧
      RDivisor.IsFormIndependentDifferent sZ jS P n B
        (Mori.RationalMap.transformDivisor g.toRationalMap Θ_R) ∧
      (letI := functionFieldAlgebra (jS ≫ sZ)
       letI := functionFieldAlgebra (jR ≫ sW)
       letI := functionFieldMapAlgebra g
       haveI : IsScalarTower k S.functionField R.functionField := by
         have h := isScalarTower_functionFieldMap (jS ≫ sZ) g
         rwa [← Category.assoc, hg, Category.assoc, hsW] at h
       Flips.IsRCartierPullback g
         (Divisor.toRDivisor (formDivisor (jS ≫ sZ) ρ) +
           Mori.RationalMap.transformDivisor g.toRationalMap Θ_R)
         (Divisor.toRDivisor (formDivisor (jR ≫ sW)
           (topFormsMap k S.functionField R.functionField n ρ)) + Θ_R)) := by
  subst hsW
  classical
  haveI : LocallyOfFiniteType (f ≫ sZ) := hW.1.toLocallyOfFiniteType
  have hP' : Flips.birationalInverseTransform f hf (Finsupp.single P (1 : ℤ)) =
      Finsupp.single Q 1 := DivisorWithCoeffs.mapPrimeDivisors_single_of_eq_some hPQ 1
  have hηS : jS (genericPoint S) = P.genericPoint := map_genericPoint_eq_of_range_r jS P hjS
  have hηR : jR (genericPoint R) = Q.genericPoint := map_genericPoint_eq_of_range_r jR Q hjR
  have hgb : Function.Bijective (functionFieldMap g) :=
    functionFieldMap_bijective_of_strictTransform_r hZ hW hf hP' hηS hηR hg
  have hdimW : topologicalKrullDim W = ((n + 1 : ℕ) : WithBot ℕ∞) :=
    (topologicalKrullDim_eq_of_functionFieldMap_bijective sZ f
      hf.functionFieldMap_bijective).trans hdim
  have hdimW' : topologicalKrullDim W = (n : WithBot ℕ∞) + 1 := by
    rw [hdimW]; exact Nat.cast_succ n
  obtain ⟨Ω, hΩ⟩ := exists_isCrepantBoundaryWith_r f hdim hσ (Δ := Finsupp.single P 1 + B)
    (by rw [← add_assoc]; exact hD)
  have hΩQ : Ω.coeff Q = 1 := by
    rw [Flips.IsCrepantBoundaryWith.coeff_of_transformPrimeDivisor_inverse_eq_some hZ hW hf hΩ hPQ,
      DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_single_self, hB]
    norm_num
  have hΩQ0 : (Ω - Finsupp.single Q 1).coeff Q = 0 := by
    rw [DivisorWithCoeffs.coeff_sub, hΩQ, DivisorWithCoeffs.coeff_single_self]
    norm_num
  have hsm : IsSmoothScheme (f ≫ sZ) := (isSmoothScheme_iff _).mpr inferInstance
  obtain ⟨Θ_R, hΘ_R, -⟩ := RDivisor.existsUnique_isRestriction jR Q hjR
    (Ω - Finsupp.single Q 1) (isCartierCombination_of_isSmoothScheme_r hsm _) hΩQ0
  letI := functionFieldAlgebra sZ
  letI := functionFieldAlgebra (f ≫ sZ)
  letI := functionFieldMapAlgebra f
  haveI := isScalarTower_functionFieldMap sZ f
  letI := functionFieldAlgebra (jS ≫ sZ)
  letI := functionFieldAlgebra (jR ≫ f ≫ sZ)
  letI := functionFieldMapAlgebra g
  haveI hST : IsScalarTower k S.functionField R.functionField := by
    have h := isScalarTower_functionFieldMap (jS ≫ sZ) g
    rwa [← Category.assoc, hg, Category.assoc] at h
  have hres_W := IsTopFormResidue.pullback_strictTransform hZ hW hf hP' hηS hηR hg hres
  have hω0 : topFormsMap k Z.functionField W.functionField (n + 1) σ ≠ 0 := fun h =>
    hσ (MMP.Mori.topFormsMap_injective_of_bijective
      (K := Z.functionField) (L := W.functionField) hf.functionFieldMap_bijective (n + 1)
      (h.trans (map_zero _).symm))
  have hρR0 : topFormsMap k S.functionField R.functionField n ρ ≠ 0 := fun h =>
    hρ (MMP.Mori.topFormsMap_injective_of_bijective
      (K := S.functionField) (L := R.functionField) hgb n (h.trans (map_zero _).symm))
  have hbr : divisorOfForm (pullbackRationalPluriForms sZ f (σ.toPluriForms sZ)) =
      formDivisor (f ≫ sZ) (topFormsMap k Z.functionField W.functionField (n + 1) σ) :=
    divisorOfForm_pullback_eq_formDivisor_r sZ f hdim hdimW σ hσ hf.functionFieldMap_bijective
  obtain ⟨m, r, L, L', hL, hD1, hpb, hG⟩ := hΩ.2.2
  choose hBL hpbL using hpb
  have hcY : Flips.IsCartierCombination
      (Divisor.toRDivisor (formDivisor (f ≫ sZ)
        (topFormsMap k Z.functionField W.functionField (n + 1) σ)) + Ω) := by
    rw [← hbr]; exact ⟨m, r, L', fun i => (hpbL i).isCartier (hL i), hG⟩
  have hDW : Flips.IsCartierCombination
      (Divisor.toRDivisor (formDivisor (f ≫ sZ)
        (topFormsMap k Z.functionField W.functionField (n + 1) σ)) + Finsupp.single Q 1 +
        (Ω - Finsupp.single Q 1)) := by
    have e : Divisor.toRDivisor (formDivisor (f ≫ sZ)
        (topFormsMap k Z.functionField W.functionField (n + 1) σ)) + Finsupp.single Q 1 +
        (Ω - Finsupp.single Q 1) = Divisor.toRDivisor (formDivisor (f ≫ sZ)
        (topFormsMap k Z.functionField W.functionField (n + 1) σ)) + Ω := by abel
    rw [e]; exact hcY
  have hdiff : RDivisor.IsDifferent (f ≫ sZ) jR Q
      (topFormsMap k Z.functionField W.functionField (n + 1) σ)
      (topFormsMap k S.functionField R.functionField n ρ) (Ω - Finsupp.single Q 1) Θ_R :=
    (RDivisor.isDifferent_iff_isRestriction (f ≫ sZ) hdimW' jR Q hjR hres_W _ _).mpr hΘ_R
  have hΨ := (RDivisor.isDifferent_iff_isFormIndependentDifferent hW hjR hdimW hω0 hρR0 hres_W
    hΩQ0 hDW Θ_R).mp hdiff
  have hFID := RDivisor.IsFormIndependentDifferent.transformDivisor_of_isCrepantBoundaryWith hZ
    hjS hB hW hf hjR hPQ hg hΩ hΨ
  refine ⟨Ω, Θ_R, hΩ, hΘ_R, hFID, ?_⟩
  have hdiffS := hFID.2 σ ρ hσ hρ hres hD
  have hΘ : RDivisor.IsRestriction jS P
      (Divisor.toRDivisor (formDivisor sZ σ) + Finsupp.single P 1 + B)
      (Mori.RationalMap.transformDivisor g.toRationalMap Θ_R +
        Divisor.toRDivisor (formDivisor (jS ≫ sZ) ρ)) := hdiffS
  have hΘ_T : RDivisor.IsRestriction jR Q
      (Divisor.toRDivisor (formDivisor (f ≫ sZ)
        (topFormsMap k Z.functionField W.functionField (n + 1) σ)) + Ω)
      (Θ_R + Divisor.toRDivisor (formDivisor (jR ≫ f ≫ sZ)
        (topFormsMap k S.functionField R.functionField n ρ))) := by
    have e : Divisor.toRDivisor (formDivisor (f ≫ sZ)
        (topFormsMap k Z.functionField W.functionField (n + 1) σ)) + Finsupp.single Q 1 +
        (Ω - Finsupp.single Q 1) = Divisor.toRDivisor (formDivisor (f ≫ sZ)
        (topFormsMap k Z.functionField W.functionField (n + 1) σ)) + Ω := by abel
    have h' : RDivisor.IsRestriction jR Q
        (Divisor.toRDivisor (formDivisor (f ≫ sZ)
          (topFormsMap k Z.functionField W.functionField (n + 1) σ)) + Finsupp.single Q 1 +
          (Ω - Finsupp.single Q 1))
        (Θ_R + Divisor.toRDivisor (formDivisor (jR ≫ f ≫ sZ)
          (topFormsMap k S.functionField R.functionField n ρ))) := hdiff
    rwa [e] at h'
  have hpbG : Flips.IsRCartierPullback f
      (Divisor.toRDivisor (formDivisor sZ σ) + Finsupp.single P 1 + B)
      (Divisor.toRDivisor (formDivisor (f ≫ sZ)
        (topFormsMap k Z.functionField W.functionField (n + 1) σ)) + Ω) := by
    have h0 := hΩ.2.2
    have e1 : Divisor.toRDivisor (formDivisor sZ σ) + (Finsupp.single P 1 + B) =
        Divisor.toRDivisor (formDivisor sZ σ) + Finsupp.single P 1 + B := (add_assoc _ _ _).symm
    rw [e1, hbr] at h0
    exact h0
  have := Flips.IsRCartierPullback.isRCartierPullback_of_isRestriction hZ hW hf hPQ hjS hjR
    hg.symm hpbG hΘ hΘ_T
  rwa [add_comm (Mori.RationalMap.transformDivisor g.toRationalMap Θ_R),
    add_comm Θ_R] at this

end Side

/-- **Existence of adapted resolutions.** Let `(π, π_Y, Δ, φ)` be a restriction setting over `U`,
with `X` of dimension `n + 1`, `S = ⌊Δ⌋` and `T = φ_* S`, such that `T` is normal. Then
`(π, π_Y, Δ, φ)` has an adapted resolution `(W, p, q, Θ_R, Ψ_R, σ, ρ, ρ_T)`, with strict
transform `R` of `S` and restrictions `f = p|_R`, `g = q|_R`. -/
@[mmp "lem_bsl_terminal_negative_resolution"]
public theorem exists_isAdaptedResolution
    {X Y U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    [Y.IsSeparated]
    {π : X ⟶ U} {πY : Y ⟶ U} {n : ℕ} {K : Divisor X} {Δ : RDivisor X} {φ : X.RationalMap Y}
    (h : IsRestrictionSetting sX sY sU π πY (n + 1) K Δ φ)
    {S : Mori.PrimeDivisor X} {T : Mori.PrimeDivisor Y}
    (hS : DivisorWithCoeffs.roundDown Δ = Finsupp.single S 1)
    (hST : Mori.RationalMap.transformPrimeDivisor φ S = some T)
    [IsNormal S.idealSheaf.subscheme] [IsNormal T.idealSheaf.subscheme] :
    ∃ (W : Scheme.{0}) (p : W ⟶ X) (q : W ⟶ Y) (R : Mori.PrimeDivisor W)
      (f : R.idealSheaf.subscheme ⟶ S.idealSheaf.subscheme)
      (g : R.idealSheaf.subscheme ⟶ T.idealSheaf.subscheme)
      (Θ_R Ψ_R : RDivisor R.idealSheaf.subscheme) (σ : RationalTopForms sX (n + 1))
      (ρ : RationalTopForms (S.idealSheaf.subschemeι ≫ sX) n)
      (ρ_T : RationalTopForms (T.idealSheaf.subschemeι ≫ sY) n),
      IsAdaptedResolution sX sY n Δ φ hST p q R f g Θ_R Ψ_R σ ρ ρ_T := by
  classical
  have hX : IsNormalVariety ℂ sX := h.isLogSmooth.isLogPair.isNormalVariety
  have hYv : IsNormalVariety ℂ sY :=
    ⟨h.isWeakLogCanonicalModel.isQuasiProjectiveVariety_target.toIsVariety, inferInstance⟩
  have hφ := h.isWeakLogCanonicalModel.isNonPositive.isBirationalContractionOver
  obtain ⟨W, p, q, hpq, R, hsmW, hR1, hR2, hsmR, f, g, hdomf, hcf, hcg, hind⟩ :=
    MMP.BCHM.RationalMap.exists_isCommonResolution_comp_inducedMap_eq h.isProjectiveVariety_base
      hX hYv h.isGrothendieckProjective hφ.isGrothendieckProjective_target h.comp_eq
      h.comp_eq_target hφ.isBirational hφ.isOver hST
  have hW : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  have hWq : IsNormalVariety ℂ (q ≫ sY) := by rw [hpq.comp_eq_comp]; exact hW
  have hpbir := hpq.isBirationalMorphism_fst
  have hqbir := hpq.isBirationalMorphism_snd
  haveI : IsDominant f := hdomf
  haveI : IsDominant p := hpbir.isDominant
  haveI : IsDominant q := hqbir.isDominant
  haveI : LocallyOfFiniteType (p ≫ sX) := hW.1.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (q ≫ sY) := hWq.1.toLocallyOfFiniteType
  haveI : IsIntegral W := hW.1.toIsIntegral
  haveI : IsNormal W := hW.2
  haveI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (p ≫ sX)
  haveI : CompactSpace W := by
    haveI := hW.1.toQuasiCompact
    exact QuasiCompact.compactSpace_of_compactSpace (p ≫ sX)
  haveI : IsLocallyNoetherian S.idealSheaf.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (S.idealSheaf.subschemeι ≫ sX)
  haveI : CompactSpace S.idealSheaf.subscheme :=
    S.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
  haveI : IsLocallyNoetherian T.idealSheaf.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (T.idealSheaf.subschemeι ≫ sY)
  haveI : CompactSpace T.idealSheaf.subscheme :=
    T.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
  haveI : IsLocallyNoetherian R.idealSheaf.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (R.idealSheaf.subschemeι ≫ p ≫ sX)
  haveI : CompactSpace R.idealSheaf.subscheme :=
    R.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
  haveI hsmW' : Smooth (p ≫ sX) := (isSmoothScheme_iff _).mp hsmW
  haveI hsmR' : Smooth (R.idealSheaf.subschemeι ≫ p ≫ sX) := (isSmoothScheme_iff _).mp hsmR
  haveI : IsNormal R.idealSheaf.subscheme :=
    isNormal_of_smooth_over_field (R.idealSheaf.subschemeι ≫ p ≫ sX)
  have hS' : Set.range S.idealSheaf.subschemeι.base = (S.support : Set X) :=
    Scheme.IdealSheafData.range_subschemeι _
  have hT' : Set.range T.idealSheaf.subschemeι.base = (T.support : Set Y) :=
    Scheme.IdealSheafData.range_subschemeι _
  have hR' : Set.range R.idealSheaf.subschemeι.base = (R.support : Set W) :=
    Scheme.IdealSheafData.range_subschemeι _
  have hηS := map_genericPoint_eq_of_range_r S.idealSheaf.subschemeι S hS'
  have hηT := map_genericPoint_eq_of_range_r T.idealSheaf.subschemeι T hT'
  have hηR := map_genericPoint_eq_of_range_r R.idealSheaf.subschemeι R hR'
  have hP' : Flips.birationalInverseTransform p hpbir (Finsupp.single S (1 : ℤ)) =
      Finsupp.single R 1 := DivisorWithCoeffs.mapPrimeDivisors_single_of_eq_some hR1 1
  have hQ' : Flips.birationalInverseTransform q hqbir (Finsupp.single T (1 : ℤ)) =
      Finsupp.single R 1 := DivisorWithCoeffs.mapPrimeDivisors_single_of_eq_some hR2 1
  obtain ⟨heqq, -⟩ :=
    Flips.map_genericPoint_eq_and_isIso_stalkMap_of_birationalInverseTransform_single_eq_single
      hYv q hWq hqbir hQ'
  haveI : IsDominant g := by
    have hgη : g (genericPoint R.idealSheaf.subscheme) = genericPoint T.idealSheaf.subscheme := by
      apply T.idealSheaf.subschemeι.isClosedEmbedding.injective
      rw [← Scheme.Hom.comp_apply, hcg, Scheme.Hom.comp_apply, hηR, heqq, hηT]
    rw [isDominant_iff]
    intro y
    have hy : y ∈ closure ({genericPoint T.idealSheaf.subscheme} : Set T.idealSheaf.subscheme) := by
      rw [(genericPoint_spec _).def]; trivial
    have hmem : genericPoint T.idealSheaf.subscheme ∈
        Set.range (g : R.idealSheaf.subscheme → T.idealSheaf.subscheme) := ⟨_, hgη⟩
    exact closure_mono (Set.singleton_subset_iff.mpr hmem) hy
  have hbf := functionFieldMap_bijective_of_strictTransform_r hX hW hpbir hP' hηS hηR hcf
  have hbg := functionFieldMap_bijective_of_strictTransform_r hYv hWq hqbir hQ' hηT hηR hcg
  have hK := h.isWeakLogCanonicalModel.isLogCanonical.2.1
  have hdimX : topologicalKrullDim X = ((n + 1 : ℕ) : WithBot ℕ∞) := hK.topologicalKrullDim_eq
  have hdimX' : topologicalKrullDim X = (n : WithBot ℕ∞) + 1 := by
    rw [hdimX]; exact Nat.cast_succ n
  have hdimW : topologicalKrullDim W = ((n + 1 : ℕ) : WithBot ℕ∞) :=
    (topologicalKrullDim_eq_of_functionFieldMap_bijective sX p
      hpbir.functionFieldMap_bijective).trans hdimX
  have hdimY : topologicalKrullDim Y = ((n + 1 : ℕ) : WithBot ℕ∞) :=
    (topologicalKrullDim_eq_of_functionFieldMap_bijective sY q
      hqbir.functionFieldMap_bijective).symm.trans hdimW
  have hbd := h.isWeakLogCanonicalModel.isLogCanonical.1.isBoundary
  have hΔ0 : 0 ≤ Δ := DivisorWithCoeffs.isEffective_iff_nonneg.mp fun P => (hbd P).1
  have hΔS : Δ.coeff S = 1 := by
    have h1 := congrArg (fun D : Divisor X => D.coeff S) hS
    simp only [DivisorWithCoeffs.coeff_roundDown, DivisorWithCoeffs.coeff_apply,
      Finsupp.single_eq_same] at h1
    have h2 := (Int.floor_eq_iff.mp h1)
    have h3 := (hbd S).2
    have h4 : (1 : ℝ) ≤ Δ.coeff S := by
      have h5 := h2.1
      simp only [Int.cast_one] at h5
      exact h5
    exact le_antisymm h3 h4
  have hcT : (Mori.RationalMap.transformDivisor φ Δ).coeff T = 1 := by
    rw [hφ.coeff_transformDivisor hX.1 hYv hST Δ, hΔS]
  have hBX : (Δ - Finsupp.single S 1).coeff S = 0 := by
    rw [DivisorWithCoeffs.coeff_sub, hΔS]
    simp [DivisorWithCoeffs.coeff_apply]
  have hBY : (Mori.RationalMap.transformDivisor φ Δ - Finsupp.single T 1).coeff T = 0 := by
    rw [DivisorWithCoeffs.coeff_sub, hcT]
    simp [DivisorWithCoeffs.coeff_apply]
  obtain ⟨σ, ρ, hσ, hρ, hres⟩ := exists_isTopFormResidue sX S.idealSheaf.subschemeι S hηS
    (n := n) (by exact_mod_cast hdimX)
  obtain ⟨σY, heqσ, hdivσ⟩ := exists_form_on_target hX hYv hφ hpq σ
  letI := functionFieldAlgebra sX
  letI := functionFieldAlgebra sY
  letI := functionFieldAlgebra (p ≫ sX)
  letI := functionFieldMapAlgebra p
  letI := functionFieldMapAlgebra q
  haveI hTp := isScalarTower_functionFieldMap sX p
  haveI hTq : IsScalarTower ℂ Y.functionField W.functionField := by
    have h := isScalarTower_functionFieldMap sY q
    rwa [hpq.comp_eq_comp] at h
  letI := functionFieldAlgebra (S.idealSheaf.subschemeι ≫ sX)
  letI := functionFieldAlgebra (T.idealSheaf.subschemeι ≫ sY)
  letI := functionFieldAlgebra (R.idealSheaf.subschemeι ≫ p ≫ sX)
  letI := functionFieldMapAlgebra f
  letI := functionFieldMapAlgebra g
  haveI hTf : IsScalarTower ℂ S.idealSheaf.subscheme.functionField
      R.idealSheaf.subscheme.functionField := by
    have h := isScalarTower_functionFieldMap (S.idealSheaf.subschemeι ≫ sX) f
    rwa [← Category.assoc, hcf, Category.assoc] at h
  haveI hTg : IsScalarTower ℂ T.idealSheaf.subscheme.functionField
      R.idealSheaf.subscheme.functionField := by
    have h := isScalarTower_functionFieldMap (T.idealSheaf.subschemeι ≫ sY) g
    rwa [← Category.assoc, hcg, Category.assoc, hpq.comp_eq_comp] at h
  have heqσ' : topFormsMap ℂ X.functionField W.functionField (n + 1) σ =
      topFormsMap ℂ Y.functionField W.functionField (n + 1) σY := heqσ
  have hσY0 : σY ≠ 0 := by
    rintro rfl
    have h2 : topFormsMap ℂ X.functionField W.functionField (n + 1) σ = 0 :=
      heqσ'.trans (map_zero _)
    exact hσ (MMP.Mori.topFormsMap_injective_of_bijective
      (K := X.functionField) (L := W.functionField) hpbir.functionFieldMap_bijective (n + 1)
      (h2.trans (map_zero _).symm))
  have hρf0 : topFormsMap ℂ S.idealSheaf.subscheme.functionField
      R.idealSheaf.subscheme.functionField n ρ ≠ 0 := fun h2 =>
    hρ (MMP.Mori.topFormsMap_injective_of_bijective
      (K := S.idealSheaf.subscheme.functionField) (L := R.idealSheaf.subscheme.functionField)
      hbf n (h2.trans (map_zero _).symm))
  obtain ⟨ρT, hρT⟩ := topFormsMap_surjective_of_bijective (k := ℂ)
    (K := T.idealSheaf.subscheme.functionField) (L := R.idealSheaf.subscheme.functionField) hbg n
    (topFormsMap ℂ S.idealSheaf.subscheme.functionField R.idealSheaf.subscheme.functionField n ρ)
  have hρT0 : ρT ≠ 0 := by
    rintro rfl
    exact hρf0 (hρT.symm.trans (map_zero _))
  have hresW : IsTopFormResidue (p ≫ sX) R.idealSheaf.subschemeι
      (topFormsMap ℂ X.functionField W.functionField (n + 1) σ)
      (topFormsMap ℂ S.idealSheaf.subscheme.functionField
        R.idealSheaf.subscheme.functionField n ρ) :=
    IsTopFormResidue.pullback_strictTransform hX hW hpbir hP' hηS hηR hcf hres
  have hresW' : IsTopFormResidue (p ≫ sX) R.idealSheaf.subschemeι
      (topFormsMap ℂ Y.functionField W.functionField (n + 1) σY)
      (topFormsMap ℂ T.idealSheaf.subscheme.functionField
        R.idealSheaf.subscheme.functionField n ρT) := by
    rw [← heqσ', hρT]; exact hresW
  have hresT : IsTopFormResidue sY T.idealSheaf.subschemeι σY ρT :=
    isTopFormResidue_of_pullback_strictTransform_sW hYv hpq.comp_eq_comp hWq hqbir hQ' hηT hηR
      hcg hbg hresW'
  have hsmX : IsSmoothScheme sX := h.isLogSmooth.isSmoothScheme
  have hDX := isCartierCombination_of_isSmoothScheme_r hsmX
    (Divisor.toRDivisor (formDivisor sX σ) + Finsupp.single S 1 + (Δ - Finsupp.single S 1))
  have hDY := MMP.Fourfold.IsQFactorial.isCartierCombination h.isQFactorial_target
    (Divisor.toRDivisor (formDivisor sY σY) + Finsupp.single T 1 +
      (Mori.RationalMap.transformDivisor φ Δ - Finsupp.single T 1))
  obtain ⟨ΩX, Θ_R, hΩX, hΘR, hFIDX, hpbX⟩ :=
    side_lemma (f := p) (sW := p ≫ sX) hX rfl hW hpbir hR1 hS' hR' hcf hdimX hσ hρ hres hBX hDX
  obtain ⟨ΩY, Ψ_R, hΩY, hΨR, hFIDY, hpbY⟩ :=
    side_lemma (f := q) (sW := p ≫ sX) hYv hpq.comp_eq_comp hW hqbir hR2 hT' hR' hcg hdimY
      hσY0 hρT0 hresT hBY hDY
  have hΩX' : Flips.IsCrepantBoundaryWith sX p σ Δ ΩX := by
    have e : Finsupp.single S 1 + (Δ - Finsupp.single S 1) = Δ := by abel
    rwa [e] at hΩX
  have hΩY' : Flips.IsCrepantBoundaryWith sY q σY (Mori.RationalMap.transformDivisor φ Δ) ΩY := by
    have e : Finsupp.single T 1 + (Mori.RationalMap.transformDivisor φ Δ -
        Finsupp.single T 1) = Mori.RationalMap.transformDivisor φ Δ := by abel
    rwa [e] at hΩY
  have hN0 := omega_diff_nonneg h hpq hσ hσY0 hΩX' hΩY'
  have hNQ : (ΩX - ΩY).coeff R = 0 := by
    have e1 := coeff_eq_zero_of_isRestriction_r hΘR
    have e2 := coeff_eq_zero_of_isRestriction_r hΨR
    have e : ΩX - ΩY = (ΩX - Finsupp.single R 1) - (ΩY - Finsupp.single R 1) := by abel
    rw [e, DivisorWithCoeffs.coeff_sub, e1, e2]; simp
  have hcart : ∀ Q ∈ (ΩX - ΩY).support, ∃ m : ℕ, 0 < m ∧
      Divisor.IsCartier ((m : ℤ) • (Finsupp.single Q 1 : Divisor W)) := fun Q _ =>
    ⟨1, one_pos, by simpa using MMP.Fourfold.isCartier_of_isSmoothScheme hsmW (Finsupp.single Q 1)⟩
  have hres' : (ΩX - ΩY).IsRestriction R.idealSheaf.subschemeι R (Θ_R - Ψ_R) := by
    have := RDivisor.IsRestriction.smul_add_smul hΘR hΨR 1 (-1)
    have e1 : (1 : ℝ) • (ΩX - Finsupp.single R 1) + (-1 : ℝ) • (ΩY - Finsupp.single R 1) =
        ΩX - ΩY := by module
    have e2 : (1 : ℝ) • Θ_R + (-1 : ℝ) • Ψ_R = Θ_R - Ψ_R := by module
    rwa [e1, e2] at this
  have hle : Ψ_R ≤ Θ_R :=
    sub_nonneg.mp ((RDivisor.isCartierCombination_and_isRestriction_nonneg
      R.idealSheaf.subschemeι R hR' (ΩX - ΩY) hN0 hNQ hcart).2 _ hres').1
  have hsmS : IsSmoothScheme (S.idealSheaf.subschemeι ≫ sX) := by
    have hmem : S ∈ (MMP.Intersection.reducedDivisor Δ).support := by
      rw [Finsupp.mem_support_iff]
      change (MMP.Intersection.reducedDivisor Δ).coeff S ≠ 0
      unfold MMP.Intersection.reducedDivisor
      rw [MMP.Intersection.coeff_reducedDivisorOf]
      have : S ∈ Δ.support := by
        rw [Finsupp.mem_support_iff]
        change Δ.coeff S ≠ 0
        rw [hΔS]; norm_num
      simp [this]
    exact h.isLogSmooth.isSNCDivisor.2.1 S hmem
  haveI : Smooth sX := (isSmoothScheme_iff _).mp hsmX
  haveI : Smooth (S.idealSheaf.subschemeι ≫ sX) := (isSmoothScheme_iff _).mp hsmS
  have hrestr : (Δ - Finsupp.single S 1).IsRestriction S.idealSheaf.subschemeι S
      (Mori.RationalMap.transformDivisor f.toRationalMap Θ_R) :=
    (RDivisor.isDifferent_iff_isRestriction sX hdimX' S.idealSheaf.subschemeι S hS' hres _ _).mp
      (hFIDX.2 σ ρ hσ hρ hres hDX)
  have hpbX' : Flips.IsRCartierPullback f
      (Divisor.toRDivisor (formDivisor (S.idealSheaf.subschemeι ≫ sX) ρ) +
        Mori.RationalMap.transformDivisor f.toRationalMap Θ_R)
      (Divisor.toRDivisor (formDivisor (R.idealSheaf.subschemeι ≫ p ≫ sX)
        (topFormsMap ℂ S.idealSheaf.subscheme.functionField
          R.idealSheaf.subscheme.functionField n ρ)) + Θ_R) := hpbX
  have hpbY' : Flips.IsRCartierPullback g
      (Divisor.toRDivisor (formDivisor (T.idealSheaf.subschemeι ≫ sY) ρT) +
        Mori.RationalMap.transformDivisor g.toRationalMap Ψ_R)
      (Divisor.toRDivisor (formDivisor (R.idealSheaf.subschemeι ≫ p ≫ sX)
        (topFormsMap ℂ T.idealSheaf.subscheme.functionField
          R.idealSheaf.subscheme.functionField n ρT)) + Ψ_R) := hpbY
  rw [hρT] at hpbY'
  refine ⟨W, p, q, R, f, g, Θ_R, Ψ_R, σ, ρ, ρT, ?_⟩
  exact
  { topologicalKrullDim_eq := hdimX'
    roundDown_eq := hS
    isCommonResolution := hpq
    smooth := hsmW'
    transformPrimeDivisor_inverse_fst := hR1
    transformPrimeDivisor_inverse_snd := hR2
    smooth_subscheme := hsmR'
    comp_fst := hcf
    comp_snd := hcg
    isDominant_fst := hdomf
    isDominant_snd := inferInstance
    comp_inducedMap := hind
    isRestriction := hrestr
    isFormIndependentDifferent := hFIDY
    le := hle
    ne_zero := hσ
    ne_zero_fst := hρ
    ne_zero_snd := hρT0
    isTopFormResidue := hres
    exists_isTopFormResidue := ⟨σY, heqσ, hresT⟩
    topFormsMap_eq := hρT.symm
    isRCartierPullback_fst := hpbX'
    isRCartierPullback_snd := hpbY' }

end MMP.BCHM.IsRestrictionSetting
