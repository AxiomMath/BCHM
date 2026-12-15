module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.KltTrivialFibration
public import MMP.AlgebraicGeometry.Singularities.Snc.GenericRelativeSnc
public import MMP.AlgebraicGeometry.Resolution.Principalization.SimultaneousLogResolution
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.KltTrivialSubLcGeneric
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Discriminant.QDivisor
public import MMP.AlgebraicGeometry.MMP.Contraction.SmallContractionBasics
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.KltTrivialSubLcGeneric
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.Discriminant.QDivisor

/-!
# The log resolution and the generic locus of a klt-trivial fibration

Let `f : (X, B) → Y` be a klt-trivial fibration over a field `k` of characteristic zero, with the
form `Ω`. There are a projective birational morphism `μ : X̃ ⟶ X` from a smooth variety, an snc
divisor `G` on `X̃` and a dense open `T°` of the smooth locus of `Y` such that, with `p = f ∘ μ`
and `B̃ = μ^*(K_X + B) - div_{X̃}(μ^*Ω)`:

* `Supp B̃ ⊆ Supp G`;
* `p` is a contraction;
* `p` is smooth at every point of `p⁻¹(T°)`;
* every component of `G` meeting `p⁻¹(T°)` dominates `Y` and has coefficient `< 1` in `B̃`;
* at every closed point `x` of `p⁻¹(T°)`, the images in the local ring `𝒪_{X̃_{p(x)},x}` of the
  fibre of local equations at `x` of the components of `G` through `x` are part of a regular
  system of parameters of that local ring.

The resolution is a projective log resolution of `(X, Supp B)`, `G` the reduced divisor on the
strict transform of `Supp B` and the exceptional divisors, and `T°` the open over which `G` is
relatively snc for `p`; the bound on the coefficients of the horizontal components is the bound
on the discrepancies of the divisors over `X` dominating `Y` in `Flips.IsKltTrivialFibration`.

## Main results

* `Flips.IsKltTrivialFibration.exists_resolution_relativeSNC`: the data `(μ, G, T°)`.

## Implementation notes

* `B̃` is a `ℚ`-divisor, given by the `ℚ`-Cartier pull-back relation
  `div_{X̃}(μ^*Ω) + B̃ = μ^*(K_X + B)` (`Mori.QDivisor.IsPullback`); the condition that `μ` maps
  the generic point of `X̃` outside `Supp (K_X + B)` is part of the existential.
* A component `E` of `G` is an element of `G.support`; it dominates `Y` when `p(η_E) = η_Y`.
* A point of the fibre `X̃_t = p.fiber t` is written as a point `z` of the scheme-theoretic fibre,
  with image `x = p.fiberι t z` in `X̃`, as in `Flips.IsSNCDivisor.exists_dense_open_relativeSNC`.
  The local equations of a component `E` of `G` through `x` are generators of the stalk of its
  ideal sheaf at `x`, and the conclusion is stated for every choice of them.
* [Ambro2004] works over `ℂ`; here `k` is any field of characteristic zero.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-- A dominant morphism of integral schemes maps the generic point of the source outside the
support of every `ℚ`-divisor. -/
private theorem map_componentGenericPoint_notMem_qSupp_res {V W : Scheme.{u}} [IsIntegral V]
    (g : V ⟶ W) [IsDominant g]
    (D : QDivisor W) (C : irreducibleComponents V) : g (componentGenericPoint V C) ∉ D.supp := by
  intro hmem
  obtain ⟨E, -, hE⟩ := DivisorWithCoeffs.mem_supp_iff.mp hmem
  have hZ : (C.1 : Set V) = Set.univ := by
    simpa only [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] using C.2
  have hgen : IsGenericPoint (componentGenericPoint V C) Set.univ := by
    have := isGenericPoint_componentGenericPoint V C
    rwa [hZ] at this
  have hfgen : closure {g (componentGenericPoint V C)} = Set.univ := by
    have := (hgen.image g.continuous).def
    rwa [Set.image_univ, g.denseRange.closure_range] at this
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hE
  have hall : ∀ y : W, y ≤ E.genericPoint := fun y => by
    refine specializes_iff_mem_closure.mpr ?_
    have hcl : closure {g (componentGenericPoint V C)} ⊆ closure {E.genericPoint} :=
      closure_minimal (Set.singleton_subset_iff.mpr hE) isClosed_closure
    refine hcl ?_
    rw [hfgen]
    trivial
  have hmax : IsMax E.genericPoint := fun y _ => hall y
  have h0 := Order.coheight_eq_zero.mpr hmax
  rw [E.coheight_genericPoint] at h0
  exact one_ne_zero h0

/-- The pull-back of a `ℚ`-Cartier `ℚ`-divisor is its pull-back as an `ℝ`-Cartier divisor. -/
private theorem isRCartierPullback_of_isPullback_res {X Y : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y] (f : Y ⟶ X) {B : QDivisor X}
    (hBq : B.IsQCartier)
    {hB : ∀ Z : irreducibleComponents Y, f (componentGenericPoint Y Z) ∉ B.supp}
    {B' : QDivisor Y} (h : B.IsPullback f hB B') :
    IsRCartierPullback f (QDivisor.toRDivisor B) (QDivisor.toRDivisor B') := by
  obtain ⟨m, hm, D, hD, hDc⟩ := hBq.exists_pos
  obtain ⟨D', hD', hp⟩ := h m hm D hD hDc
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  refine ⟨1, fun _ => 1 / (m : ℝ), fun _ => D, fun _ => D', fun _ => hDc, ?_, fun _ => ⟨_, hp⟩,
    ?_⟩ <;> rw [Fin.sum_univ_one] <;> ext E
  · have := congrArg (fun G : QDivisor X => G.coeff E) hD
    simp only [DivisorWithCoeffs.coeff_smul, Divisor.coeff_toQDivisor, zsmul_eq_mul,
      Int.cast_natCast] at this
    simp only [QDivisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_smul, Divisor.coeff_toRDivisor,
      smul_eq_mul]
    rw [show ((D.coeff E : ℤ) : ℝ) = ((D.coeff E : ℚ) : ℝ) by push_cast; rfl, this]
    push_cast; field_simp
  · have := congrArg (fun G : QDivisor Y => G.coeff E) hD'
    simp only [DivisorWithCoeffs.coeff_smul, Divisor.coeff_toQDivisor, zsmul_eq_mul,
      Int.cast_natCast] at this
    simp only [QDivisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_smul, Divisor.coeff_toRDivisor,
      smul_eq_mul]
    rw [show ((D'.coeff E : ℤ) : ℝ) = ((D'.coeff E : ℚ) : ℝ) by push_cast; rfl, this]
    push_cast; field_simp

/-- A point of an open subscheme which is closed in the open subscheme is closed in the scheme,
for schemes locally of finite type over a field. -/
private theorem isClosed_singleton_of_isOpenImmersion_res {k : Type u} [Field k]
    {Y W : Scheme.{u}}
    (sX : Y ⟶ Spec (.of k)) [LocallyOfFiniteType sX] (j : W ⟶ Y) [IsOpenImmersion j] {x : W}
    (hx : IsClosed ({x} : Set W)) : IsClosed ({j x} : Set Y) := by
  have := LocallyOfFiniteType.jacobsonSpace sX
  refine isClosed_singleton_of_isLocallyClosed_singleton ?_
  have h1 : ({j x} : Set Y) = j '' {x} := by simp
  rw [h1]
  exact (hx.isLocallyClosed).image j.isOpenEmbedding.toIsInducing
    j.isOpenEmbedding.isOpen_range.isLocallyClosed

/-- **The log resolution and the generic locus of a klt-trivial fibration.** Let
`f : (X, B) → Y` be a klt-trivial fibration over a field of characteristic zero, with the form
`Ω` and the data `(r, φ, D)`. There are a projective birational morphism `μ : X̃ ⟶ X` from a
smooth variety, the `ℚ`-divisor `B̃` with `div_{X̃}(μ^*Ω) + B̃ = μ^*(K_X + B)`, an snc divisor
`G` on `X̃` and a dense open `T°` of the smooth locus of `Y` such that, with `p = μ ≫ f`:
`Supp B̃ ⊆ Supp G`; `p` is a contraction; `p` is smooth at every point of `p⁻¹(T°)`; every
component `E` of `G` meeting `p⁻¹(T°)` dominates `Y` and has `coeff_E(B̃) < 1`; and for every
`t ∈ T°` and every point `z` of the fibre `X̃_t` with closed image `x` in `X̃`, the images in
`𝒪_{X̃_t,z}` of local equations at `x` of the components of `G` through `x` are part of a
regular system of parameters. -/
@[mmp "lem_cbf_discriminant_bad_locus_resolution"]
public theorem IsKltTrivialFibration.exists_resolution_relativeSNC {k : Type u} [Field k]
    [CharZero k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : X ⟶ Y} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : QDivisor X}
    {r : ℕ} {φ : (RationalFunctions X)ˣ} {D : QDivisor Y}
    (h : IsKltTrivialFibration sX sY f n Ω B r φ D) :
    ∃ (X' : Scheme.{u}) (_ : IsIntegral X') (_ : IsLocallyNoetherian X') (_ : IsNormal X')
      (μ : X' ⟶ X) (_ : IsProper μ) (hμ : IsBirationalMorphism μ),
      IsProjectiveMorphism μ ∧ Mori.IsVariety k (μ ≫ sX) ∧ IsSmoothScheme (μ ≫ sX) ∧
      haveI : IsDominant μ := hμ.isDominant
      haveI : CompactSpace X' := QuasiCompact.compactSpace_of_compactSpace μ
      ∃ (B' : QDivisor X') (G : Divisor X') (T₀ : Y.Opens),
        (∃ hB : ∀ Z : irreducibleComponents X',
            μ (componentGenericPoint X' Z) ∉ (Divisor.toQDivisor (divisorOfForm Ω) + B).supp,
          (Divisor.toQDivisor (divisorOfForm Ω) + B).IsPullback μ hB
            (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX μ Ω)) + B')) ∧
        IsSNCDivisor (μ ≫ sX) G ∧ Dense (T₀ : Set Y) ∧ T₀ ≤ Mori.smoothLocus sY ∧
        (∀ E, B'.coeff E ≠ 0 → E ∈ G.support) ∧
        IsContraction k sY (μ ≫ sX) (μ ≫ f) ∧
        (∀ x : X', (μ ≫ f) x ∈ T₀ → x ∈ Mori.smoothLocus (μ ≫ f)) ∧
        (∀ E ∈ G.support, (∃ x ∈ E.support, (μ ≫ f) x ∈ T₀) →
          (μ ≫ f) E.genericPoint = genericPoint Y ∧ B'.coeff E < 1) ∧
        ∀ t ∈ T₀, ∀ z : (μ ≫ f).fiber t, IsClosed ({(μ ≫ f).fiberι t z} : Set X') →
          ∀ g : {E : Mori.PrimeDivisor X' // E ∈ G.support ∧ (μ ≫ f).fiberι t z ∈ E.support} →
              X'.presheaf.stalk ((μ ≫ f).fiberι t z),
            (∀ E, IdealSheafData.stalk E.1.idealSheaf ((μ ≫ f).fiberι t z) = Ideal.span {g E}) →
            ∃ (m : ℕ) (w : Fin m → ((μ ≫ f).fiber t).presheaf.stalk z)
              (j : {E : Mori.PrimeDivisor X' // E ∈ G.support ∧
                (μ ≫ f).fiberι t z ∈ E.support} → Fin m),
              IsRegularSystemOfParameters w ∧ Function.Injective j ∧
                ∀ E, ((μ ≫ f).fiberι t).stalkMap z (g E) = w (j E) := by
  classical
  obtain ⟨hc, hX, hY, hΩ, hK, hQC, -, -, -, hdisc, -⟩ := h
  have hsX : f ≫ sY = sX := hc.comp_eq
  haveI : IsProper f := hc.isProper
  haveI hYvarY : AlgebraicGeometry.IsVariety k sY := hY.1
  have hKB : IsCartierCombination
      (Divisor.toRDivisor (divisorOfForm Ω) + QDivisor.toRDivisor B) := by
    have := isCartierCombination_of_isQCartier_aux hQC
    simpa only [map_add, QDivisor.toRDivisor_toQDivisor] using this
  let S : Finset (Mori.PrimeDivisor X) := (QDivisor.toRDivisor B).support
  let G₀ : RDivisor X := ∑ P ∈ S, Finsupp.single P (1 : ℝ)
  have hG₀ : ∀ P, G₀ P = if P ∈ S then 1 else 0 := by
    intro P
    simp only [G₀, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
  have hG₀b : IsBoundary G₀ := fun P => by
    change 0 ≤ G₀ P ∧ G₀ P ≤ 1
    rw [hG₀]
    split_ifs <;> norm_num
  obtain ⟨X', μ, hres, hproj⟩ := exists_isLogResolution_isProjectiveMorphism sX hX G₀ hG₀b
  obtain ⟨-, hYvar, hYsm, hfp, hfb, G, -, hGiff, hGsnc⟩ := id hres
  haveI := hfp
  haveI : IsNormal X' :=
    isNormal_of_isRegular X' (MMP.Threefold.Resolution.isRegular_of_isSmoothScheme hYsm)
  haveI : IsIntegral X' := hYvar.toIsIntegral
  haveI : LocallyOfFiniteType (μ ≫ sX) := hYvar.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian X' := LocallyOfFiniteType.isLocallyNoetherian (μ ≫ sX)
  haveI : CompactSpace X' := hYvar.toQuasiCompact.compactSpace_of_compactSpace
  haveI : IsDominant μ := hfb.isDominant
  haveI : AlgebraicGeometry.IsVariety k (μ ≫ sX) := hYvar
  have hY' : IsNormalVariety k (μ ≫ sX) := ⟨hYvar, inferInstance⟩
  have hn := hK.topologicalKrullDim_eq
  have hKY := isCanonicalDivisor_divisorOfForm_pullback_aux hX hΩ hK μ hY' hfb
  have hBs : ∀ Z : irreducibleComponents X',
      μ (componentGenericPoint X' Z) ∉ (Divisor.toQDivisor (divisorOfForm Ω) + B).supp :=
    fun Z => map_componentGenericPoint_notMem_qSupp_res μ _ Z
  obtain ⟨Gq, hGq⟩ := (hQC.existsUnique_isPullback hBs).exists
  set KY := divisorOfForm (pullbackRationalPluriForms sX μ Ω) with hKYdef
  let B' : QDivisor X' := Gq - Divisor.toQDivisor KY
  have hGqB : Divisor.toQDivisor KY + B' = Gq := by simp [B']
  have hΓ : IsRCartierPullback μ
      (Divisor.toRDivisor (divisorOfForm Ω) + QDivisor.toRDivisor B)
      (Divisor.toRDivisor KY + QDivisor.toRDivisor B') := by
    have h1 := isRCartierPullback_of_isPullback_res μ hQC hGq
    have e1 : QDivisor.toRDivisor (Divisor.toQDivisor (divisorOfForm Ω) + B) =
        Divisor.toRDivisor (divisorOfForm Ω) + QDivisor.toRDivisor B := by
      simp only [map_add, QDivisor.toRDivisor_toQDivisor]
    have e2 : Divisor.toRDivisor KY + QDivisor.toRDivisor B' = QDivisor.toRDivisor Gq := by
      rw [← hGqB]; simp only [map_add, QDivisor.toRDivisor_toQDivisor]
    rw [e1] at h1; rw [e2]; exact h1
  set Γ : RDivisor X' := QDivisor.toRDivisor B' with hΓdef
  have hΓc : ∀ P, Γ.coeff P = (B'.coeff P : ℝ) := fun P => QDivisor.coeff_toRDivisor B' P
  have hΓG : ∀ P, Γ.coeff P ≠ 0 → P ∈ G.support := by
    intro P hP
    by_cases hex : IsExceptionalPrimeDivisor sX μ P
    · rw [Finsupp.mem_support_iff]
      have := (hGiff P).mpr (Or.inr hex)
      rw [DivisorWithCoeffs.coeff_apply] at this
      rw [this]
      exact one_ne_zero
    · rw [Finsupp.mem_support_iff]
      have h1 := coeff_crepant_eq_birationalInverseTransform_aux hX hΩ hK hKB μ hY' hfb hΓ hex
      obtain ⟨Q, hQ⟩ := exists_strictTransform_of_not_isExceptional_aux hX hn μ hY' hfb hex
      rw [h1, DivisorWithCoeffs.coeff_apply, hQ] at hP
      have hQS : Q ∈ S := Finsupp.mem_support_iff.mpr hP
      have h2 := (hGiff P).mpr (Or.inl (by
        rw [DivisorWithCoeffs.coeff_apply, hQ, hG₀, if_pos hQS]
        exact one_ne_zero))
      rw [DivisorWithCoeffs.coeff_apply] at h2
      rw [h2]
      exact one_ne_zero
  have hKDY : IsCartierCombination (Divisor.toRDivisor KY + Γ) := by
    obtain ⟨m', r', L', L'', hLc, -, hpb, heq⟩ := hΓ
    refine ⟨m', r', L'', fun j => (hpb j).2.isCartier (hLc j), ?_⟩
    rw [heq]
    simp only [toRDivisor_eq_mapCoeffs]
  have hlt : ∀ P : Mori.PrimeDivisor X', f (μ P.genericPoint) = genericPoint Y →
      Γ.coeff P < 1 := by
    intro P hP
    have hσ0 := MMP.Fourfold.SNCWeight.SNCModel.pullbackRationalPluriForms_ne_zero' μ
      hfb.functionFieldMap_bijective
      (toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX) hn) hΩ
    let ER : ProperDivisorOver k (μ ≫ sX) :=
      ⟨DivisorOver.ofPrimeDivisor k hY' P, (inferInstance : IsProper (𝟙 X'))⟩
    have hER : ER.valuation = P.divisorialValuation := Valuation.ext fun φ => by
      change P.divisorialValuation (functionFieldMap (𝟙 X') φ) = _
      rw [functionFieldMap_id_apply]
    have h1 := isDiscrepancy_divisorialValuation hY' _ hσ0 hKY hKDY P
    rw [← hER] at h1
    have h2 := (isDiscrepancy_comap_functionFieldMap_iff hX hΩ hK hKB μ hY' hfb hΓ hKY ER _).mpr
      h1
    let DE : ProperDivisorOver k sX := ProperDivisorOver.mk ⟨X', μ, hY', hfb, P⟩ hfp
    have hDE : DE.valuation = ER.valuation.comap (functionFieldMap μ) := by
      rw [hER]
      exact Valuation.ext fun φ => rfl
    have h3 := hdisc DE hP _ (hDE ▸ h2)
    linarith
  haveI : IsDominant (μ ≫ f) := inferInstance
  haveI : IsProper (μ ≫ f) := inferInstance
  haveI : IsNoetherian X' := {}
  obtain ⟨T₀, hdense, hle, hrel⟩ := IsSNCDivisor.exists_dense_open_relativeSNC (sV := μ ≫ sX)
    (sT := sY) hYsm (μ ≫ f) (by rw [Category.assoc, hsX]) hGsnc
  haveI : LocallyOfFiniteType ((μ ≫ f) ≫ sY) := by
    rw [Category.assoc, hsX]; infer_instance
  haveI : LocallyOfFiniteType (μ ≫ f) := locallyOfFiniteType_of_comp (μ ≫ f) sY
  haveI : LocallyOfFinitePresentation (μ ≫ f) :=
    instLocallyOfFinitePresentationOfIsLocallyNoetherianOfLocallyOfFiniteType _
  have hcontr : IsContraction k sY (μ ≫ sX) (μ ≫ f) := by
    obtain ⟨hμapp, -⟩ := isIso_app_and_exists_isBiregular_of_isBirationalMorphism hX μ hYvar hfb
    refine ⟨hY.1, hYvar, by rw [Category.assoc, hsX], inferInstance, fun U => ?_⟩
    rw [Scheme.Hom.comp_app]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (hc.isIso_app U) (hμapp (f ⁻¹ᵁ U))
  have hsmAll : ∀ x : X', (μ ≫ f) x ∈ T₀ → x ∈ (μ ≫ f).smoothLocus := by
    refine IsSubLcOverGenericPoint.mem_smoothLocus_of_forall_closed (sV := μ ≫ sX) (μ ≫ f) T₀ ?_
    intro x hxcl hx
    obtain ⟨t, z, rfl⟩ : ∃ t z, (μ ≫ f).fiberι t z = x :=
      ⟨_, (μ ≫ f).asFiber x, Scheme.Hom.fiberι_asFiber (μ ≫ f) x⟩
    have hpx : (μ ≫ f) ((μ ≫ f).fiberι t z) = t :=
      (Set.ext_iff.mp (Scheme.Hom.range_fiberι (μ ≫ f) t) _).mp ⟨z, rfl⟩
    have ht : t ∈ T₀ := hpx ▸ hx
    have := (hrel t ht z hxcl).2.1
    rwa [smoothLocus_eq_smoothLocus] at this
  have hhor : ∀ E ∈ G.support, (∃ x ∈ E.support, (μ ≫ f) x ∈ T₀) →
      (μ ≫ f) E.genericPoint = genericPoint Y := by
    rintro E hE ⟨x₁, hx₁E, hx₁T⟩
    have hcl : IsClosed (((μ ≫ f) ⁻¹ᵁ T₀).ι ⁻¹' (E.support : Set X')) := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact isClosed_closure.preimage ((μ ≫ f) ⁻¹ᵁ T₀).ι.continuous
    haveI : CompactSpace ((μ ≫ f) ⁻¹ᵁ T₀) :=
      isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
    obtain ⟨x, hxS, hxcl⟩ := hcl.exists_closed_singleton
      (⟨⟨x₁, hx₁T⟩, hx₁E⟩ : (((μ ≫ f) ⁻¹ᵁ T₀).ι ⁻¹' (E.support : Set X')).Nonempty)
    have hx' : IsClosed ({((μ ≫ f) ⁻¹ᵁ T₀).ι x} : Set X') :=
      isClosed_singleton_of_isOpenImmersion_res (μ ≫ sX) _ hxcl
    have hxT : (μ ≫ f) (((μ ≫ f) ⁻¹ᵁ T₀).ι x) ∈ T₀ := x.2
    obtain ⟨t, z, hz⟩ : ∃ t z, (μ ≫ f).fiberι t z = ((μ ≫ f) ⁻¹ᵁ T₀).ι x :=
      ⟨_, (μ ≫ f).asFiber _, Scheme.Hom.fiberι_asFiber _ _⟩
    have hpx : (μ ≫ f) ((μ ≫ f).fiberι t z) = t :=
      (Set.ext_iff.mp (Scheme.Hom.range_fiberι (μ ≫ f) t) _).mp ⟨z, rfl⟩
    have ht : t ∈ T₀ := by rw [← hpx, hz]; exact hxT
    have hcl' : IsClosed ({(μ ≫ f).fiberι t z} : Set X') := by rw [hz]; exact hx'
    exact (hrel t ht z hcl').1 E hE (by rw [hz]; exact hxS)
  refine ⟨X', inferInstance, inferInstance, inferInstance, μ, hfp, hfb, hproj, hYvar, hYsm, ?_⟩
  refine ⟨B', G, T₀, ⟨hBs, by rw [hGqB]; exact hGq⟩, hGsnc, hdense, hle,
    fun E hE => hΓG E (by rw [hΓc]; exact_mod_cast hE), hcontr,
    fun x hx => by rw [smoothLocus_eq_smoothLocus]; exact hsmAll x hx, ?_, ?_⟩
  · intro E hE hex
    refine ⟨hhor E hE hex, ?_⟩
    have := hlt E (hhor E hE hex)
    rw [hΓc] at this
    exact_mod_cast this
  · intro t ht z hz g hg
    exact (hrel t ht z hz).2.2 g hg

end MMP.Flips
