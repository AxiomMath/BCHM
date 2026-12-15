module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Fourfold.FixedParts
public import MMP.AlgebraicGeometry.MMP.Fourfold.FiniteGeneration
public import MMP.AlgebraicGeometry.MMP.Fourfold.ElementaryAlgebra
public import MMP.AlgebraicGeometry.MMP.BasepointFree.UniformRelativeFreeness
public import MMP.AlgebraicGeometry.MMP.MinimalModel.RealKltCompactification
public import MMP.AlgebraicGeometry.Singularities.RealKltPolytope
public import MMP.AlgebraicGeometry.MMP.Compactification.KltCompactificationExistsAux
public import MMP.AlgebraicGeometry.SpreadingOut.CartesianFibres
public import MMP.AlgebraicGeometry.Morphisms.Birational.CompResolution
public import MMP.AlgebraicGeometry.Morphisms.Birational.PartialMapComp
public import MMP.AlgebraicGeometry.Morphisms.Birational.Representatives
public import MMP.AlgebraicGeometry.Positivity.SemiampleDescent
public import MMP.AlgebraicGeometry.MMP.Threefold.DiscrepancyComparison
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyWithRestrictOpen
public import MMP.AlgebraicGeometry.SpreadingOut.CanonicalDivisor
public import MMP.AlgebraicGeometry.Divisor.Canonical.DivisorOfForm
public import MMP.AlgebraicGeometry.Divisor.Canonical.Compatible
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.Uniqueness
public import MMP.AlgebraicGeometry.Singularities.RelativeCanonical.LinEquiv
public import MMP.AlgebraicGeometry.Singularities.DivisorOverValuationIso
public import MMP.AlgebraicGeometry.Singularities.LocalGenerator
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforward

/-!
Helpers of card `lem_bqp_affine_birational_model`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bqp_affine_birational_model` is a card.
-/

@[expose] public section

namespace Helpers_lem_bqp_affine_birational_model

open CategoryTheory AlgebraicGeometry
open MMP.Mori MMP.Flips MMP.Fourfold
open AlgebraicGeometry.OpenWeilRestriction




section ConvexNeighbourhood

/-- A real vector satisfying every rational linear relation of a finite family of rational vectors
lies in their real span. -/
theorem mem_span_of_forall_rat {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (a : κ → ι → ℚ) (x : ι → ℝ)
    (hx : ∀ c : ι → ℚ, (∀ k, ∑ i, c i * a k i = 0) → ∑ i, (c i : ℝ) * x i = 0) :
    x ∈ Submodule.span ℝ (Set.range fun k i => (a k i : ℝ)) := by
  classical
  have h := MMP.Fourfold.mem_span_rational_solutions {c | ∀ k, ∑ i, c i * a k i = 0} x
    hx
  refine Submodule.span_le.mpr ?_ h
  rintro _ ⟨y, hy, rfl⟩
  have hyW : y ∈ Submodule.span ℚ (Set.range a) := by
    by_contra hnot
    obtain ⟨g, hg, hgW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    let c : ι → ℚ := fun i => g (Pi.single i 1)
    have hgx : ∀ z : ι → ℚ, g z = ∑ i, c i * z i := fun z => by
      rw [LinearMap.pi_apply_eq_sum_univ g z]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [c, smul_eq_mul]
      rw [mul_comm]
      congr 2
      ext j
      simp [Pi.single_apply, eq_comm]
    have hc : ∀ k, ∑ i, c i * a k i = 0 := fun k => by
      rw [← hgx]
      have : g (a k) ∈ (Submodule.span ℚ (Set.range a)).map g :=
        ⟨a k, Submodule.subset_span ⟨k, rfl⟩, rfl⟩
      rw [hgW] at this
      exact (Submodule.mem_bot ℚ).mp this
    exact hg (by rw [hgx]; exact hy c hc)
  obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hyW
  rw [← hβ]
  have : (fun i => ((∑ k, β k • a k) i : ℝ)) = ∑ k, (β k : ℝ) • fun i => (a k i : ℝ) := by
    ext i
    simp [Finset.sum_apply]
  show (fun i => ((∑ k, β k • a k) i : ℝ)) ∈ _
  rw [this]
  exact Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- A linear map from a finite-dimensional space has a bounded right inverse on its range. -/
theorem exists_bound_preimage {κ E : Type*} [Fintype κ] [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (A : (κ → ℝ) →ₗ[ℝ] E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ LinearMap.range A, ∃ μ, A μ = w ∧ ‖μ‖ ≤ C * ‖w‖ := by
  obtain ⟨g, hg⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  let gc := LinearMap.toContinuousLinearMap g
  refine ⟨‖gc‖, norm_nonneg _, fun w hw => ⟨g ⟨w, hw⟩, ?_, ?_⟩⟩
  · simpa using congrArg Subtype.val (LinearMap.congr_fun hg ⟨w, hw⟩)
  · exact gc.le_opNorm ⟨w, hw⟩



end ConvexNeighbourhood

section UniformFreeness

/-- The coefficients of `∑ᵢ xᵢ Pᵢ` for distinct primes `Pᵢ`. -/
theorem coeff_sum_single_of_injective {R : Type*} [AddCommMonoid R] {Y : Scheme.{0}}
    {r : ℕ} {pr : Fin r → MMP.Mori.PrimeDivisor Y} (hpr : Function.Injective pr) (x : Fin r → R) :
    (∀ j, DivisorWithCoeffs.coeff (∑ i, Finsupp.single (pr i) (x i)) (pr j) = x j) ∧
      ∀ P, P ∉ Set.range pr → DivisorWithCoeffs.coeff (∑ i, Finsupp.single (pr i) (x i)) P = 0 := by
  classical
  refine ⟨fun j => ?_, fun P hP => ?_⟩
  · rw [DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply,
      Finset.sum_eq_single j (fun i _ hij => Finsupp.single_eq_of_ne' (hpr.ne hij))
        (fun h => absurd (Finset.mem_univ j) h), Finsupp.single_eq_same]
  · rw [DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
    exact Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne' fun h => hP ⟨i, h⟩

theorem toRDivisor_sum_single_of_injective {Y : Scheme.{0}} {r : ℕ}
    {pr : Fin r → MMP.Mori.PrimeDivisor Y}
    (hpr : Function.Injective pr) (v : Fin r → ℚ) :
    (∑ i, Finsupp.single (pr i) (v i : ℝ) : RDivisor Y) =
      QDivisor.toRDivisor (∑ i, Finsupp.single (pr i) (v i)) := by
  ext P
  change DivisorWithCoeffs.coeff (∑ i, Finsupp.single (pr i) (v i : ℝ)) P =
    (QDivisor.toRDivisor (∑ i, Finsupp.single (pr i) (v i))).coeff P
  rw [QDivisor.coeff_toRDivisor]
  by_cases hP : P ∈ Set.range pr
  · obtain ⟨j, rfl⟩ := hP
    rw [(coeff_sum_single_of_injective hpr _).1 j, (coeff_sum_single_of_injective hpr v).1 j]
  · rw [(coeff_sum_single_of_injective hpr _).2 P hP,
      (coeff_sum_single_of_injective hpr v).2 P hP, Rat.cast_zero]

theorem sum_single_coeff_of_injective {Y : Scheme.{0}} {r : ℕ}
    {pr : Fin r → MMP.Mori.PrimeDivisor Y}
    (hpr : Function.Injective pr) {Δ : RDivisor Y}
    (hΔ : ∀ P, P ∉ Set.range pr → Δ.coeff P = 0) :
    (∑ i, Finsupp.single (pr i) (Δ.coeff (pr i)) : RDivisor Y) = Δ := by
  ext P
  change DivisorWithCoeffs.coeff (∑ i, Finsupp.single (pr i) (Δ.coeff (pr i))) P = Δ.coeff P
  by_cases hP : P ∈ Set.range pr
  · obtain ⟨j, rfl⟩ := hP
    rw [(coeff_sum_single_of_injective hpr _).1 j]
  · rw [(coeff_sum_single_of_injective hpr _).2 P hP, hΔ P hP]

/-- On a klt pair every boundary coefficient is `< 1`. -/
theorem coeff_lt_one_of_isKltPair {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] {Θ : QDivisor Y} (hΘ : IsKltPair sY Θ)
    (P : MMP.Mori.PrimeDivisor Y) : Θ.coeff P < 1 := by
  obtain ⟨-, n, K, hK, -⟩ := id hΘ.1.isPair
  exact MMP.Mori.roundDown_nonpos_iff.mp ((isKltPair_iff_mori_isKltPair sY hK hΘ.1).mp hΘ).2.2 P


end UniformFreeness

section FreePolytope



end FreePolytope

section ProjectiveBase

theorem genericPoint_mem_of_nonempty' {X : Scheme.{0}} [IrreducibleSpace X] {U : X.Opens}
    (hU : (U : Set X).Nonempty) : genericPoint X ∈ U :=
  (genericPoint_specializes _).mem_open U.2 hU.choose_spec

theorem isDominant_fromSpecStalk_genericPoint' (X : Scheme.{0}) [IrreducibleSpace X] :
    IsDominant (X.fromSpecStalk (genericPoint X)) := by
  refine ⟨Dense.mono (Set.singleton_subset_iff.mpr ⟨_, Scheme.fromSpecStalk_closedPoint⟩) ?_⟩
  rw [dense_iff_closure_eq, (genericPoint_spec X).def]

/-- If `ψ'` is an inverse of `ψ : X ⤏ Y` and `φ : Spec k(X) ⟶ Spec k(Y)` lifts
`Spec k(X) ⟶ Y` along `ψ`, then `Spec k(X) ⟶ Spec k(Y) ⟶ X` along `ψ'` is the canonical map. -/
theorem comp_fromFunctionField_eq_of_isInverse' {X Y : Scheme.{0}} [IsIntegral X]
    [IsIntegral Y]
    {ψ : X.RationalMap Y} {ψ' : Y.RationalMap X} (hinv : MMP.Mori.RationalMap.IsInverse ψ ψ')
    (φ : Spec X.functionField ⟶ Spec Y.functionField)
    (hφ : φ ≫ Y.fromSpecStalk (genericPoint Y) = ψ.fromFunctionField) :
    φ ≫ ψ'.fromFunctionField = X.fromSpecStalk (genericPoint X) := by
  obtain ⟨e, he1, he2⟩ := hinv
  have hx : genericPoint X ∈ e.source := genericPoint_mem_of_nonempty' e.dense_source.nonempty
  have hy : genericPoint Y ∈ e.target := genericPoint_mem_of_nonempty' e.dense_target.nonempty
  have hψ : ψ.fromFunctionField = e.source.fromSpecStalkOfMem (genericPoint X) hx ≫
      e.iso.hom ≫ e.target.ι := by
    rw [← he1, Scheme.RationalMap.fromFunctionField_toRationalMap]
    rfl
  have hψ' : ψ'.fromFunctionField = e.target.fromSpecStalkOfMem (genericPoint Y) hy ≫
      e.iso.inv ≫ e.source.ι := by
    rw [← he2, Scheme.RationalMap.fromFunctionField_toRationalMap]
    rfl
  have c : φ ≫ e.target.fromSpecStalkOfMem (genericPoint Y) hy =
      e.source.fromSpecStalkOfMem (genericPoint X) hx ≫ e.iso.hom := by
    rw [← cancel_mono e.target.ι, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι, hφ, hψ,
      Category.assoc]
  rw [hψ', ← Category.assoc, c, Category.assoc, Iso.hom_inv_id_assoc,
    Scheme.Opens.fromSpecStalkOfMem_ι]

/-- On a common model `p : T ⟶ X`, `q : T ⟶ Y` of a rational map `φ` over `Z`, with `Z`
separated, the two composites `T ⟶ Z` agree. -/
theorem comp_eq_comp_of_isOver_of_comp_eq' {X Y Z T S : Scheme.{0}} (sZ : Z ⟶ S)
    [IsSeparated sZ]
    [IsIntegral T] [IsIntegral X] (fX : X ⟶ Z) (fY : Y ⟶ Z) {φ : X.RationalMap Y}
    (hover : MMP.Flips.RationalMap.IsOver fX fY φ) (p : T ⟶ X) (q : T ⟶ Y) [IsDominant p]
    {h : X.RationalMap T} (hh : MMP.Mori.RationalMap.IsInverse p.toRationalMap h)
    (hhq : h.compHom q = φ) (hs : (p ≫ fX) ≫ sZ = (q ≫ fY) ≫ sZ) : p ≫ fX = q ≫ fY := by
  have := isDominant_fromSpecStalk_genericPoint' T
  refine ext_of_isDominant_of_isSeparated sZ hs (T.fromSpecStalk (genericPoint T)) ?_
  set σ : Spec T.functionField ⟶ Spec X.functionField :=
    Spec.map (CommRingCat.ofHom (functionFieldMap p))
  have hσ : σ ≫ X.fromSpecStalk (genericPoint X) = T.fromSpecStalk (genericPoint T) ≫ p :=
    functionFieldMap_fromSpecStalk p
  have h1 : σ ≫ h.fromFunctionField = T.fromSpecStalk (genericPoint T) :=
    comp_fromFunctionField_eq_of_isInverse' hh σ
      (by rw [hσ, MMP.Flips.RationalMap.fromFunctionField_hom])
  have h2 : φ.fromFunctionField ≫ fY = X.fromSpecStalk (genericPoint X) ≫ fX := by
    rw [← MMP.Flips.RationalMap.fromFunctionField_compHom, hover,
      MMP.Flips.RationalMap.fromFunctionField_hom]
  calc T.fromSpecStalk (genericPoint T) ≫ p ≫ fX
      = σ ≫ X.fromSpecStalk (genericPoint X) ≫ fX := by rw [reassoc_of% hσ]
    _ = σ ≫ φ.fromFunctionField ≫ fY := by rw [h2]
    _ = σ ≫ h.fromFunctionField ≫ q ≫ fY := by
      rw [← hhq, MMP.Flips.RationalMap.fromFunctionField_compHom, Category.assoc]
    _ = T.fromSpecStalk (genericPoint T) ≫ q ≫ fY := by rw [reassoc_of% h1]




end ProjectiveBase

section Compactification

/-- If `i ≫ f̄ = f ≫ j` with `i`, `j` open immersions and `f` birational, then `f̄` is birational:
on a nonempty open `W` of the source where `f` is an open immersion, `f̄` restricted to the image
of `W` is the open immersion `W ⟶ T ⟶ T̄`. -/
theorem isBirationalMorphism_of_comp_eq' {S T Sb Tb : Scheme.{0}} [IrreducibleSpace Sb]
    [IrreducibleSpace Tb] [Nonempty S] {f : S ⟶ T} {fb : Sb ⟶ Tb} {i : S ⟶ Sb} {j : T ⟶ Tb}
    [IsOpenImmersion i] [IsOpenImmersion j] (h : i ≫ fb = f ≫ j)
    (hf : IsBirationalMorphism f) : IsBirationalMorphism fb := by
  obtain ⟨W, hW, hWo⟩ := hf.exists_isOpenImmersion
  have hc : (i.isoImage W).hom ≫ (i ''ᵁ W).ι = W.ι ≫ i := Scheme.Hom.isoImage_hom_ι _ _
  have e : (i ''ᵁ W).ι ≫ fb = (i.isoImage W).inv ≫ (W.ι ≫ f) ≫ j := by
    rw [← cancel_epi (i.isoImage W).hom, reassoc_of% hc, Iso.hom_inv_id_assoc]
    simp only [Category.assoc]
    rw [h]
  have : IsOpenImmersion ((i ''ᵁ W).ι ≫ fb) := by rw [e]; infer_instance
  obtain ⟨w, hw⟩ := hW
  exact MMP.Spreading.isBirationalMorphism_of_isOpenImmersion_ι_comp' fb (i ''ᵁ W)
    ⟨i w, w, hw, rfl⟩

/-- A dense open subvariety has the dimension of the ambient variety. -/
theorem topologicalKrullDim_eq_of_isOpenImmersion' {S Sb : Scheme.{0}}
    (sS : S ⟶ Spec (.of ℂ)) (sSb : Sb ⟶ Spec (.of ℂ)) [MMP.Mori.IsVariety ℂ sS]
    [MMP.Mori.IsVariety ℂ sSb] [Nonempty S] (i : S ⟶ Sb) [IsOpenImmersion i] :
    topologicalKrullDim Sb = topologicalKrullDim S := by
  have : IsIntegral S := AlgebraicGeometry.IsVariety.toIsIntegral (f := sS)
  have : IsIntegral Sb := AlgebraicGeometry.IsVariety.toIsIntegral (f := sSb)
  have : IsOpenImmersion ((⊤ : S.Opens).ι ≫ i) := inferInstance
  obtain ⟨x⟩ := ‹Nonempty S›
  exact MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sSb sS
    (MMP.Spreading.isBirationalMorphism_of_isOpenImmersion_ι_comp' i ⊤ ⟨x, trivial⟩)

open MMP.Positivity in
/-- A canonical divisor `K` of a dense open subvariety `i : S ⟶ S̄` of a normal variety extends to
a canonical divisor `K̄` of `S̄` with the same coefficient along the closure of every prime divisor
of `S`: write `K = div(ω)` for a rational top form `ω` on `S` and take `K̄ = div(ω̄)` for the form
`ω̄` on `S̄` with `i^* ω̄ = ω`, which exists since `i` induces an isomorphism of function fields.
-/
theorem exists_isCanonicalDivisor_coeff_primeDivisorMap' {S Sb : Scheme.{0}}
    [IsIntegral S] [IsLocallyNoetherian S] [IsNormal S] [CompactSpace S] [IsIntegral Sb]
    [IsLocallyNoetherian Sb] [IsNormal Sb] [CompactSpace Sb] {sSb : Sb ⟶ Spec (.of ℂ)}
    (hSb : IsNormalVariety ℂ sSb) (i : S ⟶ Sb) [IsOpenImmersion i] [Nonempty S] {n : ℕ}
    {K : Divisor S} (hK : K.IsCanonicalDivisor (i ≫ sSb) n) :
    ∃ Kb : Divisor Sb, Kb.IsCanonicalDivisor sSb n ∧
      ∀ P, Kb.coeff (OpenWeilRestriction.primeDivisorMap i P) = K.coeff P := by
  have : LocallyOfFiniteType sSb := hSb.1.toLocallyOfFiniteType
  have : MMP.Mori.IsVariety ℂ sSb := hSb.1
  have : QuasiCompact (i ≫ sSb) := inferInstance
  have hS : IsNormalVariety ℂ (i ≫ sSb) := ⟨(MMP.Mori.isVariety_iff ℂ _).mpr
    ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩, inferInstance⟩
  have : MMP.Mori.IsVariety ℂ (i ≫ sSb) := hS.1
  have : LocallyOfFiniteType (i ≫ sSb) := inferInstance
  obtain ⟨x⟩ := ‹Nonempty S›
  have hib : IsBirationalMorphism i := by
    have : IsOpenImmersion ((⊤ : S.Opens).ι ≫ i) := inferInstance
    exact MMP.Spreading.isBirationalMorphism_of_isOpenImmersion_ι_comp' i ⊤ ⟨x, trivial⟩
  have := hib.isDominant
  have hbij := hib.functionFieldMap_bijective
  have hn : topologicalKrullDim Sb = n := by
    rw [topologicalKrullDim_eq_of_isOpenImmersion' (i ≫ sSb) sSb i, hK.topologicalKrullDim_eq]
  have hd := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sSb) hn
  obtain ⟨ω₁, hω₁0, hω₁⟩ := IsCanonicalDivisor.exists_ordForm_eq hS hK
  let := functionFieldAlgebra sSb
  let := functionFieldAlgebra (i ≫ sSb)
  let := functionFieldMapAlgebra i
  have := isScalarTower_functionFieldMap sSb i
  obtain ⟨ω, hω⟩ := exists_isPullbackGenerator_of_bijective sSb i hbij hd
  obtain ⟨g, hg⟩ := hbij.2
    ((ZTensorPower.basis (basisOfSpanSingleton hω.2.1 hω.2.2) 1).repr ω₁ ())
  let τ : RationalPluriForms sSb n 1 :=
    g • ZTensorPower.basis (basisOfSpanSingleton hω.1 hω.ne_zero) 1 ()
  have hpull : pullbackRationalPluriForms sSb i τ = ω₁ := by
    change pullbackForms (K := Sb.functionField) (K' := S.functionField) 1 τ = ω₁
    rw [pullbackForms_eq hω, pullbackFormsAlong]
    simp only [τ, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]
    change functionFieldMap i g • _ = ω₁
    rw [hg]
    exact basis_unit_repr_smul _ ω₁
  have hτ0 : τ ≠ 0 := by
    intro h0
    apply hω₁0
    rw [← hpull, h0]
    change pullbackForms (K := Sb.functionField) (K' := S.functionField) 1 0 = 0
    rw [pullbackForms_eq hω, pullbackFormsAlong]
    simp
  obtain ⟨Kb₀, hKb₀⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isNormalVariety sSb hSb hn
  have hlin := linearlyEquivalent_divisorOfForm_zsmul hSb hKb₀ hτ0
  rw [one_zsmul] at hlin
  refine ⟨divisorOfForm τ, hKb₀.of_linearlyEquivalent hlin, fun P => ?_⟩
  rw [coeff_divisorOfForm, ← hω₁ P, ← hpull]
  exact (ordForm_pullbackRationalPluriForms_of_isIso i hbij hd P _
    (OpenWeilRestriction.genericPoint_primeDivisorMap i P).symm τ).symm



end Compactification

section IsoTransport


theorem isSeparated_terminal_of'' {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    (hX : IsNormalVariety ℂ sX) : IsSeparated (X ↘ ⊤_ Scheme) := by
  haveI := hX.1.toIsSeparated
  rw [show (X ↘ ⊤_ Scheme) = sX ≫ (Spec (.of ℂ) ↘ ⊤_ Scheme) from
    Limits.terminal.hom_ext _ _]
  infer_instance


end IsoTransport

section RestrictPolytope

section Hull

variable {α β : Type*}

/-- A rational linear form evaluated on a real finitely supported function, summed over either
support. -/
theorem sum_ratCast_mul_comm' (c : α →₀ ℚ) (D : α →₀ ℝ) :
    (c.sum fun P cP => (cP : ℝ) * D P) = D.sum fun P t => (c P : ℝ) * t := by
  classical
  rw [Finsupp.sum_of_support_subset c Finset.subset_union_left _ (by simp),
    Finsupp.sum_of_support_subset D Finset.subset_union_right _ (by simp)]

/-- A rational linear form on `β`, evaluated on the push-forward of `D` along an injective map, is
the pulled-back form evaluated on `D`. -/
theorem sum_ratCast_mul_mapDomain' {g : α → β} (hg : Function.Injective g) (c : β →₀ ℚ)
    (D : α →₀ ℝ) :
    (c.sum fun P cP => (cP : ℝ) * Finsupp.mapDomain g D P) =
      (Finsupp.comapDomain g c hg.injOn).sum fun W cW => (cW : ℝ) * D W := by
  rw [sum_ratCast_mul_comm', sum_ratCast_mul_comm',
    Finsupp.sum_mapDomain_index (fun _ => mul_zero _) fun _ _ _ => mul_add _ _ _]
  rfl

/-- Push-forward of real divisors along an injective map of prime divisors identifies the smallest
rational affine hull of `Θ` with that of its push-forward. -/
theorem isInSmallestRationalAffineHull_mapDomain_iff' {X Y : Scheme.{0}}
    {g : MMP.Mori.PrimeDivisor X → MMP.Mori.PrimeDivisor Y} (hg : Function.Injective g)
    (Θ : RDivisor X) (Ψ : RDivisor Y) :
    IsInSmallestRationalAffineHull (Finsupp.mapDomain g Θ) Ψ ↔
      ∃ Φ : RDivisor X, IsInSmallestRationalAffineHull Θ Φ ∧ Ψ = Finsupp.mapDomain g Φ := by
  classical
  simp only [IsInSmallestRationalAffineHull, DivisorWithCoeffs.coeff_apply]
  rw [Finsupp.mapDomain_support_of_injective hg]
  constructor
  · rintro ⟨hsupp, heq⟩
    have hrange : (Ψ.support : Set _) ⊆ Set.range g := fun P hP => by
      obtain ⟨W, -, rfl⟩ := Finset.mem_image.mp (hsupp hP)
      exact ⟨W, rfl⟩
    have hΨ : Ψ = Finsupp.mapDomain g (Finsupp.comapDomain g Ψ hg.injOn) :=
      (Finsupp.mapDomain_comapDomain g hg Ψ hrange).symm
    refine ⟨Finsupp.comapDomain g Ψ hg.injOn, ⟨fun W hW => ?_, fun c q hc => ?_⟩, hΨ⟩
    · rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply] at hW
      obtain ⟨W', hW', hgW⟩ := Finset.mem_image.mp (hsupp (Finsupp.mem_support_iff.mpr hW))
      rwa [← hg hgW]
    · have h := heq (Finsupp.mapDomain g c) q
        (by rwa [sum_ratCast_mul_mapDomain' hg, Finsupp.comapDomain_mapDomain g hg])
      rwa [hΨ, sum_ratCast_mul_mapDomain' hg, Finsupp.comapDomain_mapDomain g hg] at h
  · rintro ⟨Φ, ⟨hsupp, heq⟩, rfl⟩
    refine ⟨?_, fun c q hc => ?_⟩
    · rw [Finsupp.mapDomain_support_of_injective hg]
      exact Finset.image_subset_image hsupp
    · rw [sum_ratCast_mul_mapDomain' hg] at hc ⊢
      exact heq _ q hc

end Hull


end RestrictPolytope

section TransportModel


/-- Every prime divisor of the target of an isomorphism is a push-forward. -/
theorem exists_primeDivisorMap_eq_of_isIso {X X' : Scheme.{0}} (e : X ⟶ X') [IsIso e]
    (Q : MMP.Mori.PrimeDivisor X') : ∃ P, OpenWeilRestriction.primeDivisorMap e P = Q := by
  refine (OpenWeilRestriction.mem_range_primeDivisorMap_iff e Q).2 ?_
  refine ⟨inv e Q.genericPoint, ?_⟩
  rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
  rfl

theorem rationalMap_compHom_compHom {X₁ X₂ X₃ X₄ : Scheme.{0}} (φ : X₁.RationalMap X₂)
    (a : X₂ ⟶ X₃) (b : X₃ ⟶ X₄) : (φ.compHom a).compHom b = φ.compHom (a ≫ b) := by
  obtain ⟨φ, rfl⟩ := φ.exists_rep
  rw [← Scheme.RationalMap.compHom_toRationalMap, ← Scheme.RationalMap.compHom_toRationalMap,
    ← Scheme.RationalMap.compHom_toRationalMap]
  congr 1

theorem toRationalMap_compHom' {X Z T : Scheme.{0}} (f : X ⟶ Z) (g : Z ⟶ T) :
    f.toRationalMap.compHom g = (f ≫ g).toRationalMap := by
  rw [Scheme.Hom.toRationalMap, ← Scheme.RationalMap.compHom_toRationalMap,
    Scheme.Hom.toPartialMap_compHom]


/-- Nefness over a base transports along an isomorphism of the base. -/
theorem isRelativelyNef_comp_iso {X B B' : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [QuasiCompact sX] [IsLocallyNoetherian X] [IsNormal X] {f : X ⟶ B'} (g : B' ⟶ B) [IsIso g]
    {D : RDivisor X} (h : MMP.Flips.IsRelativelyNef ℂ sX f D) :
    MMP.Flips.IsRelativelyNef ℂ sX (f ≫ g) D := by
  obtain ⟨m, r, L, hL, hD, hnef⟩ := h
  refine ⟨m, r, L, hL, hD, fun C hC x hx => hnef C ?_ x hx⟩
  intro y hy
  have := hC y hy
  simp only [Scheme.Hom.comp_apply] at this
  exact g.isOpenEmbedding.injective this




theorem inv_comp_comp {X X' Y : Scheme.{0}} [IsIntegral X] [IsIntegral X'] [Nonempty Y]
    (e : X ⟶ X') [IsIso e] (φ' : X'.RationalMap Y) :
    (inv e).toRationalMap.comp (e.toRationalMap.comp φ') = φ' := by
  rw [← Scheme.RationalMap.comp_assoc]
  have key : ∀ (r : X'.RationalMap X') (_ : r.IsDominant), r = Scheme.RationalMap.id X' →
      r.comp φ' = φ' := by
    rintro r _ rfl
    exact Scheme.RationalMap.id_comp φ'
  refine key _ inferInstance ?_
  rw [Scheme.RationalMap.comp_toRationalMap, toRationalMap_compHom', IsIso.inv_hom_id]






end TransportModel

section RestrictDivisors


/-- A partial map over a base over a separated `Ū`: the compatibility holds on all of the
domain. -/
theorem partialMap_comp_eq' {Xbar Ybar Ubar : Scheme.{0}} [IrreducibleSpace Xbar]
    [IsReduced Xbar] [Ubar.IsSeparated]
    {πbar : Xbar ⟶ Ubar} {ψbar : Ybar ⟶ Ubar} (g : Xbar.PartialMap Ybar)
    (hg : g.toRationalMap.compHom ψbar = πbar.toRationalMap) :
    g.hom ≫ ψbar = g.domain.ι ≫ πbar := by
  rw [← Scheme.RationalMap.compHom_toRationalMap] at hg
  obtain ⟨W, hWd, hWl0, hWr0, hEq0⟩ := Scheme.PartialMap.toRationalMap_eq_iff.mp hg
  have hWl : W ≤ g.domain := hWl0
  have hWr : W ≤ ⊤ := hWr0
  have hEq : Xbar.homOfLE hWl ≫ g.hom ≫ ψbar = Xbar.homOfLE hWr ≫ Xbar.topIso.hom ≫ πbar :=
    hEq0
  have hdense : Dense ((g.domain).ι ⁻¹' (W : Set Xbar)) :=
    Dense.preimage hWd g.domain.ι.isOpenEmbedding.isOpenMap
  have hrange : Set.range (Xbar.homOfLE hWl) = g.domain.ι ⁻¹' (W : Set Xbar) := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      have e1 : g.domain.ι (Xbar.homOfLE hWl w) = W.ι w :=
        congrArg (fun f => f w) (Scheme.homOfLE_ι Xbar (hWl : W ≤ g.domain))
      show g.domain.ι (Xbar.homOfLE hWl w) ∈ W
      rw [e1]; exact w.2
    · intro hx
      refine ⟨⟨g.domain.ι x, hx⟩, ?_⟩
      apply g.domain.ι.isOpenEmbedding.injective
      exact congrArg (fun f => f (⟨g.domain.ι x, hx⟩ : W))
        (Scheme.homOfLE_ι Xbar (hWl : W ≤ g.domain))
  haveI hdom : IsDominant (Xbar.homOfLE hWl) := ⟨by
    rw [DenseRange, hrange]; exact hdense⟩
  have h2 : Xbar.homOfLE hWl ≫ g.domain.ι = W.ι := Scheme.homOfLE_ι Xbar (hWl : W ≤ g.domain)
  have h3 : Xbar.homOfLE hWr ≫ Xbar.topIso.hom = W.ι := by
    rw [Scheme.topIso_hom]; exact Scheme.homOfLE_ι Xbar (hWr : W ≤ ⊤)
  have hR : Xbar.homOfLE hWr ≫ Xbar.topIso.hom ≫ πbar =
      (Xbar.homOfLE hWl ≫ g.domain.ι) ≫ πbar := by
    rw [h2, ← h3, Category.assoc]
  have key : Xbar.homOfLE hWl ≫ g.hom ≫ ψbar = Xbar.homOfLE hWl ≫ g.domain.ι ≫ πbar := by
    rw [hEq, hR, Category.assoc]
  exact ext_of_isDominant (Xbar.homOfLE hWl) key

/-- A rational map of an open subscheme defined at `x` is, as a rational map of the ambient
irreducible scheme, defined at `x`. -/
theorem mem_domain_of_mem_domain_restrict' {Xbar Ybar : Scheme.{0}}
    [IrreducibleSpace Xbar]
    (X : Xbar.Opens) [Nonempty X] (V : Ybar.Opens)
    (g : Xbar.PartialMap Ybar) (h : X.toScheme.PartialMap V.toScheme)
    (hle : h.domain ≤ X.ι ⁻¹ᵁ g.domain)
    (hcomm : X.ι.resLE g.domain h.domain hle ≫ g.hom = h.hom ≫ V.ι)
    {x : X.toScheme} (hx : x ∈ h.toRationalMap.domain) :
    X.ι x ∈ g.toRationalMap.domain := by
  obtain ⟨g₁, hxg₁, hg₁⟩ := Scheme.RationalMap.mem_domain.mp hx
  obtain ⟨W₁, hW₁d, hW₁l, hW₁r, hW₁⟩ := Scheme.PartialMap.toRationalMap_eq_iff.mp hg₁
  let N' : Xbar.Opens := X.ι ''ᵁ g₁.domain
  let eN : g₁.domain.toScheme ≅ N'.toScheme := Scheme.Hom.isoImage X.ι g₁.domain
  have hN' : X.ι x ∈ N' := ⟨x, hxg₁, rfl⟩
  let g' : Xbar.PartialMap Ybar :=
    ⟨N', (N'.isOpen.dense ⟨_, hN'⟩), eN.inv ≫ g₁.hom ≫ V.ι⟩
  refine Scheme.RationalMap.mem_domain.mpr ⟨g', hN', ?_⟩
  rw [Scheme.PartialMap.toRationalMap_eq_iff]
  let W : Xbar.Opens := X.ι ''ᵁ W₁
  let eW : W₁.toScheme ≅ W.toScheme := Scheme.Hom.isoImage X.ι W₁
  have iW : eW.hom ≫ W.ι = W₁.ι ≫ X.ι := Scheme.Hom.isoImage_hom_ι X.ι W₁
  have iN : eN.hom ≫ N'.ι = g₁.domain.ι ≫ X.ι := Scheme.Hom.isoImage_hom_ι X.ι g₁.domain
  have hWne : (W : Set Xbar).Nonempty := by
    obtain ⟨p, hp⟩ := hW₁d.nonempty
    exact ⟨X.ι p, p, hp, rfl⟩
  have hWl' : W ≤ N' := fun y ⟨w, hw, hy⟩ => ⟨w, hW₁l hw, hy⟩
  have hWl : W ≤ g'.domain := hWl'
  have hWr : W ≤ g.domain := by
    rintro _ ⟨w, hw, rfl⟩
    exact hle (hW₁r hw)
  refine ⟨W, W.isOpen.dense hWne, hWl, hWr, ?_⟩
  have e1 : eW.hom ≫ Xbar.homOfLE hWl' = Scheme.homOfLE X.toScheme hW₁l ≫ eN.hom := by
    rw [← cancel_mono N'.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι, iW,
      iN, ← Category.assoc, Scheme.homOfLE_ι]
  have e2 : eW.hom ≫ Xbar.homOfLE hWr =
      Scheme.homOfLE X.toScheme hW₁r ≫ X.ι.resLE g.domain h.domain hle := by
    rw [← cancel_mono g.domain.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι, iW,
      Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.homOfLE_ι]
  have hW₁' : Scheme.homOfLE X.toScheme hW₁l ≫ g₁.hom =
      Scheme.homOfLE X.toScheme hW₁r ≫ h.hom := hW₁
  have key : Xbar.homOfLE hWl' ≫ g'.hom = Xbar.homOfLE hWr ≫ g.hom := by
    rw [← cancel_epi eW.hom, ← Category.assoc eW.hom, ← Category.assoc eW.hom, e1, e2]
    change (Scheme.homOfLE X.toScheme hW₁l ≫ eN.hom) ≫ (eN.inv ≫ g₁.hom ≫ V.ι) = _
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (Scheme.homOfLE X.toScheme hW₁l), hW₁', Category.assoc, ← hcomm]
  exact key

/-- A partial map over a base restricts to the preimage of an open subset of the base, with
domain the preimage of the domain. -/
theorem exists_restrictPartialMap_full' {Xbar Ybar Ubar : Scheme.{0}}
    {πbar : Xbar ⟶ Ubar} {ψbar : Ybar ⟶ Ubar} (g : Xbar.PartialMap Ybar)
    (hE : g.hom ≫ ψbar = g.domain.ι ≫ πbar) (U : Ubar.Opens) :
    ∃ h : (πbar ⁻¹ᵁ U).toScheme.PartialMap (ψbar ⁻¹ᵁ U).toScheme,
      ∃ hdom : h.domain = (πbar ⁻¹ᵁ U).ι ⁻¹ᵁ g.domain,
        (πbar ⁻¹ᵁ U).ι.resLE g.domain h.domain hdom.le ≫ g.hom = h.hom ≫ (ψbar ⁻¹ᵁ U).ι := by
  have hd0 : Dense ((πbar ⁻¹ᵁ U).ι ⁻¹' (g.domain : Set Xbar)) :=
    Dense.preimage g.dense_domain (πbar ⁻¹ᵁ U).ι.isOpenEmbedding.isOpenMap
  have hdense : Dense (((πbar ⁻¹ᵁ U).ι ⁻¹ᵁ g.domain : (πbar ⁻¹ᵁ U).toScheme.Opens) :
      Set (πbar ⁻¹ᵁ U).toScheme) := hd0
  have hrange : Set.range ((πbar ⁻¹ᵁ U).ι.resLE g.domain ((πbar ⁻¹ᵁ U).ι ⁻¹ᵁ g.domain) le_rfl ≫
      g.hom) ⊆ Set.range (ψbar ⁻¹ᵁ U).ι := by
    rintro _ ⟨d, rfl⟩
    rw [Scheme.Opens.range_ι]
    have h1 := congrArg (fun f => f ((πbar ⁻¹ᵁ U).ι.resLE g.domain
      ((πbar ⁻¹ᵁ U).ι ⁻¹ᵁ g.domain) le_rfl d)) hE
    have h2 : g.domain.ι ((πbar ⁻¹ᵁ U).ι.resLE g.domain ((πbar ⁻¹ᵁ U).ι ⁻¹ᵁ g.domain) le_rfl d) =
        (πbar ⁻¹ᵁ U).ι (((πbar ⁻¹ᵁ U).ι ⁻¹ᵁ g.domain).ι d) :=
      congrArg (fun f => f d) (Scheme.Hom.resLE_comp_ι (πbar ⁻¹ᵁ U).ι (le_refl _))
    show ψbar (g.hom ((πbar ⁻¹ᵁ U).ι.resLE g.domain ((πbar ⁻¹ᵁ U).ι ⁻¹ᵁ g.domain) le_rfl d)) ∈ U
    have h3 : ψbar (g.hom ((πbar ⁻¹ᵁ U).ι.resLE g.domain ((πbar ⁻¹ᵁ U).ι ⁻¹ᵁ g.domain) le_rfl d)) =
        πbar ((πbar ⁻¹ᵁ U).ι (((πbar ⁻¹ᵁ U).ι ⁻¹ᵁ g.domain).ι d)) := by
      simp only [Scheme.Hom.comp_apply] at h1
      rw [h1, h2]
    rw [h3]
    exact (((πbar ⁻¹ᵁ U).ι ⁻¹ᵁ g.domain).ι d).2
  exact ⟨⟨_, hdense, IsOpenImmersion.lift (ψbar ⁻¹ᵁ U).ι _ hrange⟩, rfl,
    (IsOpenImmersion.lift_fac _ _ hrange).symm⟩

/-- A birational map of integral schemes identifies their function fields. -/
theorem exists_functionField_hom' {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    {h : X.RationalMap Y} (hh : MMP.Mori.RationalMap.IsBirational h) :
    ∃ θ : Y.functionField →+* X.functionField,
      Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
        h.fromFunctionField := by
  obtain ⟨g, hg⟩ := h.exists_rep
  obtain ⟨W, hWg, hWne, hoi⟩ := hh.exists_isOpenImmersion_homOfLE_comp g hg
  haveI : Nonempty W := ⟨⟨hWne.some, hWne.some_mem⟩⟩
  haveI : IsDominant (X.homOfLE hWg ≫ g.hom) := by
    constructor
    obtain ⟨x⟩ := ‹Nonempty W›
    exact (X.homOfLE hWg ≫ g.hom).isOpenEmbedding.isOpenMap.isOpen_range.dense ⟨_, ⟨x, rfl⟩⟩
  haveI : IsDominant W.ι := Scheme.Opens.isDominant_ι_of_nonempty W
  have hxW : genericPoint X ∈ W :=
    ((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr (by simpa using hWne)
  have hι : Function.Bijective (functionFieldMap W.ι) :=
    MMP.Mori.functionFieldMap_bijective_of_isOpenImmersion W.ι ⊤ ⟨⟨genericPoint X, hxW⟩, trivial⟩
  have hq : Function.Bijective (functionFieldMap (X.homOfLE hWg ≫ g.hom)) :=
    MMP.Mori.functionFieldMap_bijective_of_isOpenImmersion _ ⊤ ⟨⟨genericPoint X, hxW⟩, trivial⟩
  let ep := RingEquiv.ofBijective _ hι
  let θ : Y.functionField →+* X.functionField :=
    ep.symm.toRingHom.comp (functionFieldMap (X.homOfLE hWg ≫ g.hom))
  have hθ' : (functionFieldMap W.ι).comp θ = functionFieldMap (X.homOfLE hWg ≫ g.hom) :=
    RingHom.ext fun s => ep.apply_symm_apply _
  refine ⟨θ, ?_⟩
  have hA : Spec.map (CommRingCat.ofHom (functionFieldMap W.ι)) ≫
      W.fromSpecStalkOfMem (genericPoint X) hxW =
        W.toScheme.fromSpecStalk (genericPoint W.toScheme) := by
    rw [← cancel_mono W.ι, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
      functionFieldMap_fromSpecStalk W.ι]
  have hm : h.fromFunctionField = g.domain.fromSpecStalkOfMem (genericPoint X)
      g.genericPoint_mem_domain ≫ g.hom := by
    rw [← hg, Scheme.RationalMap.fromFunctionField_toRationalMap]
    rfl
  have hW : W.fromSpecStalkOfMem (genericPoint X) hxW ≫ X.homOfLE hWg =
      g.domain.fromSpecStalkOfMem (genericPoint X) g.genericPoint_mem_domain := by
    rw [← cancel_mono g.domain.ι]
    simp
  have : IsIso (CommRingCat.ofHom (functionFieldMap W.ι)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hι
  refine (cancel_epi (Spec.map (CommRingCat.ofHom (functionFieldMap W.ι)))).1 ?_
  calc Spec.map (CommRingCat.ofHom (functionFieldMap W.ι)) ≫
        Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y)
      = Spec.map (CommRingCat.ofHom (functionFieldMap (X.homOfLE hWg ≫ g.hom))) ≫
        Y.fromSpecStalk (genericPoint Y) := by
        rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hθ']
    _ = W.toScheme.fromSpecStalk (genericPoint W.toScheme) ≫ (X.homOfLE hWg ≫ g.hom) :=
        functionFieldMap_fromSpecStalk _
    _ = Spec.map (CommRingCat.ofHom (functionFieldMap W.ι)) ≫ h.fromFunctionField := by
        rw [hm, ← hW, ← hA]
        simp only [Category.assoc]


/-- Two restrictions of equal rational maps are equal rational maps. -/
theorem toRationalMap_restrict_eq {Xbar Ybar : Scheme.{0}} [IrreducibleSpace Xbar]
    (X : Xbar.Opens) (V : Ybar.Opens) (g₁ g₂ : Xbar.PartialMap Ybar)
    (hg : g₁.toRationalMap = g₂.toRationalMap)
    (h₁ h₂ : X.toScheme.PartialMap V.toScheme)
    (hle₁ : h₁.domain ≤ X.ι ⁻¹ᵁ g₁.domain)
    (hc₁ : X.ι.resLE g₁.domain h₁.domain hle₁ ≫ g₁.hom = h₁.hom ≫ V.ι)
    (hle₂ : h₂.domain ≤ X.ι ⁻¹ᵁ g₂.domain)
    (hc₂ : X.ι.resLE g₂.domain h₂.domain hle₂ ≫ g₂.hom = h₂.hom ≫ V.ι) :
    h₁.toRationalMap = h₂.toRationalMap := by
  obtain ⟨W, hWd, hW1, hW2, hEq⟩ := Scheme.PartialMap.toRationalMap_eq_iff.mp hg
  have hW1' : W ≤ g₁.domain := hW1
  have hW2' : W ≤ g₂.domain := hW2
  let N : X.toScheme.Opens := (X.ι ⁻¹ᵁ W) ⊓ h₁.domain ⊓ h₂.domain
  have hNd : Dense (N : Set X.toScheme) := by
    have h0 : Dense (X.ι ⁻¹' (W : Set Xbar)) :=
      Dense.preimage hWd X.ι.isOpenEmbedding.isOpenMap
    have h1 : Dense ((X.ι ⁻¹ᵁ W : X.toScheme.Opens) : Set X.toScheme) := h0
    have h2 := Dense.inter_of_isOpen_left h1 h₁.dense_domain (X.ι ⁻¹ᵁ W).isOpen
    exact Dense.inter_of_isOpen_left h2 h₂.dense_domain
      ((X.ι ⁻¹ᵁ W ⊓ h₁.domain).isOpen)
  have hN1 : N ≤ h₁.domain := fun x hx => hx.1.2
  have hN2 : N ≤ h₂.domain := fun x hx => hx.2
  have hNW : N ≤ X.ι ⁻¹ᵁ W := fun x hx => hx.1.1
  refine Scheme.PartialMap.toRationalMap_eq_iff.mpr ⟨N, hNd, hN1, hN2, ?_⟩
  change X.toScheme.homOfLE hN1 ≫ h₁.hom = X.toScheme.homOfLE hN2 ≫ h₂.hom
  rw [← cancel_mono V.ι]
  have hrange : Set.range (N.ι ≫ X.ι) ⊆ Set.range W.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hNW x.2
  let L : N.toScheme ⟶ W.toScheme := IsOpenImmersion.lift W.ι (N.ι ≫ X.ι) hrange
  have hL : L ≫ W.ι = N.ι ≫ X.ι := IsOpenImmersion.lift_fac _ _ _
  have e1 : X.toScheme.homOfLE hN1 ≫ X.ι.resLE g₁.domain h₁.domain hle₁ =
      L ≫ Xbar.homOfLE hW1' := by
    rw [← cancel_mono g₁.domain.ι, Category.assoc, Category.assoc, Scheme.Hom.resLE_comp_ι,
      Scheme.homOfLE_ι, hL, ← Category.assoc, Scheme.homOfLE_ι]
  have e2 : X.toScheme.homOfLE hN2 ≫ X.ι.resLE g₂.domain h₂.domain hle₂ =
      L ≫ Xbar.homOfLE hW2' := by
    rw [← cancel_mono g₂.domain.ι, Category.assoc, Category.assoc, Scheme.Hom.resLE_comp_ι,
      Scheme.homOfLE_ι, hL, ← Category.assoc, Scheme.homOfLE_ι]
  rw [Category.assoc, Category.assoc, ← hc₁, ← hc₂, ← Category.assoc, ← Category.assoc, e1, e2,
    Category.assoc, Category.assoc]
  exact congrArg (fun m => L ≫ m) hEq


end RestrictDivisors

section RestrictFreeness

/-- The generic point of the closure of a prime divisor of an open subscheme, read through the
abbreviation `MMP.Mori.PrimeDivisor.genericPoint`. -/
theorem genericPoint_primeDivisorMap'' {X Y : Scheme.{0}} (j : X ⟶ Y)
    [IsOpenImmersion j] (W : MMP.Mori.PrimeDivisor X) :
    MMP.Mori.PrimeDivisor.genericPoint (OpenWeilRestriction.primeDivisorMap j W) =
      j W.genericPoint :=
  OpenWeilRestriction.genericPoint_primeDivisorMap j W

/-- An integral scheme has exactly one irreducible component. -/
theorem irreducibleComponents_eq' {X : Scheme.{0}} [IsIntegral X]
    (Z Z' : irreducibleComponents X) : Z = Z' := by
  have h : ∀ Z : irreducibleComponents X, (Z : Set X) = Set.univ := fun Z => by
    have h1 : (Z : Set X) ∈ ({Set.univ} : Set (Set X)) := by
      rw [← irreducibleComponents_eq_singleton]; exact Z.2
    exact h1
  exact Subtype.ext ((h Z).trans (h Z').symm)

/-- Generization from the generic point of a component to the function field. -/
noncomputable abbrev toFF' {X : Scheme.{0}} [IsIntegral X] (Z : irreducibleComponents X) :
    X.presheaf.stalk (componentGenericPoint X Z) →+* X.functionField :=
  (X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial :
    genericPoint X ⤳ componentGenericPoint X Z)).hom

theorem stalkSpecializes_bijective_of_eq' {X : Scheme.{0}} {x y : X} (h : x ⤳ y)
    (e : x = y) : Function.Bijective (X.presheaf.stalkSpecializes h).hom := by
  subst e
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  exact ⟨fun _ _ h => h, fun a => ⟨a, rfl⟩⟩

theorem toFF_bijective' {X : Scheme.{0}} [IsIntegral X] (Z : irreducibleComponents X) :
    Function.Bijective (toFF' Z) :=
  stalkSpecializes_bijective_of_eq' _ (MMP.Fourfold.componentGenericPoint_eq_genericPoint Z).symm

/-- An index of the unique irreducible component, as a component meeting a nonempty open. -/
noncomputable def componentIndex' {X : Scheme.{0}} [IsIntegral X] (W : X.Opens)
    [Nonempty W] :
    {Z : irreducibleComponents X // componentGenericPoint X Z ∈ W} :=
  ⟨⟨Set.univ, by rw [irreducibleComponents_eq_singleton]; rfl⟩, by
    rw [MMP.Fourfold.componentGenericPoint_eq_genericPoint]
    obtain ⟨⟨x, hx⟩⟩ := ‹Nonempty W›
    exact ((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr ⟨x, trivial, hx⟩⟩

/-- The value in the function field of a rational function of an integral scheme. -/
theorem evalFF_bijective' {X : Scheme.{0}} [IsIntegral X] (Z : irreducibleComponents X) :
    Function.Bijective (MMP.Threefold.Mori.Helpers.evalFF Z :
      MMP.Mori.RationalFunctions X →+* X.functionField) := by
  refine ⟨fun φ ψ h => ?_, fun t => ?_⟩
  · have h' : φ Z = ψ Z := (toFF_bijective' Z).1 h
    funext Z'
    obtain rfl : Z' = Z := irreducibleComponents_eq' _ _
    exact h'
  · obtain ⟨s, hs⟩ := (toFF_bijective' Z).2 t
    refine ⟨fun Z' => ?_, ?_⟩
    · obtain rfl : Z' = Z := irreducibleComponents_eq' _ _
      exact s
    · exact hs

section OpenImmersion

variable {S Sb : Scheme.{0}} [IsIntegral S] [IsIntegral Sb] [IsLocallyNoetherian S] [IsLocallyNoetherian Sb] [IsNormal S] [IsNormal Sb] (i : S ⟶ Sb) [IsOpenImmersion i] [IsDominant i]

theorem functionFieldMap_bijective_of_isOpenImmersion'' :
    Function.Bijective (functionFieldMap i) :=
  MMP.Mori.functionFieldMap_bijective_of_isOpenImmersion i ⊤ ⟨genericPoint S, trivial⟩

theorem ord_functionFieldMap_primeDivisorMap' (P : MMP.Mori.PrimeDivisor S)
    (g : Sb.functionField) :
    S.ord (functionFieldMap i g) P.genericPoint =
      Sb.ord g (OpenWeilRestriction.primeDivisorMap i P).genericPoint :=
  MMP.Positivity.ord_functionFieldMap_of_isIso i P _
    (OpenWeilRestriction.genericPoint_primeDivisorMap i P).symm g

/-- The ring isomorphism `K(S̄) ≅ K(S)` of rational functions along an open immersion. -/
noncomputable def rationalFunctionsEquiv' :
    MMP.Mori.RationalFunctions Sb ≃+* MMP.Mori.RationalFunctions S :=
  (RingEquiv.ofBijective _ (evalFF_bijective' (componentIndex' (⊤ : Sb.Opens)).1)).trans
    ((RingEquiv.ofBijective _ (functionFieldMap_bijective_of_isOpenImmersion'' i)).trans
      (RingEquiv.ofBijective _ (evalFF_bijective' (componentIndex' (⊤ : S.Opens)).1)).symm)

theorem evalFF_rationalFunctionsEquiv' (Z : irreducibleComponents S)
    (Zb : irreducibleComponents Sb) (g : MMP.Mori.RationalFunctions Sb) :
    MMP.Threefold.Mori.Helpers.evalFF Z (rationalFunctionsEquiv' i g) =
      functionFieldMap i (MMP.Threefold.Mori.Helpers.evalFF Zb g) := by
  rw [irreducibleComponents_eq' Z (componentIndex' (⊤ : S.Opens)).1,
    irreducibleComponents_eq' Zb (componentIndex' (⊤ : Sb.Opens)).1]
  exact (RingEquiv.ofBijective _ (evalFF_bijective' (componentIndex' (⊤ : S.Opens)).1)).apply_symm_apply _

theorem ord_rationalFunctionsEquiv' (P : MMP.Mori.PrimeDivisor S)
    (g : (MMP.Mori.RationalFunctions Sb)ˣ) :
    P.ord (Units.map (rationalFunctionsEquiv' i).toMonoidHom g) =
      MMP.Mori.PrimeDivisor.ord (OpenWeilRestriction.primeDivisorMap i P) g := by
  rw [MMP.Threefold.Mori.Helpers.ord_eq_scheme_ord, MMP.Threefold.Mori.Helpers.ord_eq_scheme_ord]
  change S.ord (MMP.Threefold.Mori.Helpers.evalFF _ (rationalFunctionsEquiv' i g)) _ = _
  rw [evalFF_rationalFunctionsEquiv' i _
      (MMP.Mori.PrimeDivisor.component (OpenWeilRestriction.primeDivisorMap i P)),
    ord_functionFieldMap_primeDivisorMap']

end OpenImmersion


/-- **Relative freeness restricts to open subschemes over open subschemes of the base.** -/
theorem isRelativelyFreeDivisor_restrictOpen' {X B T : Scheme.{0}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] {π : X ⟶ B} {j : T ⟶ B}
    (U : X.Opens) [Nonempty U] [CompactSpace U] {πU : U.toScheme ⟶ T}
    (hπU : πU ≫ j = U.ι ≫ π) {D : Divisor X} (hD : D.IsCartier)
    (hfree : IsRelativelyFreeDivisor π D) :
    IsRelativelyFreeDivisor πU (D.restrictOpen U) := by
  haveI : IsDominant U.ι := MMP.Positivity.DivisorOver.isDominant_of_isOpenImmersion U.ι
  have hπ : ∀ y, π (U.ι y) = j (πU y) := fun y => by
    rw [← Scheme.Hom.comp_apply, ← hπU, Scheme.Hom.comp_apply]
  refine isRelativelyFreeDivisor_of_forall_exists πU fun x => ?_
  obtain ⟨W, hW, ψ, hψ, hψx⟩ := exists_coeff_add_ord_eq_zero_of_isRelativelyFree π hD hfree (U.ι x)
  refine ⟨j ⁻¹ᵁ W, by show j (πU x) ∈ W; rw [← hπ]; exact hW,
    Units.map (rationalFunctionsEquiv' U.ι).toMonoidHom ψ, fun P hP => ?_, fun P hxP => ?_⟩
  · have hP' : ((primeDivisorMap U.ι P).support ∩ π ⁻¹ᵁ W).Nonempty := by
      refine (MMP.Mori.PrimeDivisor.genericPoint_mem_iff _ _).mp ?_
      rw [genericPoint_primeDivisorMap'']
      show π (U.ι P.genericPoint) ∈ W
      rw [hπ]
      exact (P.genericPoint_mem_iff (πU ⁻¹ᵁ (j ⁻¹ᵁ W))).mpr hP
    rw [ord_rationalFunctionsEquiv']
    exact hψ _ hP'
  · rw [ord_rationalFunctionsEquiv']
    refine hψx _ ?_
    have hx : x ∈ closure ({AlgebraicGeometry.PrimeDivisor.genericPoint P} : Set U.toScheme) := by
      rw [← AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact hxP
    show U.ι x ∈ AlgebraicGeometry.PrimeDivisor.support (primeDivisorMap U.ι P)
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure, genericPoint_primeDivisorMap,
      ← Set.image_singleton]
    exact image_closure_subset_closure_image U.ι.continuous ⟨x, hx, rfl⟩

end RestrictFreeness

section AssemblyHelpers

/-- An open immersion with range an open `U` is an isomorphism onto `U`. -/
theorem exists_iso_lift_of_opensRange_eq {S X : Scheme.{0}} (U : X.Opens) (j : S ⟶ X)
    [IsOpenImmersion j] (h : j.opensRange = U) :
    ∃ (e : S ⟶ U.toScheme) (_ : IsIso e), e ≫ U.ι = j := by
  have hr : Set.range j ⊆ Set.range U.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι, ← h]
    exact ⟨x, rfl⟩
  let e : S ⟶ U.toScheme := IsOpenImmersion.lift U.ι j hr
  have hfac : e ≫ U.ι = j := IsOpenImmersion.lift_fac _ _ _
  haveI : IsOpenImmersion (e ≫ U.ι) := by rw [hfac]; infer_instance
  haveI : IsOpenImmersion e := IsOpenImmersion.of_comp e U.ι
  refine ⟨e, (isIso_iff_isOpenImmersion_and_epi_base e).2 ⟨inferInstance, ?_⟩, hfac⟩
  rw [TopCat.epi_iff_surjective]
  intro y
  have hy : y.1 ∈ j.opensRange := by rw [h]; exact y.2
  obtain ⟨x, hx⟩ := hy
  refine ⟨x, U.ι.isOpenEmbedding.injective ?_⟩
  have := congrArg (fun f => f x) hfac
  simp only [Scheme.Hom.comp_apply] at this
  rw [this]
  exact hx

/-- The prime divisor map of a composite of open immersions. -/
theorem primeDivisorMap_comp_eq {A B C : Scheme.{0}} (e : A ⟶ B) [IsOpenImmersion e]
    (f : B ⟶ C) [IsOpenImmersion f] (j : A ⟶ C) [IsOpenImmersion j] (hj : e ≫ f = j)
    (P : MMP.Mori.PrimeDivisor A) :
    OpenWeilRestriction.primeDivisorMap f (OpenWeilRestriction.primeDivisorMap e P) =
      OpenWeilRestriction.primeDivisorMap j P := by
  refine AlgebraicGeometry.PrimeDivisor.genericPoint_injective ?_
  have h1 := OpenWeilRestriction.genericPoint_primeDivisorMap j P
  have h2 := OpenWeilRestriction.genericPoint_primeDivisorMap f
    (OpenWeilRestriction.primeDivisorMap e P)
  have h3 := OpenWeilRestriction.genericPoint_primeDivisorMap e P
  change (OpenWeilRestriction.primeDivisorMap f
      (OpenWeilRestriction.primeDivisorMap e P)).genericPoint =
    (OpenWeilRestriction.primeDivisorMap j P).genericPoint
  rw [h1, h2, h3, ← hj]
  rfl





end AssemblyHelpers


end Helpers_lem_bqp_affine_birational_model
