module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.BasepointFree.BigAdjointSemiample
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforward
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyExistence
public import MMP.AlgebraicGeometry.Intersection.RIntersectionNumber
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyWithRestrictOpen
public import MMP.AlgebraicGeometry.Resolution.Surface.NegativeDefinite.SurfaceMatrix
public import MMP.AlgebraicGeometry.Intersection.CurveProjectionFormula
public import MMP.AlgebraicGeometry.FiberSpace.VerticalFibreDivisor
public import MMP.AlgebraicGeometry.Morphisms.Birational.TwoOutOfThree

/-!
Helpers of card `thm_bqp_klt_compactification`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `thm_bqp_klt_compactification` is a card.
-/

@[expose] public section

namespace Helpers_thm_bqp_klt_compactification

open CategoryTheory AlgebraicGeometry
open MMP.Mori MMP.Flips




section Aux


theorem toRationalMap_ofIso' {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] :
    (Scheme.PartialIso.ofIso (asIso f)).toRationalMap = f.toRationalMap := by
  rw [Scheme.PartialIso.toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff]
  refine ⟨⊤, dense_univ, le_rfl, le_rfl, ?_⟩
  simp only [Scheme.PartialMap.restrict, Scheme.PartialIso.toPartialMap_hom,
    Scheme.Hom.toPartialMap_hom, Scheme.PartialIso.ofIso, Iso.trans_hom, asIso_hom,
    Iso.symm_hom, Category.assoc, Scheme.toIso_inv_ι, Category.comp_id]
  rfl

theorem symm_ofIso' {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] :
    (Scheme.PartialIso.ofIso (asIso f)).symm = Scheme.PartialIso.ofIso (asIso (inv f)) := by
  refine Scheme.PartialIso.ext _ _ rfl rfl ?_
  ext1
  simp [Scheme.PartialIso.ofIso, Scheme.PartialIso.symm]

theorem isInverse_of_isIso' {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] :
    MMP.Mori.RationalMap.IsInverse f.toRationalMap (inv f).toRationalMap := by
  refine ⟨Scheme.PartialIso.ofIso (asIso f), toRationalMap_ofIso' f, ?_⟩
  rw [symm_ofIso']
  exact toRationalMap_ofIso' (inv f)

theorem isSeparated_terminal_of' {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    (hX : IsNormalVariety ℂ sX) : IsSeparated (X ↘ ⊤_ Scheme) := by
  haveI := hX.1.toIsSeparated
  rw [show (X ↘ ⊤_ Scheme) = sX ≫ (Spec (.of ℂ) ↘ ⊤_ Scheme) from
    Limits.terminal.hom_ext _ _]
  infer_instance

/-- The pull-back of a divisor along the identity is the divisor itself. -/
theorem isPullback_id' {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] (M : Divisor X)
    (hB : ∀ Z : irreducibleComponents X, (𝟙 X : X ⟶ X) (componentGenericPoint X Z) ∉ M.supp) :
    M.IsPullback (𝟙 X) hB M := by
  intro U φ hφ E hE
  have hmem := E.map_componentGenericPoint_mem (𝟙 X) hE
  obtain ⟨a, ha⟩ := hφ.exists_unit_stalk hmem (hB E.component)
    (isGenericPoint_componentGenericPoint X E.component).mem
  rw [pullbackComponent_eq hB hφ hmem (isGenericPoint_componentGenericPoint X E.component).mem a
    ha]
  rw [hφ E hE, PrimeDivisor.ord_eq_ordUnit]
  congr 1
  ext
  change (φ : RationalFunctions X) E.component = _
  rw [← ha]
  unfold stalkToRationalFunctions
  simp [TopCat.Presheaf.stalkSpecializes_refl]
  rfl

/-- An `ℝ`-divisor pulled back along the identity. -/
theorem isRCartierPullback_id' {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] {m : ℕ} {r : Fin m → ℝ} {L : Fin m → Divisor X} (hL : ∀ j, (L j).IsCartier)
    {D : RDivisor X} (hD : D = ∑ j, r j • Divisor.toRDivisor (L j)) :
    IsRCartierPullback (𝟙 X) D D :=
  ⟨m, r, L, L, hL, hD, fun j => ⟨fun Z =>
    map_componentGenericPoint_notMem_supp_of_isDominant (𝟙 X) (L j) Z,
    isPullback_id' (L j) _⟩, hD⟩


theorem residueFieldDegree_of_isOpenImmersion' {X Y : Scheme.{0}} (g : X ⟶ Y)
    [IsOpenImmersion g] (x : X) : residueFieldDegree g x = 1 := by
  unfold residueFieldDegree
  letI := (g.residueFieldMap x).hom.toAlgebra
  have hb : Function.Bijective (algebraMap (Y.residueField (g x)) (X.residueField x)) := by
    have : IsIso (g.residueFieldMap x) := inferInstance
    exact ((asIso (g.residueFieldMap x)).commRingCatIsoToRingEquiv).bijective
  let e := AlgEquiv.ofBijective (Algebra.ofId (Y.residueField (g x)) (X.residueField x)) hb
  rw [← e.toLinearEquiv.finrank_eq, Module.finrank_self]

theorem not_isProperCurve_of_isContractedBy' {X Y : Scheme.{0}}
    {sY : Y ⟶ Spec (.of ℂ)} [IsSeparated sY]
    {sX : X ⟶ Spec (.of ℂ)} (f : X ⟶ Y) (hf : f ≫ sY = sX) (C : ProperCurve sX)
    (hC : C.IsContractedBy f) : ¬ IsProperCurve sY (f C.point) := by
  subst hf
  refine C.not_isProperCurve_of_forall_eq f (y := f.base C.point) fun z => hC _ ?_
  rw [← C.range_ι]
  exact ⟨z, rfl⟩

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
    haveI := isSeparated_terminal_of' $hX))

/-- **A pull-back from the base has degree zero on contracted curves.** Let `y : Y ⟶ X₀` be a
morphism of normal varieties over `ℂ`, `U ⊆ X₀` open and `D` an `ℝ`-Cartier divisor on `Y` whose
restriction to `y⁻¹(U)` is the pull-back of an `ℝ`-divisor on `U`. Then `D · C = 0` for every
curve `C` contracted by `y` with image in `U`. -/
theorem intNum_eq_zero_of_isRCartierPullback_restrict
    {Y X0 : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)} {s0 : X0 ⟶ Spec (.of ℂ)}
    [IsLocallyNoetherian Y] [IsNormal Y] [QuasiCompact sY]
    (hY : IsNormalVariety ℂ sY) (h0 : IsNormalVariety ℂ s0) (y : Y ⟶ X0) (hys : y ≫ s0 = sY)
    (U : X0.Opens) [IsLocallyNoetherian U.toScheme] [IsNormal U.toScheme]
    [IsLocallyNoetherian (y ⁻¹ᵁ U).toScheme] [IsNormal (y ⁻¹ᵁ U).toScheme]
    {D : RDivisor Y} (hD : IsCartierCombination D) {M : RDivisor U.toScheme}
    (hM : IsRCartierPullback (y ∣_ U) M (DivisorWithCoeffs.restrictOpen (y ⁻¹ᵁ U) D))
    (C : ProperCurve sY) (hC : C.IsContractedBy y) (hCU : y C.point ∈ U) {x : ℝ}
    (hx : HasIntersectionNumber sY D C x) : x = 0 := by
  var_inst hY sY
  var_inst h0 s0
  have hCV : closure ({C.point} : Set Y) ⊆ ((y ⁻¹ᵁ U : Y.Opens) : Set Y) := fun z hz => by
    change y z ∈ U
    rw [hC z hz]
    exact hCU
  haveI : Nonempty (y ⁻¹ᵁ U) := ⟨⟨C.point, hCV (subset_closure rfl)⟩⟩
  haveI : Nonempty U := ⟨⟨y C.point, hCU⟩⟩
  have hVv : IsNormalVariety ℂ ((y ⁻¹ᵁ U).ι ≫ sY) := hY.restrictOpen (y ⁻¹ᵁ U)
  have hUv : IsNormalVariety ℂ (U.ι ≫ s0) := h0.restrictOpen U
  var_inst hVv ((y ⁻¹ᵁ U).ι ≫ sY)
  var_inst hUv (U.ι ≫ s0)
  haveI : IsDominant (y ⁻¹ᵁ U).ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty _
  obtain ⟨CV, hCVpt⟩ := MMP.Threefold.Resolution.exists_properCurve_of_closure_subset ℂ
    (y ⁻¹ᵁ U) C hCV
  have hcomm : (y ∣_ U) ≫ U.ι ≫ s0 = (y ⁻¹ᵁ U).ι ≫ sY := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, hys]
  have hptcomm : ∀ z : (y ⁻¹ᵁ U).toScheme, U.ι ((y ∣_ U) z) = y ((y ⁻¹ᵁ U).ι z) := fun z => by
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
  have hCVc : CV.IsContractedBy (y ∣_ U) := by
    intro z hz
    apply U.ι.isOpenEmbedding.injective
    rw [hptcomm, hptcomm]
    have h1 : CV.point ⤳ z := specializes_iff_mem_closure.mpr hz
    have h2 := h1.map (y ⁻¹ᵁ U).ι.continuous
    rw [hCVpt] at h2
    exact (hC _ (specializes_iff_mem_closure.mp h2)).trans (by rw [hCVpt])
  have hc := not_isProperCurve_of_isContractedBy' (sY := U.ι ≫ s0) (y ∣_ U) hcomm CV hCVc
  have h1 := hM.hasIntersectionNumber_zero hcomm CV hc
  have hpb := Helpers_lem_bqp_exceptional_contracted.isRCartierPullback_restrictOpen (y ⁻¹ᵁ U) hD
  have h2 := hpb.hasIntersectionNumber (sW := (y ⁻¹ᵁ U).ι ≫ sY) rfl CV C hCVpt hx
  have h3 := h1.unique h2
  rw [residueFieldDegree_of_isOpenImmersion'] at h3
  simpa using h3.symm

theorem finite_of_forall_isClosed_singleton' {T : Type*} [TopologicalSpace T]
    [TopologicalSpace.NoetherianSpace T] [QuasiSober T]
    (h : ∀ x : T, IsClosed ({x} : Set T)) : Finite T := by
  have hfin := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents (α := T)
  have hsub : ∀ Z ∈ irreducibleComponents T, Z.Subsingleton := by
    intro Z hZ
    obtain ⟨η, hη⟩ := QuasiSober.sober hZ.1 (isClosed_of_mem_irreducibleComponents Z hZ)
    have hη' : closure {η} = Z := hη
    have : Z = {η} := by
      rw [← hη', (h η).closure_eq]
    rw [this]
    exact Set.subsingleton_singleton
  have hall : ∀ Z ∈ irreducibleComponents T, Z.Finite := fun Z hZ => (hsub Z hZ).finite
  have := hfin.sUnion hall
  rw [sUnion_irreducibleComponents] at this
  exact Set.finite_univ_iff.mp this

theorem finite_of_forall_isClosed_singleton_of_isClosed {T : Type*} [TopologicalSpace T]
    [TopologicalSpace.NoetherianSpace T] [QuasiSober T] {F : Set T} (hF : IsClosed F)
    (h : ∀ x ∈ F, IsClosed ({x} : Set T)) : F.Finite := by
  haveI : QuasiSober F := hF.isClosedEmbedding_subtypeVal.quasiSober
  haveI : Finite F := finite_of_forall_isClosed_singleton' (T := F) fun x => by
    have := (h x.1 x.2).preimage (continuous_subtype_val : Continuous (Subtype.val : F → T))
    convert this using 1
    ext z
    simp [Subtype.ext_iff]
  exact Set.toFinite F






/-- A dominant proper morphism of integral schemes inducing a bijection of function fields is
birational. -/
theorem isBirationalMorphism_of_functionFieldMap_bijective {X Y Z : Scheme.{0}}
    [IsIntegral Y] [IsIntegral Z] (g : Y ⟶ Z) [LocallyOfFiniteType g] [IsProper g]
    [IsDominant g] (hbij : Function.Bijective (functionFieldMap g)) :
    IsBirationalMorphism g := by
  haveI : Finite (irreducibleComponents Y) := by
    rw [irreducibleComponents_eq_singleton]
    exact Set.finite_singleton _
  haveI : Finite (irreducibleComponents Z) := by
    rw [irreducibleComponents_eq_singleton]
    exact Set.finite_singleton _
  have hsurj : Function.Surjective g := by
    have h1 : Set.range g = Set.univ :=
      (g.isClosedMap.isClosed_range.closure_eq).symm.trans
        (DenseRange.closure_range (IsDominant.denseRange (f := g)))
    exact Set.range_eq_univ.mp h1
  haveI : Surjective g := ⟨hsurj⟩
  haveI : IsIso (g.stalkMap (genericPoint Y)) := by
    haveI : ValuationRing (Z.presheaf.stalk (g (genericPoint Y))) := by
      rw [map_genericPoint_of_isDominant]
      infer_instance
    exact MMP.Positivity.isIso_stalkMap_of_valuationRing g hbij _
  have hb : IsBirational g := isBirational_of_isIso_stalkMap_genericPoint g
  obtain ⟨U, V, hUV, hU, hV, hiso⟩ := exists_dense_opens_isIso_resLE_of_isBirational g hb
    (Or.inl ⟨inferInstance, inferInstance⟩)
  exact MMP.Flips.isBirationalMorphism_of_isIso_resLE g U V hU.nonempty hV.nonempty hUV hiso

/-- If `h ≫ w` is birational and `h` is a dominant proper morphism of integral schemes, then
`h` and `w` are birational. -/
theorem isBirationalMorphism_of_comp_birational {Y T X0 : Scheme.{0}} [IsIntegral Y]
    [IsIntegral T] [IsIntegral X0] (h : Y ⟶ T) (w : T ⟶ X0) [LocallyOfFiniteType h] [IsProper h]
    [LocallyOfFiniteType w] [IsProper w] [IsDominant h] (hy : IsBirationalMorphism (h ≫ w)) :
    IsBirationalMorphism h ∧ IsBirationalMorphism w := by
  haveI := hy.isDominant
  haveI : IsDominant w := IsDominant.of_comp h w
  have hbij : Function.Bijective (functionFieldMap h) := by
    refine ⟨(functionFieldMap h).injective, fun s => ?_⟩
    obtain ⟨z, hz⟩ := hy.functionFieldMap_bijective.2 s
    refine ⟨functionFieldMap w z, ?_⟩
    rw [MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply]
    exact hz
  have hh := isBirationalMorphism_of_functionFieldMap_bijective (X := X0) h hbij
  exact ⟨hh, hh.of_comp hy⟩

/-- **A pull-back plus principal divisors is a pull-back.** If `gH` is a pull-back of `H` along a
birational morphism `h : Y ⟶ T` and `D - gH` is a real combination of principal divisors, then
`D` is a pull-back along `h`. -/
theorem exists_isRCartierPullback_of_sub_principal {Y T : Scheme.{0}} [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [IsIntegral T]
    [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T] (h : Y ⟶ T)
    (hb : IsBirationalMorphism h) {H : RDivisor T} {gH D : RDivisor Y}
    (hpb : IsRCartierPullback h H gH) {m : ℕ} (s : Fin m → ℝ)
    (φ : Fin m → (RationalFunctions Y)ˣ)
    (hD : D - gH = ∑ i, s i • Divisor.toRDivisor (principalDivisor (φ i))) :
    ∃ D' : RDivisor T, IsRCartierPullback h D' D := by
  classical
  haveI : IsDominant h := hb.isDominant
  obtain ⟨m₀, r, L, L', hL, hH, hpbj, hgH⟩ := hpb
  choose ψ hψ hψφ using fun i => MMP.Fourfold.exists_pullbackRationalFunction_eq hb (φ i)
  refine ⟨∑ j, r j • Divisor.toRDivisor (L j) +
    ∑ i, s i • Divisor.toRDivisor (principalDivisor (ψ i)), m₀ + m, Fin.append r s,
    Fin.append L (fun i => principalDivisor (ψ i)),
    Fin.append L' (fun i => principalDivisor (φ i)),
    fun j => Fin.addCases (motive := fun j => (Fin.append L (fun i => principalDivisor (ψ i)) j).IsCartier)
      (fun i => by simpa using hL i)
      (fun i => by simpa using Divisor.isCartier_principalDivisor (ψ i)) j, ?_,
    fun j => Fin.addCases (motive := fun j => ∃ hB : ∀ Z : irreducibleComponents Y,
        h (componentGenericPoint Y Z) ∉
          (Fin.append L (fun i => principalDivisor (ψ i)) j).supp,
        (Fin.append L (fun i => principalDivisor (ψ i)) j).IsPullback h hB
          (Fin.append L' (fun i => principalDivisor (φ i)) j))
      (fun i => by simpa using hpbj i)
      (fun i => by
        simpa using (⟨hψ i, by
          rw [← hψφ i]
          exact Divisor.isPullback_principalDivisor (ψ i) (hψ i)⟩ :
          ∃ hB : ∀ Z : irreducibleComponents Y, h (componentGenericPoint Y Z) ∉
              (principalDivisor (ψ i)).supp,
            (principalDivisor (ψ i)).IsPullback h hB (principalDivisor (φ i)))) j, ?_⟩
  · simp [Fin.sum_univ_add]
  · have : D = gH + ∑ i, s i • Divisor.toRDivisor (principalDivisor (φ i)) := by
      rw [← hD]; abel
    rw [this, hgH]
    simp [Fin.sum_univ_add]


/-- A presentation of `div(ω) + B`, coefficientwise, is a presentation as `ℝ`-divisors. -/
theorem toRDivisor_add_eq_sum_of_coeff {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {n : ℕ} {B : RDivisor X}
    {ω : RationalPluriForms sX n 1} {m : ℕ} {r : Fin m → ℝ} {C : Fin m → Divisor X}
    (h : ∀ Γ : MMP.Mori.PrimeDivisor X, (Γ.ordForm ω : ℝ) + B.coeff Γ = ∑ i, r i * (C i).coeff Γ) :
    Divisor.toRDivisor (divisorOfForm ω) + B = ∑ j, r j • Divisor.toRDivisor (C j) := by
  ext Γ
  have := h Γ
  change (Divisor.toRDivisor (divisorOfForm ω) + B).coeff Γ =
    (∑ j, r j • Divisor.toRDivisor (C j)).coeff Γ
  rw [coeff_sum_smul_toRDivisor, DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor,
    coeff_divisorOfForm]
  exact this

/-- A log discrepancy `a` of a proper model `E` gives the discrepancy `a - 1` of its valuation,
computed with any canonical divisor `K` for which `K + B` is `ℝ`-Cartier. -/
theorem isDiscrepancy_of_isLogDiscrepancy {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    (hX : IsNormalVariety ℂ sX)
    {n n' : ℕ} {K : Divisor X} (hK : K.IsCanonicalDivisor sX n) {B : RDivisor X}
    (hKB : IsCartierCombination (Divisor.toRDivisor K + B)) {E : ProperDivisorOver ℂ sX} {a : ℝ}
    (h : MMP.Intersection.IsLogDiscrepancy sX n' B E.toDivisorOver a) :
    IsDiscrepancy sX n K B E.valuation (a - 1) := by
  have hn := hK.topologicalKrullDim_eq
  obtain ⟨-, -, ω', hω0', ⟨K', hK', hK'ω⟩, m', r', C, C', hCc, hsum', hpb, ha⟩ := h
  obtain rfl : n = n' := by
    have h' := hK'.topologicalKrullDim_eq
    rw [hn] at h'
    exact_mod_cast h'
  have hw' : IsDiscrepancyWith sX n B ω' r' C E (a - 1) :=
    ⟨hX, hn, hω0', hCc, toRDivisor_add_eq_sum_of_coeff hsum', C', hpb, by linarith⟩
  obtain ⟨ω, hω0, hω⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hX hK
  obtain rfl : divisorOfForm ω = K := DivisorWithCoeffs.ext' hω
  obtain ⟨m, r, L, hLc, hsum⟩ := hKB
  have hsum₁ : Divisor.toRDivisor (divisorOfForm ω) + B = ∑ j, r j • Divisor.toRDivisor (L j) := by
    simpa only [toRDivisor_eq_mapCoeffs] using hsum
  obtain ⟨c, hc⟩ := MMP.Flips.exists_isDiscrepancyWith_of_isCartier hX hn hω0 hLc hsum₁ E
  rw [← hc.eq hw' rfl]
  exact ⟨hK, ⟨m, r, L, hLc, hsum⟩, E.hasNonemptyCenter, E, ω, m, r, L, rfl, rfl, hc⟩

/-- A klt pair in the sense of *Flips and abundance* is a real klt pair. -/
theorem isRealKltPair_of_isKawamataLogTerminal' {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {n : ℕ} {K : Divisor X} {B : RDivisor X} (h : IsKawamataLogTerminal sX n K B) :
    MMP.Fourfold.IsRealKltPair sX B := by
  obtain ⟨hlv, hK, hKB, hpos⟩ := h
  have hX : IsNormalVariety ℂ sX := hlv.isNormalVariety
  refine ⟨hX, fun P => ?_, ⟨n, K, hK, ?_⟩, fun n' E a ha => ?_⟩
  · obtain ⟨ω, hω0, hω⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hX hK
    obtain rfl : divisorOfForm ω = K := DivisorWithCoeffs.ext' hω
    have hP := isDiscrepancy_divisorialValuation hX ω hω0 hK hKB P
    have := hpos _ hP.2.2.1 _ ⟨_, hP, rfl⟩
    linarith
  · obtain ⟨m, r, L, hLc, hsum⟩ := hKB
    refine ⟨m, r, L, hLc, fun Γ => ?_⟩
    have hsum' : Divisor.toRDivisor K + B = ∑ j, r j • Divisor.toRDivisor (L j) := by
      simpa only [toRDivisor_eq_mapCoeffs] using hsum
    have := congrArg (fun D : RDivisor X => D.coeff Γ) hsum'
    simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor,
      coeff_sum_smul_toRDivisor] at this
    rw [← this]
    rfl
  · let E₀ : ProperDivisorOver ℂ sX := ⟨E, ha.2.1⟩
    have hd := isDiscrepancy_of_isLogDiscrepancy hX hK hKB (E := E₀) ha
    have := hpos _ E₀.hasNonemptyCenter _ ⟨_, hd, rfl⟩
    linarith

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
    haveI := isSeparated_terminal_of' $hX))





/-- A klt pair for one canonical divisor is klt for any other canonical divisor. -/
theorem isKawamataLogTerminal_of_isCanonicalDivisor {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] (hX : IsNormalVariety ℂ sX) {n : ℕ} {K K' : Divisor X}
    {D : RDivisor X} (hK : K.IsCanonicalDivisor sX n) (hK' : K'.IsCanonicalDivisor sX n)
    (h : IsKawamataLogTerminal sX n K D) : IsKawamataLogTerminal sX n K' D := by
  obtain ⟨ω', hω0', hω'⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hX hK'
  have e' : divisorOfForm ω' = K' := DivisorWithCoeffs.ext' hω'
  have hlin := MMP.Positivity.linearlyEquivalent_divisorOfForm_zsmul hX hK (m := 1) hω0'
  rw [e', one_smul] at hlin
  obtain ⟨χ, hχ⟩ := hlin
  obtain ⟨m, r, L, hLc, hsum⟩ := h.2.2.1
  have hsum' : Divisor.toRDivisor K + D = ∑ j, r j • Divisor.toRDivisor (L j) := by
    simpa only [toRDivisor_eq_mapCoeffs] using hsum
  have hK'eq : K' = K + principalDivisor χ := by rw [← hχ]; abel
  have hc : IsCartierCombination (Divisor.toRDivisor K' + D) := by
    refine ⟨m + 1, Fin.cons 1 r, Fin.cons (principalDivisor χ) L, fun j => ?_, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) j
      · simpa using Divisor.isCartier_principalDivisor χ
      · simpa using hLc i
    · have : Divisor.toRDivisor K' + D = ∑ j : Fin (m + 1),
          (Fin.cons (1 : ℝ) r : Fin (m + 1) → ℝ) j •
            Divisor.toRDivisor ((Fin.cons (principalDivisor χ) L : Fin (m + 1) → Divisor X) j) := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, one_smul]
        rw [← hsum', hK'eq, map_add]
        abel
      simpa only [toRDivisor_eq_mapCoeffs] using this
  exact ⟨h.1, hK', hc, fun F hF b hb => h.2.2.2 F hF b (hb.of_isCanonicalDivisor hK h.2.2.1)⟩

end Aux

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
    haveI := isSeparated_terminal_of' $hX))

/-- A proper dominant morphism is surjective. -/
theorem surjective_of_isProper_of_isDominant {X Y : Scheme.{0}} (f : X ⟶ Y) [IsProper f]
    [IsDominant f] : Function.Surjective f := by
  have h1 : Set.range f = Set.univ :=
    (f.isClosedMap.isClosed_range.closure_eq).symm.trans
      (DenseRange.closure_range (IsDominant.denseRange (f := f)))
  exact Set.range_eq_univ.mp h1

end Helpers_thm_bqp_klt_compactification
