module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Singularities.SncLogDiscrepancyFormula
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyLocal
public import MMP.AlgebraicGeometry.Singularities.Adjunction.EffectiveResidueAdjunction

/-!
Helpers of card `lem_bcv_model_dlt_lc`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bcv_model_dlt_lc` is a card.
-/

@[expose] public section

namespace Helpers_lem_bcv_model_dlt_lc

universe u

open CategoryTheory AlgebraicGeometry
open MMP.Mori MMP.Flips
variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

section Restriction

/-- A nonempty open subscheme of an irreducible scheme is dominant. -/
theorem isDominant_ι_of_nonempty {Y : Scheme.{u}} [IrreducibleSpace Y] (V : Y.Opens)
    [Nonempty V] : IsDominant V.ι :=
  Opens.isDominant_ι (V.isOpen.dense ⟨_, (Classical.arbitrary V).2⟩)

/-- A nonempty open subscheme of an integral scheme has the same function field. -/
theorem functionFieldMap_ι_bijective {Y : Scheme.{u}} [IsIntegral Y] (V : Y.Opens)
    [Nonempty V] [IsDominant V.ι] : Function.Bijective (functionFieldMap V.ι) :=
  functionFieldMap_bijective_of_isOpenImmersion V.ι ⊤ ⟨Classical.arbitrary V, trivial⟩

/-- Pull-back of Cartier divisors transports along an equality of morphisms. -/
theorem isPullback_of_eq_hom {Y Z : Scheme.{u}} [IsLocallyNoetherian Y] [IsNormal Y]
    [IsLocallyNoetherian Z] [IsNormal Z] {f f' : Y ⟶ Z} (e : f = f') {B : Divisor Z}
    {hB : ∀ W : irreducibleComponents Y, f (componentGenericPoint Y W) ∉ B.supp}
    {hB' : ∀ W : irreducibleComponents Y, f' (componentGenericPoint Y W) ∉ B.supp}
    {B' : Divisor Y} (h : B.IsPullback f hB B') : B.IsPullback f' hB' B' := by
  subst e
  exact h

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]

/-- `E ∩ f⁻¹(U)` has the generic point of `E`. -/
theorem ι_genericPoint_eq (D : DivisorOver k sX) (U : X.Opens)
    (E' : MMP.Mori.PrimeDivisor (D.f ⁻¹ᵁ U).toScheme)
    (hE' : OpenWeilRestriction.primeDivisorMap (D.f ⁻¹ᵁ U).ι E' = D.E) :
    (D.f ⁻¹ᵁ U).ι E'.genericPoint = D.E.genericPoint := by
  rw [← hE']
  exact (OpenWeilRestriction.genericPoint_primeDivisorMap _ _).symm

/-- The closure in `X` of a prime divisor of `U` meeting `U ∩ V` meets `V`. -/
theorem primeDivisorMap_support_inter_nonempty (U : X.Opens) [Nonempty U]
    [IsDominant U.ι] {V : X.Opens} (W : MMP.Mori.PrimeDivisor U.toScheme)
    (hW : (W.support ∩ U.ι ⁻¹ᵁ V).Nonempty) :
    ((OpenWeilRestriction.primeDivisorMap U.ι W).support ∩ V).Nonempty := by
  rw [← MMP.Mori.PrimeDivisor.genericPoint_mem_iff]
  exact (congrArg (· ∈ V) (OpenWeilRestriction.genericPoint_primeDivisorMap U.ι W)).mpr
    ((W.genericPoint_mem_iff _).2 hW)

/-- The restriction of a Cartier divisor to a dense open subscheme is Cartier. -/
theorem isCartier_restrictOpen {D : Divisor X} (h : D.IsCartier) (U : X.Opens)
    [Nonempty U] [IsDominant U.ι] : Divisor.IsCartier (D.restrictOpen U) := by
  intro x
  obtain ⟨V, hxV, φ, hφ⟩ := h (U.ι x)
  obtain ⟨g, hg, hφg⟩ := MMP.Positivity.exists_ord_eq_of_units φ
  obtain ⟨φ', hφ'⟩ := MMP.Positivity.exists_units_of_ne_zero
    ((map_ne_zero (functionFieldMap U.ι)).2 hg)
  refine ⟨U.ι ⁻¹ᵁ V, hxV, φ', fun W hW => ?_⟩
  rw [DivisorWithCoeffs.coeff_restrictOpen, hφ _ (primeDivisorMap_support_inter_nonempty U W hW),
    hφg, hφ',
    MMP.Positivity.ord_functionFieldMap_of_isIso U.ι W _
      (OpenWeilRestriction.genericPoint_primeDivisorMap _ _).symm]

/-- The pull-back of a nonzero form along a dominant morphism inducing an isomorphism of
function fields is nonzero. -/
theorem pullbackRationalPluriForms_ne_zero [PerfectField k] [LocallyOfFiniteType sX]
    {Y : Scheme.{u}} [IsIntegral Y] (f : Y ⟶ X) [IsDominant f]
    (hbij : Function.Bijective (functionFieldMap f)) {d : ℕ}
    (hd : letI := functionFieldAlgebra sX; (Algebra.trdeg k X.functionField).toNat = d)
    {m : ℤ} {τ : RationalPluriForms sX d m} (hτ : τ ≠ 0) :
    pullbackRationalPluriForms sX f τ ≠ 0 := by
  let := functionFieldAlgebra sX
  obtain ⟨ω, hω⟩ := exists_isPullbackGenerator_of_bijective sX f hbij hd
  let := functionFieldAlgebra (f ≫ sX)
  let := functionFieldMapAlgebra f
  have := isScalarTower_functionFieldMap sX f
  intro h0
  have h0' : pullbackFormsAlong hω m τ = 0 := pullbackForms_eq hω m τ ▸ h0
  have h1 : algebraMap X.functionField Y.functionField
      ((ZTensorPower.basis (basisOfSpanSingleton hω.1 hω.ne_zero) m).repr τ ()) = 0 := by
    rw [← repr_pullbackFormsAlong hω m τ, h0']
    simp
  exact repr_ne_zero_of_ne_zero _ hτ ((map_eq_zero_iff _ (algebraMap _ _).injective).mp h1)

/-- Pulling a form back along `a : A ⟶ X` and then along `c : Z ⟶ A` is pulling it back along
`φ = c ≫ a`, when both induce isomorphisms of function fields; in particular the orders along a
prime divisor of `Z` agree. -/
theorem ordForm_pullback_pullback [PerfectField k] [LocallyOfFiniteType sX]
    {A Z : Scheme.{u}} [IsIntegral A] [IsIntegral Z] [IsLocallyNoetherian Z]
    (a : A ⟶ X) (c : Z ⟶ A) [IsDominant a] [IsDominant c] [LocallyOfFiniteType (a ≫ sX)]
    (φ : Z ⟶ X) [IsDominant φ]
    (h : c ≫ a = φ) (hbija : Function.Bijective (functionFieldMap a))
    (hbijc : Function.Bijective (functionFieldMap c)) {d : ℕ}
    (hd : letI := functionFieldAlgebra sX; (Algebra.trdeg k X.functionField).toNat = d)
    (E : MMP.Mori.PrimeDivisor Z) {m : ℤ} (τ : RationalPluriForms sX d m) :
    E.ordForm (pullbackRationalPluriForms (a ≫ sX) c (pullbackRationalPluriForms sX a τ)) =
      E.ordForm (pullbackRationalPluriForms sX φ τ) := by
  subst h
  have key : pullbackRationalPluriForms (a ≫ sX) c (pullbackRationalPluriForms sX a τ) =
      pullbackRationalPluriForms sX (c ≫ a) τ := by
    let := functionFieldAlgebra sX
    let := functionFieldAlgebra (a ≫ sX)
    let := functionFieldAlgebra (c ≫ a ≫ sX)
    let := functionFieldMapAlgebra a
    let := functionFieldMapAlgebra c
    let := functionFieldMapAlgebra (c ≫ a)
    have := isScalarTower_functionFieldMap sX a
    have := isScalarTower_functionFieldMap (a ≫ sX) c
    have : IsScalarTower k X.functionField Z.functionField :=
      isScalarTower_functionFieldMap sX (c ≫ a)
    have : IsScalarTower X.functionField A.functionField Z.functionField :=
      IsScalarTower.of_algebraMap_eq fun x =>
        (MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply c a x).symm
    obtain ⟨ω, hω⟩ := exists_isPullbackGenerator_of_bijective sX a hbija hd
    have hdA : (Algebra.trdeg k A.functionField).toNat = d := by
      rwa [← trdeg_functionField_eq_of_bijective sX a hbija]
    obtain ⟨ω₁, hω₁⟩ := exists_isPullbackGenerator_of_bijective (a ≫ sX) c hbijc hdA
    exact MMP.Threefold.Mori.Helpers.pullbackForms_comp hω
      (MMP.Threefold.Mori.Helpers.IsPullbackGenerator.of_span hω₁ hω.2.1 hω.2.2) τ
  exact congrArg E.ordForm key

/-- The pull-back of a form along `U ⊆ X` has the same order along `E ∩ f⁻¹(U)` as the form
along `E`. -/
theorem ordPullback_pullback_ι [PerfectField k] {n m : ℕ} (hX : IsNormalVariety k sX)
    (hn : topologicalKrullDim X = n) (D : DivisorOver k sX)
    (U : X.Opens) [Nonempty U] [IsDominant U.ι] (hY : IsNormalVariety k ((D.f ∣_ U) ≫ U.ι ≫ sX))
    (hf : IsBirationalMorphism (D.f ∣_ U)) (E' : MMP.Mori.PrimeDivisor (D.f ⁻¹ᵁ U).toScheme)
    (hE' : OpenWeilRestriction.primeDivisorMap (D.f ⁻¹ᵁ U).ι E' = D.E)
    (τ : RationalPluriForms sX n m) :
    (⟨_, D.f ∣_ U, hY, hf, E'⟩ : DivisorOver k (U.ι ≫ sX)).ordPullback
        (pullbackRationalPluriForms sX U.ι τ) = D.ordPullback τ := by
  have := D.isIntegral
  have := D.isLocallyNoetherian
  have := D.isNormal
  have := D.isDominant
  have := hY.isIntegral
  have := hY.isLocallyNoetherian
  have := hY.isNormal
  have : IsDominant (D.f ∣_ U) := hf.isDominant
  have := isDominant_ι_of_nonempty (D.f ⁻¹ᵁ U)
  have : LocallyOfFiniteType sX := hX.1.toLocallyOfFiniteType
  have : LocallyOfFiniteType (D.f ≫ sX) := D.isNormalVariety.1.toLocallyOfFiniteType
  have hd := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX) hn
  have hbijf := D.isBirationalMorphism.functionFieldMap_bijective
  have hbijW := functionFieldMap_ι_bijective (D.f ⁻¹ᵁ U)
  have hdY : letI := functionFieldAlgebra (D.f ≫ sX)
      (Algebra.trdeg k D.Y.functionField).toNat = n := by
    rwa [← trdeg_functionField_eq_of_bijective sX D.f hbijf]
  change E'.ordForm (pullbackRationalPluriForms (U.ι ≫ sX) (D.f ∣_ U)
      (pullbackRationalPluriForms sX U.ι τ)) = D.E.ordForm (pullbackRationalPluriForms sX D.f τ)
  rw [ordForm_pullback_pullback U.ι (D.f ∣_ U) ((D.f ⁻¹ᵁ U).ι ≫ D.f) (morphismRestrict_ι D.f U)
      (functionFieldMap_ι_bijective U) hf.functionFieldMap_bijective hd,
    ← MMP.Positivity.ordForm_pullbackRationalPluriForms_of_isIso (D.f ⁻¹ᵁ U).ι hbijW hdY E' D.E
      (ι_genericPoint_eq D U E' hE') (pullbackRationalPluriForms sX D.f τ),
    ordForm_pullback_pullback D.f (D.f ⁻¹ᵁ U).ι _ rfl hbijf hbijW hd]

/-- A nonempty open subscheme of a variety has the dimension of the variety: both are the
transcendence degree of the common function field. -/
theorem topologicalKrullDim_opens_eq (hX : IsNormalVariety k sX) (U : X.Opens)
    [Nonempty U] [IsDominant U.ι] : topologicalKrullDim U = topologicalKrullDim X := by
  have : LocallyOfFiniteType sX := hX.1.toLocallyOfFiniteType
  have hbij := functionFieldMap_ι_bijective U
  let := functionFieldAlgebra sX
  let := functionFieldAlgebra (U.ι ≫ sX)
  rw [← toENat_trdeg_functionField (sX := U.ι ≫ sX),
    ← trdeg_functionField_eq_of_bijective sX U.ι hbij, toENat_trdeg_functionField (sX := sX)]

/-- The valuation `ord_E` of a divisor `(Y, f, E)` over `X` has nonempty center on `X`. -/
theorem hasNonemptyCenter_valuation (E : ProperDivisorOver k sX) :
    HasNonemptyCenter k sX E.valuation := by
  have := E.isIntegral
  have := E.isNormal
  have := E.isLocallyNoetherian
  have := E.isDominant
  refine ⟨⟨E.Y, E.f ≫ sX, E.isNormalVariety, E.E,
    functionFieldAlgEquiv sX E.f E.isBirationalMorphism.functionFieldMap_bijective, ?_⟩, E, rfl⟩
  rfl

/-- The pull-back of a Cartier divisor along the inclusion of a nonempty open subscheme is its
restriction. -/
theorem isPullback_ι_restrictOpen {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNormal Y] (U : Y.Opens) [Nonempty U] [CompactSpace U] {D : Divisor Y} (hD : D.IsCartier) :
    haveI : IsDominant U.ι := isDominant_ι_of_nonempty U
    D.IsPullback U.ι (MMP.Threefold.Bridges.map_componentGenericPoint_notMem_supp U.ι D)
      (D.restrictOpen U) := by
  have : IsDominant U.ι := isDominant_ι_of_nonempty U
  obtain ⟨D', hD'⟩ := MMP.Threefold.Bridges.exists_isPullback_of_isDominant U.ι hD
  convert hD'
  ext W
  obtain ⟨V, hV, φ, hφ⟩ := hD (U.ι W.genericPoint)
  rw [MMP.Threefold.Bridges.coeff_isPullback_eq_ord_evalFF hD' hφ W hV
    (MMP.Mori.pointComponent (U.ι W.genericPoint)),
    MMP.Positivity.ord_functionFieldMap_of_isIso U.ι W (OpenWeilRestriction.primeDivisorMap U.ι W)
      (OpenWeilRestriction.genericPoint_primeDivisorMap _ _).symm]
  rw [DivisorWithCoeffs.coeff_restrictOpen]
  set P : MMP.Mori.PrimeDivisor Y := OpenWeilRestriction.primeDivisorMap U.ι W
  have hPV : P.genericPoint ∈ V := by
    convert hV using 1
    exact OpenWeilRestriction.genericPoint_primeDivisorMap U.ι W
  rw [hφ P ((P.genericPoint_mem_iff V).mp hPV), MMP.Threefold.Mori.Helpers.ord_eq_scheme_ord]
  have hZ : P.component = MMP.Mori.pointComponent (U.ι W.genericPoint) := Subsingleton.elim
    (h := MMP.Threefold.Mori.Helpers.subsingleton_irreducibleComponents (X := Y)) _ _
  rw [hZ]

/-- The divisor of the restriction of a rational top form to a nonempty open subscheme is the
restriction of its divisor. -/
theorem divisorOfForm_pullback_ι [PerfectField k] [CompactSpace X] [LocallyOfFiniteType sX]
    (U : X.Opens) [Nonempty U] [CompactSpace U] {n : ℕ}
    (hn : topologicalKrullDim X = n) (ω : RationalPluriForms sX n 1) :
    haveI : IsDominant U.ι := isDominant_ι_of_nonempty U
    divisorOfForm (pullbackRationalPluriForms sX U.ι ω) = (divisorOfForm ω).restrictOpen U := by
  have : IsDominant U.ι := isDominant_ι_of_nonempty U
  have hd := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX) hn
  have hbij : Function.Bijective (functionFieldMap U.ι) :=
    MMP.Mori.functionFieldMap_bijective_of_isOpenImmersion U.ι ⊤
      ⟨Classical.arbitrary _, trivial⟩
  ext W
  rw [DivisorWithCoeffs.coeff_restrictOpen, coeff_divisorOfForm, coeff_divisorOfForm]
  exact MMP.Positivity.ordForm_pullbackRationalPluriForms_of_isIso U.ι hbij hd W _
    (OpenWeilRestriction.genericPoint_primeDivisorMap _ _).symm ω

/-- **A discrepancy of a divisor over `X` is a discrepancy over an open subscheme.** Let `(Y, f, E)`
be a divisor over `X` with `f(η_E) ∈ U`. Its restriction `(f⁻¹ U, f ∣_ U, E ∩ f⁻¹ U)` is a divisor
over `U`, and a discrepancy of `E` over `(X, Δ)` is a discrepancy of the restriction over
`(U, Δ|_U)`, for the canonical divisor `K|_U`. -/
theorem exists_isDiscrepancy_restrictOpen [PerfectField k] [CompactSpace X]
    [LocallyOfFiniteType sX] (hX : IsNormalVariety k sX) (U : X.Opens) [Nonempty U]
    [CompactSpace U] {n : ℕ} {K : Divisor X} {Δ : RDivisor X} (hK : K.IsCanonicalDivisor sX n)
    (E : ProperDivisorOver k sX) (hEU : E.f E.E.genericPoint ∈ U)
    {ω : RationalPluriForms sX n 1} (hωK : divisorOfForm ω = K) {m : ℕ} {r : Fin m → ℝ}
    {L : Fin m → Divisor X} {a : ℝ} (hw : IsDiscrepancyWith sX n Δ ω r L E a) :
    ∃ E' : ProperDivisorOver k (U.ι ≫ sX),
      IsDiscrepancy (U.ι ≫ sX) n (K.restrictOpen U) (Δ.restrictOpen U) E'.valuation a := by
  haveI := isDominant_ι_of_nonempty U
  have := E.isIntegral
  have := E.isLocallyNoetherian
  have := E.isNormal
  have := E.isDominant
  have := E.isProper
  have : CompactSpace E.Y := QuasiCompact.compactSpace_of_compactSpace E.f
  haveI : Nonempty (E.f ⁻¹ᵁ U) := ⟨⟨E.E.genericPoint, hEU⟩⟩
  haveI : CompactSpace (E.f ⁻¹ᵁ U) := by
    haveI : IsNoetherian E.Y := {}
    infer_instance
  have hYnv : IsNormalVariety k ((E.f ∣_ U) ≫ U.ι ≫ sX) := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
    exact E.isNormalVariety.restrictOpen _
  have hf := MMP.Mori.isBirationalMorphism_morphismRestrict E.isBirationalMorphism U
  obtain ⟨E', hE'⟩ := (OpenWeilRestriction.mem_range_primeDivisorMap_iff (E.f ⁻¹ᵁ U).ι E.E).2
    (by rwa [Scheme.Opens.range_ι])
  have hp : IsProper (E.f ∣_ U) := inferInstance
  let Eᵤ : ProperDivisorOver k (U.ι ≫ sX) := ⟨⟨_, E.f ∣_ U, hYnv, hf, E'⟩, hp⟩
  refine ⟨Eᵤ, ?_⟩
  obtain ⟨-, hn, hω0, hLc, hsum, L', hpb, rfl⟩ := hw
  have hnU : topologicalKrullDim U = n := (topologicalKrullDim_opens_eq hX U).trans hn
  have hd := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX) hn
  have hω0U : pullbackRationalPluriForms sX U.ι ω ≠ 0 :=
    pullbackRationalPluriForms_ne_zero U.ι (functionFieldMap_ι_bijective U) hd hω0
  have hωU : divisorOfForm (pullbackRationalPluriForms sX U.ι ω) = K.restrictOpen U :=
    hωK ▸ divisorOfForm_pullback_ι U hn ω
  have hLcU : ∀ j, Divisor.IsCartier ((L j).restrictOpen U) := fun j =>
    isCartier_restrictOpen (hLc j) U
  have hsumU : Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX U.ι ω)) +
      Δ.restrictOpen U = ∑ j, r j • Divisor.toRDivisor ((L j).restrictOpen U) := by
    ext P
    have key := congrArg (fun D : RDivisor X =>
      D.coeff (OpenWeilRestriction.primeDivisorMap U.ι P)) hsum
    simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor,
      coeff_sum_smul_toRDivisor] at key
    rw [hωU]
    simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor, coeff_sum_smul_toRDivisor,
      DivisorWithCoeffs.coeff_restrictOpen]
    rw [← hωK]
    exact key
  haveI : IsDominant (E.f ∣_ U) := hf.isDominant
  choose Q hQ using fun j => MMP.Threefold.Bridges.exists_isPullback_of_isDominant (E.f ∣_ U)
    (hLcU j)
  have hQeq : ∀ j, Q j = (L' j).restrictOpen (E.f ⁻¹ᵁ U) := fun j => by
    obtain ⟨hB, hA⟩ := hpb j
    have h1 := Divisor.IsPullback.comp (hLc j) (isPullback_ι_restrictOpen U (hLc j)) (hQ j)
      (MMP.Threefold.Bridges.map_componentGenericPoint_notMem_supp ((E.f ∣_ U) ≫ U.ι) (L j))
    have h2 := Divisor.IsPullback.comp (hLc j) hA
      (isPullback_ι_restrictOpen (E.f ⁻¹ᵁ U) (hA.isCartier (hLc j)))
      (MMP.Threefold.Bridges.map_componentGenericPoint_notMem_supp ((E.f ⁻¹ᵁ U).ι ≫ E.f) (L j))
    exact h1.eq (hLc j)
      (isPullback_of_eq_hom (morphismRestrict_ι E.f U).symm h2)
  have hordU : Eᵤ.toDivisorOver.ordPullback (pullbackRationalPluriForms sX U.ι ω) =
      E.toDivisorOver.ordPullback ω :=
    ordPullback_pullback_ι hX hn E.toDivisorOver U hYnv hf E' hE' ω
  refine ⟨hK.restrictOpen hX U, ⟨m, r, fun j => (L j).restrictOpen U, hLcU, ?_⟩,
    hasNonemptyCenter_valuation Eᵤ, Eᵤ, pullbackRationalPluriForms sX U.ι ω, m, r,
    fun j => (L j).restrictOpen U, rfl, hωU,
    hX.restrictOpen U, hnU, hω0U, hLcU, hsumU, Q, fun j => ⟨_, hQ j⟩, ?_⟩
  · rw [← hωU]
    exact hsumU
  · rw [hordU]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hQeq j, DivisorWithCoeffs.coeff_restrictOpen, hE']

end Restriction


end Helpers_lem_bcv_model_dlt_lc
