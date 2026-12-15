module
public import MMP.AlgebraicGeometry.Positivity.BigSectionsComparison
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackEffectiveOnOpen
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform
public import MMP.AlgebraicGeometry.MMP.MinimalModel.NefModelEquivalence
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyWithRestrictOpen
public import MMP.AlgebraicGeometry.Positivity.RestrictOpenBase
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackComp

/-!
# Pull-backs of relatively big divisors along birational morphisms

Let `π : X ⟶ U` be a projective morphism from a normal variety `X`, let `p : W ⟶ X` be a
projective birational morphism from a normal variety `W`, and let `D` be an `ℝ`-Cartier divisor
on `X` which is big over `U`. Then the pull-back `p^* D` is big over `U` for the composite
`p ≫ π : W ⟶ U`.

For a natural number `m` and an open subset `V ⊆ U`, the sections of `𝒪_X(⌊mD⌋)` over `π⁻¹(V)`
are rational functions `φ` on `X` with `div_X(φ) + mD ≥ 0` on `π⁻¹(V)`; pulling back,
`div_W(φ) + m p^*D ≥ 0` on `(p ≫ π)⁻¹(V)`, so they are sections of `𝒪_W(⌊m p^*D⌋)`. Hence the
rank at the generic point of `U` of the push-forward of `𝒪_W(⌊m p^*D⌋)` is at least that of the
push-forward of `𝒪_X(⌊mD⌋)`.

## Main results

* `Mori.RDivisor.IsBigOver.comp_of_isRCartierPullback`: if `D` is big over `U` along `π` and
  an `ℝ`-divisor `G` on `W` is a pull-back of `D` along `p`, then `G` is big over `U` along
  `p ≫ π`.

## Implementation notes

The varieties live over an arbitrary field `k`. Only `X` carries a structure morphism
`sX : X ⟶ Spec k`, locally of finite type; `W` is then locally of finite type over `k` through
the projective morphism `p`. Of the base `U` only quasi-compactness and quasi-separatedness are
used, the hypotheses under which a composite of projective morphisms is projective; a variety
has both. Both `X` and `W` are integral, locally Noetherian and normal, which is the setting in
which divisors, divisorial sheaves and pull-backs of `ℝ`-Cartier divisors are defined.

Projectivity of `π` is part of `Mori.RDivisor.IsBigOver`, so it is not a separate hypothesis. The
pull-back `p^* D` is the relation `Flips.IsRCartierPullback p D G`, whose datum contains a
presentation of `D` as a real combination of Cartier divisors; so `D` being `ℝ`-Cartier is not
stated separately, and the conclusion is asserted for every such `G`.

Since `X` is not assumed separated over `k`, the inclusion of sections of `𝒪_X(⌊mD⌋)` into those
of `𝒪_W(⌊m p^*D⌋)` is established over an affine open subset `V ⊆ U` of the same dimension as `U`
(which exists since the dimension of `U` is finite). Over `V` the schemes `π⁻¹(V)` and
`(p ≫ π)⁻¹(V)` are normal varieties over `k`; bigness over `U` and over `V` agree, since the
generic fibre, the dimension of the source and the dimension of the base are unchanged.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §3][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RDivisor

section Aux

open MMP.Mori Helpers_lem_voc_sections_non_positive

/-- **Effectivity over an open, for a rational function.** Let `r : T ⟶ Z` be a dominant morphism
of normal varieties, `D'` a pull-back of the `ℝ`-Cartier divisor `D` on `Z`, `g ∈ k(Z)` nonzero and
`O ⊆ Z` open. If `ord_P g + m D_P ≥ 0` for every prime divisor `P` of `Z` meeting `O`, then
`ord_F (r^*g) + m D'_F ≥ 0` for every prime divisor `F` of `T` meeting `r⁻¹O`. -/
private theorem ord_add_smul_coeff_nonneg_of_preimage {T Z : Scheme.{u}} [IsIntegral T]
    [IsIntegral Z] [CompactSpace T] [CompactSpace Z] [IsLocallyNoetherian T] [IsNormal T]
    [IsLocallyNoetherian Z] [IsNormal Z] (r : T ⟶ Z) [IsDominant r] {D : RDivisor Z}
    {G : RDivisor T} (hG : MMP.Flips.IsRCartierPullback r D G) {g : Z.functionField} (hg : g ≠ 0)
    (m : ℝ) (O : Z.Opens)
    (hO : ∀ P : MMP.Mori.PrimeDivisor Z, (P.support ∩ (O : Set Z)).Nonempty →
      0 ≤ (Z.ord g P.genericPoint : ℝ) + m * D.coeff P)
    (F : MMP.Mori.PrimeDivisor T) (hF : (F.support ∩ (r ⁻¹ᵁ O : Set T)).Nonempty) :
    0 ≤ (T.ord (functionFieldMap r g) F.genericPoint : ℝ) + m * G.coeff F := by
  let ψ : (RationalFunctions Z)ˣ :=
    Units.map (rationalFunctionsEquivFunctionField Z).symm.toMonoidHom (Units.mk0 g hg)
  have hψ' : rationalFunctionsEquivFunctionField Z ψ = g := by
    simp [ψ]
  have hψ : ∀ Z' : irreducibleComponents T,
      r (componentGenericPoint T Z') ∉ (principalDivisor ψ).supp := fun Z' =>
    MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant r _ Z'
  have hpb := isRCartierPullback_principal_add_smul r hG m ψ hψ
  have e1 : ∀ {S : Scheme.{u}} [IsLocallyNoetherian S] [IsNormal S] (A : Divisor S) (B : RDivisor S)
      (P : MMP.Mori.PrimeDivisor S),
      (Divisor.toRDivisor A + m • B).coeff P = ((A.coeff P : ℤ) : ℝ) + m * B.coeff P :=
    fun A B P => rfl
  have h := MMP.Flips.IsRCartierPullback.coeff_nonneg_of_preimage hpb (O := O) (fun P hP => by
    have := hO P hP
    rw [← hψ', ← ord_eq_ord_rationalFunctionsEquivFunctionField'] at this
    rw [e1, coeff_principalDivisor]
    exact this) F hF
  have hc := coeff_eq_ord_of_isPullback' r (Divisor.isPullback_principalDivisor ψ hψ)
    (Divisor.isLocalEquation_principalDivisor ψ ⊤) F trivial
  rw [hψ'] at hc
  rw [e1] at h
  rw [← hc]
  exact h

/-- **The case of varieties over `k`.** Big divisors pull back along projective birational
morphisms of normal varieties over `k`. -/
private theorem isBigOver_comp_of_isNormalVariety {k : Type u} [Field k] {W X U : Scheme.{u}}
    [CompactSpace U] [QuasiSeparatedSpace U] {sX : X ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W]
    {π : X ⟶ U} {p : W ⟶ X} (hX : IsNormalVariety k sX) (hW : IsNormalVariety k (p ≫ sX))
    (hp : IsGrothendieckProjective p) (hpb : IsBirationalMorphism p)
    {D : RDivisor X} (hD : D.IsBigOver π) {G : RDivisor W}
    (hG : MMP.Flips.IsRCartierPullback p D G) :
    G.IsBigOver (p ≫ π) := by
  haveI : IsDominant p := hpb.isDominant
  haveI : QuasiCompact sX := hX.1.toQuasiCompact
  haveI : QuasiCompact (p ≫ sX) := hW.1.toQuasiCompact
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  haveI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace (p ≫ sX)
  obtain ⟨ψ, hinv⟩ := hpb.exists_isInverse
  have hψb : RationalMap.IsBirational ψ := hinv.isBirational_inverse
  have hbij := hpb.functionFieldMap_bijective
  let t : W.functionField →+* X.functionField :=
    (RingEquiv.ofBijective _ hbij).symm.toRingHom
  have htp : ∀ g, functionFieldMap p (t g) = g := fun g =>
    (RingEquiv.ofBijective _ hbij).apply_symm_apply g
  have htt : ∀ c, t (functionFieldMap p c) = c := fun c =>
    (RingEquiv.ofBijective _ hbij).symm_apply_apply c
  have ht : Spec.map (CommRingCat.ofHom t) ≫ W.fromSpecStalk (genericPoint W) =
      ψ.fromFunctionField := by
    have key := specMap_comp_fromFunctionField_of_isInverse' hinv (functionFieldMap p)
      ((functionFieldMap_fromSpecStalk p).trans (fromFunctionField_toRationalMap_hom' p).symm)
    rw [← key, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have : t.comp (functionFieldMap p) = RingHom.id _ := RingHom.ext htt
    rw [this, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
  have hover : MMP.Flips.RationalMap.IsOver π (p ≫ π) ψ := by
    have h1 : ψ.fromFunctionField ≫ p = X.fromSpecStalk (genericPoint X) := by
      have := congrArg Scheme.RationalMap.fromFunctionField hinv.compHom_eq_id
      rw [MMP.Flips.RationalMap.fromFunctionField_compHom] at this
      rw [this]
      exact (fromFunctionField_toRationalMap_hom' (𝟙 X)).trans (Category.comp_id _)
    refine Scheme.RationalMap.eq_of_fromFunctionField_eq _ _ ?_
    rw [MMP.Flips.RationalMap.fromFunctionField_compHom, ← Category.assoc, h1,
      fromFunctionField_toRationalMap_hom']
  have hπ' : IsGrothendieckProjective (p ≫ π) := IsProjective.comp hp hD.1
  refine IsBigOver.of_isBirational_of_mem_divisorialSubmodule hX hW hπ' hψb hover t ht hD ?_
  intro m _ V g h
  rw [mem_divisorialSubmodule_iff'] at h ⊢
  have hc : ∀ {Z : Scheme.{u}} [IsLocallyNoetherian Z] [IsNormal Z] (E : MMP.Mori.PrimeDivisor Z)
      (B : RDivisor Z), (DivisorWithCoeffs.roundDown ((m : ℝ) • B)).coeff E =
        ⌊(m : ℝ) * B.coeff E⌋ := fun E B => by
    rw [DivisorWithCoeffs.coeff_roundDown]
    simp only [DivisorWithCoeffs.coeff, Finsupp.smul_apply, smul_eq_mul]
  simp only [hc] at h ⊢
  intro F hF
  by_cases hg : g = 0
  · exact Or.inl hg
  right
  have htg : t g ≠ 0 := fun h0 => hg (by rw [← htp g, h0, map_zero])
  have hO : ∀ P : MMP.Mori.PrimeDivisor X, (P.support ∩ ((π ⁻¹ᵁ V : X.Opens) : Set X)).Nonempty →
      0 ≤ (X.ord (t g) P.genericPoint : ℝ) + (m : ℝ) * D.coeff P := fun P hP => by
    rcases h P hP with h0 | hle
    · exact absurd h0 htg
    · exact (neg_floor_le_iff ((m : ℝ) * D.coeff P) _).mp hle
  have key := ord_add_smul_coeff_nonneg_of_preimage p hG htg (m : ℝ) (π ⁻¹ᵁ V) hO F hF
  rw [htp] at key
  exact (neg_floor_le_iff _ _).mpr key

/-- The pull-back of an `ℝ`-Cartier divisor along `p` restricts to the pull-back along the
restriction of `p` over an open subset. -/
private theorem isRCartierPullback_morphismRestrict {W X : Scheme.{u}} [IsIntegral W]
    [IsLocallyNoetherian W] [IsNormal W] [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace W] [CompactSpace X] {p : W ⟶ X} [IsDominant p] (S : X.Opens) [Nonempty S]
    [CompactSpace S] [Nonempty (p ⁻¹ᵁ S)] [CompactSpace (p ⁻¹ᵁ S)] {D : RDivisor X}
    {G : RDivisor W} (hG : MMP.Flips.IsRCartierPullback p D G) :
    MMP.Flips.IsRCartierPullback (p ∣_ S) (DivisorWithCoeffs.restrictOpen S D)
      (DivisorWithCoeffs.restrictOpen (p ⁻¹ᵁ S) G) := by
  haveI : IsDominant S.ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty S
  haveI : IsDominant (p ⁻¹ᵁ S).ι :=
    Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty (p ⁻¹ᵁ S)
  obtain ⟨hDcc, hGcc⟩ :=
    Helpers_lem_bqp_exceptional_contracted.isCartierCombination_of_isRCartierPullback' hG
  have hres := Helpers_lem_bqp_exceptional_contracted.isRCartierPullback_restrictOpen S hDcc
  have hresW :=
    Helpers_lem_bqp_exceptional_contracted.isRCartierPullback_restrictOpen (p ⁻¹ᵁ S) hGcc
  obtain ⟨Gp, hGp, -⟩ := MMP.Flips.existsUnique_isRCartierPullback (p ∣_ S)
    (Helpers_lem_bqp_exceptional_contracted.isCartierCombination_of_isRCartierPullback' hres).2
  have h1 : MMP.Flips.IsRCartierPullback ((p ∣_ S) ≫ S.ι) D Gp :=
    (MMP.Flips.IsRCartierPullback.comp_iff hres).mpr hGp
  have h2 : MMP.Flips.IsRCartierPullback ((p ⁻¹ᵁ S).ι ≫ p) D
      (DivisorWithCoeffs.restrictOpen (p ⁻¹ᵁ S) G) :=
    (MMP.Flips.IsRCartierPullback.comp_iff hG).mpr hresW
  rw [morphismRestrict_ι] at h1
  rwa [MMP.Flips.IsRCartierPullback.eq _ h1 h2] at hGp

end Aux

/-- **Big divisors pull back along birational morphisms.** Let `X` be a normal variety over a
field `k`, `π : X ⟶ U` a morphism to a quasi-compact quasi-separated scheme, `p : W ⟶ X` a
projective birational morphism from a normal integral scheme `W`, and `D` an `ℝ`-divisor on `X`
big over `U` along `π`. If `G` is a pull-back
of `D` along `p`, then `G` is big over `U` along `p ≫ π`. -/
@[mmp "lem_bcv_poly_pullback_big"]
public theorem IsBigOver.comp_of_isRCartierPullback {k : Type u} [Field k]
    {W X U : Scheme.{u}} [CompactSpace U] [QuasiSeparatedSpace U]
    {sX : X ⟶ Spec (.of k)} [LocallyOfFiniteType sX]
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W]
    {π : X ⟶ U} {p : W ⟶ X} (hp : IsGrothendieckProjective p) (hpb : IsBirationalMorphism p)
    {D : RDivisor X} (hD : D.IsBigOver π) {G : RDivisor W}
    (hG : MMP.Flips.IsRCartierPullback p D G) :
    G.IsBigOver (p ≫ π) := by
  obtain ⟨hπ, hdom, a, b, ha, hb, hlim⟩ := id hD
  haveI : IsDominant π := hdom
  haveI : IsDominant p := hpb.isDominant
  haveI : IsProper p := hp.isProper
  haveI : IsProper π := hπ.isProper
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace π
  haveI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace p
  obtain ⟨V, hVaff, hVne, hVdim⟩ := Scheme.exists_isAffineOpen_topologicalKrullDim_eq hb
  haveI : IsAffine V := hVaff
  haveI : Nonempty V := hVne
  haveI : Nonempty (π ⁻¹ᵁ V) := by
    have hVset : (V : Set U).Nonempty := ⟨_, (Classical.arbitrary V).2⟩
    obtain ⟨x, hx⟩ := hdom.denseRange.exists_mem_open V.isOpen hVset
    exact ⟨⟨x, hx⟩⟩
  haveI : Nonempty (p ⁻¹ᵁ (π ⁻¹ᵁ V)) := by
    have hVset : ((π ⁻¹ᵁ V : X.Opens) : Set X).Nonempty := ⟨_, (Classical.arbitrary (π ⁻¹ᵁ V)).2⟩
    obtain ⟨x, hx⟩ := (inferInstance : IsDominant p).denseRange.exists_mem_open
      (π ⁻¹ᵁ V).isOpen hVset
    exact ⟨⟨x, hx⟩⟩
  have hπ1 : IsGrothendieckProjective (π ∣_ V) :=
    IsProjective.of_isPullback (isPullback_morphismRestrict π V) hπ
  have hp1 : IsGrothendieckProjective (p ∣_ (π ⁻¹ᵁ V)) :=
    IsProjective.of_isPullback (isPullback_morphismRestrict p (π ⁻¹ᵁ V)) hp
  haveI : IsProper (π ∣_ V) := hπ1.isProper
  haveI : IsProper (p ∣_ (π ⁻¹ᵁ V)) := hp1.isProper
  haveI : CompactSpace (π ⁻¹ᵁ V) := QuasiCompact.compactSpace_of_compactSpace (π ∣_ V)
  haveI : CompactSpace (p ⁻¹ᵁ (π ⁻¹ᵁ V)) :=
    QuasiCompact.compactSpace_of_compactSpace (p ∣_ (π ⁻¹ᵁ V))
  haveI : IsSeparated (Limits.terminal.from (π ⁻¹ᵁ V).toScheme) := by
    have : IsSeparated ((π ∣_ V) ≫ Limits.terminal.from V.toScheme) := inferInstance
    rwa [Limits.terminal.comp_from] at this
  haveI : IsSeparated ((π ⁻¹ᵁ V).ι ≫ sX) := by
    haveI : IsSeparated (((π ⁻¹ᵁ V).ι ≫ sX) ≫ Limits.terminal.from (Spec (.of k))) := by
      rwa [Limits.terminal.comp_from]
    exact IsSeparated.of_comp _ (Limits.terminal.from (Spec (.of k)))
  have hX1 : IsNormalVariety k ((π ⁻¹ᵁ V).ι ≫ sX) :=
    ⟨(isVariety_iff k _).mpr ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩,
      inferInstance⟩
  have hW1 : IsNormalVariety k ((p ∣_ (π ⁻¹ᵁ V)) ≫ (π ⁻¹ᵁ V).ι ≫ sX) :=
    ⟨(isVariety_iff k _).mpr ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩,
      inferInstance⟩
  have hpb1 : IsBirationalMorphism (p ∣_ (π ⁻¹ᵁ V)) :=
    isBirationalMorphism_morphismRestrict hpb (π ⁻¹ᵁ V)
  have hG1 := isRCartierPullback_morphismRestrict (π ⁻¹ᵁ V) hG
  have hD1 : IsBigOver (π ∣_ V) (DivisorWithCoeffs.restrictOpen (π ⁻¹ᵁ V) D) := by
    refine ⟨hπ1, inferInstance, a, b, ?_, hVdim, ?_⟩
    · rwa [Scheme.Opens.topologicalKrullDim_eq_of_locallyOfFiniteType sX (π ⁻¹ᵁ V)]
    · simpa only [relativeGenericRank_morphismRestrict_roundDown_smul] using hlim
  have hcore := isBigOver_comp_of_isNormalVariety hX1 hW1 hp1 hpb1 hD1 hG1
  obtain ⟨-, -, a', b', ha', hb', hlim'⟩ := hcore
  have hb'b : b' = b := by
    have h := hb'.symm.trans hVdim
    exact_mod_cast h
  haveI : Nonempty ((p ≫ π) ⁻¹ᵁ V) := inferInstanceAs (Nonempty (p ⁻¹ᵁ (π ⁻¹ᵁ V)))
  refine ⟨IsProjective.comp hp hπ, inferInstance, a', b', ?_, by rw [hb, hb'b], ?_⟩
  · rwa [← Scheme.Opens.topologicalKrullDim_eq_of_locallyOfFiniteType (p ≫ sX)
      (p ⁻¹ᵁ (π ⁻¹ᵁ V))]
  · have hrank : ∀ m : ℕ, relativeGenericRank ((p ∣_ π ⁻¹ᵁ V) ≫ (π ∣_ V))
        (DivisorWithCoeffs.roundDown ((m : ℝ) •
          DivisorWithCoeffs.restrictOpen (p ⁻¹ᵁ (π ⁻¹ᵁ V)) G)).divisorialSheaf =
        relativeGenericRank (p ≫ π)
          (DivisorWithCoeffs.roundDown ((m : ℝ) • G)).divisorialSheaf := fun m => by
      have := relativeGenericRank_morphismRestrict_roundDown_smul (p ≫ π) V G m
      rwa [morphismRestrict_comp] at this
    simpa only [hrank] using hlim'

end MMP.Mori.RDivisor
