module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.Valuation
public import MMP.AlgebraicGeometry.MMP.Abundance.Basic
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.Uniqueness

/-!
Helpers of card `lem_tsr_etale_divisor_lift`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tsr_etale_divisor_lift` is a card.
-/

@[expose] public section

namespace Helpers_lem_tsr_etale_divisor_lift

universe u

open CategoryTheory AlgebraicGeometry Limits MMP.Mori




section Helpers

/-- The generic point of an irreducible scheme lies in every nonempty open. -/
theorem genericPoint_mem_of_nonempty {S : Scheme.{u}} [IrreducibleSpace S] {U : S.Opens}
    (h : (U : Set S).Nonempty) : genericPoint S ∈ U := by
  obtain ⟨v, hv⟩ := h
  exact ((genericPoint_spec S).mem_open_set_iff U.isOpen).2 ⟨v, Set.mem_univ _, hv⟩

/-- A morphism that is both an open and a closed immersion, from a nonempty scheme to an
irreducible one, is an isomorphism: its range is a nonempty clopen subset. -/
theorem isIso_of_isOpenImmersion_of_isClosedImmersion {X Y : Scheme} (f : X ⟶ Y)
    [IsOpenImmersion f] [IsClosedImmersion f] [Nonempty X] [IrreducibleSpace Y] : IsIso f :=
  haveI := IrreducibleSpace.connectedSpace Y
  (isIso_iff_isOpenImmersion_and_surjective f).mpr ⟨inferInstance, ⟨Set.range_eq_univ.mp <|
    (isClopen_iff.mp ⟨f.isClosedEmbedding.isClosed_range, f.isOpenEmbedding.isOpen_range⟩
      ).resolve_left (Set.range_nonempty f).ne_empty⟩⟩

/-- If `f` is separated and an open immersion on a nonempty open `U` of an irreducible scheme
`Y`, then `f` is an isomorphism over the image `W` of `U`: the inverse of `f` on `W` is a
section of `f⁻¹(W) ⟶ W`, hence a closed immersion, and also an open immersion, into the
irreducible `f⁻¹(W)`. -/
theorem isBiregular_opensRange {X Y : Scheme} [IrreducibleSpace Y] (f : Y ⟶ X)
    [IsSeparated f] (U : Y.Opens) [Nonempty U] [IsOpenImmersion (U.ι ≫ f)] :
    IsBiregular f (U.ι ≫ f).opensRange := by
  set W := (U.ι ≫ f).opensRange
  let τ0 : (W : Scheme) ⟶ Y := (U.ι ≫ f).isoOpensRange.inv ≫ U.ι
  have hτ0 : τ0 ≫ f = W.ι := by
    simp only [τ0, Category.assoc, ← (U.ι ≫ f).isoOpensRange_hom_ι, Iso.inv_hom_id_assoc]
    rfl
  let τ : (W : Scheme) ⟶ f ⁻¹ᵁ W := IsOpenImmersion.lift (f ⁻¹ᵁ W).ι τ0 <| by
    rintro _ ⟨w, rfl⟩
    rw [Scheme.Opens.range_ι]
    change f (τ0 w) ∈ W
    rw [← Scheme.Hom.comp_apply, hτ0]
    exact w.2
  have hτ : τ ≫ (f ⁻¹ᵁ W).ι = τ0 := IsOpenImmersion.lift_fac _ _ _
  have hsec : τ ≫ (f ∣_ W) = 𝟙 _ := by
    rw [← cancel_mono W.ι, Category.assoc, morphismRestrict_ι, reassoc_of% hτ, hτ0,
      Category.id_comp]
  haveI : IsOpenImmersion τ := by
    haveI : IsOpenImmersion (τ ≫ (f ⁻¹ᵁ W).ι) := by
      rw [hτ]
      dsimp [τ0]
      infer_instance
    exact IsOpenImmersion.of_comp τ (f ⁻¹ᵁ W).ι
  haveI : IsClosedImmersion τ := by
    haveI : IsClosedImmersion (τ ≫ (f ∣_ W)) := by
      rw [hsec]
      infer_instance
    exact IsClosedImmersion.of_comp τ (f ∣_ W)
  haveI : Nonempty W := ⟨(U.ι ≫ f).isoOpensRange.hom (Classical.arbitrary U)⟩
  obtain ⟨y⟩ : Nonempty (f ⁻¹ᵁ W) := ⟨τ (Classical.arbitrary W)⟩
  haveI : IrreducibleSpace (f ⁻¹ᵁ W) := Subtype.irreducibleSpace ⟨⟨y.1, y.2⟩,
    (IrreducibleSpace.isIrreducible_univ Y).2.open_subset (f ⁻¹ᵁ W).2 (Set.subset_univ _)⟩
  haveI := isIso_of_isOpenImmersion_of_isClosedImmersion τ
  change IsIso (f ∣_ W)
  rw [show f ∣_ W = inv τ by rw [← cancel_epi τ, hsec, IsIso.hom_inv_id]]
  infer_instance

/-- A separated birational morphism from an irreducible scheme is an isomorphism over a nonempty
open subset of the target. -/
theorem exists_isBiregular_of_isBirationalMorphism {X Y : Scheme.{u}} [IrreducibleSpace Y]
    (f : Y ⟶ X) [IsSeparated f] (hf : IsBirationalMorphism f) :
    ∃ V : X.Opens, (V : Set X).Nonempty ∧ IsBiregular f V := by
  obtain ⟨e, he⟩ := hf
  rw [Scheme.PartialIso.toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff] at he
  obtain ⟨W, hW, hWe, hWf, h⟩ := he
  have hWe' : W ≤ e.source := hWe
  have hWf' : W ≤ ⊤ := le_top
  have h1 : (Y.homOfLE hWf' ≫ Y.topIso.hom) = W.ι := by
    rw [Scheme.topIso_hom]
    exact Scheme.homOfLE_ι _ _
  haveI : IsOpenImmersion (W.ι ≫ f) := by
    rw [← h1, Category.assoc]
    have h2 : IsOpenImmersion (Y.homOfLE hWe' ≫ e.iso.hom ≫ e.target.ι) := inferInstance
    have h3 : (Y.homOfLE hWe' ≫ e.iso.hom ≫ e.target.ι) = Y.homOfLE hWf' ≫ Y.topIso.hom ≫ f := h
    rwa [h3] at h2
  haveI : Nonempty Y := IrreducibleSpace.toNonempty
  haveI : Nonempty W := hW.nonempty.to_subtype
  exact ⟨_, ⟨_, Set.mem_range_self (Classical.arbitrary W)⟩, isBiregular_opensRange f W⟩

/-- Biregularity over `V` is inherited by a base change, over the preimage of `V`. -/
theorem isBiregular_preimage_of_isPullback {P' P Y₁ Y : Scheme.{u}} {m : P' ⟶ P}
    {p' : P' ⟶ Y₁} {p : P ⟶ Y} {g : Y₁ ⟶ Y} (H : IsPullback m p' p g) {V : Y.Opens}
    (hV : IsBiregular g V) : IsBiregular m (p ⁻¹ᵁ V) := by
  have hUY : m ⁻¹ᵁ (p ⁻¹ᵁ V) = m ⁻¹ᵁ (p ⁻¹ᵁ V) ⊓ p' ⁻¹ᵁ (g ⁻¹ᵁ V) := by
    refine (inf_eq_left.2 ?_).symm
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, H.w]
  have H' := Scheme.Hom.isPullback_resLE H (US := V) (UT := g ⁻¹ᵁ V) (UX := p ⁻¹ᵁ V)
    le_rfl le_rfl hUY
  have hg : IsIso (g.resLE V (g ⁻¹ᵁ V) le_rfl) := by
    rw [Scheme.Hom.resLE_eq_morphismRestrict]
    exact hV
  rw [IsBiregular, ← Scheme.Hom.resLE_eq_morphismRestrict]
  exact MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms Scheme) H'.flip hg

/-- The extension of function fields of a composite of dominant morphisms. -/
theorem functionFieldMap_comp_apply {X Y W : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [IsIntegral W] (f : X ⟶ Y) (g : Y ⟶ W) [IsDominant f] [IsDominant g]
    (a : W.functionField) :
    functionFieldMap (f ≫ g) a = functionFieldMap f (functionFieldMap g a) := by
  suffices h : CommRingCat.ofHom (functionFieldMap (f ≫ g)) =
      CommRingCat.ofHom ((functionFieldMap f).comp (functionFieldMap g)) from
    congrArg (fun φ : W.functionField ⟶ X.functionField ↦ φ.hom a) h
  apply Spec.map_injective
  apply (cancel_mono (W.fromSpecStalk (genericPoint W))).mp
  rw [functionFieldMap_fromSpecStalk (f ≫ g)]
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, functionFieldMap_fromSpecStalk g,
    ← Category.assoc (Spec.map (CommRingCat.ofHom (functionFieldMap f))),
    functionFieldMap_fromSpecStalk f]
  exact (Category.assoc _ _ _).symm

open IsLocalRing in
/-- Along a local homomorphism of discrete valuation rings with `𝔪_R R' = 𝔪_{R'}`, the order of
vanishing is preserved: a uniformizer maps to a uniformizer. -/
theorem ordFrac_map_eq {R R' K K' : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
    [Field K] [Field K'] [Algebra R K] [IsFractionRing R K] [Algebra R' K'] [IsFractionRing R' K']
    (φ : R →+* R') (hφ : (maximalIdeal R).map φ = maximalIdeal R') (ψ : K →+* K')
    (hψ : ∀ a, ψ (algebraMap R K a) = algebraMap R' K' (φ a)) (x : K) :
    Ring.ordFrac R' (ψ x) = Ring.ordFrac R x := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖ' : Irreducible (φ ϖ) := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer, ← hφ,
      (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ, Ideal.map_span,
      Set.image_singleton]
  have key : ∀ a : R, a ≠ 0 → Ring.ordFrac R' (algebraMap R' K' (φ a)) =
      Ring.ordFrac R (algebraMap R K a) := by
    intro a ha
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
    simp only [map_mul, map_pow, Ring.ordFrac_irreducible hϖ, Ring.ordFrac_irreducible hϖ',
      Ring.ordFrac_of_isUnit (u.isUnit), Ring.ordFrac_of_isUnit (u.isUnit.map φ)]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  by_cases ha : a = 0
  · simp [ha]
  rw [map_div₀, map_div₀, map_div₀, hψ, hψ, key a ha, key b (nonZeroDivisors.ne_zero hb)]

/-- The local ring at a point of codimension one of a normal locally Noetherian integral scheme is
a discrete valuation ring. -/
theorem isDiscreteValuationRing_stalk_of_coheight {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] {z : X} (hz : Order.coheight z = 1) :
    IsDiscreteValuationRing (X.presheaf.stalk z) := by
  have h5 : IsNoetherianRing (X.presheaf.stalk z) ∧ IsLocalRing (X.presheaf.stalk z) ∧
      IsDomain (X.presheaf.stalk z) ∧ IsIntegrallyClosed (X.presheaf.stalk z) ∧
      ringKrullDim (X.presheaf.stalk z) = 1 :=
    ⟨inferInstance, inferInstance, inferInstance, IsNormal.stalk_normal z, by
      rw [ringKrullDim_stalk_eq_coheight, hz]; rfl⟩
  obtain ⟨_, h⟩ := ((isDiscreteValuationRing_tfae (X.presheaf.stalk z)).out 5 1).mp h5
  exact h



/-- Equal dominant morphisms induce the same extension of function fields. -/
theorem functionFieldMap_congr {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    {a b : X ⟶ Y} (h : a = b) [IsDominant a] [IsDominant b] (x : Y.functionField) :
    functionFieldMap a x = functionFieldMap b x := by
  subst h
  rfl

/-- Let `f : Z ⟶ X` be a separated birational morphism of irreducible schemes and `g : W ⟶ X`
a dominant morphism from an irreducible scheme. Then there is an open `V ⊆ X` containing the
generic point over which `f` is an isomorphism, and the base change of `f` along `g` is an
isomorphism over `g⁻¹(V)`. -/
theorem exists_isBiregular_pullback_snd {W X Z : Scheme.{u}} [IrreducibleSpace X]
    (f : Z ⟶ X) [IsSeparated f] [IrreducibleSpace Z] (hf : IsBirationalMorphism f) (g : W ⟶ X) :
    ∃ V : X.Opens, genericPoint X ∈ V ∧ IsBiregular (pullback.snd f g) (g ⁻¹ᵁ V) := by
  obtain ⟨V, hVne, hV⟩ := exists_isBiregular_of_isBirationalMorphism f hf
  exact ⟨V, genericPoint_mem_of_nonempty hVne,
    isBiregular_preimage_of_isPullback (IsPullback.of_hasPullback f g).flip hV⟩


/-- The base change of a separated birational morphism of irreducible schemes along an étale
dominant morphism from an irreducible scheme is birational. -/
theorem isBirationalMorphism_pullback_snd {W X Z : Scheme.{u}} [IrreducibleSpace W]
    [IrreducibleSpace X] [IrreducibleSpace Z] (f : Z ⟶ X) [IsSeparated f] [IsDominant f]
    (hf : IsBirationalMorphism f) (g : W ⟶ X) [Etale g] [IsDominant g]
    [IrreducibleSpace (pullback f g : Scheme.{u})] : IsBirationalMorphism (pullback.snd f g) := by
  obtain ⟨V, hη, hbir⟩ := exists_isBiregular_pullback_snd f hf g
  set V' : W.Opens := g ⁻¹ᵁ V with hV'
  have hηW : g (genericPoint W) = genericPoint X := map_genericPoint_of_isDominant g
  have hV'ne : (V' : Set W).Nonempty :=
    ⟨genericPoint W, show g (genericPoint W) ∈ V by rw [hηW]; exact hη⟩
  haveI : IsIso (pullback.snd f g ∣_ V') := hbir
  refine MMP.Flips.isBirationalMorphism_of_isIso_resLE (pullback.snd f g)
    (pullback.snd f g ⁻¹ᵁ V') V' ?_ hV'ne le_rfl ?_
  · obtain ⟨w, hw⟩ := hV'ne
    exact ⟨(inv (pullback.snd f g ∣_ V') ⟨w, hw⟩).1, (inv (pullback.snd f g ∣_ V') ⟨w, hw⟩).2⟩
  · rw [Scheme.Hom.resLE_eq_morphismRestrict]
    infer_instance

end Helpers

end Helpers_lem_tsr_etale_divisor_lift
