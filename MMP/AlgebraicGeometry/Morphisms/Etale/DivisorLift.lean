module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.Valuation
public import MMP.AlgebraicGeometry.MMP.Abundance.Basic
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.Uniqueness
public import MMP.AlgebraicGeometry.Morphisms.Etale.StalkMap
public import MMP.AlgebraicGeometry.Morphisms.Flat.IsOpenMap

/-!
# Lifting divisors over a variety along étale morphisms

Let `g : W ⟶ X` be an étale morphism of varieties over a field `k` and `(Y, f, E)` a divisor over
`X` with `f` proper, whose center `closure (f(E))` meets the image `g(W)`. Then there is a divisor
`(Y', f', E')` over `W` with `f'` proper whose valuation restricts to that of `E` along
`g^* : k(X) → k(W)`: `ord_{E'}(g^* φ) = ord_E(φ)` for every `φ ∈ k(X)^×`.

The divisor is obtained by base change: `Y' = Y ×_X W` is normal, being étale over the normal
variety `Y`, and irreducible, since its generic points lie over the generic point of `Y`, and
those correspond to the points of `W` over the generic point of `X`. The base change `f'` of `f`
is proper and birational. As `g(W)` is open and meets the closure of `f(η_E)`, it contains
`f(η_E)`, so some point `ζ_E` of `Y'` lies over `η_E`; its closure `E'` is a prime divisor of `Y'`,
and the étale projection `Y' ⟶ Y` preserves orders of vanishing along `E'` and `E`.

## Main results

* `Mori.DivisorOver.exists_lift_of_etale`: a divisor over `X` with proper morphism, whose
  center meets the image of an étale `g : W ⟶ X`, lifts to a divisor over `W` with proper
  morphism and the same valuation on `k(X)`.

## Implementation notes

The variety `W` has structure morphism `g ≫ s_X`, so that `g` is a morphism of `k`-varieties, and
divisors over `W` are `Mori.DivisorOver k (g ≫ s_X)`. The proof of
`Mori.DivisorOver.exists_lift_of_etale` uses only the normality of `Y`, so `W` and `X` are only
assumed to be varieties, not normal varieties.

The pull-back `g^* : k(X) → k(W)` is `AlgebraicGeometry.functionFieldMap g`, which needs `g` to be
dominant. An étale morphism of integral schemes with target locally of finite type over a field is
dominant, and this is assumed as the instance `[IsDominant g]`.

The equality of orders `ord_{E'}(g^* φ) = ord_E(φ)` for `φ ≠ 0` is stated as the equality of
valuations `v_{E'}(g^* φ) = v_E(φ)` for all `φ ∈ k(X)`, through `Mori.DivisorOver.valuation`; a
nonzero `φ` of order `n` has valuation `exp (-n)`
(`Mori.PrimeDivisor.divisorialValuation_eq_exp_neg_ord`), and both sides vanish at `φ = 0`.

## References

* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KollarMori], Definition 2.24
-/

open CategoryTheory AlgebraicGeometry Limits MMP.Mori

universe u

namespace MMP.Mori.DivisorOver

section Helpers

/-- The generic point of an irreducible scheme lies in every nonempty open. -/
private theorem genericPoint_mem_of_nonempty {S : Scheme.{u}} [IrreducibleSpace S] {U : S.Opens}
    (h : (U : Set S).Nonempty) : genericPoint S ∈ U := by
  obtain ⟨v, hv⟩ := h
  exact ((genericPoint_spec S).mem_open_set_iff U.isOpen).2 ⟨v, Set.mem_univ _, hv⟩

/-- A morphism that is both an open and a closed immersion, from a nonempty scheme to an
irreducible one, is an isomorphism: its range is a nonempty clopen subset. -/
private theorem isIso_of_isOpenImmersion_of_isClosedImmersion {X Y : Scheme} (f : X ⟶ Y)
    [IsOpenImmersion f] [IsClosedImmersion f] [Nonempty X] [IrreducibleSpace Y] : IsIso f :=
  haveI := IrreducibleSpace.connectedSpace Y
  (isIso_iff_isOpenImmersion_and_surjective f).mpr ⟨inferInstance, ⟨Set.range_eq_univ.mp <|
    (isClopen_iff.mp ⟨f.isClosedEmbedding.isClosed_range, f.isOpenEmbedding.isOpen_range⟩
      ).resolve_left (Set.range_nonempty f).ne_empty⟩⟩

/-- If `f` is separated and an open immersion on a nonempty open `U` of an irreducible scheme
`Y`, then `f` is an isomorphism over the image `W` of `U`: the inverse of `f` on `W` is a
section of `f⁻¹(W) ⟶ W`, hence a closed immersion, and also an open immersion, into the
irreducible `f⁻¹(W)`. -/
private theorem isBiregular_opensRange {X Y : Scheme} [IrreducibleSpace Y] (f : Y ⟶ X)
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
private theorem exists_isBiregular_of_isBirationalMorphism {X Y : Scheme.{u}} [IrreducibleSpace Y]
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
private theorem isBiregular_preimage_of_isPullback {P' P Y₁ Y : Scheme.{u}} {m : P' ⟶ P}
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
private theorem functionFieldMap_comp_apply {X Y W : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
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
private theorem ordFrac_map_eq {R R' K K' : Type*} [CommRing R] [IsDomain R]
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
private theorem isDiscreteValuationRing_stalk_of_coheight {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] {z : X} (hz : Order.coheight z = 1) :
    IsDiscreteValuationRing (X.presheaf.stalk z) := by
  have h5 : IsNoetherianRing (X.presheaf.stalk z) ∧ IsLocalRing (X.presheaf.stalk z) ∧
      IsDomain (X.presheaf.stalk z) ∧ IsIntegrallyClosed (X.presheaf.stalk z) ∧
      ringKrullDim (X.presheaf.stalk z) = 1 :=
    ⟨inferInstance, inferInstance, inferInstance, IsNormal.stalk_normal z, by
      rw [ringKrullDim_stalk_eq_coheight, hz]; rfl⟩
  obtain ⟨_, h⟩ := ((isDiscreteValuationRing_tfae (X.presheaf.stalk z)).out 5 1).mp h5
  exact h

/-- Orders of rational functions are preserved by an étale morphism at a point of codimension
one: `v_y(f^* g) = v_{f y}(g)`. -/
private theorem ord_functionFieldMap_of_etale {X Y : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (f : Y ⟶ X) [Etale f] [IsDominant f] {y : Y} (hy : Order.coheight y = 1)
    (hfy : Order.coheight (f y) = 1) (g : X.functionField) :
    Y.ord (functionFieldMap f g) y = X.ord g (f y) := by
  by_cases hg : g = 0
  · simp [hg]
  have := isDiscreteValuationRing_stalk_of_coheight hy
  have := isDiscreteValuationRing_stalk_of_coheight hfy
  have h := ordFrac_map_eq (K := X.functionField) (K' := Y.functionField) (f.stalkMap y).hom
    (MMP.Etale.stalkMap_structure f y).2.2.1 (functionFieldMap f)
    (functionFieldMap_algebraMap_stalk f y) g
  rw [Scheme.ord_eq_iff hy ((map_ne_zero _).mpr hg), Scheme.ordHom]
  have h2 := (Scheme.ord_eq_iff hfy hg (n := X.ord g (f y))).mp rfl
  rw [Scheme.ordHom] at h2
  exact h.trans h2

/-- An étale morphism of normal integral schemes carries the valuation of a prime divisor `E'`
to that of a prime divisor `E` with `f(η_{E'}) = η_E`: `v_{E'}(f^* ψ) = v_E(ψ)`. -/
private theorem divisorialValuation_functionFieldMap_of_etale {X Y : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (f : Y ⟶ X) [Etale f] [IsDominant f] (E' : PrimeDivisor Y) (E : PrimeDivisor X)
    (h : f E'.genericPoint = E.genericPoint) (ψ : X.functionField) :
    E'.divisorialValuation (functionFieldMap f ψ) = E.divisorialValuation ψ := by
  by_cases hψ : ψ = 0
  · simp [hψ]
  rw [E'.divisorialValuation_eq_exp_neg_ord ((map_ne_zero _).mpr hψ),
    E.divisorialValuation_eq_exp_neg_ord hψ,
    ord_functionFieldMap_of_etale f E'.coheight_genericPoint (h ▸ E.coheight_genericPoint) ψ, h]

/-- Equal dominant morphisms induce the same extension of function fields. -/
private theorem functionFieldMap_congr {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    {a b : X ⟶ Y} (h : a = b) [IsDominant a] [IsDominant b] (x : Y.functionField) :
    functionFieldMap a x = functionFieldMap b x := by
  subst h
  rfl

/-- Let `f : Z ⟶ X` be a separated birational morphism of irreducible schemes and `g : W ⟶ X`
a dominant morphism from an irreducible scheme. Then there is an open `V ⊆ X` containing the
generic point over which `f` is an isomorphism, and the base change of `f` along `g` is an
isomorphism over `g⁻¹(V)`. -/
private theorem exists_isBiregular_pullback_snd {W X Z : Scheme.{u}} [IrreducibleSpace X]
    (f : Z ⟶ X) [IsSeparated f] [IrreducibleSpace Z] (hf : IsBirationalMorphism f) (g : W ⟶ X) :
    ∃ V : X.Opens, genericPoint X ∈ V ∧ IsBiregular (pullback.snd f g) (g ⁻¹ᵁ V) := by
  obtain ⟨V, hVne, hV⟩ := exists_isBiregular_of_isBirationalMorphism f hf
  exact ⟨V, genericPoint_mem_of_nonempty hVne,
    isBiregular_preimage_of_isPullback (IsPullback.of_hasPullback f g).flip hV⟩

/-- The base change of a separated birational morphism of irreducible schemes along an étale
dominant morphism from an irreducible scheme is irreducible. -/
private theorem irreducibleSpace_pullback {W X Z : Scheme.{u}} [IrreducibleSpace W]
    [IrreducibleSpace X] [IrreducibleSpace Z] (f : Z ⟶ X) [IsSeparated f] [IsDominant f]
    (hf : IsBirationalMorphism f) (g : W ⟶ X) [Etale g] [IsDominant g] :
    IrreducibleSpace (pullback f g : Scheme.{u}) := by
  obtain ⟨V, hη, hbir⟩ := exists_isBiregular_pullback_snd f hf g
  set V' : W.Opens := g ⁻¹ᵁ V with hV'
  have hηZ : f (genericPoint Z) = genericPoint X := map_genericPoint_of_isDominant f
  have hηW : g (genericPoint W) = genericPoint X := map_genericPoint_of_isDominant g
  have hV'ne : (V' : Set W).Nonempty :=
    ⟨genericPoint W, show g (genericPoint W) ∈ V by rw [hηW]; exact hη⟩
  haveI : IsIso (pullback.snd f g ∣_ V') := hbir
  haveI : Nonempty V' := hV'ne.to_subtype
  haveI : IrreducibleSpace V'.toScheme := Subtype.irreducibleSpace
    ⟨hV'ne, (IrreducibleSpace.isIrreducible_univ W).2.open_subset V'.isOpen (Set.subset_univ _)⟩
  let j : V'.toScheme ⟶ pullback f g :=
    inv (pullback.snd f g ∣_ V') ≫ (pullback.snd f g ⁻¹ᵁ V').ι
  have hrange : Set.range j = pullback.snd f g ⁻¹' (V' : Set W) := by
    have hs : Function.Surjective (inv (pullback.snd f g ∣_ V')) :=
      (inv (pullback.snd f g ∣_ V')).surjective
    have h1 : Set.range j = Set.range (pullback.snd f g ⁻¹ᵁ V').ι := by
      ext z
      constructor
      · rintro ⟨v, rfl⟩
        exact ⟨inv (pullback.snd f g ∣_ V') v, (Scheme.Hom.comp_apply _ _ _).symm⟩
      · rintro ⟨x, rfl⟩
        obtain ⟨v, rfl⟩ := hs x
        exact ⟨v, Scheme.Hom.comp_apply _ _ _⟩
    rw [h1, Scheme.Opens.range_ι]
    rfl
  have hirr : IsIrreducible (pullback.snd f g ⁻¹' (V' : Set W)) := by
    rw [← hrange, ← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ V'.toScheme).image j j.continuous.continuousOn
  have hdense : Dense (pullback.snd f g ⁻¹' (V' : Set W)) := by
    rw [dense_iff_inter_open]
    intro U hU hUne
    have hopen : IsOpen ((pullback.fst f g) '' U) :=
      (Scheme.Hom.isOpenMap_of_flat (pullback.fst f g)) U hU
    obtain ⟨z, hzU, hz⟩ := (genericPoint_mem_of_nonempty
      (U := ⟨_, hopen⟩) (hUne.image _) : genericPoint Z ∈ (pullback.fst f g) '' U)
    refine ⟨z, hzU, ?_⟩
    change g (pullback.snd f g z) ∈ V
    rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply, hz, hηZ]
    exact hη
  rw [irreducibleSpace_def]
  have := hirr.closure
  rwa [hdense.closure_eq] at this

/-- The base change of a separated birational morphism of irreducible schemes along an étale
dominant morphism from an irreducible scheme is birational. -/
private theorem isBirationalMorphism_pullback_snd {W X Z : Scheme.{u}} [IrreducibleSpace W]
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

/-- **Lifting divisors along étale morphisms.** Let `g : W ⟶ X` be an étale morphism of
varieties over `k` (with `W` a `k`-variety through `g ≫ s_X`), and `D = (Y, f, E)` a divisor over
`X` with `f` proper whose center meets `g(W)`. Then there is a divisor `D' = (Y', f', E')` over
`W` with `f'` proper and `v_{E'}(g^* φ) = v_E(φ)` for every `φ ∈ k(X)`, i.e.
`ord_{E'}(g^* φ) = ord_E(φ)` for `φ ≠ 0`. -/
@[mmp "lem_tsr_etale_divisor_lift"]
public theorem exists_lift_of_etale {k : Type u} [Field k] {W X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsVariety k sX] (g : W ⟶ X) [Etale g] [IsDominant g]
    [IsVariety k (g ≫ sX)] (D : DivisorOver k sX) [IsProper D.f]
    (hD : ((D.center : Set X) ∩ Set.range g).Nonempty) :
    ∃ D' : DivisorOver k (g ≫ sX), IsProper D'.f ∧
      ∀ φ : X.functionField, D'.valuation (functionFieldMap g φ) = D.valuation φ := by
  haveI := D.isIntegral
  haveI := D.isNormal
  haveI := D.isLocallyNoetherian
  haveI := D.isDominant
  haveI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (g ≫ sX)
  haveI : IsSeparated D.f := inferInstance
  -- the base change `Y' = Y ×_X W`
  haveI hirr : IrreducibleSpace (pullback D.f g : Scheme.{u}) :=
    irreducibleSpace_pullback D.f D.isBirationalMorphism g
  haveI hnorm : IsNormal (pullback D.f g) := isNormal_of_etale (pullback.fst D.f g)
  haveI : IsReduced (pullback D.f g) := inferInstance
  haveI : IsIntegral (pullback D.f g) := isIntegral_of_irreducibleSpace_of_isReduced _
  haveI : IsLocallyNoetherian (pullback D.f g) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd D.f g ≫ g ≫ sX)
  haveI : IsProper (pullback.snd D.f g) := inferInstance
  haveI : QuasiCompact (pullback.snd D.f g) := inferInstance
  haveI : QuasiCompact (g ≫ sX) := ‹IsVariety k (g ≫ sX)›.toQuasiCompact
  haveI : IsSeparated (g ≫ sX) := ‹IsVariety k (g ≫ sX)›.toIsSeparated
  haveI : LocallyOfFiniteType (g ≫ sX) := ‹IsVariety k (g ≫ sX)›.toLocallyOfFiniteType
  haveI : QuasiCompact (pullback.snd D.f g ≫ g ≫ sX) := inferInstance
  haveI : IsVariety k (pullback.snd D.f g ≫ g ≫ sX) := ⟨⟩
  haveI hdomfst : IsDominant (pullback.fst D.f g) :=
    ⟨((Scheme.Hom.isOpenMap_of_flat (pullback.fst D.f g)).isOpen_range).dense
      (Set.range_nonempty _)⟩
  have hbir : IsBirationalMorphism (pullback.snd D.f g) :=
    isBirationalMorphism_pullback_snd D.f D.isBirationalMorphism g
  haveI : IsDominant (pullback.snd D.f g) := hbir.isDominant
  -- a point of `Y'` over the generic point of `E`
  obtain ⟨x, hxc, w0, hw0⟩ := hD
  have hx : x ∈ closure {D.f D.E.genericPoint} := D.center_eq_closure_genericPoint ▸ hxc
  have hopen : IsOpen (Set.range g) := (Scheme.Hom.isOpenMap_of_flat g).isOpen_range
  obtain ⟨y, ⟨w, rfl⟩, hy⟩ := mem_closure_iff.1 hx _ hopen ⟨w0, hw0⟩
  obtain ⟨ζ, hζ1, -⟩ := Scheme.Pullback.exists_preimage_pullback D.E.genericPoint w
    (Set.mem_singleton_iff.1 hy).symm
  have hcoh : Order.coheight ζ = 1 := by
    have h := (MMP.Etale.stalkMap_structure (pullback.fst D.f g) ζ).2.2.2.2.2
    rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight] at h
    have h3 : Order.coheight ζ = Order.coheight (pullback.fst D.f g ζ) := by exact_mod_cast h
    rw [h3, hζ1]
    exact D.E.coheight_genericPoint
  let E' : PrimeDivisor (pullback D.f g) := PrimeDivisor.ofCoheightOne ζ hcoh
  have hE' : E'.genericPoint = ζ := PrimeDivisor.genericPoint_ofCoheightOne ζ hcoh
  let D' : DivisorOver k (g ≫ sX) :=
    { Y := pullback D.f g
      f := pullback.snd D.f g
      isNormalVariety := ⟨inferInstance, hnorm⟩
      isBirationalMorphism := hbir
      E := E' }
  refine ⟨D', inferInstanceAs (IsProper (pullback.snd D.f g)), fun φ => ?_⟩
  have e1 : D'.valuation (functionFieldMap g φ) =
      E'.divisorialValuation (functionFieldMap (pullback.snd D.f g) (functionFieldMap g φ)) :=
    rfl
  have e2 : D.valuation φ = D.E.divisorialValuation (functionFieldMap D.f φ) := rfl
  rw [e1, e2, ← functionFieldMap_comp_apply (pullback.snd D.f g) g φ,
    functionFieldMap_congr (pullback.condition (f := D.f) (g := g)).symm φ,
    functionFieldMap_comp_apply (pullback.fst D.f g) D.f φ]
  exact divisorialValuation_functionFieldMap_of_etale (pullback.fst D.f g) E' D.E
    (by rw [hE', hζ1]) _

end MMP.Mori.DivisorOver
