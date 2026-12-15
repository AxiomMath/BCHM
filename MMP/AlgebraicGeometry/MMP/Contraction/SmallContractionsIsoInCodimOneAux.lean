module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Contraction.Defs

/-!
Helpers of card `lem_bcv_scaling_small_iso_codim_one`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bcv_scaling_small_iso_codim_one` is a card.
-/

@[expose] public section

namespace Helpers_lem_bcv_scaling_small_iso_codim_one

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori Topology





section Topology

variable {A T : Type*} [TopologicalSpace A] [TopologicalSpace T] {ψ : A → T}

/-- The closure of the image of an irreducible closed subset under an open embedding. -/
def closureImage (hψ : IsOpenEmbedding ψ) (Z : IrreducibleCloseds A) :
    IrreducibleCloseds T :=
  ⟨closure (ψ '' Z), (Z.isIrreducible.image ψ hψ.continuous.continuousOn).closure,
    isClosed_closure⟩

/-- The preimage of an irreducible closed subset meeting the image of an open embedding. -/
def preimageIrr (hψ : IsOpenEmbedding ψ) (B : IrreducibleCloseds T)
    (hne : ((B : Set T) ∩ Set.range ψ).Nonempty) : IrreducibleCloseds A :=
  ⟨ψ ⁻¹' B, B.isIrreducible.preimage hψ hne, B.isClosed.preimage hψ.continuous⟩

lemma preimage_closureImage (hψ : IsOpenEmbedding ψ) (Z : IrreducibleCloseds A) :
    ψ ⁻¹' (closureImage hψ Z : Set T) = Z := by
  change ψ ⁻¹' closure (ψ '' Z) = Z
  rw [← hψ.isInducing.closure_eq_preimage_closure_image, Z.isClosed.closure_eq]

lemma closureImage_preimageIrr (hψ : IsOpenEmbedding ψ) (B : IrreducibleCloseds T)
    (hne : ((B : Set T) ∩ Set.range ψ).Nonempty) :
    closureImage hψ (preimageIrr hψ B hne) = B := by
  have hne' : (ψ ⁻¹' B).Nonempty := by obtain ⟨_, hb, x, rfl⟩ := hne; exact ⟨x, hb⟩
  exact SetLike.coe_injective <| closure_image_preimage_of_isPreirreducible ψ hψ.isOpenMap B
    hne' B.isIrreducible.isPreirreducible B.isClosed

/-- Taking closures of images along an open embedding preserves codimension. -/
lemma codimension_closureImage (hψ : IsOpenEmbedding ψ) (Z : IrreducibleCloseds A) :
    codimension (closureImage hψ Z) = codimension Z := by
  rw [codimension_eq_coheight, codimension_eq_coheight]
  have hmono : StrictMono (closureImage hψ) := fun a b hab ↦
    lt_of_le_of_ne (closure_mono (Set.image_mono hab.le)) fun h ↦ hab.ne <|
      SetLike.coe_injective <| by
        simpa only [preimage_closureImage] using
          congrArg (fun W : IrreducibleCloseds T ↦ ψ ⁻¹' (W : Set T)) h
  refine (Order.coheight_eq_of_strictMono _ hmono (fun a B hab ↦ ?_) Z).symm
  have hne : ((B : Set T) ∩ Set.range ψ).Nonempty := by
    obtain ⟨x, hx⟩ := a.isIrreducible.nonempty
    exact ⟨ψ x, hab.le (subset_closure ⟨x, hx, rfl⟩), x, rfl⟩
  refine ⟨preimageIrr hψ B hne, lt_of_le_of_ne (fun x hx ↦ hab.le (subset_closure ⟨x, hx, rfl⟩))
    ?_, closureImage_preimageIrr hψ B hne⟩
  rintro rfl
  exact hab.ne (closureImage_preimageIrr hψ B hne)

/-- If `V₁ ⊆ X` is closed of codimension `≥ 2` with complement `A` (an open of `X`
mapped by `f` by an open embedding `χ`), and `W₂ ⊆ Z` is closed of codimension `≥ 2`, then
`V₁ ∪ f⁻¹(W₂)` has codimension `≥ 2`. -/
lemma two_le_closedsCodimension_sup_preimage {X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] {ψ : A → X} (hψ : IsOpenEmbedding ψ) {χ : A → Z}
    (hχ : IsOpenEmbedding χ) {f : X → Z} (hf : Continuous f) (hfψ : ∀ a, f (ψ a) = χ a)
    {V₁ : Closeds X} (hV₁ : Set.range ψ = (V₁ : Set X)ᶜ) (h₁ : 2 ≤ closedsCodimension V₁)
    {W₂ : Closeds Z} (h₂ : 2 ≤ closedsCodimension W₂) :
    2 ≤ closedsCodimension (V₁ ⊔ W₂.preimage hf) := by
  rw [le_closedsCodimension_iff] at h₁ h₂ ⊢
  intro T hT
  have hT' : (T : Set X) ⊆ (V₁ : Set X) ∪ f ⁻¹' W₂ := hT
  by_cases hTV : (T : Set X) ⊆ V₁
  · exact h₁ T hTV
  obtain ⟨w, hwT, hwV⟩ := Set.not_subset.mp hTV
  have hwr : w ∈ Set.range ψ := by rw [hV₁]; exact hwV
  have hTW : (T : Set X) ⊆ f ⁻¹' W₂ :=
    ((isPreirreducible_iff_isClosed_union_isClosed.mp T.isIrreducible.isPreirreducible)
      _ _ V₁.isClosed (W₂.isClosed.preimage hf) hT').resolve_left hTV
  let TA := preimageIrr hψ T ⟨w, hwT, hwr⟩
  have e1 : closureImage hψ TA = T := closureImage_preimageIrr hψ T _
  have hS : (closureImage hχ TA : Set Z) ⊆ W₂ :=
    closure_minimal (by
      rintro _ ⟨a, ha, rfl⟩
      rw [← hfψ]
      exact hTW ha) W₂.isClosed
  have := h₂ _ hS
  rwa [codimension_closureImage hχ TA, ← codimension_closureImage hψ TA, e1] at this

/-- A closed subset of codimension `≥ 2` of an irreducible space is not everything. -/
lemma nonempty_compl_of_two_le {T : Type*} [TopologicalSpace T] [IrreducibleSpace T]
    {V : Closeds T} (h : 2 ≤ closedsCodimension V) : ((V.compl : Opens T) : Set T).Nonempty := by
  by_contra hne
  have hall : ∀ x, x ∈ (V : Set T) := fun x ↦ by
    by_contra hx
    exact hne ⟨x, hx⟩
  have h2 := le_closedsCodimension_iff.mp h
    ⟨Set.univ, IrreducibleSpace.isIrreducible_univ T, isClosed_univ⟩ (fun x _ ↦ hall x)
  have hmax : IsMax (⟨Set.univ, IrreducibleSpace.isIrreducible_univ T, isClosed_univ⟩ :
      IrreducibleCloseds T) :=
    fun _ _ _ _ ↦ trivial
  rw [codimension_eq_coheight, Order.coheight_eq_zero.mpr hmax] at h2
  exact absurd h2 (by norm_num)

end Topology

section Schemes

variable {X Z : Scheme.{u}}

/-- If `f` restricts to an isomorphism `U₁ ≅ Y₁`, then it restricts to an open immersion on
`U₁ ∩ f⁻¹ Y₂` with image `Y₁ ∩ Y₂`. -/
lemma isOpenImmersion_comp_inf (f : X ⟶ Z) {Y₁ : Z.Opens} (Y₂ : Z.Opens)
    {U₁ : X.Opens} (h₁ : U₁ ≤ f ⁻¹ᵁ Y₁) [IsIso (f.resLE Y₁ U₁ h₁)] {U : X.Opens}
    (hU : U = U₁ ⊓ f ⁻¹ᵁ Y₂) :
    IsOpenImmersion (U.ι ≫ f) ∧ Set.range (U.ι ≫ f) = ((Y₁ ⊓ Y₂ : Z.Opens) : Set Z) := by
  subst hU
  have hι : IsOpenImmersion (U₁.ι ≫ f) := by
    rw [← Scheme.Hom.resLE_comp_ι f h₁]; infer_instance
  have hle : U₁ ⊓ f ⁻¹ᵁ Y₂ ≤ U₁ := inf_le_left
  have hfac : (U₁ ⊓ f ⁻¹ᵁ Y₂).ι ≫ f = X.homOfLE hle ≫ U₁.ι ≫ f := by
    rw [← Category.assoc, Scheme.homOfLE_ι]
  refine ⟨?_, ?_⟩
  · rw [hfac]; infer_instance
  · ext z
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      exact ⟨h₁ hx.1, hx.2⟩
    · rintro ⟨hz1, hz2⟩
      obtain ⟨u, hu⟩ := (Surjective.surj (f := f.resLE Y₁ U₁ h₁)) ⟨z, hz1⟩
      have h3 : f (U₁.ι u) = z := by
        have := congrArg (fun φ => φ u) (Scheme.Hom.resLE_comp_ι f h₁)
        simp only [Scheme.Hom.comp_apply] at this
        rw [← this, hu]; rfl
      exact ⟨⟨U₁.ι u, u.2, show f (U₁.ι u) ∈ (Y₂ : Set Z) by rw [h3]; exact hz2⟩, h3⟩

/-- A partial map `U ⟶ Xp` through an open `Up ⊆ Xp` on which `fp` is an open immersion, that
agrees with `f` after composing with `fp`, is equivalent to a partial isomorphism `e` whose
composite with `fp` is equivalent to `f`. -/
lemma equiv_partialIso_of_comp_eq {Xp : Scheme.{u}} [IrreducibleSpace X]
    (e : X.PartialIso Xp) (f : X ⟶ Z) (fp : Xp ⟶ Z)
    (hover : (e.toPartialMap.compHom fp).equiv f.toPartialMap)
    {U : X.Opens} (hU : Dense (U : Set X)) {Up : Xp.Opens} (hUp : (Up : Set Xp).Nonempty)
    (ι : U.toScheme ≅ Up.toScheme) [IsOpenImmersion (Up.ι ≫ fp)]
    (hι : ι.hom ≫ Up.ι ≫ fp = U.ι ≫ f) :
    (Scheme.PartialMap.mk U hU (ι.hom ≫ Up.ι)).equiv e.toPartialMap := by
  obtain ⟨W', hW', hW'l, hW'r, hE⟩ := hover
  have hW'e : W' ≤ e.source := hW'l
  simp only [Scheme.PartialMap.restrict_hom, Scheme.PartialMap.compHom_hom,
    Scheme.PartialIso.toPartialMap_hom, Scheme.Hom.toPartialMap_hom, Scheme.topIso_hom,
    Category.assoc] at hE
  replace hE : X.homOfLE hW'e ≫ (e.iso.hom ≫ e.target.ι) ≫ fp = W'.ι ≫ f :=
    hE.trans (Scheme.homOfLE_ι_assoc X (show W' ≤ ⊤ from hW'r) f)
  -- the open set of points of `e.source` mapped into `Up`
  let G : X.Opens := e.source.ι ''ᵁ ((e.iso.hom ≫ e.target.ι) ⁻¹ᵁ Up)
  have hGmem : ∀ x : X, x ∈ G ↔ ∃ y : e.source, e.source.ι y = x ∧
      (e.iso.hom ≫ e.target.ι) y ∈ Up := by
    intro x
    change x ∈ (G : Set X) ↔ _
    rw [Scheme.Hom.coe_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, rfl, hy⟩
    · rintro ⟨y, rfl, hy⟩
      exact ⟨y, hy, rfl⟩
  have hGne : (G : Set X).Nonempty := by
    obtain ⟨t, htUp, hte⟩ := e.dense_target.inter_open_nonempty (Up : Set Xp) Up.2 hUp
    obtain ⟨y, hy⟩ := (Surjective.surj (f := e.iso.hom)) ⟨t, hte⟩
    refine ⟨e.source.ι y, (hGmem _).2 ⟨y, rfl, ?_⟩⟩
    show e.target.ι (e.iso.hom y) ∈ Up
    rw [hy]
    exact htUp
  have hGd : Dense (G : Set X) := G.2.dense hGne
  let W : X.Opens := W' ⊓ U ⊓ G
  have hWd : Dense (W : Set X) :=
    ((hW'.inter_of_isOpen_left hU W'.2).inter_of_isOpen_left hGd (W'.2.inter U.2))
  have hWW' : W ≤ W' := inf_le_left.trans inf_le_left
  have hWU : W ≤ U := inf_le_left.trans inf_le_right
  have hWG : W ≤ G := inf_le_right
  have hWe : W ≤ e.source := hWW'.trans hW'e
  let q2 : W.toScheme ⟶ Xp := X.homOfLE hWe ≫ e.iso.hom ≫ e.target.ι
  have hrange : Set.range q2 ⊆ Set.range Up.ι := by
    rintro _ ⟨w, rfl⟩
    obtain ⟨y, hyw, hy⟩ := (hGmem _).1 (hWG w.2)
    have hy' : X.homOfLE hWe w = y := by
      apply e.source.ι.isOpenEmbedding.injective
      rw [hyw, ← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
      rfl
    rw [Scheme.Opens.range_ι]
    show (e.iso.hom ≫ e.target.ι) (X.homOfLE hWe w) ∈ Up
    rw [hy']
    exact hy
  let s2 : W.toScheme ⟶ Up.toScheme := IsOpenImmersion.lift Up.ι q2 hrange
  have hs2 : s2 ≫ Up.ι = q2 := IsOpenImmersion.lift_fac _ _ _
  have hs : X.homOfLE hWU ≫ ι.hom = s2 := by
    rw [← cancel_mono (Up.ι ≫ fp)]
    have h1 : X.homOfLE hWU ≫ ι.hom ≫ Up.ι ≫ fp = W.ι ≫ f := by
      rw [hι, Scheme.homOfLE_ι_assoc]
    have h2 : s2 ≫ Up.ι ≫ fp = W.ι ≫ f := by
      rw [← Category.assoc, hs2]
      have := congrArg (fun φ => X.homOfLE hWW' ≫ φ) hE
      simp only [← Category.assoc, Scheme.homOfLE_homOfLE, Scheme.homOfLE_ι] at this
      simpa [q2, Category.assoc] using this
    rw [Category.assoc, h1, h2]
  refine ⟨W, hWd, hWU, hWe, ?_⟩
  show X.homOfLE hWU ≫ ι.hom ≫ Up.ι = X.homOfLE hWe ≫ e.iso.hom ≫ e.target.ι
  rw [← Category.assoc, hs, hs2]

end Schemes

end Helpers_lem_bcv_scaling_small_iso_codim_one
