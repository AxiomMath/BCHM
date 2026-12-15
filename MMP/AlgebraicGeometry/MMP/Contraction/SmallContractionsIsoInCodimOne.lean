module
public import MMP.AlgebraicGeometry.MMP.Contraction.Defs

/-!
# Two small contractions to one base are isomorphic in codimension one

Let `f : X ⟶ Z` and `f⁺ : X⁺ ⟶ Z` be small birational contractions (`Flips.IsSmall`) of varieties
over a field `k` and `g : X ⤏ X⁺` a modification of `f` into `f⁺` (`Flips.IsModificationOf`): a
birational map with `f⁺ ∘ g = f` as rational maps. Then there are closed subsets `V ⊆ X` and
`V⁺ ⊆ X⁺` of codimension at least two such that `g` is defined on `X ∖ V` and its restriction to
`X ∖ V` is an isomorphism `ι : X ∖ V ≅ X⁺ ∖ V⁺` with `f⁺ ∘ ι = f|_{X ∖ V}`. In
`Flips.IsModificationOf.exists_iso_of_isSmall`, `X⁺` and `f⁺` are written `Xp` and `fp`.

Since `f` and `f⁺` are small, there are closed subsets `V₁ ⊆ X`, `V₂ ⊆ X⁺` and `W₁, W₂ ⊆ Z` of
codimension at least two such that `f` restricts to an isomorphism `X ∖ V₁ ≅ Z ∖ W₁` and `f⁺` to
an isomorphism `X⁺ ∖ V₂ ≅ Z ∖ W₂`. Taking `V = V₁ ∪ f⁻¹(W₂)` and `V⁺ = V₂ ∪ (f⁺)⁻¹(W₁)`, the
restrictions of `f` to `X ∖ V` and of `f⁺` to `X⁺ ∖ V⁺` are isomorphisms onto `Z ∖ (W₁ ∪ W₂)`,
and `ι` is the restriction of `f` to `X ∖ V` followed by the inverse of the restriction of `f⁺`
to `X⁺ ∖ V⁺`. Let `U` be the intersection of `X ∖ V` with the domain of a representative of `g`;
it is a dense open subset of `X ∖ V`, and `f⁺ ∘ g = f = f⁺ ∘ ι` on `U`. Since the restriction of
`f⁺` to `X⁺ ∖ V⁺` is an open immersion and hence a monomorphism, `g = ι` on `U`, so `ι` is the
restriction of `g` to `X ∖ V`.

## Main results

* `Flips.IsModificationOf.exists_iso_of_isSmall`: a modification between small birational
  contractions to a common base restricts to an isomorphism `X ∖ V ≅ X⁺ ∖ V⁺` over `Z`, for
  closed subsets `V ⊆ X` and `V⁺ ⊆ X⁺` of codimension at least two.

## Implementation notes

A modification `g : X ⤏ X⁺` is said to be defined on an open `U ⊆ X` with restriction
`φ : U ⟶ X⁺` when some representative of `g` has domain containing `U` and restricts to `φ` on
`U`.

In [BCHM, §3.1] the varieties `X`, `X⁺` and `Z` are normal.
`Flips.IsModificationOf.exists_iso_of_isSmall` does not assume normality: `f` and `f⁺` are only
required to be small birational contractions of varieties.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §3.1][BCHM]
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace MMP.Flips.IsModificationOf

open MMP.Mori Topology

section Topology

variable {A T : Type*} [TopologicalSpace A] [TopologicalSpace T] {ψ : A → T}

/-- The preimage of an irreducible closed subset meeting the image of an open embedding. -/
private def preimageIrr (hψ : IsOpenEmbedding ψ) (B : IrreducibleCloseds T)
    (hne : ((B : Set T) ∩ Set.range ψ).Nonempty) : IrreducibleCloseds A :=
  ⟨ψ ⁻¹' B, B.isIrreducible.preimage hψ hne, B.isClosed.preimage hψ.continuous⟩

private lemma map_preimageIrr (hψ : IsOpenEmbedding ψ) (B : IrreducibleCloseds T)
    (hne : ((B : Set T) ∩ Set.range ψ).Nonempty) :
    IrreducibleCloseds.map ψ hψ.continuous (preimageIrr hψ B hne) = B := by
  have hne' : (ψ ⁻¹' B).Nonempty := by
    obtain ⟨_, hb, x, rfl⟩ := hne
    exact ⟨x, hb⟩
  exact SetLike.coe_injective <| closure_image_preimage_of_isPreirreducible ψ hψ.isOpenMap B
    hne' B.isIrreducible.isPreirreducible B.isClosed

private lemma codimension_map (hψ : IsOpenEmbedding ψ) (Z : IrreducibleCloseds A) :
    codimension (IrreducibleCloseds.map ψ hψ.continuous Z) = codimension Z := by
  rw [codimension_eq_coheight, codimension_eq_coheight, hψ.coheight_map]

/-- If `V₁ ⊆ X` is closed of codimension `≥ 2` with complement `A` (an open of `X`
mapped by `f` by an open embedding `χ`), and `W₂ ⊆ Z` is closed of codimension `≥ 2`, then
`V₁ ∪ f⁻¹(W₂)` has codimension `≥ 2`. -/
private lemma two_le_closedsCodimension_sup_preimage {X Z : Type*} [TopologicalSpace X]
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
  have hwr : w ∈ Set.range ψ := by rwa [hV₁]
  have hTW : (T : Set X) ⊆ f ⁻¹' W₂ :=
    ((isPreirreducible_iff_isClosed_union_isClosed.mp T.isIrreducible.isPreirreducible)
      _ _ V₁.isClosed (W₂.isClosed.preimage hf) hT').resolve_left hTV
  let TA := preimageIrr hψ T ⟨w, hwT, hwr⟩
  have e1 : IrreducibleCloseds.map ψ hψ.continuous TA = T := map_preimageIrr hψ T _
  have hS : (IrreducibleCloseds.map χ hχ.continuous TA : Set Z) ⊆ W₂ :=
    closure_minimal (by
      rintro _ ⟨a, ha, rfl⟩
      rw [← hfψ]
      exact hTW ha) W₂.isClosed
  have := h₂ _ hS
  rwa [codimension_map hχ TA, ← codimension_map hψ TA, e1] at this

/-- A closed subset of codimension `≥ 2` of an irreducible space is not everything. -/
private lemma nonempty_compl_of_two_le {T : Type*} [TopologicalSpace T] [IrreducibleSpace T]
    {V : Closeds T} (h : 2 ≤ closedsCodimension V) : ((V.compl : Opens T) : Set T).Nonempty := by
  by_contra hne
  have hall : ∀ x, x ∈ (V : Set T) := fun x ↦ Classical.byContradiction fun hx ↦ hne ⟨x, hx⟩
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
private lemma isOpenImmersion_comp_inf (f : X ⟶ Z) {Y₁ : Z.Opens} (Y₂ : Z.Opens)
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
  · rw [hfac]
    infer_instance
  · ext z
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      exact ⟨h₁ hx.1, hx.2⟩
    · rintro ⟨hz1, hz2⟩
      obtain ⟨u, hu⟩ := (Surjective.surj (f := f.resLE Y₁ U₁ h₁)) ⟨z, hz1⟩
      have h3 : f (U₁.ι u) = z := by
        have := congrArg (fun φ => φ u) (Scheme.Hom.resLE_comp_ι f h₁)
        simp only [Scheme.Hom.comp_apply] at this
        rw [← this, hu]
        rfl
      exact ⟨⟨U₁.ι u, u.2, show f (U₁.ι u) ∈ (Y₂ : Set Z) by rwa [h3]⟩, h3⟩

/-- A partial map `U ⟶ Xp` through an open `Up ⊆ Xp` on which `fp` is an open immersion, that
agrees with `f` after composing with `fp`, is equivalent to a partial isomorphism `e` whose
composite with `fp` is equivalent to `f`. -/
private lemma equiv_partialIso_of_comp_eq {Xp : Scheme.{u}} [IrreducibleSpace X]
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

/-- If `f` restricts to an isomorphism `X ∖ V₁ ≅ Z ∖ W₁` with `V₁` of codimension `≥ 2`, and `W₂`
has codimension `≥ 2`, then `V₁ ∪ f⁻¹(W₂)` has codimension `≥ 2`. -/
public lemma two_le_closedsCodimension_sup_preimage_of_isIso (f : X ⟶ Z) {V₁ : Closeds X}
    {W₁ W₂ : Closeds Z} (h₁ : V₁.compl ≤ f ⁻¹ᵁ W₁.compl)
    [IsIso (f.resLE W₁.compl V₁.compl h₁)] (hV₁ : 2 ≤ closedsCodimension V₁)
    (hW₂ : 2 ≤ closedsCodimension W₂) :
    2 ≤ closedsCodimension (V₁ ⊔ W₂.preimage f.continuous) := by
  refine two_le_closedsCodimension_sup_preimage (Scheme.Opens.ι V₁.compl).isOpenEmbedding
    (χ := f.resLE W₁.compl V₁.compl h₁ ≫ Scheme.Opens.ι W₁.compl) ?_ f.continuous
    (fun a ↦ ?_) ?_ hV₁ hW₂
  · exact Scheme.Hom.isOpenEmbedding (f.resLE W₁.compl V₁.compl h₁ ≫ Scheme.Opens.ι W₁.compl)
  · have := congrArg (fun φ => φ a) (Scheme.Hom.resLE_comp_ι f h₁)
    simpa using this.symm
  · rw [Scheme.Opens.range_ι]
    rfl

end Schemes

/-- **Two small contractions to one base.** Let `f : X ⟶ Z` and `f⁺ : X⁺ ⟶ Z` be small birational
contractions of varieties over `k`, and `g : X ⤏ X⁺` a modification of `f` into `f⁺`. Then there
are closed subsets `V ⊆ X`, `V⁺ ⊆ X⁺` of codimension at least two and an isomorphism
`ι : X ∖ V ≅ X⁺ ∖ V⁺` such that `g` has a representative defined on `X ∖ V` restricting there to
`ι`, and `f⁺ ∘ ι = f|_{X ∖ V}`. -/
@[mmp "lem_bcv_scaling_small_iso_codim_one"]
public theorem exists_iso_of_isSmall {k : Type u} [Field k] {X Xp Z : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {sXp : Xp ⟶ Spec (.of k)} {sZ : Z ⟶ Spec (.of k)}
    {f : X ⟶ Z} {fp : Xp ⟶ Z} {g : X.RationalMap Xp}
    (hf : IsSmall k sZ sX f) (hfp : IsSmall k sZ sXp fp) (hg : IsModificationOf f fp g) :
    ∃ (V : Closeds X) (Vp : Closeds Xp), 2 ≤ closedsCodimension V ∧
      2 ≤ closedsCodimension Vp ∧
      ∃ ι : Scheme.Opens.toScheme V.compl ≅ Scheme.Opens.toScheme Vp.compl,
        (∃ p : X.PartialMap Xp, p.toRationalMap = g ∧
          ∃ hV : V.compl ≤ p.domain,
            X.homOfLE hV ≫ p.hom = ι.hom ≫ Scheme.Opens.ι Vp.compl) ∧
        ι.hom ≫ Scheme.Opens.ι Vp.compl ≫ fp = Scheme.Opens.ι V.compl ≫ f := by
  haveI : AlgebraicGeometry.IsVariety k sX := hf.isVariety_source
  haveI : AlgebraicGeometry.IsVariety k sXp := hfp.isVariety_source
  obtain ⟨V₁, W₁, hV₁, hW₁, h₁, hiso₁⟩ := hf.exists_isIso
  obtain ⟨V₂, W₂, hV₂, hW₂, h₂, hiso₂⟩ := hfp.exists_isIso
  haveI := hiso₁
  haveI := hiso₂
  obtain ⟨V, hVdef⟩ : ∃ V : Closeds X, V = V₁ ⊔ W₂.preimage f.continuous := ⟨_, rfl⟩
  obtain ⟨Vp, hVpdef⟩ : ∃ Vp : Closeds Xp, Vp = V₂ ⊔ W₁.preimage fp.continuous := ⟨_, rfl⟩
  have hVc : V.compl = V₁.compl ⊓ f ⁻¹ᵁ W₂.compl := by
    subst hVdef
    ext x
    simp [Closeds.coe_sup]
  have hVpc : Vp.compl = V₂.compl ⊓ fp ⁻¹ᵁ W₁.compl := by
    subst hVpdef
    ext x
    simp [Closeds.coe_sup]
  have hcodV : 2 ≤ closedsCodimension V := by
    rw [hVdef]
    exact two_le_closedsCodimension_sup_preimage_of_isIso f h₁ hV₁ hW₂
  have hcodVp : 2 ≤ closedsCodimension Vp := by
    rw [hVpdef]
    exact two_le_closedsCodimension_sup_preimage_of_isIso fp h₂ hV₂ hW₁
  obtain ⟨hIa, hRa⟩ := isOpenImmersion_comp_inf f W₂.compl h₁ hVc
  obtain ⟨hIb, hRb⟩ := isOpenImmersion_comp_inf fp W₁.compl h₂ hVpc
  haveI := hIa
  haveI := hIb
  let ι : Scheme.Opens.toScheme V.compl ≅ Scheme.Opens.toScheme Vp.compl :=
    IsOpenImmersion.isoOfRangeEq (Scheme.Opens.ι V.compl ≫ f) (Scheme.Opens.ι Vp.compl ≫ fp)
      (by rw [hRa, hRb, inf_comm])
  have hι : ι.hom ≫ Scheme.Opens.ι Vp.compl ≫ fp = Scheme.Opens.ι V.compl ≫ f :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have hVne : ((V.compl : Opens X) : Set X).Nonempty := nonempty_compl_of_two_le hcodV
  have hVpne : ((Vp.compl : Opens Xp) : Set Xp).Nonempty := nonempty_compl_of_two_le hcodVp
  have hVd : Dense ((V.compl : Opens X) : Set X) := V.compl.2.dense hVne
  obtain ⟨e, hee⟩ := hg.1
  have h2 : g.compHom fp = f.toRationalMap := hg.2
  rw [← hee, ← Scheme.RationalMap.compHom_toRationalMap] at h2
  have hequiv := equiv_partialIso_of_comp_eq e f fp (Scheme.PartialMap.toRationalMap_eq_iff.mp h2)
    hVd hVpne ι hι
  refine ⟨V, Vp, hcodV, hcodVp, ι,
    ⟨⟨V.compl, hVd, ι.hom ≫ Scheme.Opens.ι Vp.compl⟩, ?_, le_rfl, ?_⟩, hι⟩
  · rw [← hee]
    exact Scheme.PartialMap.toRationalMap_eq_iff.mpr hequiv
  · simp [Scheme.homOfLE_rfl]

end MMP.Flips.IsModificationOf
