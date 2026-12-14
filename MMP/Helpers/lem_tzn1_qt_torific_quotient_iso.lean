module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_qt_torific_quotient_iso`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_torific_quotient_iso` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_torific_quotient_iso

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry




/-- A morphism that is an isomorphism over `W` is one over every open `V ≤ W`. -/
theorem isIso_mr_of_le {X Y : Scheme.{u}} (f : X ⟶ Y) {V W : Y.Opens}
    (hVW : V ≤ W) [IsIso (f ∣_ W)] : IsIso (f ∣_ V) := by
  have h : MorphismProperty.isomorphisms Scheme (f ∣_ W ∣_ (W.ι ⁻¹ᵁ V)) :=
    IsZariskiLocalAtTarget.restrict (P := MorphismProperty.isomorphisms Scheme)
      (MorphismProperty.isomorphisms.infer_property _) _
  replace h := (MorphismProperty.arrow_mk_iso_iff _
    (morphismRestrictRestrict f W (W.ι ⁻¹ᵁ V))).mp h
  have hV : W.ι ''ᵁ (W.ι ⁻¹ᵁ V) = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_eq_right.mpr hVW
  exact (MorphismProperty.arrow_mk_iso_iff _ (morphismRestrictEq f hV)).mp h

/-- Isomorphy over every affine open of `U` gives isomorphy over `U`. -/
theorem isIso_mr_of_forall_affine {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens)
    (h : ∀ V : Y.Opens, IsAffineOpen V → V ≤ U → IsIso (f ∣_ V)) : IsIso (f ∣_ U) := by
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := MorphismProperty.isomorphisms Scheme) fun x ↦ ?_
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (a := x.1) x.2 U.isOpen
  have hVU' : V ≤ U := hVU
  refine ⟨U.ι ⁻¹ᵁ V, hxV, ?_⟩
  have hV' : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_eq_right.mpr hVU'
  haveI := h V hV hVU'
  have h1 : MorphismProperty.isomorphisms Scheme (f ∣_ V) :=
    MorphismProperty.isomorphisms.infer_property _
  have h2 := (MorphismProperty.arrow_mk_iso_iff _ (morphismRestrictEq f hV')).mpr h1
  exact (MorphismProperty.arrow_mk_iso_iff _ (morphismRestrictRestrict f U _)).mpr h2

/-- A morphism that is an isomorphism over `U` has bijective `app` on `U`. -/
theorem isIso_app_of_isIso_mr {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens)
    [IsIso (f ∣_ U)] : IsIso (f.app U) := by
  have h : IsIso ((f ∣_ U).app ⊤) := inferInstance
  rw [morphismRestrict_app] at h
  have e : U.ι ''ᵁ ⊤ = U := Scheme.Opens.ι_image_top U
  have h1 : IsIso (f.app (U.ι ''ᵁ ⊤)) := by
    haveI : IsIso (X.presheaf.map (eqToHom (image_morphismRestrict_preimage f U ⊤)).op) :=
      inferInstance
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ (f.app (U.ι ''ᵁ ⊤))
      (X.presheaf.map (eqToHom (image_morphismRestrict_preimage f U ⊤)).op) inferInstance h
  have key : ∀ (W : Y.Opens), W = U → IsIso (f.app W) → IsIso (f.app U) := by
    intro W hW hh; subst hW; exact hh
  exact key _ e h1

/-- Over an affine open disjoint from the support, the ideal sheaf is the unit ideal. -/
theorem ideal_eq_top_of_le_compl {Y : Scheme.{u}} (J : Y.IdealSheafData) {V : Y.Opens}
    (hV : IsAffineOpen V) (hle : V ≤ J.support.compl) : J.ideal ⟨V, hV⟩ = ⊤ := by
  by_contra hne
  obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal _ hne
  let x : Y := hV.fromSpec ⟨m, hm.isPrime⟩
  have hxV : x ∈ V := by
    have : x ∈ Set.range hV.fromSpec := ⟨_, rfl⟩
    rw [hV.range_fromSpec] at this; exact this
  have hx : x ∈ J.support := by
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨V, hV⟩) hxV]
    have h2 : (⟨m, hm.isPrime⟩ : PrimeSpectrum Γ(Y, V)) ∈
        PrimeSpectrum.zeroLocus (J.ideal ⟨V, hV⟩ : Set Γ(Y, V)) := hJm
    rw [← hV.fromSpec_preimage_zeroLocus] at h2
    exact h2
  exact hle hxV hx

/-- An affine open on which the ideal sheaf is the unit ideal misses the support. -/
theorem le_compl_of_ideal_eq_top {X : Scheme.{u}} (I : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) (h : I.ideal ⟨U, hU⟩ = ⊤) : U ≤ I.support.compl := by
  intro x hxU hx
  have hx' : x ∈ I.support := hx
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨U, hU⟩) hxU, h] at hx'
  rw [Scheme.mem_zeroLocus_iff] at hx'
  exact hx' 1 trivial (by simpa using hxU)

/-- If `f` maps the pieces `𝒜 i` into the pieces `ℬ i` of two internal direct sum
decompositions and is injective, then `f r ∈ ℬ j` forces `r ∈ 𝒜 j`. -/
theorem mem_of_map_mem_of_isInternal {ι R S : Type*} [DecidableEq ι] [AddCommGroup R]
    [AddCommGroup S] (𝒜 : ι → AddSubgroup R) (ℬ : ι → AddSubgroup S)
    (h𝒜 : DirectSum.IsInternal 𝒜) (hℬ : DirectSum.IsInternal ℬ) (f : R →+ S)
    (hf : Function.Injective f) (hle : ∀ i x, x ∈ 𝒜 i → f x ∈ ℬ i) (j : ι) (r : R)
    (hr : f r ∈ ℬ j) : r ∈ 𝒜 j := by
  have htop : ⨆ i, 𝒜 i = ⊤ := by
    rw [eq_top_iff]
    rintro a -
    obtain ⟨g, rfl⟩ := h𝒜.2 a
    induction g using DirectSum.induction_on with
    | zero => exact zero_mem _
    | of i x =>
      rw [DirectSum.coeAddMonoidHom_of]
      exact (le_iSup 𝒜 i) x.2
    | add x y hx hy =>
      rw [map_add]
      exact add_mem hx hy
  have hind := hℬ.addSubgroup_iSupIndep j
  have hsplit : 𝒜 j ⊔ (⨆ (i) (_ : i ≠ j), 𝒜 i) = ⊤ := by
    refine top_unique ?_
    rw [← htop]
    refine iSup_le fun i => ?_
    by_cases hij : i = j
    · subst hij; exact le_sup_left
    · exact le_trans (le_iSup₂ (f := fun i (_ : i ≠ j) => 𝒜 i) i hij) le_sup_right
  have hr' : r ∈ 𝒜 j ⊔ (⨆ (i) (_ : i ≠ j), 𝒜 i) := by rw [hsplit]; trivial
  obtain ⟨s, hs, s', hs', rfl⟩ := AddSubgroup.mem_sup.1 hr'
  have h1 : f s' ∈ ℬ j := by
    have := (ℬ j).sub_mem hr (hle j s hs)
    simpa [map_add] using this
  have h2 : f s' ∈ ⨆ (i) (_ : i ≠ j), ℬ i := by
    have : (⨆ (i) (_ : i ≠ j), 𝒜 i) ≤ (⨆ (i) (_ : i ≠ j), ℬ i).comap f := by
      refine iSup₂_le fun i hi => ?_
      intro x hx
      exact le_iSup₂ (f := fun i (_ : i ≠ j) => ℬ i) i hi (hle i x hx)
    exact this hs'
  have h3 : f s' = 0 := by
    have := hind.le_bot ⟨h1, h2⟩
    simpa using this
  have h4 : s' = 0 := hf (by rw [h3, map_zero])
  rw [h4, add_zero]
  exact hs


theorem appLE_congr_hom'' {A B : Scheme} {φ ψ : A ⟶ B} (hφψ : φ = ψ) (U : B.Opens)
    (V : A.Opens) (e : V ≤ φ ⁻¹ᵁ U) (e' : V ≤ ψ ⁻¹ᵁ U) :
    φ.appLE U V e = ψ.appLE U V e' := by
  subst hφψ; rfl

theorem appLE_homogeneous_aux'' {A₁ A₂ X₁ X₂ B : Scheme} (a₁ pr₁ : A₁ ⟶ X₁)
    (a₂ pr₂ : A₂ ⟶ X₂) (fs₁ : A₁ ⟶ B) (fs₂ : A₂ ⟶ B) (f : X₁ ⟶ X₂) (g : A₁ ⟶ A₂)
    (e1 : a₁ ≫ f = g ≫ a₂) (e2 : pr₁ ≫ f = g ≫ pr₂) (e3 : g ≫ fs₂ = fs₁) (c : Γ(B, ⊤))
    (V : X₂.Opens) (U : X₁.Opens) (h : U ≤ f ⁻¹ᵁ V) (s : Γ(X₂, V))
    (hs : a₂.appLE V (a₂ ⁻¹ᵁ V ⊓ pr₂ ⁻¹ᵁ V) inf_le_left s =
      fs₂.appLE ⊤ (a₂ ⁻¹ᵁ V ⊓ pr₂ ⁻¹ᵁ V) le_top c *
        pr₂.appLE V (a₂ ⁻¹ᵁ V ⊓ pr₂ ⁻¹ᵁ V) inf_le_right s) :
    a₁.appLE U (a₁ ⁻¹ᵁ U ⊓ pr₁ ⁻¹ᵁ U) inf_le_left (f.appLE V U h s) =
      fs₁.appLE ⊤ (a₁ ⁻¹ᵁ U ⊓ pr₁ ⁻¹ᵁ U) le_top c *
        pr₁.appLE U (a₁ ⁻¹ᵁ U ⊓ pr₁ ⁻¹ᵁ U) inf_le_right (f.appLE V U h s) := by
  have ha : a₁ ⁻¹ᵁ U ≤ g ⁻¹ᵁ (a₂ ⁻¹ᵁ V) := by
    have := Scheme.Hom.preimage_mono a₁ h
    rwa [← Scheme.Hom.comp_preimage, e1, Scheme.Hom.comp_preimage] at this
  have hp : pr₁ ⁻¹ᵁ U ≤ g ⁻¹ᵁ (pr₂ ⁻¹ᵁ V) := by
    have := Scheme.Hom.preimage_mono pr₁ h
    rwa [← Scheme.Hom.comp_preimage, e2, Scheme.Hom.comp_preimage] at this
  have hO : a₁ ⁻¹ᵁ U ⊓ pr₁ ⁻¹ᵁ U ≤ g ⁻¹ᵁ (a₂ ⁻¹ᵁ V ⊓ pr₂ ⁻¹ᵁ V) :=
    le_inf (inf_le_left.trans ha) (inf_le_right.trans hp)
  have k1 : f.appLE V U h ≫ a₁.appLE U (a₁ ⁻¹ᵁ U ⊓ pr₁ ⁻¹ᵁ U) inf_le_left =
      a₂.appLE V (a₂ ⁻¹ᵁ V ⊓ pr₂ ⁻¹ᵁ V) inf_le_left ≫
        g.appLE _ (a₁ ⁻¹ᵁ U ⊓ pr₁ ⁻¹ᵁ U) hO := by
    rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact appLE_congr_hom'' e1 _ _ _ _
  have k2 : f.appLE V U h ≫ pr₁.appLE U (a₁ ⁻¹ᵁ U ⊓ pr₁ ⁻¹ᵁ U) inf_le_right =
      pr₂.appLE V (a₂ ⁻¹ᵁ V ⊓ pr₂ ⁻¹ᵁ V) inf_le_right ≫
        g.appLE _ (a₁ ⁻¹ᵁ U ⊓ pr₁ ⁻¹ᵁ U) hO := by
    rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact appLE_congr_hom'' e2 _ _ _ _
  have k3 : fs₂.appLE ⊤ (a₂ ⁻¹ᵁ V ⊓ pr₂ ⁻¹ᵁ V) le_top ≫
      g.appLE _ (a₁ ⁻¹ᵁ U ⊓ pr₁ ⁻¹ᵁ U) hO =
      fs₁.appLE ⊤ (a₁ ⁻¹ᵁ U ⊓ pr₁ ⁻¹ᵁ U) le_top :=
    (Scheme.Hom.appLE_comp_appLE g fs₂ ⊤ (a₂ ⁻¹ᵁ V ⊓ pr₂ ⁻¹ᵁ V) (a₁ ⁻¹ᵁ U ⊓ pr₁ ⁻¹ᵁ U) le_top
      hO).trans (appLE_congr_hom'' e3 _ _ _ _)
  have k1' := congrArg (fun φ => φ.hom s) k1
  have k2' := congrArg (fun φ => φ.hom s) k2
  have k3' := congrArg (fun φ => φ.hom c) k3
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at k1' k2' k3'
  rw [k1', k2', ← k3', hs, map_mul]


end Helpers_lem_tzn1_qt_torific_quotient_iso
