module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Torification.Quotient.FiniteOverQuotientBlowup
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.IsoOffCentre
public import MMP.AlgebraicGeometry.Toroidal.Torification.Quotient.StableAffineOpenGrading

/-!
# The quotient of the torific blow-up is an isomorphism off the descended centre

Let `T = Spec k[M]` act on an integral normal `k`-scheme `Z` with a good quotient `π : Z → Y`, let
`l` be a finite family of degrees with `∑ j, l j = 0`, let `𝓘 ⊆ 𝒪_Z` be an ideal sheaf with
`𝓘(π⁻¹ V) = ∏ j, R_{l j} · R` for affine opens `V ⊆ Y`, `π⁻¹ V = Spec R`, let `J ⊆ 𝒪_Y` be the
descended ideal sheaf and `ε : Bl_J Y → Y` its blow-up, and let `b : Z^tor → Z` be the normalized
blow-up of `Z` along `𝓘`, with a `T`-action making `b` equivariant. Let `q : Z^tor → Bl_J Y`
satisfy `ε ∘ q = π ∘ b`, and let `q = p' ∘ π^tor` with `π^tor : Z^tor → Y^tor` a good quotient and
`p'` affine.

Then `ε ∘ p'` is an isomorphism over `Y ∖ V(J)`. Indeed, over an affine open `V' ⊆ Y ∖ V(J)`
with `π⁻¹ V' = Spec R'` one has `J_{V'} = 𝒪(V')`, so `ε` is an isomorphism over `V'`; the ideal
`𝓘 = J_{V'} R' = R'` is the unit ideal on `Spec R'`, so the blow-up of `Z` is an isomorphism over
`Spec R'`, and since `R'` is normal so is the normalization. Hence
`(ε p')⁻¹ V' = Spec R'_0 = Spec 𝒪(V')`, `π` being a good quotient.

## Main results

* `IsGoodQuotient.isIso_morphismRestrict_comp_blowUpToBase`: the restriction of
  `p' ≫ blowUpToBase J` over the complement of the support of `J` is an isomorphism.

## Implementation notes

* `Z` is `X.left` for a `k`-scheme `X : Over (Spec k)`, and `Y^tor` is `Ytor`. Characteristic
  zero and `Z` being locally of finite type, which give the finiteness of `p'` in
  `IsGoodQuotient.isFinite_of_isGoodQuotient_normalizedBlowUp`, are not assumed.
* `Y ∖ V(J)` is the open complement of the closed set `J.support`.

## References

* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*],
  §4.2.1
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

universe u

namespace MMP

/-- A morphism that is an isomorphism over `W` is one over every open `V ≤ W`. -/
private theorem isIso_mr_of_le {X Y : Scheme.{u}} (f : X ⟶ Y) {V W : Y.Opens}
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
private theorem isIso_mr_of_forall_affine {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens)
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
private theorem isIso_app_of_isIso_mr {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens)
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
private theorem ideal_eq_top_of_le_compl {Y : Scheme.{u}} (J : Y.IdealSheafData) {V : Y.Opens}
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
private theorem le_compl_of_ideal_eq_top {X : Scheme.{u}} (I : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) (h : I.ideal ⟨U, hU⟩ = ⊤) : U ≤ I.support.compl := by
  intro x hxU hx
  have hx' : x ∈ I.support := hx
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨U, hU⟩) hxU, h] at hx'
  rw [Scheme.mem_zeroLocus_iff] at hx'
  exact hx' 1 trivial (by simpa using hxU)

/-- If `f` maps the pieces `𝒜 i` into the pieces `ℬ i` of two internal direct sum
decompositions and is injective, then `f r ∈ ℬ j` forces `r ∈ 𝒜 j`. -/
private theorem mem_of_map_mem_of_isInternal {ι R S : Type*} [DecidableEq ι] [AddCommGroup R]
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

/-- Equality of opens transports homogeneous sections. -/
private theorem mem_homogeneousSections_congr {k : Type u} [Field k] {M : Type u}
    [AddCommMonoid M] (χ : M) (X : Over (Spec (.of k)))
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X]
    {V V' : X.left.Opens} (h : V = V') (x : Γ(X.left, V')) :
    X.left.presheaf.map (eqToHom h).op x ∈ homogeneousSections χ X V ↔
      x ∈ homogeneousSections χ X V' := by
  subst h
  simp

private theorem appLE_congr_hom'' {A B : Scheme} {φ ψ : A ⟶ B} (hφψ : φ = ψ) (U : B.Opens)
    (V : A.Opens) (e : V ≤ φ ⁻¹ᵁ U) (e' : V ≤ ψ ⁻¹ᵁ U) :
    φ.appLE U V e = ψ.appLE U V e' := by
  subst hφψ; rfl

private theorem appLE_homogeneous_aux'' {A₁ A₂ X₁ X₂ B : Scheme} (a₁ pr₁ : A₁ ⟶ X₁)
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

/-- Pulling back along an equivariant morphism maps homogeneous sections to homogeneous
sections. -/
private theorem appLE_mem_homogeneousSections_of_isModHom {k : Type u} [Field k] {M : Type u}
    [AddCommMonoid M] {X₁ X₂ : Over (Spec (.of k))}
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X₁]
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X₂] (f : X₁ ⟶ X₂)
    [IsModHom ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) f]
    (χ : M) (V : X₂.left.Opens) (U : X₁.left.Opens) (h : U ≤ f.left ⁻¹ᵁ V) (s : Γ(X₂.left, V))
    (hs : s ∈ homogeneousSections χ X₂ V) :
    f.left.appLE V U h s ∈ homogeneousSections χ X₁ U := by
  set G := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)) with hG
  have h1 : ModObj.smul (M := G) (X := X₁) ≫ f = (G ◁ f) ≫ ModObj.smul (M := G) (X := X₂) :=
    IsModHom.smul_hom
  have h2 : (G ◁ f) ≫ snd G X₂ = snd G X₁ ≫ f := whiskerLeft_snd _ _
  have h3 : (G ◁ f) ≫ fst G X₂ = fst G X₁ := whiskerLeft_fst _ _
  have e1 := congrArg (·.left) h1
  have e2 := congrArg (·.left) h2
  have e3 := congrArg (·.left) h3
  simp only [Over.comp_left] at e1 e2 e3
  unfold homogeneousSections at hs ⊢
  change _ = _ at hs ⊢
  exact appLE_homogeneous_aux'' (ModObj.smul (M := G) (X := X₁)).left (snd G X₁).left
    (ModObj.smul (M := G) (X := X₂)).left (snd G X₂).left (fst G X₁).left (fst G X₂).left
    f.left (G ◁ f).left e1 e2.symm e3
    ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M χ)) V U h s hs

/-- Let `Spec k[M]` act on an integral normal `k`-scheme `X` with a good quotient `π : X → Y`,
let `I` be the ideal sheaf with `I(π⁻¹ V) = ∏ j, R_{l j} · R` on affine opens `V ⊆ Y`, where
`∑ j, l j = 0`, let `J` be the descended ideal sheaf on `Y`, and let `normalizedBlowUp I hX` carry
an equivariant action. If `q ≫ blowUpToBase J = normalizedBlowUp I hX ≫ π` and `q = πtor ≫ p'`
with `πtor` a good quotient and `p'` affine, then `p' ≫ blowUpToBase J` restricts to an
isomorphism over the complement of `J.support`. -/
@[mmp "lem_tzn1_qt_torific_quotient_iso"]
public theorem IsGoodQuotient.isIso_morphismRestrict_comp_blowUpToBase {k : Type u}
    [Field k] {M : Type u} [AddCommMonoid M] {X : Over (Spec (.of k))}
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X] [IsIntegral X.left]
    [IsNormal X.left]
    {Y : Scheme.{u}} {π : X.left ⟶ Y} (hπ : IsGoodQuotient M π)
    {ι : Type*} [Fintype ι] {l : ι → M} (hl : ∑ j, l j = 0) (I : X.left.IdealSheafData)
    (hI : ∀ V : Y.affineOpens,
      I.ideal ⟨π ⁻¹ᵁ V.1, @IsAffineHom.isAffine_preimage _ _ π hπ.1 V.1 V.2⟩ =
        ∏ j, Ideal.span (homogeneousSections (l j) X (π ⁻¹ᵁ V.1) : Set Γ(X.left, π ⁻¹ᵁ V.1)))
    (J : Y.IdealSheafData)
    (hJ : ∀ V : Y.affineOpens, J.ideal V =
      Ideal.span {y : Γ(Y, V.1) | ∃ r : ι → Γ(X.left, π ⁻¹ᵁ V.1),
        (∀ j, r j ∈ homogeneousSections (l j) X (π ⁻¹ᵁ V.1)) ∧ π.app V.1 y = ∏ j, r j})
    (hX : ∀ U : (blowUp I).Opens, IsCompact (U : Set (blowUp I)) →
      (irreducibleComponents U).Finite)
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.mk (normalizedBlowUp I hX ≫ X.hom))]
    (hb : IsModHom ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.homMk (normalizedBlowUp I hX) rfl : Over.mk (normalizedBlowUp I hX ≫ X.hom) ⟶ X))
    (q : Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp I) hX ⟶ blowUp J)
    (hq : q ≫ blowUpToBase J = normalizedBlowUp I hX ≫ π)
    {Ytor : Scheme.{u}} (p' : Ytor ⟶ blowUp J) [IsAffineHom p']
    (πtor : Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp I) hX ⟶ Ytor)
    (hπtor : IsGoodQuotient (X := Over.mk (normalizedBlowUp I hX ≫ X.hom)) M πtor)
    (hπp : πtor ≫ p' = q) :
    IsIso ((p' ≫ blowUpToBase J) ∣_ J.support.compl) := by
  classical
  haveI : IsAffineHom π := hπ.1
  haveI : IsAffineHom πtor := hπtor.1
  haveI := hb
  subst hπp
  refine isIso_mr_of_forall_affine _ _ fun V' hV' hle => ?_
  have hJtop : J.ideal ⟨V', hV'⟩ = ⊤ := ideal_eq_top_of_le_compl J hV' hle
  have hW₀ : IsAffineOpen (π ⁻¹ᵁ V') := hV'.preimage π
  have hItop : I.ideal ⟨π ⁻¹ᵁ V', hW₀⟩ = ⊤ := by
    have h1 := hI ⟨V', hV'⟩
    have h2 := hJ ⟨V', hV'⟩
    have h3 : Ideal.map (π.app V').hom (J.ideal ⟨V', hV'⟩) ≤
        ∏ j, Ideal.span (homogeneousSections (l j) X (π ⁻¹ᵁ V') :
          Set Γ(X.left, π ⁻¹ᵁ V')) := by
      rw [h2, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨y, ⟨r, hr, e⟩, rfl⟩
      show (π.app V').hom y ∈ _
      rw [show (π.app V').hom y = ∏ j, r j from e]
      exact Ideal.prod_mem_prod fun j _ => Ideal.subset_span (hr j)
    rw [hJtop, Ideal.map_top] at h3
    rw [h1]
    exact top_unique h3
  have hle₀ : π ⁻¹ᵁ V' ≤ I.support.compl := le_compl_of_ideal_eq_top I hW₀ hItop
  haveI hbiso : IsIso (normalizedBlowUp I hX ∣_ I.support.compl) :=
    isIso_normalizedBlowUp_restrict_compl_support I hX
  haveI hb₀ : IsIso (normalizedBlowUp I hX ∣_ π ⁻¹ᵁ V') := isIso_mr_of_le _ hle₀
  haveI hεc : IsIso (blowUpToBase J ∣_ J.support.compl) :=
    isIso_blowUpToBase_restrict_compl_support J
  haveI hε₀ : IsIso (blowUpToBase J ∣_ V') := isIso_mr_of_le _ hle
  have hAffW : IsAffineOpen (blowUpToBase J ⁻¹ᵁ V') := by
    haveI : IsAffine (V' : Scheme) := hV'
    exact IsAffine.of_isIso (blowUpToBase J ∣_ V')
  have hWaff : IsAffineOpen (p' ⁻¹ᵁ (blowUpToBase J ⁻¹ᵁ V')) := hAffW.preimage p'
  have hW₁aff : IsAffineOpen (πtor ⁻¹ᵁ (p' ⁻¹ᵁ (blowUpToBase J ⁻¹ᵁ V'))) := hWaff.preimage πtor
  have hW : πtor ⁻¹ᵁ (p' ⁻¹ᵁ (blowUpToBase J ⁻¹ᵁ V')) =
      normalizedBlowUp I hX ⁻¹ᵁ (π ⁻¹ᵁ V') := by
    show ((πtor ≫ p') ≫ blowUpToBase J) ⁻¹ᵁ V' = (normalizedBlowUp I hX ≫ π) ⁻¹ᵁ V'
    rw [hq]
  have hstX : (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
        (X := X)).left ⁻¹ᵁ (π ⁻¹ᵁ V') =
      (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X).left ⁻¹ᵁ
        (π ⁻¹ᵁ V') := by
    show ((ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
        (X := X)).left ≫ π) ⁻¹ᵁ V' = ((snd ((Spec (.of (AddMonoidAlgebra k M))).asOver
          (Spec (.of k))) X).left ≫ π) ⁻¹ᵁ V'
    rw [hπ.2.1]
  have hstXt : (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
        (X := Over.mk (normalizedBlowUp I hX ≫ X.hom))).left ⁻¹ᵁ
        (πtor ⁻¹ᵁ (p' ⁻¹ᵁ (blowUpToBase J ⁻¹ᵁ V'))) =
      (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
        (Over.mk (normalizedBlowUp I hX ≫ X.hom))).left ⁻¹ᵁ
        (πtor ⁻¹ᵁ (p' ⁻¹ᵁ (blowUpToBase J ⁻¹ᵁ V'))) := by
    show ((ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
        (X := Over.mk (normalizedBlowUp I hX ≫ X.hom))).left ≫ πtor) ⁻¹ᵁ
          (p' ⁻¹ᵁ (blowUpToBase J ⁻¹ᵁ V')) =
      ((snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
        (Over.mk (normalizedBlowUp I hX ≫ X.hom))).left ≫ πtor) ⁻¹ᵁ
          (p' ⁻¹ᵁ (blowUpToBase J ⁻¹ᵁ V'))
    rw [hπtor.2.1]
  have hint₁ := (homogeneousSections_isInternal_basicOpen_of_stable (X := X) hW₀ hstX).1.1
  have hint₂ := (homogeneousSections_isInternal_basicOpen_of_stable
    (X := Over.mk (normalizedBlowUp I hX ≫ X.hom)) hW₁aff hstXt).1.1
  have hπ2 := hπ.2.2 V' hV'
  have hπt2 := hπtor.2.2 _ hWaff
  haveI hβ : IsIso ((normalizedBlowUp I hX).app (π ⁻¹ᵁ V')) := isIso_app_of_isIso_mr _ _
  haveI hγ : IsIso ((blowUpToBase J).app V') := isIso_app_of_isIso_mr _ _
  have hβb := (ConcreteCategory.isIso_iff_bijective ((normalizedBlowUp I hX).app (π ⁻¹ᵁ V'))).1 hβ
  have hγb := (ConcreteCategory.isIso_iff_bijective ((blowUpToBase J).app V')).1 hγ
  have hTb : Function.Bijective
      ((Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp I) hX).presheaf.map
        (eqToHom hW).op) :=
    (ConcreteCategory.isIso_iff_bijective _).1 inferInstance
  have hcomm : ∀ a : Γ(Y, V'),
      πtor.app (p' ⁻¹ᵁ (blowUpToBase J ⁻¹ᵁ V')) (p'.app (blowUpToBase J ⁻¹ᵁ V')
        ((blowUpToBase J).app V' a)) =
      (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp I) hX).presheaf.map
        (eqToHom hW).op ((normalizedBlowUp I hX).app (π ⁻¹ᵁ V') (π.app V' a)) := by
    intro a
    have h1 := Scheme.Hom.congr_app hq V'
    have h2 := congrArg (fun φ => φ.hom a) h1
    simp only [Scheme.Hom.comp_app, CommRingCat.hom_comp, RingHom.comp_apply] at h2
    exact h2
  have hle' : ∀ (χ : M) (r : Γ(X.left, π ⁻¹ᵁ V')),
      r ∈ homogeneousSections χ X (π ⁻¹ᵁ V') →
      (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp I) hX).presheaf.map
        (eqToHom hW).op ((normalizedBlowUp I hX).app (π ⁻¹ᵁ V') r) ∈
        homogeneousSections χ (Over.mk (normalizedBlowUp I hX ≫ X.hom))
          (πtor ⁻¹ᵁ (p' ⁻¹ᵁ (blowUpToBase J ⁻¹ᵁ V'))) := by
    intro χ r hr
    have h := appLE_mem_homogeneousSections_of_isModHom
      (Over.homMk (normalizedBlowUp I hX) rfl : Over.mk (normalizedBlowUp I hX ≫ X.hom) ⟶ X)
      χ (π ⁻¹ᵁ V') (normalizedBlowUp I hX ⁻¹ᵁ (π ⁻¹ᵁ V')) le_rfl r hr
    have h2 : (normalizedBlowUp I hX).app (π ⁻¹ᵁ V') r ∈
        homogeneousSections χ (Over.mk (normalizedBlowUp I hX ≫ X.hom))
          (normalizedBlowUp I hX ⁻¹ᵁ (π ⁻¹ᵁ V')) := by
      simpa only [Over.homMk_left, Scheme.Hom.appLE_eq_app] using h
    exact (mem_homogeneousSections_congr χ (Over.mk (normalizedBlowUp I hX ≫ X.hom)) hW _).2 h2
  let ψ := ((normalizedBlowUp I hX).app (π ⁻¹ᵁ V') ≫
      (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp I) hX).presheaf.map
        (eqToHom hW).op).hom
  have hψ : ∀ r, ψ r = (Stacks.AlgebraicGeometry.Normalization.normalizationScheme
      (blowUp I) hX).presheaf.map (eqToHom hW).op ((normalizedBlowUp I hX).app (π ⁻¹ᵁ V') r) :=
    fun r => rfl
  have hψb : Function.Bijective ψ := hTb.comp hβb
  have key : ∀ s ∈ homogeneousSections (0 : M) (Over.mk (normalizedBlowUp I hX ≫ X.hom))
      (πtor ⁻¹ᵁ (p' ⁻¹ᵁ (blowUpToBase J ⁻¹ᵁ V'))),
      ∃ r ∈ homogeneousSections (0 : M) X (π ⁻¹ᵁ V'), ψ r = s := by
    intro s hs
    obtain ⟨r, rfl⟩ := hψb.2 s
    refine ⟨r, mem_of_map_mem_of_isInternal
      (fun χ : M => homogeneousSections χ X (π ⁻¹ᵁ V'))
      (fun χ : M => homogeneousSections χ (Over.mk (normalizedBlowUp I hX ≫ X.hom))
        (πtor ⁻¹ᵁ (p' ⁻¹ᵁ (blowUpToBase J ⁻¹ᵁ V'))))
      hint₁ hint₂ ψ.toAddMonoidHom hψb.1 (fun i x hx => by
        rw [show ψ.toAddMonoidHom x = ψ x from rfl, hψ]
        exact hle' i x hx) 0 r hs, rfl⟩
  have hδ : Function.Bijective (p'.app (blowUpToBase J ⁻¹ᵁ V')) := by
    constructor
    · intro c c' hcc
      obtain ⟨a, rfl⟩ := hγb.2 c
      obtain ⟨a', rfl⟩ := hγb.2 c'
      have h1 : ψ (π.app V' a) = ψ (π.app V' a') := by
        rw [hψ, hψ, ← hcomm, ← hcomm, hcc]
      have h2 := hπ2.1 (hψb.1 h1)
      rw [h2]
    · intro c
      have hc : πtor.app _ c ∈ homogeneousSections (0 : M)
          (Over.mk (normalizedBlowUp I hX ≫ X.hom))
          (πtor ⁻¹ᵁ (p' ⁻¹ᵁ (blowUpToBase J ⁻¹ᵁ V'))) := by
        rw [← SetLike.mem_coe, ← hπt2.2]
        exact ⟨c, rfl⟩
      obtain ⟨r, hr, hrs⟩ := key _ hc
      have hr' : r ∈ Set.range (π.app V') := by
        rw [hπ2.2]; exact hr
      obtain ⟨a, rfl⟩ := hr'
      refine ⟨(blowUpToBase J).app V' a, hπt2.1 ?_⟩
      rw [hcomm, ← hψ, hrs]
  haveI hδiso : IsIso (p'.app (blowUpToBase J ⁻¹ᵁ V')) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hδ
  have hp'iso : IsIso (p' ∣_ (blowUpToBase J ⁻¹ᵁ V')) :=
    (isIso_morphismRestrict_iff_isIso_app p' hAffW).2 hδiso
  rw [morphismRestrict_comp]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ hp'iso hε₀

end MMP
