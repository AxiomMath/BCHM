module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_cb_blowup_base_change_rees_model_glue`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_cb_blowup_base_change_rees_model_glue` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_cb_blowup_base_change_rees_model_glue

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory

  AlgebraicGeometry LaurentPolynomial TensorProduct




theorem g_resLE_isoSpec {W W'' : Scheme.{u}} (g : W'' ⟶ W) (U : W.affineOpens)
    (D : W''.affineOpens) (hDU : D.1 ≤ g ⁻¹ᵁ U.1) :
    g.resLE U.1 D.1 hDU ≫ U.2.isoSpec.hom = D.2.isoSpec.hom ≫ Spec.map (g.appLE U.1 D.1 hDU) := by
  have hUa : IsAffineOpen U.1 := U.2
  have hDa : IsAffineOpen D.1 := D.2
  rw [← cancel_mono (hUa.isoSpec.inv ≫ U.1.ι)]
  simp only [Category.assoc]
  erw [Iso.hom_inv_id_assoc]
  rw [IsAffineOpen.isoSpec_inv_ι, IsAffineOpen.SpecMap_appLE_fromSpec _ hUa hDa]
  rw [Scheme.Hom.resLE_comp_ι]
  have e : D.2.isoSpec.hom ≫ hDa.fromSpec = D.1.ι := by
    rw [← IsAffineOpen.isoSpec_inv_ι hDa]
    erw [Iso.hom_inv_id_assoc]
  rw [reassoc_of% e]

/-- The local square: over affine opens `U ⊆ W` and `D ⊆ g⁻¹ U`, the open `Q = W' ×_W D` of the
fibre product is the base change of the chart `σ⁻¹ U ⟶ Spec A(U)` along `Spec A''(D) ⟶ Spec A(U)`. -/
theorem exists_isPullback_of_chart {W W' W'' : Scheme.{u}} (σ : W' ⟶ W) (g : W'' ⟶ W)
    (U : W.affineOpens) (D : W''.affineOpens) (hDU : D.1 ≤ g ⁻¹ᵁ U.1)
    {AU AD : Type u} [CommRing AU] [CommRing AD]
    (αU : Γ(W, U.1) ⟶ .of AU) (αD : Γ(W'', D.1) ⟶ .of AD) (ψ : CommRingCat.of AU ⟶ .of AD)
    (j : (σ ⁻¹ᵁ U.1).toScheme ⟶ Spec (.of AU)) [IsOpenImmersion j]
    (hj : σ ∣_ U.1 ≫ U.2.isoSpec.hom = j ≫ Spec.map αU)
    {Q : Scheme.{u}} (ιQ : Q ⟶ pullback σ g) [IsOpenImmersion ιQ]
    (hQ : Set.range ιQ = pullback.snd σ g ⁻¹' (D.1 : Set W''))
    {Y : Scheme.{u}} (jY : Y ⟶ Spec (.of AD)) [IsOpenImmersion jY]
    (hjY : Set.range jY = Spec.map ψ ⁻¹' Set.range j)
    (ℓ : Y ⟶ (σ ⁻¹ᵁ U.1).toScheme) (hℓ : ℓ ≫ j = jY ≫ Spec.map ψ)
    (ν : Y ⟶ Q)
    (hν₁ : ν ≫ ιQ ≫ pullback.snd σ g = jY ≫ Spec.map αD ≫ D.2.isoSpec.inv ≫ D.1.ι)
    (hν₂ : ν ≫ ιQ ≫ pullback.fst σ g = ℓ ≫ (σ ⁻¹ᵁ U.1).ι)
    (F : Spec (.of AD) ⟶ pullback (Spec.map (g.appLE U.1 D.1 hDU)) (Spec.map αU))
    (hF₁ : F ≫ pullback.fst _ _ = Spec.map αD) (hF₂ : F ≫ pullback.snd _ _ = Spec.map ψ) :
    ∃ (q : Q ⟶ pullback (Spec.map (g.appLE U.1 D.1 hDU)) (Spec.map αU)) (_ : IsOpenImmersion q),
      IsPullback jY ν F q := by
  have hUD : D.1.ι ≫ g = g.resLE U.1 D.1 hDU ≫ U.1.ι := (Scheme.Hom.resLE_comp_ι g hDU).symm
  have hfst_range : Set.range (ιQ ≫ pullback.fst σ g) ⊆ Set.range (σ ⁻¹ᵁ U.1).ι := by
    rintro _ ⟨p, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hp : (ιQ p) ∈ Set.range ιQ := ⟨p, rfl⟩
    rw [hQ] at hp
    have h1 : σ (pullback.fst σ g (ιQ p)) = g (pullback.snd σ g (ιQ p)) := by
      have := congrArg (fun f => f (ιQ p)) (pullback.condition (f := σ) (g := g))
      exact this
    show σ (pullback.fst σ g (ιQ p)) ∈ U.1
    rw [h1]
    exact hDU hp
  have hsnd_range : Set.range (ιQ ≫ pullback.snd σ g) ⊆ Set.range D.1.ι := by
    rintro _ ⟨p, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hp : (ιQ p) ∈ Set.range ιQ := ⟨p, rfl⟩
    rw [hQ] at hp
    exact hp
  let fQ : Q ⟶ (σ ⁻¹ᵁ U.1).toScheme := IsOpenImmersion.lift (σ ⁻¹ᵁ U.1).ι _ hfst_range
  let sQ : Q ⟶ D.1.toScheme := IsOpenImmersion.lift D.1.ι _ hsnd_range
  have hfQ : fQ ≫ (σ ⁻¹ᵁ U.1).ι = ιQ ≫ pullback.fst σ g := IsOpenImmersion.lift_fac _ _ _
  have hsQ : sQ ≫ D.1.ι = ιQ ≫ pullback.snd σ g := IsOpenImmersion.lift_fac _ _ _
  have sqL : IsPullback sQ ιQ D.1.ι (pullback.snd σ g) :=
    IsOpenImmersion.isPullback sQ ιQ D.1.ι (pullback.snd σ g) hsQ.symm (by
      apply TopologicalSpace.Opens.ext
      show (pullback.snd σ g ⁻¹' Set.range D.1.ι) = Set.range ιQ
      rw [Scheme.Opens.range_ι, hQ])
  have sqR : IsPullback (pullback.fst σ g) (pullback.snd σ g) σ g := IsPullback.of_hasPullback σ g
  have sq0' : IsPullback (ιQ ≫ pullback.fst σ g) sQ σ (D.1.ι ≫ g) :=
    IsPullback.paste_horiz sqL.flip sqR
  have R2 : IsPullback (σ ⁻¹ᵁ U.1).ι (σ ∣_ U.1) σ U.1.ι := (isPullback_morphismRestrict σ U.1).flip
  have hw : fQ ≫ σ ∣_ U.1 = sQ ≫ g.resLE U.1 D.1 hDU := by
    rw [← cancel_mono U.1.ι]
    have e1 : fQ ≫ σ ∣_ U.1 ≫ U.1.ι = ιQ ≫ pullback.fst σ g ≫ σ := by
      rw [morphismRestrict_ι, ← Category.assoc, hfQ, Category.assoc]
    have e2 : sQ ≫ g.resLE U.1 D.1 hDU ≫ U.1.ι = sQ ≫ D.1.ι ≫ g := by rw [hUD]
    simp only [Category.assoc]
    rw [e1, e2, pullback.condition, ← Category.assoc, ← Category.assoc, hsQ]
  have sq0 : IsPullback fQ sQ (σ ∣_ U.1) (g.resLE U.1 D.1 hDU) := by
    have h := sq0'
    rw [← hfQ, hUD] at h
    exact IsPullback.of_right h hw R2
  have hgD := g_resLE_isoSpec g U D hDU
  have sq0S : IsPullback fQ (sQ ≫ D.2.isoSpec.hom) (j ≫ Spec.map αU)
      (Spec.map (g.appLE U.1 D.1 hDU)) := by
    have := IsPullback.of_iso sq0 (Iso.refl Q) (Iso.refl _) D.2.isoSpec U.2.isoSpec
      (fst' := fQ) (snd' := sQ ≫ D.2.isoSpec.hom) (f' := σ ∣_ U.1 ≫ U.2.isoSpec.hom)
      (g' := Spec.map (g.appLE U.1 D.1 hDU)) (by simp) (by simp) (by simp) hgD
    rwa [hj] at this
  have hcomm : (sQ ≫ D.2.isoSpec.hom) ≫ Spec.map (g.appLE U.1 D.1 hDU) =
      (fQ ≫ j) ≫ Spec.map αU := by
    have := sq0S.w
    simp only [Category.assoc] at this ⊢
    exact this.symm
  let q : Q ⟶ pullback (Spec.map (g.appLE U.1 D.1 hDU)) (Spec.map αU) :=
    pullback.lift (sQ ≫ D.2.isoSpec.hom) (fQ ≫ j) hcomm
  have hq1 : q ≫ pullback.fst _ _ = sQ ≫ D.2.isoSpec.hom := pullback.lift_fst _ _ _
  have hq2 : q ≫ pullback.snd _ _ = fQ ≫ j := pullback.lift_snd _ _ _
  have sq1 : IsPullback q fQ (pullback.snd _ _) j := by
    refine IsPullback.of_right ?_ hq2
      (IsPullback.of_hasPullback (Spec.map (g.appLE U.1 D.1 hDU)) (Spec.map αU))
    rw [hq1]
    exact sq0S.flip
  haveI : IsOpenImmersion q :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq1.flip inferInstance
  have hrange : q.opensRange = pullback.snd (Spec.map (g.appLE U.1 D.1 hDU)) (Spec.map αU) ⁻¹ᵁ
      j.opensRange := by
    have := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback sq1.flip ⊤
    simp only [TopologicalSpace.Opens.map_top, Scheme.Hom.image_top_eq_opensRange] at this
    exact this
  refine ⟨q, inferInstance, (IsOpenImmersion.isPullback ν jY q F ?_ ?_).flip⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, hF₁, hq1]
      have h1 : (ν ≫ sQ) ≫ D.1.ι = (jY ≫ Spec.map αD ≫ D.2.isoSpec.inv) ≫ D.1.ι := by
        rw [Category.assoc, hsQ, hν₁]
        simp only [Category.assoc]
      have h2 := cancel_mono D.1.ι |>.1 h1
      calc jY ≫ Spec.map αD = (jY ≫ Spec.map αD ≫ D.2.isoSpec.inv) ≫ D.2.isoSpec.hom := by simp
        _ = (ν ≫ sQ) ≫ D.2.isoSpec.hom := by rw [h2]
        _ = _ := by simp
    · rw [Category.assoc, Category.assoc, hF₂, hq2]
      have h1 : (ν ≫ fQ) ≫ (σ ⁻¹ᵁ U.1).ι = ℓ ≫ (σ ⁻¹ᵁ U.1).ι := by
        rw [Category.assoc, hfQ, hν₂]
      have h2 := cancel_mono (σ ⁻¹ᵁ U.1).ι |>.1 h1
      rw [← Category.assoc ν, h2, hℓ]
  · have h3 : F ⁻¹ᵁ (pullback.snd (Spec.map (g.appLE U.1 D.1 hDU)) (Spec.map αU) ⁻¹ᵁ
        j.opensRange) = Spec.map ψ ⁻¹ᵁ j.opensRange := by
      rw [← hF₂]; rfl
    rw [hrange, h3]
    apply TopologicalSpace.Opens.ext
    exact hjY.symm






theorem mem_nonZeroDivisors_of_flat' {A B : Type*} [CommRing A] [CommRing B]
    (ψ : A →+* B) (hψ : ψ.Flat) {x : A} (hx : x ∈ nonZeroDivisors A) :
    ψ x ∈ nonZeroDivisors B := by
  letI := ψ.toAlgebra
  haveI : Module.Flat A B := hψ
  have hreg : IsSMulRegular B x := Module.Flat.isSMulRegular_of_nonZeroDivisors hx
  rw [mem_nonZeroDivisors_iff_right]
  intro b hb
  apply hreg
  show x • b = x • (0 : B)
  rw [Algebra.smul_def, smul_zero]
  rw [mul_comm]
  exact hb

theorem T_one_mem_nonZeroDivisors' {R : Type u} [CommRing R] (A : Subalgebra R R[T;T⁻¹])
    (x : A) (hx : (x : R[T;T⁻¹]) = T 1) : x ∈ nonZeroDivisors A := by
  rw [mem_nonZeroDivisors_iff_right]
  intro y hy
  have h1 : (y : R[T;T⁻¹]) * (T 1 : R[T;T⁻¹]) = 0 := by
    rw [← hx]
    exact congrArg Subtype.val hy
  have hu : IsUnit (T 1 : R[T;T⁻¹]) := isUnit_T 1
  exact Subtype.ext ((hu.mul_left_eq_zero).1 h1)

theorem nzd_of_iso {R S : CommRingCat.{u}} (e : R ≅ S) {x : R}
    (hx : x ∈ nonZeroDivisors R) : e.hom x ∈ nonZeroDivisors S := by
  rw [mem_nonZeroDivisors_iff_right] at hx ⊢
  intro y hy
  have h : e.inv y * x = 0 := by
    have h1 : e.hom (e.inv y * x) = e.hom 0 := by
      rw [map_mul, map_zero, Iso.inv_hom_id_apply]
      exact hy
    have h2 := congrArg e.inv h1
    rwa [Iso.hom_inv_id_apply, map_zero, map_zero] at h2
  have h3 := hx _ h
  have h4 := congrArg e.hom h3
  rwa [Iso.inv_hom_id_apply, map_zero] at h4

/-- The exceptional coordinate of `Spec A`, for `A ⊆ R[T,T⁻¹]` containing `T`, stays a
non-zero-divisor on every open subset of a scheme flat over `Spec A`. -/
theorem appLE_T_mem_nonZeroDivisors {R : Type u} [CommRing R] (B : Subalgebra R R[T;T⁻¹])
    (x : B) (hx : (x : R[T;T⁻¹]) = T 1) {Z : Scheme.{u}} (a : Z ⟶ Spec (.of B)) [Flat a]
    (O : Z.Opens) :
    a.appLE ⊤ O le_top ((Scheme.ΓSpecIso (.of B)).inv x) ∈ nonZeroDivisors Γ(Z, O) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro t ht
  refine TopCat.Presheaf.IsSheaf.section_ext Z.sheaf.property ?_
  intro z hz
  obtain ⟨V', hV', hzV', hV'sub⟩ := exists_isAffineOpen_mem_and_subset (x := z) (U := O) hz
  refine ⟨V', hV'sub, hzV', ?_⟩
  have hfl : RingHom.Flat (a.appLE ⊤ V' le_top).hom :=
    HasRingHomProperty.appLE @Flat a inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨V', hV'⟩ le_top
  have hx0 : (Scheme.ΓSpecIso (.of B)).inv x ∈ nonZeroDivisors Γ(Spec (.of B), ⊤) := by
    have hb := T_one_mem_nonZeroDivisors' B x hx
    exact nzd_of_iso (Scheme.ΓSpecIso (.of B)).symm hb
  have h1 := mem_nonZeroDivisors_of_flat' _ hfl hx0
  have h2 : (a.appLE ⊤ V' le_top).hom ((Scheme.ΓSpecIso (.of B)).inv x) =
      Z.presheaf.map (homOfLE hV'sub).op (a.appLE ⊤ O le_top ((Scheme.ΓSpecIso (.of B)).inv x)) := by
    have e2 := Scheme.Hom.appLE_map a (U := ⊤) (V := O) (V' := V') le_top (homOfLE hV'sub).op
    have e2' := congrArg (fun F => F.hom ((Scheme.ΓSpecIso (.of B)).inv x)) e2
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at e2'
    exact e2'.symm
  rw [h2] at h1
  show (Z.presheaf.map (homOfLE hV'sub).op).hom t = (Z.presheaf.map (homOfLE hV'sub).op).hom 0
  rw [map_zero]
  apply (mem_nonZeroDivisors_iff_right.1 h1)
  rw [← map_mul, ht, map_zero]



theorem appTop_comp_apply' {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : Γ(Z, ⊤)) :
    (f ≫ g).appTop x = f.appTop (g.appTop x) := by
  rw [Scheme.Hom.comp_appTop]; rfl

/-- The map from a scheme into `W' ×_W U''` with prescribed components. -/
theorem exists_nu {W W' W'' : Scheme.{u}} (σ : W' ⟶ W) (g : W'' ⟶ W)
    (U'' : W''.affineOpens) {Z : Scheme.{u}} (σX : Z ⟶ U''.1.toScheme) (h : Z ⟶ W')
    (hh : h ≫ σ = σX ≫ U''.1.ι ≫ g) :
    ∃ ν : Z ⟶ (pullback.snd σ g ⁻¹ᵁ U''.1).toScheme,
      ν ≫ (pullback.snd σ g ∣_ U''.1) = σX ∧
      ν ≫ (pullback.snd σ g ⁻¹ᵁ U''.1).ι ≫ pullback.fst σ g = h ∧
      ν ≫ (pullback.snd σ g ⁻¹ᵁ U''.1).ι ≫ pullback.snd σ g = σX ≫ U''.1.ι := by
  let pl : Z ⟶ pullback σ g := pullback.lift h (σX ≫ U''.1.ι) hh
  have hpl1 : pl ≫ pullback.fst σ g = h := pullback.lift_fst _ _ _
  have hpl2 : pl ≫ pullback.snd σ g = σX ≫ U''.1.ι := pullback.lift_snd _ _ _
  have hrg : Set.range pl ⊆ Set.range (pullback.snd σ g ⁻¹ᵁ U''.1).ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    show pullback.snd σ g (pl z) ∈ (U''.1 : Set W'')
    have : pullback.snd σ g (pl z) = (σX ≫ U''.1.ι) z := by
      rw [← hpl2]; rfl
    rw [this]
    exact (σX z).2
  let ν : Z ⟶ (pullback.snd σ g ⁻¹ᵁ U''.1).toScheme :=
    IsOpenImmersion.lift (pullback.snd σ g ⁻¹ᵁ U''.1).ι pl hrg
  have hν : ν ≫ (pullback.snd σ g ⁻¹ᵁ U''.1).ι = pl := IsOpenImmersion.lift_fac _ _ _
  refine ⟨ν, ?_, by rw [← Category.assoc, hν, hpl1], by rw [← Category.assoc, hν, hpl2]⟩
  rw [← cancel_mono U''.1.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hν, hpl2]


theorem appLE_top_comp_apply {Y X Z : Scheme.{u}} (a : Y ⟶ X) (ι : X ⟶ Z) (O : Y.Opens)
    (z : Γ(Z, ⊤)) :
    (a ≫ ι).appLE ⊤ O le_top z = (a.appTop (ι.appTop z)) |_ O := by
  have h : (a ≫ ι).appLE ⊤ O le_top z = (a ≫ ι).appTop z |_ O := rfl
  rw [h, appTop_comp_apply']


theorem restrict_eq_iota {Z W'' : Scheme.{u}} (σ' : Z ⟶ W'') (D : W''.affineOpens)
    {A : Type u} [CommRing A] (jY : (σ' ⁻¹ᵁ D.1).toScheme ⟶ Spec (.of A))
    (α : Γ(W'', D.1) ⟶ .of A) (hjD : σ' ∣_ D.1 ≫ D.2.isoSpec.hom = jY ≫ Spec.map α) :
    (σ' ⁻¹ᵁ D.1).ι ≫ σ' = jY ≫ Spec.map α ≫ D.2.fromSpec := by
  have hDa : IsAffineOpen D.1 := D.2
  calc (σ' ⁻¹ᵁ D.1).ι ≫ σ' = σ' ∣_ D.1 ≫ D.1.ι := (morphismRestrict_ι _ _).symm
    _ = (σ' ∣_ D.1 ≫ D.2.isoSpec.hom) ≫ hDa.isoSpec.inv ≫ D.1.ι := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = _ := by rw [hjD, IsAffineOpen.isoSpec_inv_ι, Category.assoc]







theorem isIso_of_arrow_iso {A B C D : Scheme.{u}} {f : A ⟶ B} {g : C ⟶ D}
    (e : Arrow.mk f ≅ Arrow.mk g) (hg : IsIso g) : IsIso f := by
  have hl : IsIso e.hom.left := inferInstance
  have hr : IsIso e.hom.right := inferInstance
  have hw : e.hom.left ≫ g = f ≫ e.hom.right := e.hom.w
  have : f = e.hom.left ≫ g ≫ inv e.hom.right := by
    rw [← Category.assoc, hw, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [this]
  infer_instance

/-- A morphism is an isomorphism over `V` if it is so over an open cover of `V`. -/
theorem isIso_restrict_of_cover {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens)
    {ι : Type u} (O : ι → Y.Opens) (hO : ∀ i, O i ≤ V) (hcov : ∀ y ∈ V, ∃ i, y ∈ O i)
    (h : ∀ i, IsIso (f ∣_ O i)) : IsIso (f ∣_ V) := by
  have hsup : iSup (fun i => V.ι ⁻¹ᵁ O i) = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨i, hi⟩ := hcov x.1 x.2
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨i, hi⟩
  have key := (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme)
    (f := f ∣_ V) (fun i => V.ι ⁻¹ᵁ O i) hsup).2 (fun i => ?_)
  · exact (MorphismProperty.isomorphisms.iff _).1 key
  · have e : V.ι ''ᵁ V.ι ⁻¹ᵁ O i = O i := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
      exact inf_eq_right.2 (hO i)
    have h1 : IsIso (f ∣_ (V.ι ''ᵁ V.ι ⁻¹ᵁ O i)) := by rw [e]; exact h i
    exact (MorphismProperty.isomorphisms.iff _).2
      (isIso_of_arrow_iso (morphismRestrictRestrict f V (V.ι ⁻¹ᵁ O i)) h1)




section Graded

variable {S R : Type u} [CommRing S] [CommRing R] [Algebra S R]

theorem coeff_C_mul_T_aux' (a : R) (n m : ℤ) :
    (C a * T n : R[T;T⁻¹]).coeff m = if m = n then a else 0 := by
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
  simp only [Finsupp.single_apply, eq_comm]

theorem coeff_add_aux' (u v : R[T;T⁻¹]) (n : ℤ) :
    (u + v).coeff n = u.coeff n + v.coeff n := Finsupp.add_apply _ _ _

theorem coeff_smul_aux' (c : S) (u : R[T;T⁻¹]) (n : ℤ) :
    (c • u).coeff n = c • u.coeff n := Finsupp.smul_apply _ _ _

theorem eq_sum_aux' (u : R[T;T⁻¹]) :
    u = ∑ a ∈ u.coeff.support, C (u.coeff a) * T a := by
  apply LaurentPolynomial.ext
  intro b
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply]
  simp only [coeff_C_mul_T_aux']
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · simpa using h

/-- The submodule of elements of a subalgebra of `R[T,T⁻¹]` supported in degree `-e`. -/
def coeffGrade (B : Subalgebra R R[T;T⁻¹]) (e : ℤ) : Submodule S B where
  carrier := {x | ∀ n, n ≠ -e → (x : R[T;T⁻¹]).coeff n = 0}
  add_mem' := fun {x y} hx hy n hn => by
    show ((x : R[T;T⁻¹]) + (y : R[T;T⁻¹])).coeff n = 0
    rw [coeff_add_aux', hx n hn, hy n hn, add_zero]
  zero_mem' := fun n _ => rfl
  smul_mem' := fun c x hx n hn => by
    show (c • (x : R[T;T⁻¹])).coeff n = 0
    rw [coeff_smul_aux', hx n hn, smul_zero]

theorem mem_coeffGrade_iff (B : Subalgebra R R[T;T⁻¹]) (e : ℤ) (x : B) :
    x ∈ coeffGrade (S := S) B e ↔ ∃ c : R, (x : R[T;T⁻¹]) = C c * T (-e) := by
  constructor
  · intro hx
    refine ⟨(x : R[T;T⁻¹]).coeff (-e), LaurentPolynomial.ext fun n => ?_⟩
    rw [coeff_C_mul_T_aux']
    split_ifs with h
    · rw [h]
    · exact hx n h
  · rintro ⟨c, hc⟩ n hn
    show (x : R[T;T⁻¹]).coeff n = 0
    rw [hc, coeff_C_mul_T_aux', if_neg hn]

theorem coeffGrade_one (B : Subalgebra R R[T;T⁻¹]) :
    (1 : B) ∈ coeffGrade (S := S) B 0 :=
  (mem_coeffGrade_iff B 0 1).2 ⟨1, by simp [T_zero]⟩

theorem coeffGrade_mul (B : Subalgebra R R[T;T⁻¹]) {i j : ℤ} {x y : B}
    (hx : x ∈ coeffGrade (S := S) B i) (hy : y ∈ coeffGrade (S := S) B j) :
    x * y ∈ coeffGrade (S := S) B (i + j) := by
  obtain ⟨a, ha⟩ := (mem_coeffGrade_iff B i x).1 hx
  obtain ⟨b, hb⟩ := (mem_coeffGrade_iff B j y).1 hy
  refine (mem_coeffGrade_iff B (i + j) _).2 ⟨a * b, ?_⟩
  show (x : R[T;T⁻¹]) * (y : R[T;T⁻¹]) = _
  rw [ha, hb, neg_add, T_add, map_mul]
  ring

theorem isInternal_coeffGrade (B : Subalgebra R R[T;T⁻¹])
    (hB : ∀ x ∈ B, ∀ n, (C (x.coeff n) * T n : R[T;T⁻¹]) ∈ B) :
    DirectSum.IsInternal (coeffGrade (S := S) B) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · rw [iSupIndep_def]
    intro i
    rw [Submodule.disjoint_def]
    intro x hx hx'
    have key : ∀ y ∈ ⨆ (j : ℤ) (_ : j ≠ i), coeffGrade (S := S) B j,
        (y : R[T;T⁻¹]).coeff (-i) = 0 := by
      intro y hy
      refine Submodule.iSup_induction (fun j => ⨆ (_ : j ≠ i), coeffGrade (S := S) B j)
        (motive := fun y => (y : R[T;T⁻¹]).coeff (-i) = 0) hy (fun j z hz => ?_) rfl
        (fun a b ha hb => by
          show ((a : R[T;T⁻¹]) + (b : R[T;T⁻¹])).coeff (-i) = 0
          rw [coeff_add_aux', ha, hb, add_zero])
      refine Submodule.iSup_induction (fun (_ : j ≠ i) => coeffGrade (S := S) B j)
        (motive := fun y => (y : R[T;T⁻¹]).coeff (-i) = 0) hz (fun hji w hw => ?_) rfl
        (fun a b ha hb => by
          show ((a : R[T;T⁻¹]) + (b : R[T;T⁻¹])).coeff (-i) = 0
          rw [coeff_add_aux', ha, hb, add_zero])
      obtain ⟨c, hc⟩ := (mem_coeffGrade_iff B j w).1 hw
      rw [hc, coeff_C_mul_T_aux', if_neg]
      intro h
      exact hji (by omega)
    obtain ⟨c, hc⟩ := (mem_coeffGrade_iff B i x).1 hx
    have hc0 : c = 0 := by
      have := key x hx'
      rw [hc, coeff_C_mul_T_aux', if_pos rfl] at this
      exact this
    apply Subtype.ext
    rw [hc, hc0, map_zero, zero_mul]
    rfl
  · refine eq_top_iff.2 fun x _ => ?_
    have hx : x = ∑ n ∈ (x : R[T;T⁻¹]).coeff.support,
        (⟨C ((x : R[T;T⁻¹]).coeff n) * T n, hB x x.2 n⟩ : B) := by
      apply Subtype.ext
      refine (eq_sum_aux' (x : R[T;T⁻¹])).trans ?_
      exact (map_sum B.val (fun n => (⟨C ((x : R[T;T⁻¹]).coeff n) * T n, hB x x.2 n⟩ : B))
        (x : R[T;T⁻¹]).coeff.support).symm
    rw [hx]
    refine Submodule.sum_mem _ fun n _ => Submodule.mem_iSup_of_mem (-n) ?_
    exact (mem_coeffGrade_iff B (-n) _).2 ⟨_, by rw [neg_neg]⟩

/-- The grading of a homogeneous subalgebra of `R[T,T⁻¹]`. -/
@[instance_reducible]
noncomputable def gradedAlgebraCoeffGrade (B : Subalgebra R R[T;T⁻¹])
    (hB : ∀ x ∈ B, ∀ n, (C (x.coeff n) * T n : R[T;T⁻¹]) ∈ B) :
    GradedAlgebra (coeffGrade (S := S) B) :=
  { toGradedMonoid :=
      { one_mem := coeffGrade_one B
        mul_mem := fun _ _ _ _ hx hy => coeffGrade_mul B hx hy }
    toDecomposition := (isInternal_coeffGrade B hB).chooseDecomposition }

end Graded




theorem app_restrict_top {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens) (s : Γ(Y, ⊤)) :
    f.app V (s |_ V) = (f.appTop s) |_ (f ⁻¹ᵁ V) :=
  TopCat.Presheaf.map_restrict f.c le_top s


theorem snd_flat {k : Type u} [Field k] (X : Over (Spec (.of k))) :
    Flat ((snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) X).left) := by
  show Flat (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))) X.hom)
  haveI : Flat (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact (RingHom.flat_algebraMap_iff).2 inferInstance
  infer_instance

theorem isUnit_chi {k : Type u} [Field k] (Xo : Over (Spec (.of k))) (e : ℤ) :
    IsUnit ((fst ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) Xo).left.appTop
      ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T e))) :=
  ((isUnit_T e).map (Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv.hom).map
    (fst ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) Xo).left.appTop.hom

theorem comp_appTop_eq_of_form {Z Z' X W' A : Scheme.{u}} {s : Γ(W', ⊤)}
    {sX : Γ(X, ⊤)} {χ : Γ(A, ⊤)} (sm : Z ⟶ X) (smW : Z' ⟶ W') (wh : Z ⟶ Z') (fstX : Z ⟶ A)
    (fstW : Z' ⟶ A) (sndX : Z ⟶ X) (sndW : Z' ⟶ W') (h : X ⟶ W')
    (hfstW : wh ≫ fstW = fstX) (hsndW : wh ≫ sndW = sndX ≫ h)
    (hsW : smW.appTop s = fstW.appTop χ * sndW.appTop s)
    (hform : sm.appTop sX = fstX.appTop χ * sndX.appTop sX) (hh2 : h.appTop s = sX) :
    (sm ≫ h).appTop s = (wh ≫ smW).appTop s := by
  rw [appTop_comp_apply' sm h, appTop_comp_apply' wh smW, hh2, hform, hsW, map_mul,
    ← appTop_comp_apply' wh fstW, ← appTop_comp_apply' wh sndW, hfstW, hsndW,
    appTop_comp_apply' sndX h, hh2]


theorem hom_ext_spec' {Y : Scheme.{u}} {B : Type u} [CommRing B] {f g : Y ⟶ Spec (.of B)}
    (h : ∀ x : B, f.appTop ((Scheme.ΓSpecIso (.of B)).inv x) =
      g.appTop ((Scheme.ΓSpecIso (.of B)).inv x)) : f = g := by
  apply ext_to_Spec
  ext x
  exact h x

theorem appTop_spec_map_inv' {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (r : R) : (Spec.map (CommRingCat.ofHom f)).appTop ((Scheme.ΓSpecIso (.of R)).inv r) =
      (Scheme.ΓSpecIso (.of S)).inv (f r) := by
  have := congrArg (fun g => g r) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f))
  exact this.symm

theorem invariance_aux {Y X' : Scheme.{u}} {R B : Type u} [CommRing R] [CommRing B]
    (alg : R →+* B) (ι : X' ⟶ Spec (.of B)) (f g' : Y ⟶ X')
    (hfg : ∀ r : R, f.appTop (ι.appTop ((Scheme.ΓSpecIso (.of B)).inv (alg r))) =
      g'.appTop (ι.appTop ((Scheme.ΓSpecIso (.of B)).inv (alg r)))) :
    f ≫ ι ≫ Spec.map (CommRingCat.ofHom alg) = g' ≫ ι ≫ Spec.map (CommRingCat.ofHom alg) := by
  apply hom_ext_spec'
  intro r
  simp only [appTop_comp_apply']
  rw [appTop_spec_map_inv' alg r]
  exact hfg r

theorem inv_comp_aux {A B C D : Scheme.{u}} (a b : A ⟶ B) (z : B ⟶ D) (x : B ⟶ C)
    (y : C ⟶ D) (hz : z = x ≫ y) (hx : a ≫ x = b ≫ x) : a ≫ z = b ≫ z := by
  subst hz
  rw [← Category.assoc, hx, Category.assoc]

theorem fst_T_zero {Z : Scheme.{u}} {k : Type u} [Field k] (f : Z ⟶ Spec (.of k[T;T⁻¹]))
    (v : Γ(Z, ⊤)) :
    f.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 0)) * v = v := by
  rw [T_zero, map_one, map_one, one_mul]

/-- The complement of the vertex of a graded algebra, cut out by the homogeneous elements of
positive degree. -/
noncomputable abbrev gradingX {k B : Type u} [CommRing k] [CommRing B] [Algebra k B]
    (𝒜 : ℤ → Submodule k B) : (Spec (.of B)).Opens :=
  ⟨((Spec (.of B)).zeroLocus (U := ⊤) ((Scheme.ΓSpecIso (.of B)).inv ''
    {x | ∃ e : ℤ, 0 < e ∧ x ∈ 𝒜 e}))ᶜ, (Scheme.zeroLocus_isClosed _ _).isOpen_compl⟩





theorem isOpenImmersion_resLE_of_isIso {W W'' : Scheme.{u}} (g : W'' ⟶ W) (Y0 : W.Opens)
    [IsIso (g ∣_ Y0)] (U : W.affineOpens) (D : W''.affineOpens) (hDU : D.1 ≤ g ⁻¹ᵁ U.1)
    (hD : D.1 ≤ g ⁻¹ᵁ Y0) : IsOpenImmersion (g.resLE U.1 D.1 hDU) := by
  haveI : IsOpenImmersion (g.resLE U.1 D.1 hDU ≫ U.1.ι) := by
    rw [Scheme.Hom.resLE_comp_ι, ← Scheme.homOfLE_ι W'' hD, Category.assoc,
      ← morphismRestrict_ι]
    infer_instance
  exact IsOpenImmersion.of_comp _ U.1.ι

theorem exists_cover_index {W W'' : Scheme.{u}} (g : W'' ⟶ W) (U'' : W''.Opens)
    (w : W'') (hw : w ∈ U'') (V : W''.Opens) (hV : w ∈ V) :
    ∃ (U : W.affineOpens) (D : W''.affineOpens), D.1 ≤ U'' ∧ D.1 ≤ g ⁻¹ᵁ U.1 ∧ D.1 ≤ V ∧
      w ∈ D.1 := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := g w)
    (U := (⊤ : W.Opens)) trivial
  obtain ⟨D, hD, hxD, hsub⟩ := exists_isAffineOpen_mem_and_subset (x := w)
    (U := U'' ⊓ g ⁻¹ᵁ U ⊓ V) ⟨⟨hw, hxU⟩, hV⟩
  exact ⟨⟨U, hU⟩, ⟨D, hD⟩, fun y hy => (hsub hy).1.1, fun y hy => (hsub hy).1.2,
    fun y hy => (hsub hy).2, hxD⟩


end Helpers_lem_tzn1_cb_blowup_base_change_rees_model_glue
