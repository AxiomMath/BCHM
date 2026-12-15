module
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.TotallySplit
public import MMP.Attr

/-!
# Flat morphisms with a smooth fibre are smooth at a point

Let `g : Z ⟶ S` be a morphism of schemes locally of finite presentation, `z : Z` and `s = g z`.
If `g` is flat at `z` (the stalk map `𝒪_{S,s} → 𝒪_{Z,z}` is flat) and the fibre
`Z_s ⟶ Spec κ(s)` is smooth at the point `z` of `Z_s`, then `g` is smooth at `z`.

After restricting to affine opens `Spec B ⟶ Spec A` around `z` and `s`, this is the
ring-theoretic statement: if `q` is a prime of a finitely presented `A`-algebra `B` with `B_q`
flat over `A`, and the localization of the fibre `κ(p) ⊗[A] B` at the prime corresponding to
`q` is formally smooth over `κ(p)`, then `B_q` is formally smooth over `A`. That statement
follows from `Algebra.FormallySmooth.of_formallySmooth_residueField_tensor`, using
`Ideal.Fiber.localizationAlgEquivQuotient` to identify the local ring of the fibre with
`κ(p) ⊗[A_p] B_q`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.mem_smoothLocus_of_flat_of_formallySmooth_fiber`: a morphism
  locally of finite presentation which is flat at `z` and whose fibre is smooth at `z` is
  smooth at `z`, i.e. `z ∈ g.smoothLocus`.

## Implementation notes

The source assumes `g` of finite type between Noetherian schemes; the statement holds for any
`g` locally of finite presentation, which a finite type morphism to a locally Noetherian scheme
is. Flatness and smoothness at a point are expressed through stalks: `g` is flat at `z` when
`g.stalkMap z` is flat, and the fibre `g.fiber (g z)` is smooth at `g.asFiber z` when its stalk
map there is formally smooth, which is membership in the smooth locus of
`g.fiberToSpecResidueField (g z)`.

## References

* [The Stacks project][stacks-project], Tag 01V9
-/

open CategoryTheory Limits TensorProduct IsLocalRing Algebra

universe u

namespace AlgebraicGeometry

section

set_option backward.isDefEq.respectTransparency false

/-- Precomposing with an open immersion does not change a property of stalk maps. -/
public theorem stalkMap_comp_left_iff
    {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    (hP : RingHom.RespectsIso P) {X Y W : Scheme.{u}} (e : X ⟶ Y) [IsOpenImmersion e]
    (f : Y ⟶ W) (x : X) : P ((e ≫ f).stalkMap x).hom ↔ P (f.stalkMap (e x)).hom := by
  refine Iff.trans ?_ (hP.cancel_right_isIso (f.stalkMap (e x)) (e.stalkMap x))
  rw [← CommRingCat.hom_comp, ← Scheme.Hom.stalkMap_comp]

/-- Postcomposing with an open immersion does not change a property of stalk maps. -/
public theorem stalkMap_comp_right_iff
    {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    (hP : RingHom.RespectsIso P) {X Y W : Scheme.{u}} (f : X ⟶ Y) (e : Y ⟶ W)
    [IsOpenImmersion e] (x : X) : P ((f ≫ e).stalkMap x).hom ↔ P (f.stalkMap x).hom := by
  refine Iff.trans ?_ (hP.cancel_left_isIso (e.stalkMap (f x)) (f.stalkMap x))
  rw [← CommRingCat.hom_comp, ← Scheme.Hom.stalkMap_comp]

/-- If `B_q` is flat over `A` and the fibre at a prime `P` over `q` is formally smooth, then `B_q`
is formally smooth over `A`. -/
public theorem formallySmooth_localization_of_flat_of_formallySmooth_fiber
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Algebra.FinitePresentation A B]
    (p : Ideal A) [p.IsPrime] (P : Ideal (p.Fiber B)) [P.IsPrime]
    [Algebra.FormallySmooth p.ResidueField (Localization.AtPrime P)]
    [Module.Flat A (Localization.AtPrime
      (P.comap (Algebra.TensorProduct.includeRight : B →ₐ[A] p.Fiber B)))] :
    Algebra.FormallySmooth A (Localization.AtPrime
      (P.comap (Algebra.TensorProduct.includeRight : B →ₐ[A] p.Fiber B))) := by
  set q := P.comap (Algebra.TensorProduct.includeRight : B →ₐ[A] p.Fiber B)
  have : q.LiesOver p :=
    ⟨(Ideal.over_def P p).trans (by ext a; simp [q, Ideal.under])⟩
  letI := Localization.AtPrime.algebraOfLiesOver p q
  let Rp := Localization.AtPrime p
  let Sp := Localization (algebraMapSubmonoid B p.primeCompl)
  let Sq := Localization.AtPrime q
  have : IsScalarTower A Rp Sq := inferInstance
  have : Module.Flat Rp Sq := (Module.flat_iff_of_isLocalization Rp p.primeCompl Sq).mpr ‹_›
  let f : Sp →ₐ[B] Sq := IsLocalization.liftAlgHom (M := algebraMapSubmonoid B p.primeCompl)
        (f := Algebra.ofId _ _) (by
      rintro ⟨_, x, hx, rfl⟩
      simpa using! IsLocalization.map_units (M := q.primeCompl) Sq ⟨algebraMap _ _ x,
        by simp_all [q.over_def p]⟩)
  algebraize [f.toRingHom]
  have : IsScalarTower A Sp Sq := .to₁₃₄ _ B _ _
  have : IsScalarTower Rp Sp Sq := .of_algebraMap_eq' <| by
    apply IsLocalization.ringHom_ext p.primeCompl
    simp only [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]
  have : IsLocalization (algebraMapSubmonoid Sp q.primeCompl) Sq :=
    .isLocalization_of_submonoid_le _ _ (algebraMapSubmonoid B p.primeCompl) _
    (by rintro _ ⟨x, hx, rfl⟩; simp_all [q.over_def p])
  have : FinitePresentation Rp Sp := by
    have : Algebra.IsPushout A Rp B Sp :=
      .symm <| Algebra.isPushout_of_isLocalization p.primeCompl _ _ _
    exact .equiv (Algebra.IsPushout.equiv A Rp B Sp)
  have : FormallySmooth (ResidueField Rp) (ResidueField Rp ⊗[Rp] Sq) := by
    let e₂ := Ideal.Fiber.localizationAlgEquivQuotient p P
    let e₁ : ResidueField Rp ⊗[Rp] Sq ≃ₐ[Rp] Sq ⧸ (maximalIdeal Rp).map (algebraMap Rp Sq) :=
      (Algebra.TensorProduct.comm Rp _ Sq).trans
        ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot Sq
          (maximalIdeal Rp)).symm.restrictScalars Rp)
    have heq : (maximalIdeal Rp).map (algebraMap Rp Sq) = p.map (algebraMap A Sq) := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map,
        ← IsScalarTower.algebraMap_eq]
    let e : ResidueField Rp ⊗[Rp] Sq ≃ₐ[Rp] Localization.AtPrime P :=
      e₁.trans ((Ideal.quotientEquivAlgOfEq Rp heq).trans e₂.symm)
    let e' : ResidueField Rp ⊗[Rp] Sq ≃ₐ[ResidueField Rp] Localization.AtPrime P :=
      AlgEquiv.extendScalarsOfSurjective (R := Rp) IsLocalRing.residue_surjective e
    have : FormallySmooth (ResidueField Rp) (Localization.AtPrime P) := ‹_›
    exact .of_equiv e'.symm
  have := FormallySmooth.of_formallySmooth_residueField_tensor
    (R := Rp) (S := Sq) (P := Sp) (algebraMapSubmonoid _ q.primeCompl)
  exact .comp A Rp Sq

/-- Smoothness of a fibre at a point is preserved by base change along an open immersion. -/
public theorem exists_formallySmooth_fiber_of_isPullback {P X Y W : Scheme.{u}}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ W} {i : Y ⟶ W} (h : IsPullback fst snd f i)
    [IsOpenImmersion i] (p : P) (t : f.fiber (i (snd p))) (ht : f.fiberι _ t = fst p)
    (hs : ((f.fiberToSpecResidueField _).stalkMap t).hom.FormallySmooth) :
    ∃ t' : snd.fiber (snd p), snd.fiberι _ t' = p ∧
      ((snd.fiberToSpecResidueField _).stalkMap t').hom.FormallySmooth := by
  obtain ⟨M, H, hMι⟩ : ∃ M, IsPullback M (snd.fiberToSpecResidueField (snd p))
      (f.fiberToSpecResidueField (i (snd p))) (Spec.map (i.residueFieldMap (snd p))) ∧
      M ≫ f.fiberι _ = snd.fiberι _ ≫ fst :=
    ⟨_, isPullback_fiberToSpecResidueField_of_isPullback h (snd p), pullback.lift_fst _ _ _⟩
  have : IsIso M := H.isIso_fst_of_isIso
  have : IsOpenImmersion fst := MorphismProperty.of_isPullback (P := @IsOpenImmersion) h.flip
    inferInstance
  have hM : M (inv M t) = t := by
    simp [← Scheme.Hom.comp_apply]
  refine ⟨inv M t, fst.isOpenEmbedding.injective ?_, ?_⟩
  · have h1 := congr($hMι (inv M t))
    simp only [Scheme.Hom.comp_apply, hM] at h1
    exact h1.symm.trans ht
  · rw [← stalkMap_comp_right_iff RingHom.FormallySmooth.respectsIso _
      (Spec.map (i.residueFieldMap (snd p))), ← H.w,
      stalkMap_comp_left_iff RingHom.FormallySmooth.respectsIso, hM]
    exact hs

/-- Smoothness of a fibre at a point is preserved by restriction to an open of the source. -/
public theorem exists_formallySmooth_fiber_comp_of_isOpenImmersion {V W T : Scheme.{u}}
    (j : V ⟶ W) [IsOpenImmersion j] (f : W ⟶ T) (y : T) (v : V) (t : f.fiber y)
    (ht : f.fiberι y t = j v)
    (hs : ((f.fiberToSpecResidueField y).stalkMap t).hom.FormallySmooth) :
    ∃ t' : (j ≫ f).fiber y, (j ≫ f).fiberι y t' = v ∧
      (((j ≫ f).fiberToSpecResidueField y).stalkMap t').hom.FormallySmooth := by
  let k := T.fromSpecResidueField y
  let e := pullbackRightPullbackFstIso f k j
  obtain ⟨u, hu₁, hu₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := j)
    (g := pullback.fst f k) v t ht.symm
  refine ⟨e.hom u, ?_, ?_⟩
  · rw [← hu₁, ← pullbackRightPullbackFstIso_hom_fst f k j, Scheme.Hom.comp_apply]
    rfl
  · have hsnd : (j ≫ f).fiberToSpecResidueField y =
        e.inv ≫ pullback.snd j (pullback.fst f k) ≫ f.fiberToSpecResidueField y :=
      (pullbackRightPullbackFstIso_inv_snd_snd f k j).symm
    have he : e.inv (e.hom u) = u := by simp [← Scheme.Hom.comp_apply]
    rw [hsnd]
    refine (stalkMap_comp_left_iff RingHom.FormallySmooth.respectsIso e.inv _ (e.hom u)).mpr ?_
    rw [he]
    refine (stalkMap_comp_left_iff RingHom.FormallySmooth.respectsIso
      (pullback.snd j (pullback.fst f k)) (f.fiberToSpecResidueField y) u).mpr ?_
    rw [hu₂]
    exact hs

/-- The affine case `Spec B ⟶ Spec A` of flat with formally smooth fibre implies formally smooth
stalk map. -/
public theorem formallySmooth_stalkMap_spec_of_flat_of_formallySmooth_fiber
    (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] [Algebra.FinitePresentation A B]
    (y : PrimeSpectrum A) (x : PrimeSpectrum B)
    (t : (Spec.map (CommRingCat.ofHom (algebraMap A B))).fiber y)
    (ht : (Spec.map (CommRingCat.ofHom (algebraMap A B))).fiberι y t = x)
    (hs : (((Spec.map (CommRingCat.ofHom (algebraMap A B))).fiberToSpecResidueField
      y).stalkMap t).hom.FormallySmooth)
    (hflat : ((Spec.map (CommRingCat.ofHom (algebraMap A B))).stalkMap x).hom.Flat) :
    ((Spec.map (CommRingCat.ofHom (algebraMap A B))).stalkMap x).hom.FormallySmooth := by
  let E := Spec.fiberToSpecResidueFieldIso A B y
  have w : E.hom.left ≫ Spec.map (CommRingCat.ofHom (algebraMap y.asIdeal.ResidueField
      (y.asIdeal.Fiber B))) =
      (Spec.map (CommRingCat.ofHom (algebraMap A B))).fiberToSpecResidueField y ≫
        E.hom.right :=
    E.hom.w
  have hι : E.hom.left ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : B →ₐ[A] y.asIdeal.Fiber B).toRingHom) =
      (Spec.map (CommRingCat.ofHom (algebraMap A B))).fiberι y := by
    simp [E, Spec.fiberToSpecResidueFieldIso, Scheme.Hom.fiberι]
  rw [← stalkMap_comp_right_iff RingHom.FormallySmooth.respectsIso _ E.hom.right, ← w,
    stalkMap_comp_left_iff RingHom.FormallySmooth.respectsIso] at hs
  replace hs := (RingHom.FormallySmooth.respectsIso.arrow_mk_iso_iff
    (Scheme.arrowStalkMapSpecIso _ (E.hom.left t))).mp hs
  set Q : PrimeSpectrum (y.asIdeal.Fiber B) := E.hom.left t
  have hx : x = Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : B →ₐ[A] y.asIdeal.Fiber B).toRingHom) Q := by
    rw [← ht, ← hι]; rfl
  subst hx
  set I := (PrimeSpectrum.comap (algebraMap y.asIdeal.ResidueField (y.asIdeal.Fiber B))
    Q).asIdeal
  have : Q.asIdeal.LiesOver I := ⟨rfl⟩
  letI := Localization.AtPrime.algebraOfLiesOver I Q.asIdeal
  have hQ : FormallySmooth (Localization.AtPrime I) (Localization.AtPrime Q.asIdeal) := hs
  have : FormallySmooth y.asIdeal.ResidueField (Localization.AtPrime Q.asIdeal) :=
    (FormallySmooth.iff_restrictScalars (A := Localization.AtPrime I)).mpr hQ
  replace hflat := (RingHom.Flat.respectsIso.arrow_mk_iso_iff
    (Scheme.arrowStalkMapSpecIso _ _)).mp hflat
  refine (RingHom.FormallySmooth.respectsIso.arrow_mk_iso_iff
    (Scheme.arrowStalkMapSpecIso _ _)).mpr ?_
  set q := Q.asIdeal.comap (Algebra.TensorProduct.includeRight : B →ₐ[A] y.asIdeal.Fiber B)
  set p' := q.comap (algebraMap A B)
  have : q.LiesOver p' := ⟨rfl⟩
  letI := Localization.AtPrime.algebraOfLiesOver p' q
  have : Module.Flat (Localization.AtPrime p') (Localization.AtPrime q) := hflat
  have : Module.Flat A (Localization.AtPrime q) :=
    Module.Flat.trans A (Localization.AtPrime p') (Localization.AtPrime q)
  have : FormallySmooth A (Localization.AtPrime q) :=
    formallySmooth_localization_of_flat_of_formallySmooth_fiber y.asIdeal Q.asIdeal
  change FormallySmooth (Localization.AtPrime p') (Localization.AtPrime q)
  exact (FormallySmooth.iff_restrictScalars (R := A)).mp this

end

set_option backward.isDefEq.respectTransparency false in
/-- **Flat with smooth fibre implies smooth at a point.** Let `g : Z ⟶ S` be locally of finite
presentation and `z : Z`. If `g` is flat at `z` and the fibre `g.fiber (g z) ⟶ Spec κ(g z)` is
smooth at `g.asFiber z`, then `g` is smooth at `z`. -/
@[mmp "lem_msp_stacks_flat_smooth_fibre", stacks 01V9]
public theorem Scheme.Hom.mem_smoothLocus_of_flat_of_formallySmooth_fiber {Z S : Scheme.{u}}
    (g : Z ⟶ S) [LocallyOfFinitePresentation g] (z : Z) (hflat : (g.stalkMap z).hom.Flat)
    (hfib : ((g.fiberToSpecResidueField (g z)).stalkMap (g.asFiber z)).hom.FormallySmooth) :
    z ∈ g.smoothLocus := by
  obtain ⟨_, ⟨U : S.Opens, hU, rfl⟩, hzU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g z)) isOpen_univ
  obtain ⟨_, ⟨V : Z.Opens, hV, rfl⟩, hzV, hVU⟩ :=
    Z.isBasis_affineOpens.exists_subset_of_mem_open hzU (U.2.preimage g.continuous)
  have : IsAffine U := hU
  have : IsAffine V := hV
  let h := g.resLE U V hVU
  have hcomm : h ≫ U.ι = V.ι ≫ g := Scheme.Hom.resLE_comp_ι g hVU
  let v : (V : Scheme) := ⟨z, hzV⟩
  let φ := h.appTop
  let x := (Scheme.isoSpec V).hom v
  have hsq : Spec.map φ ≫ (Scheme.isoSpec U).inv = (Scheme.isoSpec V).inv ≫ h := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, Scheme.isoSpec_hom,
      Scheme.isoSpec_hom, Scheme.toSpecΓ_naturality]
  have hxv : (Scheme.isoSpec V).inv x = v := by
    change ((Scheme.isoSpec V).hom ≫ (Scheme.isoSpec V).inv) v = v
    simp
  have key : ∀ {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
      (_ : RingHom.RespectsIso P), P (g.stalkMap z).hom ↔ P ((Spec.map φ).stalkMap x).hom := by
    intro P hP
    rw [← stalkMap_comp_right_iff hP _ (Scheme.isoSpec U).inv, hsq, stalkMap_comp_left_iff hP,
      hxv, ← stalkMap_comp_right_iff hP h U.ι, hcomm, stalkMap_comp_left_iff hP]
    rfl
  obtain ⟨t₁, ht₁, hs₁⟩ := exists_formallySmooth_fiber_comp_of_isOpenImmersion V.ι g (g z) v
    (g.asFiber z) (by simp [v]) hfib
  have hgz : g z = U.ι (h v) := by rw [← Scheme.Hom.comp_apply, hcomm]; rfl
  have pb : IsPullback (𝟙 _) h (h ≫ U.ι) U.ι := by
    simpa using (IsPullback.of_horiz_isIso ⟨by simp⟩ : IsPullback (𝟙 _) h h (𝟙 _)).paste_vert
      (IsKernelPair.id_of_mono U.ι)
  obtain ⟨t₁', ht₁', hs₁'⟩ : ∃ t : (h ≫ U.ι).fiber (U.ι (h v)), (h ≫ U.ι).fiberι _ t = v ∧
      (((h ≫ U.ι).fiberToSpecResidueField _).stalkMap t).hom.FormallySmooth := by
    rw [hcomm, ← hgz]
    exact ⟨t₁, ht₁, hs₁⟩
  obtain ⟨t₂, ht₂, hs₂⟩ :=
    exists_formallySmooth_fiber_of_isPullback pb v t₁' (by simpa using ht₁') hs₁'
  have pb₂ : IsPullback (Scheme.isoSpec V).inv (Spec.map φ) h (Scheme.isoSpec U).inv :=
    IsPullback.of_horiz_isIso ⟨hsq.symm⟩
  have hhv : h v = (Scheme.isoSpec U).inv (Spec.map φ x) := by
    rw [← Scheme.Hom.comp_apply, hsq, Scheme.Hom.comp_apply, hxv]
  obtain ⟨t₂', ht₂', hs₂'⟩ : ∃ t : h.fiber ((Scheme.isoSpec U).inv (Spec.map φ x)),
      h.fiberι _ t = v ∧ ((h.fiberToSpecResidueField _).stalkMap t).hom.FormallySmooth := by
    rw [← hhv]
    exact ⟨t₂, ht₂, hs₂⟩
  obtain ⟨t₃, ht₃, hs₃⟩ :=
    exists_formallySmooth_fiber_of_isPullback pb₂ x t₂' (ht₂'.trans hxv.symm) hs₂'
  rw [Scheme.Hom.mem_smoothLocus, key RingHom.FormallySmooth.respectsIso]
  rw [key RingHom.Flat.respectsIso] at hflat
  have hfp : φ.hom.FinitePresentation :=
    (RingHom.finitePresentation_respectsIso.arrow_mk_iso_iff (arrowResLEAppIso g U V hVU)).mpr
      (g.finitePresentation_appLE hU hV hVU)
  algebraize [φ.hom]
  exact formallySmooth_stalkMap_spec_of_flat_of_formallySmooth_fiber Γ(U, ⊤) Γ(V, ⊤)
    (Spec.map φ x) x t₃ ht₃ hs₃ hflat

end AlgebraicGeometry
