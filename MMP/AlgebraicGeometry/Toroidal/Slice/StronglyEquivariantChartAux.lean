module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Quotient.EquivariantChart.ActionFromAutomorphismsAux

/-!
Helpers of card `lem_tzn1_qt_slice_pullback`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_slice_pullback` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_slice_pullback

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open Helpers_lem_tzn1_qt_equivariant_neighbourhood_action_from_automorphisms
open scoped MonObj Pointwise
open scoped TensorProduct
open scoped TensorProduct

  AlgebraicGeometry





section Action

variable {k : Type u} [Field k] {N : Type u} [AddCommGroup N]







set_option warn.classDefReducibility false in


set_option warn.classDefReducibility false in






theorem hasRoots (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (N : Type u)
    [AddCommGroup N] [Finite N] : HasEnoughRootsOfUnity k (AddMonoid.exponent N) := by
  haveI : NeZero (AddMonoid.exponent N) := ⟨AddMonoid.exponent_ne_zero_of_finite⟩
  infer_instance

theorem finite_pts [IsAlgClosed k] [CharZero k] [Finite N] : Finite (Pts k N) := by
  haveI := hasRoots k N
  exact Finite.of_injective _ (ptAlg_bijective (k := k) (N := N)).1



end Action

section RingPart


theorem isPushout_localize {B0 B L T L' T' : Type u} [CommRing B0] [CommRing B]
    [CommRing L] [CommRing T] [CommRing L'] [CommRing T'] (iB : B0 →+* B) (jL : B0 →+* L)
    (bT : B →+* T) (f : L →+* T) (x : L) [Algebra L L'] [IsLocalization.Away x L']
    [Algebra T T'] [IsLocalization.Away (f x) T']
    (hP : IsPushout (CommRingCat.ofHom iB) (CommRingCat.ofHom jL) (CommRingCat.ofHom bT)
      (CommRingCat.ofHom f)) :
    IsPushout (CommRingCat.ofHom iB) (CommRingCat.ofHom ((algebraMap L L').comp jL))
      (CommRingCat.ofHom ((algebraMap T T').comp bT))
      (CommRingCat.ofHom (IsLocalization.Away.map L' T' f x)) := by
  have H : (IsLocalization.Away.map L' T' f x).comp (algebraMap L L') =
      (algebraMap T T').comp f := by
    exact IsLocalization.map_comp _
  haveI : IsLocalization ((Submonoid.powers x).map f) T' := by
    rw [Submonoid.map_powers]; infer_instance
  have sq2 := CommRingCat.isPushout_of_isLocalization f (IsLocalization.Away.map L' T' f x) H
    (Submonoid.powers x)
  have := (hP.flip.paste_horiz sq2.flip).flip
  convert this using 2

variable {B0 B C A : Type u} [CommRing B0] [CommRing B] [CommRing C] [CommRing A] [Algebra B0 B] [Algebra B0 C] [Algebra C A] [Algebra B A]

/-- The map `C_g → A_g`. -/
noncomputable def awayMap (g : C) :
    Localization.Away g →+* Localization.Away (algebraMap C A g) :=
  IsLocalization.Away.map (Localization.Away g) (Localization.Away (algebraMap C A g))
    (algebraMap C A) g

theorem awayMap_algebraMap (g : C) (c : C) :
    awayMap (A := A) g (algebraMap C _ c) = algebraMap A _ (algebraMap C A c) := by
  unfold awayMap
  exact IsLocalization.map_eq _ c

theorem isPushout_away_of_equiv (g : C)
    (e : Localization.Away g ⊗[B0] B ≃+* Localization.Away (algebraMap C A g))
    (he : ∀ (a : Localization.Away g) (b : B),
      e (a ⊗ₜ b) = awayMap (A := A) g a * algebraMap A _ (algebraMap B A b)) :
    IsPushout (CommRingCat.ofHom (algebraMap B0 B))
      (CommRingCat.ofHom ((algebraMap C (Localization.Away g)).comp (algebraMap B0 C)))
      (CommRingCat.ofHom ((algebraMap A (Localization.Away (algebraMap C A g))).comp
        (algebraMap B A)))
      (CommRingCat.ofHom (awayMap (A := A) g)) := by
  have h := (CommRingCat.isPushout_tensorProduct B0 (Localization.Away g) B).flip
  refine IsPushout.of_iso h (Iso.refl _) (Iso.refl _) (Iso.refl _) (e.toCommRingCatIso) ?_ ?_ ?_ ?_
  · simp
  · ext x
    simp [IsScalarTower.algebraMap_apply B0 C (Localization.Away g) x]
  · ext b
    have := he 1 b
    simpa using this
  · ext a
    have := he a 1
    simpa using this

theorem isPushout_away_mul (g g'' : C)
    (hP : IsPushout (CommRingCat.ofHom (algebraMap B0 B))
      (CommRingCat.ofHom ((algebraMap C (Localization.Away g)).comp (algebraMap B0 C)))
      (CommRingCat.ofHom ((algebraMap A (Localization.Away (algebraMap C A g))).comp
        (algebraMap B A)))
      (CommRingCat.ofHom (awayMap (A := A) g)))
    (L T : Type u) [CommRing L] [CommRing T] [Algebra C L] [Algebra A T]
    [IsLocalization.Away (g * g'') L] [IsLocalization.Away (algebraMap C A (g * g'')) T] :
    IsPushout (CommRingCat.ofHom (algebraMap B0 B))
      (CommRingCat.ofHom ((algebraMap C L).comp (algebraMap B0 C)))
      (CommRingCat.ofHom ((algebraMap A T).comp (algebraMap B A)))
      (CommRingCat.ofHom (IsLocalization.Away.map L T (algebraMap C A) (g * g''))) := by
  let L₁ := Localization.Away g
  let T₁ := Localization.Away (algebraMap C A g)
  let L₂ := Localization.Away (algebraMap C L₁ g'')
  let T₂ := Localization.Away (algebraMap A T₁ (algebraMap C A g''))
  have h1 : IsLocalization.Away (g * g'') L₂ := IsLocalization.Away.mul' L₁ L₂ g g''
  have h2 : IsLocalization.Away (algebraMap C A (g * g'')) T₂ := by
    rw [map_mul]
    exact IsLocalization.Away.mul' T₁ T₂ (algebraMap C A g) (algebraMap C A g'')
  haveI : IsLocalization.Away ((awayMap (A := A) g) (algebraMap C L₁ g'')) T₂ := by
    rw [awayMap_algebraMap]; infer_instance
  have hM := isPushout_localize (T' := T₂) (L' := L₂) (algebraMap B0 B)
    ((algebraMap C L₁).comp (algebraMap B0 C))
    ((algebraMap A T₁).comp (algebraMap B A)) (awayMap (A := A) g) (algebraMap C L₁ g'') hP
  let eL : L₂ ≃ₐ[C] L := IsLocalization.algEquiv (Submonoid.powers (g * g'')) L₂ L
  let eT : T₂ ≃ₐ[A] T :=
    IsLocalization.algEquiv (Submonoid.powers (algebraMap C A (g * g''))) T₂ T
  refine IsPushout.of_iso hM (Iso.refl _) (Iso.refl _) (eL.toRingEquiv.toCommRingCatIso)
    (eT.toRingEquiv.toCommRingCatIso) ?_ ?_ ?_ ?_
  · simp
  · ext x
    show eL (algebraMap L₁ L₂ (algebraMap C L₁ (algebraMap B0 C x))) =
      algebraMap C L (algebraMap B0 C x)
    rw [← IsScalarTower.algebraMap_apply C L₁ L₂]
    exact eL.commutes _
  · ext x
    show eT (algebraMap T₁ T₂ (algebraMap A T₁ (algebraMap B A x))) =
      algebraMap A T (algebraMap B A x)
    rw [← IsScalarTower.algebraMap_apply A T₁ T₂]
    exact eT.commutes _
  · refine CommRingCat.hom_ext ?_
    refine IsLocalization.ringHom_ext (Submonoid.powers (g * g'')) (R := C) (S := L₂) ?_
    ext c
    show eT (IsLocalization.Away.map L₂ T₂ (awayMap (A := A) g) (algebraMap C L₁ g'')
        (algebraMap C L₂ c)) =
      IsLocalization.Away.map L T (algebraMap C A) (g * g'') (eL (algebraMap C L₂ c))
    rw [eL.commutes, IsScalarTower.algebraMap_apply C L₁ L₂ c]
    have e1 : IsLocalization.Away.map L₂ T₂ (awayMap (A := A) g) (algebraMap C L₁ g'')
        (algebraMap L₁ L₂ (algebraMap C L₁ c)) =
        algebraMap T₁ T₂ (awayMap (A := A) g (algebraMap C L₁ c)) :=
      IsLocalization.map_eq _ _
    have e2 : IsLocalization.Away.map L T (algebraMap C A) (g * g'') (algebraMap C L c) =
        algebraMap A T (algebraMap C A c) := IsLocalization.map_eq _ _
    rw [e1, e2, awayMap_algebraMap, ← IsScalarTower.algebraMap_apply A T₁ T₂]
    exact eT.commutes _

end RingPart

theorem exists_isPushout_subring {B0 B L T : Type u} [CommRing B0] [CommRing B]
    [CommRing L] [CommRing T] (iB : B0 →+* B) (jL : B0 →+* L) (bT : B →+* T) (ιm : L →+* T)
    (hP : IsPushout (CommRingCat.ofHom iB) (CommRingCat.ofHom jL) (CommRingCat.ofHom bT)
      (CommRingCat.ofHom ιm)) (hiB : Function.Injective iB) (hιm : Function.Injective ιm)
    (RS : Subring B) (hRS : RS = iB.range) (Rg : Subring T) (hRg : Rg = ιm.range) :
    ∃ φ : RS →+* Rg, IsPushout (CommRingCat.ofHom RS.subtype) (CommRingCat.ofHom φ)
      (CommRingCat.ofHom bT) (CommRingCat.ofHom Rg.subtype) := by
  subst hRS hRg
  let e₁ : B0 ≃+* iB.range := RingEquiv.ofBijective iB.rangeRestrict
    ⟨fun a b h => hiB (congrArg Subtype.val h), iB.rangeRestrict_surjective⟩
  let e₃ : L ≃+* ιm.range := RingEquiv.ofBijective ιm.rangeRestrict
    ⟨fun a b h => hιm (congrArg Subtype.val h), ιm.rangeRestrict_surjective⟩
  refine ⟨e₃.toRingHom.comp (jL.comp e₁.symm.toRingHom), ?_⟩
  refine IsPushout.of_iso hP e₁.toCommRingCatIso (Iso.refl _) e₃.toCommRingCatIso (Iso.refl _)
    ?_ ?_ ?_ ?_
  · ext x; rfl
  · ext x; simp
  · simp
  · ext x; rfl

theorem closure_eq_range_away {C A L T : Type u} [CommRing C] [CommRing A]
    [CommRing L] [CommRing T] [Algebra C A] [Algebra C L] [Algebra A T] (g : C)
    [IsLocalization.Away g L] [IsLocalization.Away (algebraMap C A g) T]
    (hinj : Function.Injective (algebraMap C A)) (S : Set T)
    (hS : ∀ s : T, s ∈ S ↔ ∃ (a : C) (n : ℕ),
      algebraMap A T (algebraMap C A a) = s * algebraMap A T (algebraMap C A g) ^ n) :
    Subring.closure S = (IsLocalization.Away.map L T (algebraMap C A) g).range ∧
      Function.Injective (IsLocalization.Away.map L T (algebraMap C A) g) := by
  set ιm := IsLocalization.Away.map L T (algebraMap C A) g with hιm
  have hu : IsUnit (algebraMap A T (algebraMap C A g)) :=
    IsLocalization.Away.algebraMap_isUnit (algebraMap C A g)
  have hιa : ∀ c : C, ιm (algebraMap C L c) = algebraMap A T (algebraMap C A c) := fun c =>
    IsLocalization.map_eq _ c
  have hSr : S = (ιm.range : Set T) := by
    ext s
    rw [hS]
    constructor
    · rintro ⟨a, n, h⟩
      refine ⟨IsLocalization.mk' L a (⟨g ^ n, n, rfl⟩ : Submonoid.powers g), ?_⟩
      have h0 := IsLocalization.mk'_spec L a (⟨g ^ n, n, rfl⟩ : Submonoid.powers g)
      have h1 := congrArg ιm h0
      rw [map_mul, hιa, hιa] at h1
      simp only [map_pow] at h1
      have h2 : ιm (IsLocalization.mk' L a (⟨g ^ n, n, rfl⟩ : Submonoid.powers g)) *
          algebraMap A T (algebraMap C A g) ^ n = s * algebraMap A T (algebraMap C A g) ^ n := by
        rw [← h]; exact h1
      exact (hu.pow n).mul_left_inj.1 h2
    · rintro ⟨l, rfl⟩
      obtain ⟨n, a, h⟩ := IsLocalization.Away.surj g l
      refine ⟨a, n, ?_⟩
      have h1 := congrArg ιm h
      rw [map_mul, map_pow, hιa, hιa] at h1
      exact h1.symm
  refine ⟨?_, ?_⟩
  · rw [hSr]; exact Subring.closure_eq _
  · haveI : IsLocalization ((Submonoid.powers g).map (algebraMap C A)) T := by
      rw [Submonoid.map_powers]; infer_instance
    exact IsLocalization.map_injective_of_injective (Submonoid.powers g) L T hinj

section Luna



end Luna

section Geom

variable {k : Type u} [Field k] {N : Type u} [AddCommGroup N]





end Geom

section IdealPart

/-- Sums of products `a · f b` with `a` of degree `0`. -/
abbrev genSub {A B : Type*} [CommRing A] [CommRing B] (A0 : Set A) (f : B →+* A) :
    AddSubgroup A :=
  AddSubgroup.closure (Set.image2 (fun a b ↦ a * f b) A0 Set.univ)

lemma genSub_mul {A B : Type*} [CommRing A] [CommRing B] (A0 : Set A) (f : B →+* A)
    (hmul : ∀ a ∈ A0, ∀ a' ∈ A0, a * a' ∈ A0) {x y : A} (hx : x ∈ genSub A0 f)
    (hy : y ∈ genSub A0 f) : x * y ∈ genSub A0 f := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a, ha, b, -, rfl⟩ := hx
    induction hy using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨a', ha', b', -, rfl⟩ := hy
      refine AddSubgroup.subset_closure ⟨a * a', hmul a ha a' ha', b * b', trivial, ?_⟩
      simp only [map_mul]
      ring
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | neg y _ hy => rw [mul_neg]; exact neg_mem hy
  | zero => simp
  | add x z _ _ hx hz => rw [add_mul]; exact add_mem hx hz
  | neg x _ hx => rw [neg_mul]; exact neg_mem hx

lemma subset_genSub {A B : Type*} [CommRing A] [CommRing B] (A0 : Set A) (f : B →+* A)
    (h1 : (1 : A) ∈ A0) {a : A} (ha : a ∈ A0) : a ∈ genSub A0 f :=
  AddSubgroup.subset_closure ⟨a, ha, 1, trivial, by simp⟩

lemma range_subset_genSub {A B : Type*} [CommRing A] [CommRing B] (A0 : Set A)
    (f : B →+* A) (h1 : (1 : A) ∈ A0) (b : B) : f b ∈ genSub A0 f :=
  AddSubgroup.subset_closure ⟨1, h1, b, trivial, by simp⟩

lemma graded_proj_mem {A B M : Type*} [CommRing A] [CommRing B] [AddCommMonoid M]
    [DecidableEq M] (𝒜 : M → AddSubgroup A) (ℬ : M → AddSubgroup B) [GradedRing 𝒜]
    [GradedRing ℬ] (f : B →+* A) (hf : ∀ d b, b ∈ ℬ d → f b ∈ 𝒜 d) (lam : M) {x : A}
    (hx : x ∈ genSub (𝒜 0 : Set A) f) :
    GradedRing.proj 𝒜 lam x ∈ Ideal.map f (Ideal.span (ℬ lam : Set B)) := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a, ha, b, -, rfl⟩ := hx
    have h1 : GradedRing.proj 𝒜 lam (f b) = f (GradedRing.proj ℬ lam b) := by
      induction b using DirectSum.Decomposition.inductionOn ℬ with
      | zero => simp
      | homogeneous m =>
        rename_i i
        by_cases h : i = lam
        · subst h
          simp only [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 (hf _ _ m.2),
            DirectSum.decompose_of_mem_same ℬ m.2]
        · simp only [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne 𝒜 (hf _ _ m.2) h,
            DirectSum.decompose_of_mem_ne ℬ m.2 h, map_zero]
      | add x y hx hy => simp [map_add, hx, hy]
    have h2 : GradedRing.proj 𝒜 lam (a * f b) = a * GradedRing.proj 𝒜 lam (f b) := by
      simp only [GradedRing.proj_apply]
      exact DirectSum.coe_decompose_mul_of_left_mem_zero 𝒜 ha
    rw [h2, h1]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem f (Ideal.subset_span
      (by rw [GradedRing.proj_apply]; exact (DirectSum.decompose ℬ b lam).2)))
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx




end IdealPart

section IdealGeom

variable {k : Type u} [Field k] {N : Type u} [AddCommGroup N]


end IdealGeom

section EtaleAt

variable {k : Type u} [Field k] {N : Type u} [AddCommGroup N]



end EtaleAt

section Assembly

variable {k : Type u} [Field k] {N : Type u} [AddCommGroup N]

theorem map_prod_ideal {R S T : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (s : Finset T) (I : T → Ideal R) :
    Ideal.map f (∏ j ∈ s, I j) = ∏ j ∈ s, Ideal.map f (I j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Ideal.map_top]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Ideal.map_mul, ih]







end Assembly

end Helpers_lem_tzn1_qt_slice_pullback
