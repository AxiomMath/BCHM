module
public import Mathlib
public import MMP.Attr

/-!
# Pulled-back coordinates are independent in the cotangent space

Let `S` be a scheme, `M = 𝔸(ι; S)` the relative affine space with coordinates `z_j`, and
`ψ : U ⟶ M` an étale morphism. If `x ∈ U` and the coordinates `z_j`, `j ∈ J`, vanish at `ψ x`,
then the classes of the pullbacks `ψ^* z_j`, `j ∈ J`, in the cotangent space `𝔪_x / 𝔪_x²` of
`U` at `x` are linearly independent over the residue field `κ(x)`.

## Main results

* `linearIndependent_cotangentSpace_coord_of_etale`: the classes of `ψ^* z_j`, `j ∈ J`, in
  `𝔪_x / 𝔪_x²` are `κ(x)`-linearly independent.

## Implementation notes

* Abramovich and Karu state the result for a toroidal chart `ψ : U ⟶ V ×_{𝔸^r} 𝔸_Q × 𝔸^m` and
  the coordinates `z_1, …, z_k` with `k ≤ m`. Only the étaleness of `ψ` and the affine-space
  factor are used, so the result is stated for an arbitrary étale morphism into an arbitrary
  relative affine space `𝔸(ι; S)` and an arbitrary set `J` of coordinates; the chart case is
  `S = V ×_{𝔸^r} 𝔸_Q`, `ι = Fin m`, `J = {1, …, k}`.
* The vanishing `z_j(ψ x) = 0` is stated as `(ψ^* z_j)(x) = 0`, i.e. the germ of `ψ^* z_j` at
  `x` lies in the maximal ideal of `𝒪_{U,x}`; this is the same condition and it supplies the
  elements of `𝔪_x` whose classes are taken.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory AlgebraicGeometry IsLocalRing

universe u

namespace MMP

/-- If the maximal ideal of a local ring contains elements `b k` admitting derivations `d j` with
`d j (b k) ≡ δ_{jk}` modulo the maximal ideal, then the classes of the `b k` in the cotangent
space are linearly independent. -/
private theorem linearIndependent_toCotangentSpace_of_derivation {B : Type*} [CommRing B]
    [IsLocalRing B] {J : Type*} [DecidableEq J]
    (b : J → maximalIdeal B) (d : J → Derivation ℤ B B)
    (h : ∀ j k, d j (b k) - (if j = k then 1 else 0) ∈ maximalIdeal B) :
    LinearIndependent (ResidueField B) (fun j => toCotangentSpace B (b j)) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  obtain ⟨a, ha⟩ : ∃ a : J → B, ∀ j, residue B (a j) = g j :=
    ⟨fun j => (residue_surjective (g j)).choose, fun j => (residue_surjective (g j)).choose_spec⟩
  have key : (∑ j ∈ s, a j * (b j : B)) ∈ maximalIdeal B ^ 2 := by
    have : toCotangentSpace B (∑ j ∈ s, a j • b j) = 0 := by
      rw [map_sum, ← hg]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smulₛₗ, ha]
    rw [toCotangentSpace_eq_toCotangent, Ideal.toCotangent_eq_zero] at this
    simpa using this
  have h2 : ∀ x ∈ maximalIdeal B ^ 2, ∀ j, d j x ∈ maximalIdeal B := by
    intro x hx j
    rw [pow_two] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro m hm n hn
      rw [Derivation.leibniz]
      exact add_mem (Ideal.mul_mem_right _ _ hm) (Ideal.mul_mem_right _ _ hn)
    · intro x y hx hy; rw [map_add]; exact add_mem hx hy
  have h3 := h2 _ key i
  rw [map_sum] at h3
  have h4 : ∀ j ∈ s, d i (a j * (b j : B)) - (if i = j then a j else 0) ∈ maximalIdeal B := by
    intro j _
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    have := h i j
    have e : a j * d i (b j) + (b j : B) * d i (a j) - (if i = j then a j else 0)
        = a j * (d i (b j) - (if i = j then 1 else 0)) + (b j : B) * d i (a j) := by
      split_ifs <;> ring
    rw [e]
    exact add_mem (Ideal.mul_mem_left _ _ this) (Ideal.mul_mem_right _ _ (b j).2)
  have h5 : a i ∈ maximalIdeal B := by
    have := sub_mem h3 (Ideal.sum_mem _ h4)
    rw [← Finset.sum_sub_distrib] at this
    simp only [sub_sub_cancel] at this
    rwa [Finset.sum_ite_eq, if_pos hi] at this
  rw [← ha, residue_eq_zero_iff]
  exact h5

/-- A derivation of `P` extends along a formally smooth ring map `P → B`. -/
private theorem exists_derivation_extend {P B : Type*} [CommRing P] [CommRing B] [Algebra P B]
    [Algebra.FormallySmooth P B] (D : Derivation ℤ P P) :
    ∃ D' : Derivation ℤ B B, ∀ p, D' (algebraMap P B p) = algebraMap P B (D p) := by
  let ρ : P →+* TrivSqZeroExt B B :=
    { toFun := fun p => TrivSqZeroExt.inl (algebraMap P B p) +
        TrivSqZeroExt.inr (algebraMap P B (D p))
      map_one' := by simp
      map_mul' := by
        intro p q
        ext
        · simp
        · simp only [Derivation.leibniz, map_add, map_mul, TrivSqZeroExt.snd_add,
            TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
            TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, smul_eq_mul]
          simp [mul_comm]
      map_zero' := by simp
      map_add' := by
        intro p q
        simp only [map_add, TrivSqZeroExt.inl_add, TrivSqZeroExt.inr_add]
        abel }
  letI : Algebra P (TrivSqZeroExt B B) := ρ.toAlgebra
  let g : TrivSqZeroExt B B →ₐ[P] B :=
    { (TrivSqZeroExt.fstHom ℤ B B).toRingHom with
      commutes' := by intro p; simp [RingHom.algebraMap_toAlgebra, ρ] }
  have hg : Function.Surjective g := fun b => ⟨TrivSqZeroExt.inl b, by simp [g]⟩
  have hnil : IsNilpotent (RingHom.ker (g : TrivSqZeroExt B B →+* B)) := by
    refine ⟨2, ?_⟩
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro r hr s hs
    have hr' : TrivSqZeroExt.fst r = 0 := by simpa [g] using hr
    have hs' : TrivSqZeroExt.fst s = 0 := by simpa [g] using hs
    ext <;> simp [hr', hs']
  obtain ⟨l, hl⟩ : ∃ l : B →ₐ[P] TrivSqZeroExt B B, g.comp l = AlgHom.id P B :=
    ⟨Algebra.FormallySmooth.liftOfSurjective (AlgHom.id P B) g hg hnil,
      Algebra.FormallySmooth.comp_liftOfSurjective _ _ hg hnil⟩
  have hfst : ∀ b, TrivSqZeroExt.fst (l b) = b := fun b => by
    have := congrArg (fun φ => φ b) hl
    simpa [g] using this
  refine ⟨Derivation.mk' (AddMonoidHom.toIntLinearMap
    { toFun := fun b => TrivSqZeroExt.snd (l b), map_zero' := by simp,
      map_add' := by intro a b; simp }) ?_, ?_⟩
  · intro a b
    simp [hfst]
    exact mul_comm _ _
  · intro p
    have : l (algebraMap P B p) = algebraMap P (TrivSqZeroExt B B) p := l.commutes p
    simp [this, RingHom.algebraMap_toAlgebra, ρ]
    exact (Algebra.algebraMap_eq_smul_one _).symm

/-- Coordinate derivations on a localization of an algebra étale over a polynomial ring. -/
private theorem exists_derivations_localization {A ι : Type*} [CommRing A] {C B : Type*}
    [CommRing C] [CommRing B] [Algebra C B] (M : Submonoid C) [IsLocalization M B]
    (f : MvPolynomial ι A →+* C) (hf : f.FormallyEtale) [DecidableEq ι] :
    ∃ d : ι → Derivation ℤ B B, ∀ j k,
      d j (algebraMap C B (f (MvPolynomial.X k))) = if j = k then 1 else 0 := by
  have h1 : ((algebraMap C B).comp f).FormallyEtale :=
    RingHom.FormallyEtale.comp hf (RingHom.formallyEtale_algebraMap.mpr
      (Algebra.FormallyEtale.of_isLocalization M))
  letI : Algebra (MvPolynomial ι A) B := ((algebraMap C B).comp f).toAlgebra
  haveI : Algebra.FormallyEtale (MvPolynomial ι A) B := h1
  choose d hd using fun j : ι => exists_derivation_extend
    (B := B) ((MvPolynomial.pderiv j (R := A)).restrictScalars ℤ)
  refine ⟨d, fun j k => ?_⟩
  have e : ((MvPolynomial.pderiv j (R := A)).restrictScalars ℤ) (MvPolynomial.X k) =
      if j = k then 1 else 0 := by
    change MvPolynomial.pderiv j (MvPolynomial.X k) = _
    rw [MvPolynomial.pderiv_X]
    by_cases h : j = k
    · subst h; simp
    · simp [h, Pi.single_apply, Ne.symm h]
  have := (hd j (MvPolynomial.X k)).trans (congrArg (algebraMap (MvPolynomial ι A) B) e)
  change d j (algebraMap C B (f (MvPolynomial.X k))) = _ at this
  rw [this]
  split_ifs <;> simp

private theorem ringEquiv_formallyEtale {P Q : Type*} [CommRing P] [CommRing Q] (e : P ≃+* Q) :
    (e : P →+* Q).FormallyEtale := by
  letI := (e : P →+* Q).toAlgebra
  let e' : P ≃ₐ[P] Q := AlgEquiv.ofRingEquiv (f := e) (fun x => rfl)
  exact Algebra.FormallyEtale.of_equiv e'

private theorem ringHom_etale_formallyEtale {P Q : Type*} [CommRing P] [CommRing Q]
    {f : P →+* Q} (h : f.Etale) : f.FormallyEtale := by
  letI := f.toAlgebra
  haveI : Algebra.Etale P Q := h
  exact (inferInstance : Algebra.FormallyEtale P Q)

/-- The polynomial ring over the sections of an affine scheme is the ring of sections of the
affine space over it, the variables being the coordinates. -/
private theorem exists_ringEquiv_coord {ι : Type u} (T : Scheme.{u}) [IsAffine T] :
    ∃ φ : MvPolynomial ι Γ(T, ⊤) ≃+* Γ(𝔸(ι; T), ⊤),
      ∀ k, φ (MvPolynomial.X k) = AffineSpace.coord T k := by
  let iso : CommRingCat.of (MvPolynomial ι Γ(T, ⊤)) ≅ Γ(𝔸(ι; T), ⊤) :=
    (Scheme.ΓSpecIso (.of (MvPolynomial ι Γ(T, ⊤)))).symm ≪≫
      Scheme.Γ.mapIso (AffineSpace.isoOfIsAffine ι T).op
  refine ⟨iso.commRingCatIsoToRingEquiv, fun k => ?_⟩
  change (Scheme.Γ.map (AffineSpace.isoOfIsAffine ι T).hom.op).hom
    ((Scheme.ΓSpecIso (.of (MvPolynomial ι Γ(T, ⊤)))).inv.hom (MvPolynomial.X k)) = _
  have := AffineSpace.isoOfIsAffine_inv_appTop_coord (n := ι) T k
  rw [← this]
  change (CommRingCat.Hom.hom (AffineSpace.isoOfIsAffine ι T).hom.appTop)
    (((AffineSpace.isoOfIsAffine ι T).inv.appTop) _) = _
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Iso.hom_inv_id]
  simp

/-- Transport of a ring isomorphism with the sections of an open immersion's source to the
sections of the target over the image. -/
private theorem exists_ringEquiv_image {N M : Scheme.{u}} (g : N ⟶ M) [IsOpenImmersion g]
    {P : Type*} [CommRing P] (φ : P ≃+* Γ(N, ⊤)) :
    ∃ E : P ≃+* Γ(M, g ''ᵁ ⊤), ∀ (p : P) (c : Γ(M, ⊤)), φ p = g.appTop c →
      E p = M.presheaf.map (homOfLE le_top).op c := by
  refine ⟨φ.trans (g.appIso ⊤).symm.commRingCatIsoToRingEquiv, fun p c h => ?_⟩
  have e0 : Scheme.Hom.appLE g ⊤ ⊤ le_top = Scheme.Hom.appTop g := by
    simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
    exact Category.comp_id _
  have h1 : (g.appIso ⊤).hom (M.presheaf.map (homOfLE le_top).op c) = g.appTop c := by
    rw [Scheme.Hom.appIso_hom']
    have := Scheme.Hom.map_appLE g (U := g ''ᵁ ⊤) (U' := ⊤) (V := ⊤) (by simp)
      (homOfLE le_top).op
    rw [← CommRingCat.comp_apply, this, e0]
  have h2 : (g.appIso ⊤).symm.commRingCatIsoToRingEquiv (g.appTop c) =
      M.presheaf.map (homOfLE le_top).op c := by
    rw [← h1]
    exact (g.appIso ⊤).commRingCatIsoToRingEquiv.symm_apply_apply _
  show (g.appIso ⊤).symm.commRingCatIsoToRingEquiv (φ p) = _
  rw [h, h2]

/-- Coordinate derivations on the stalk of a scheme étale over an affine space. -/
private theorem exists_derivations_stalk {ι : Type u} {S U : Scheme.{u}}
    (ψ : U ⟶ 𝔸(ι; S)) [Etale ψ] (x : U) [DecidableEq ι] :
    ∃ d : ι → Derivation ℤ (U.presheaf.stalk x) (U.presheaf.stalk x), ∀ j k,
      d j (U.presheaf.germ ⊤ x trivial (ψ.appTop (AffineSpace.coord S k))) =
        if j = k then 1 else 0 := by
  obtain ⟨i, s, hs⟩ := S.affineCover.exists_eq ((𝔸(ι; S) ↘ S) (ψ x))
  let T : Scheme.{u} := S.affineCover.X i
  let f : T ⟶ S := S.affineCover.f i
  haveI : IsAffine T := inferInstance
  haveI : IsOpenImmersion f := inferInstance
  let g : 𝔸(ι; T) ⟶ 𝔸(ι; S) := AffineSpace.map ι f
  haveI : IsOpenImmersion g :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (AffineSpace.isPullback_map (n := ι) f).flip (inferInstance : IsOpenImmersion f)
  have hpt : ψ x ∈ Set.range g := by
    obtain ⟨z, hz1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := 𝔸(ι; S) ↘ S) (g := f)
      (ψ x) s hs.symm
    refine ⟨(AffineSpace.isPullback_map (n := ι) f).isoPullback.inv z, ?_⟩
    have := (AffineSpace.isPullback_map (n := ι) f).isoPullback_inv_fst
    rw [← hz1, ← this]
    rfl
  have hU : x ∈ ψ ⁻¹ᵁ g.opensRange := hpt
  obtain ⟨W, hW, hxW, hWle⟩ := exists_isAffineOpen_mem_and_subset hU
  have e : W ≤ ψ ⁻¹ᵁ (g ''ᵁ ⊤) := by
    rw [Scheme.Hom.image_top_eq_opensRange]; exact hWle
  have hN' : IsAffineOpen (g ''ᵁ ⊤) := (isAffineOpen_top _).image_of_isOpenImmersion g
  have hEt := HasRingHomProperty.appLE @Etale ψ inferInstance ⟨_, hN'⟩ ⟨W, hW⟩ e
  obtain ⟨φ, hφ⟩ := exists_ringEquiv_coord (ι := ι) T
  obtain ⟨E, hE⟩ := exists_ringEquiv_image g φ
  have hE' : ∀ k, E (MvPolynomial.X k) =
      (𝔸(ι; S)).presheaf.map (homOfLE le_top).op (AffineSpace.coord S k) := fun k =>
    hE _ _ (by rw [hφ]; exact (AffineSpace.map_appTop_coord f k).symm)
  let R : MvPolynomial ι Γ(T, ⊤) →+* Γ(U, W) :=
    (ψ.appLE (g ''ᵁ ⊤) W e).hom.comp (E : MvPolynomial ι Γ(T, ⊤) →+* _)
  have hR : R.FormallyEtale :=
    RingHom.FormallyEtale.comp (ringEquiv_formallyEtale E) (ringHom_etale_formallyEtale hEt)
  letI : Algebra Γ(U, W) (U.presheaf.stalk x) := (U.presheaf.germ W x hxW).hom.toAlgebra
  haveI := hW.isLocalization_stalk ⟨x, hxW⟩
  obtain ⟨d, hd⟩ := exists_derivations_localization
    (B := U.presheaf.stalk x) (hW.primeIdealOf ⟨x, hxW⟩).asIdeal.primeCompl R hR
  refine ⟨d, fun j k => ?_⟩
  have hgerm : algebraMap Γ(U, W) (U.presheaf.stalk x) (R (MvPolynomial.X k)) =
      U.presheaf.germ ⊤ x trivial (ψ.appTop (AffineSpace.coord S k)) := by
    have h1 : R (MvPolynomial.X k) = (ψ.appLE ⊤ W le_top).hom (AffineSpace.coord S k) := by
      change (ψ.appLE (g ''ᵁ ⊤) W e).hom (E (MvPolynomial.X k)) = _
      rw [hE' k, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
    have h2 : (ψ.appLE ⊤ W le_top).hom (AffineSpace.coord S k) =
        U.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (ψ.appTop (AffineSpace.coord S k)) := rfl
    change (U.presheaf.germ W x hxW).hom (R (MvPolynomial.X k)) = _
    rw [h1, h2]
    exact U.presheaf.germ_res_apply (homOfLE (le_top : W ≤ ⊤)) x hxW _
  rw [← hgerm]
  exact hd j k

/-- Let `ψ : U ⟶ 𝔸(ι; S)` be étale and `x ∈ U` a point at which the coordinates `z_j`,
`j ∈ J`, vanish after pulling back. Then the classes of the germs of `ψ^* z_j`, `j ∈ J`, in the
cotangent space `𝔪_x / 𝔪_x²` are linearly independent over the residue field `κ(x)`. -/
@[mmp "lem_tzn1_al_local_desingularization_coordinates_independent"]
public theorem linearIndependent_cotangentSpace_coord_of_etale {ι : Type u} {S U : Scheme.{u}}
    (ψ : U ⟶ 𝔸(ι; S)) [Etale ψ] (x : U) (J : Set ι)
    (hx : ∀ j ∈ J, U.presheaf.germ ⊤ x trivial (ψ.appTop (AffineSpace.coord S j)) ∈
      maximalIdeal (U.presheaf.stalk x)) :
    LinearIndependent (ResidueField (U.presheaf.stalk x))
      (fun j : J ↦ toCotangentSpace (U.presheaf.stalk x)
        ⟨U.presheaf.germ ⊤ x trivial (ψ.appTop (AffineSpace.coord S j)), hx j j.2⟩) := by
  classical
  obtain ⟨d, hd⟩ := exists_derivations_stalk ψ x
  refine linearIndependent_toCotangentSpace_of_derivation
    (fun j : J ↦ (⟨U.presheaf.germ ⊤ x trivial (ψ.appTop (AffineSpace.coord S j)), hx j j.2⟩ :
      maximalIdeal (U.presheaf.stalk x))) (fun j => d j) ?_
  intro j k
  rw [hd]
  by_cases h : j = k
  · subst h; simp
  · have : (j : ι) ≠ k := fun h' => h (Subtype.ext h')
    simp [h, this]

end MMP
