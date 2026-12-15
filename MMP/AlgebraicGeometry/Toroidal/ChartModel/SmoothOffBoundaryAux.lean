module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_model_smooth_off_boundary`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_model_smooth_off_boundary` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_model_smooth_off_boundary

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AddMonoidAlgebra




section SmoothMonoidAlgebra


lemma mul_eq_zero_of_sq_eq_bot {C : Type*} [CommRing C] {I : Ideal C} (hI : I ^ 2 = ⊥)
    {x y : C} (hx : x ∈ I) (hy : y ∈ I) : x * y = 0 := by
  have : x * y ∈ I ^ 2 := by rw [pow_two]; exact Ideal.mul_mem_mul hx hy
  rw [hI] at this; simpa using this

lemma isUnit_of_isUnit_mk {C : Type*} [CommRing C] {I : Ideal C} (hI : I ^ 2 = ⊥) {c : C}
    (h : IsUnit (Ideal.Quotient.mk I c)) : IsUnit c := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : C ⧸ I)
  have h1 : c * d - 1 ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, hd, ← hu]
    simp
  have := mul_eq_zero_of_sq_eq_bot hI h1 h1
  exact IsUnit.of_mul_eq_one (d * (2 - c * d)) (by linear_combination (-1 : C) * this)

/-- Units lift along a square-zero quotient. -/
lemma units_map_mk_surjective {C : Type*} [CommRing C] {I : Ideal C} (hI : I ^ 2 = ⊥) :
    Function.Surjective (Units.map (Ideal.Quotient.mk I : C →* C ⧸ I)) := by
  intro u
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (u : C ⧸ I)
  have : IsUnit c := isUnit_of_isUnit_mk hI (by rw [hc]; exact u.isUnit)
  refine ⟨this.unit, Units.ext ?_⟩
  simpa using hc

lemma lift_of' {P G : Type*} [AddCommMonoid P] [AddCommGroup G] (ψ : P →+ G) (p : P) :
    Algebra.GrothendieckAddGroup.lift ψ (Algebra.GrothendieckAddGroup.of p) = ψ p := by
  have h := Algebra.GrothendieckAddGroup.lift.symm_apply_apply ψ
  rw [Algebra.GrothendieckAddGroup.lift_symm_apply] at h
  exact DFunLike.congr_fun h p

lemma baer_ideal {k C : Type*} [Field k] [CharZero k] [CommRing C]
    [Algebra k C] (I : Ideal C) : Module.Baer ℤ I :=
  letI : DivisibleBy I ℤ :=
    { div := fun x n => ⟨algebraMap k C ((n : k)⁻¹) * x.1, I.mul_mem_left _ x.2⟩
      div_zero := fun x => by ext; simp
      div_cancel := fun {n} x hn => by
        ext
        have hn' : (n : k) ≠ 0 := by exact_mod_cast hn
        have : (n : C) = algebraMap k C n := by simp
        simp only [Submodule.coe_smul_of_tower]
        rw [zsmul_eq_mul, this, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hn', map_one, one_mul] }
  Module.Baer.of_divisible I

/-- The unit `1 + x` for `x` in a square-zero ideal. -/
def oneAddUnit {C : Type*} [CommRing C] {I : Ideal C} (hI : I ^ 2 = ⊥) (x : I) : Cˣ where
  val := 1 + x.1
  inv := 1 - x.1
  val_inv := by
    have := mul_eq_zero_of_sq_eq_bot hI x.2 x.2
    linear_combination (-1 : C) * this
  inv_val := by
    have := mul_eq_zero_of_sq_eq_bot hI x.2 x.2
    linear_combination (-1 : C) * this

lemma val_oneAddUnit {C : Type*} [CommRing C] {I : Ideal C} (hI : I ^ 2 = ⊥) (x : I) :
    (oneAddUnit hI x : C) = 1 + x.1 := rfl

lemma oneAddUnit_add {C : Type*} [CommRing C] {I : Ideal C} (hI : I ^ 2 = ⊥) (x y : I) :
    oneAddUnit hI (x + y) = oneAddUnit hI x * oneAddUnit hI y := by
  apply Units.ext
  have := mul_eq_zero_of_sq_eq_bot hI x.2 y.2
  rw [Units.val_mul, val_oneAddUnit, val_oneAddUnit, val_oneAddUnit]
  have e : ((x + y : I) : C) = x.1 + y.1 := rfl
  rw [e]
  linear_combination (-1 : C) * this

lemma oneAddUnit_zero {C : Type*} [CommRing C] {I : Ideal C} (hI : I ^ 2 = ⊥) :
    oneAddUnit hI 0 = 1 := by
  apply Units.ext
  simp [val_oneAddUnit]

/-- `x ↦ 1 + x` as a homomorphism from a square-zero ideal to the units. -/
def oneAddHom {C : Type*} [CommRing C] {I : Ideal C} (hI : I ^ 2 = ⊥) :
    I →+ Additive Cˣ where
  toFun x := Additive.ofMul (oneAddUnit hI x)
  map_zero' := by
    apply Additive.toMul.injective
    apply Units.ext
    simp [val_oneAddUnit]
  map_add' x y := congrArg Additive.ofMul (oneAddUnit_add hI x y)

/-- The monoid algebra `k[G]` of a free abelian group is formally smooth over `k[P]` along a
homomorphism `ψ : P → G` whose group completion is injective, in characteristic zero. -/
theorem formallySmooth_aux {k : Type*} [Field k] [CharZero k]
    {P G : Type*} [AddCommMonoid P] [AddCommGroup G] [Module.Free ℤ G]
    (ψ : P →+ G) (hψ : Function.Injective (Algebra.GrothendieckAddGroup.lift ψ)) :
    letI := (mapDomainRingHom k ψ).toAlgebra
    Algebra.FormallySmooth (AddMonoidAlgebra k P) (AddMonoidAlgebra k G) := by
  letI := (mapDomainRingHom k ψ).toAlgebra
  apply Algebra.FormallySmooth.of_comp_surjective
  intro C _ _ I hI f
  letI : Algebra k C :=
    ((algebraMap (AddMonoidAlgebra k P) C).comp (algebraMap k (AddMonoidAlgebra k P))).toAlgebra
  -- the character of `G` with values in `C ⧸ I`
  let χ0 : Multiplicative G →* C ⧸ I := (f.toRingHom : AddMonoidAlgebra k G →* C ⧸ I).comp
    (AddMonoidAlgebra.of k G)
  let χ : Multiplicative G →* (C ⧸ I)ˣ := χ0.toHomUnits
  let χa : G →+ Additive (C ⧸ I)ˣ := AddMonoidHom.toMultiplicativeLeft.symm χ
  let Uq : Cˣ →* (C ⧸ I)ˣ := Units.map (Ideal.Quotient.mk I : C →* C ⧸ I)
  let Uqa : Additive Cˣ →+ Additive (C ⧸ I)ˣ := MonoidHom.toAdditive Uq
  have hUq := units_map_mk_surjective hI
  -- a lift `û` of `χa`
  let b := Module.Free.chooseBasis ℤ G
  choose u hu using fun j => hUq (χ (Multiplicative.ofAdd (b j)))
  let ûl : G →ₗ[ℤ] Additive Cˣ := b.constr ℤ (fun j => Additive.ofMul (u j))
  have hû : ∀ g, Uqa (ûl g) = χa g := by
    have : (Uqa.toIntLinearMap).comp ûl = χa.toIntLinearMap := by
      refine b.ext fun j => ?_
      simp [ûl, Uqa, hu, χa]
      exact hu j
    intro g
    exact DFunLike.congr_fun this g
  -- the images of `k[P]` in `C`
  let a : P → C := fun p => algebraMap (AddMonoidAlgebra k P) C (single p 1)
  have halg : ∀ p : P, Ideal.Quotient.mk I (a p) = χ0 (Multiplicative.ofAdd (ψ p)) := by
    intro p
    have h1 := f.commutes (single p 1)
    have h2 : algebraMap (AddMonoidAlgebra k P) (AddMonoidAlgebra k G) (single p 1) =
        single (ψ p) 1 := by
      show mapDomainRingHom k ψ (single p 1) = _
      rw [mapDomainRingHom_apply, mapDomain_single]
    rw [h2] at h1
    exact h1.symm
  have hA : ∀ p, IsUnit (a p) := fun p =>
    isUnit_of_isUnit_mk hI (by rw [halg]; exact (χ _).isUnit)
  let Aunit : P → Cˣ := fun p => (hA p).unit
  have hAq : ∀ p, Uq (Aunit p) = χ (Multiplicative.ofAdd (ψ p)) := by
    intro p
    apply Units.ext
    exact halg p
  let v : P → Cˣ := fun p => Additive.toMul (ûl (ψ p))
  have hvq : ∀ p, Uq (v p) = χ (Multiplicative.ofAdd (ψ p)) := fun p => hû (ψ p)
  have hmem : ∀ p, ((Aunit p * (v p)⁻¹ : Cˣ) : C) - 1 ∈ I := by
    intro p
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
    have : Uq (Aunit p * (v p)⁻¹) = 1 := by rw [map_mul, map_inv, hAq, hvq, mul_inv_cancel]
    exact congrArg Units.val this
  let η0 : P → I := fun p => ⟨((Aunit p * (v p)⁻¹ : Cˣ) : C) - 1, hmem p⟩
  have hη0 : ∀ p, oneAddUnit hI (η0 p) = Aunit p * (v p)⁻¹ := by
    intro p
    apply Units.ext
    rw [val_oneAddUnit]
    show 1 + (((Aunit p * (v p)⁻¹ : Cˣ) : C) - 1) = _
    ring
  have hinj : ∀ x y : I, oneAddUnit hI x = oneAddUnit hI y → x = y := by
    intro x y h
    have := congrArg Units.val h
    rw [val_oneAddUnit, val_oneAddUnit] at this
    exact Subtype.ext (add_left_cancel this)
  have hAadd : ∀ p q, Aunit (p + q) = Aunit p * Aunit q := by
    intro p q
    apply Units.ext
    show a (p + q) = a p * a q
    simp only [a, ← map_mul, single_mul_single, mul_one]
  have hA0 : Aunit 0 = 1 := by
    apply Units.ext
    show a 0 = 1
    simp only [a]
    rw [← AddMonoidAlgebra.one_def, map_one]
  have hvadd : ∀ p q, v (p + q) = v p * v q := by
    intro p q
    simp [v, map_add]
  have hv0 : v 0 = 1 := by simp [v]
  let η : P →+ I :=
    { toFun := η0
      map_zero' := by
        apply hinj
        rw [hη0, hA0, hv0, oneAddUnit_zero]; simp
      map_add' := by
        intro p q
        apply hinj
        rw [oneAddUnit_add, hη0, hη0, hη0, hAadd, hvadd]
        simp only [mul_inv_rev]
        ac_rfl }
  obtain ⟨Δ, hΔ⟩ := (baer_ideal (k := k) I).extension_property_addMonoidHom
    (Algebra.GrothendieckAddGroup.lift ψ) hψ (Algebra.GrothendieckAddGroup.lift η)
  have hΔp : ∀ p, Δ (ψ p) = η0 p := by
    intro p
    have := DFunLike.congr_fun hΔ (Algebra.GrothendieckAddGroup.of p)
    rw [AddMonoidHom.comp_apply, lift_of', lift_of'] at this
    exact this
  let ũ : G →+ Additive Cˣ := ûl.toAddMonoidHom + (oneAddHom hI).comp Δ
  have hũp : ∀ p, ũ (ψ p) = Additive.ofMul (Aunit p) := by
    intro p
    show ûl (ψ p) + oneAddHom hI (Δ (ψ p)) = _
    rw [hΔp]
    apply Additive.toMul.injective
    show v p * oneAddUnit hI (η0 p) = Aunit p
    rw [hη0, mul_left_comm, mul_inv_cancel, mul_one]
  have hũq : ∀ g, Uqa (ũ g) = χa g := by
    intro g
    show Uqa (ûl g + oneAddHom hI (Δ g)) = _
    rw [map_add, hû]
    have : Uqa (oneAddHom hI (Δ g)) = 0 := by
      apply Additive.toMul.injective
      apply Units.ext
      show Ideal.Quotient.mk I (1 + (Δ g).1) = 1
      rw [map_add, map_one, Ideal.Quotient.eq_zero_iff_mem.2 (Δ g).2, add_zero]
    rw [this, add_zero]
  let gC : Multiplicative G →* C := (Units.coeHom C).comp (AddMonoidHom.toMultiplicativeLeft ũ)
  let g : AddMonoidAlgebra k G →ₐ[k] C := AddMonoidAlgebra.lift k C G gC
  have hg : ∀ x : G, g (single x 1) = ((Additive.toMul (ũ x) : Cˣ) : C) := by
    intro x
    simp [g, gC, AddMonoidAlgebra.lift_single]
  have e1 : ∀ r : k, g (single 0 r) = algebraMap (AddMonoidAlgebra k P) C (single 0 r) := by
    intro r
    exact g.commutes r
  have e3 : ∀ r : k, algebraMap (AddMonoidAlgebra k P) (AddMonoidAlgebra k G) (single (0:P) r) =
      single 0 r := by
    intro r
    show mapDomainRingHom k ψ (single 0 r) = _
    rw [mapDomainRingHom_apply, mapDomain_single, map_zero]
  -- `g` lifts `f`
  have hgf : (Ideal.Quotient.mk I).comp (g : AddMonoidAlgebra k G →+* C) =
      (f : AddMonoidAlgebra k G →+* C ⧸ I) := by
    refine AddMonoidAlgebra.ringHom_ext (fun r => ?_) (fun x => ?_)
    · have e2 := f.commutes (single (0:P) r)
      rw [e3] at e2
      show Ideal.Quotient.mk I (g (single 0 r)) = f (single 0 r)
      rw [e1, e2]; rfl
    · show Ideal.Quotient.mk I (g (single x 1)) = f (single x 1)
      rw [hg]
      have h := congrArg Units.val (congrArg Additive.toMul (hũq x))
      exact h
  -- `g` is `k[P]`-linear
  have hga : (g : AddMonoidAlgebra k G →+* C).comp (mapDomainRingHom k ψ) =
      algebraMap (AddMonoidAlgebra k P) C := by
    refine AddMonoidAlgebra.ringHom_ext (fun r => ?_) (fun x => ?_)
    · show g (mapDomainRingHom k ψ (single 0 r)) = _
      rw [mapDomainRingHom_apply, mapDomain_single, map_zero, e1]
    · show g (mapDomainRingHom k ψ (single x 1)) = _
      rw [mapDomainRingHom_apply, mapDomain_single, hg, hũp]
      rfl
  let g' : AddMonoidAlgebra k G →ₐ[AddMonoidAlgebra k P] C :=
    { (g : AddMonoidAlgebra k G →+* C) with
      commutes' := fun x => DFunLike.congr_fun hga x }
  refine ⟨g', AlgHom.ext fun x => ?_⟩
  exact DFunLike.congr_fun hgf x

/-- In characteristic zero, the homomorphism `k[P] → k[G]` induced by `ψ : P → G` is smooth when
`P` is finitely generated, `G` is finitely generated free abelian and `ψᵍᵖ` is injective. -/
theorem smooth_mapDomainRingHom {k : Type*} [Field k] [CharZero k]
    {P G : Type*} [AddCommMonoid P] [AddMonoid.FG P] [AddCommGroup G] [Module.Free ℤ G]
    [Module.Finite ℤ G]
    (ψ : P →+ G) (hψ : Function.Injective (Algebra.GrothendieckAddGroup.lift ψ)) :
    (mapDomainRingHom k ψ).Smooth := by
  letI := (mapDomainRingHom k ψ).toAlgebra
  haveI := formallySmooth_aux (k := k) ψ hψ
  haveI : IsScalarTower k (AddMonoidAlgebra k P) (AddMonoidAlgebra k G) :=
    IsScalarTower.of_algebraMap_eq (fun r => by
      show single 0 r = mapDomainRingHom k ψ (single 0 r)
      rw [mapDomainRingHom_apply, mapDomain_single, map_zero])
  haveI : AddMonoid.FG G :=
    AddGroup.fg_iff_addMonoid_fg.1 (Module.Finite.iff_addGroup_fg.1 inferInstance)
  haveI : Algebra.FiniteType k (AddMonoidAlgebra k P) := AddMonoidAlgebra.finiteType_of_fg k P
  haveI : Algebra.FiniteType k (AddMonoidAlgebra k G) := AddMonoidAlgebra.finiteType_of_fg k G
  haveI : Algebra.FinitePresentation k (AddMonoidAlgebra k G) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  haveI : Algebra.FinitePresentation (AddMonoidAlgebra k P) (AddMonoidAlgebra k G) :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation k _ _
  exact ⟨inferInstance, inferInstance⟩


end SmoothMonoidAlgebra

section Geometry

/-- Let `T → X` be an open immersion such that `T → R` is smooth, and `S = V ×_R X`. If `M → S`
is smooth and `Y → M` is an open immersion whose image in `X` lies in the image of `T`, then
`Y → M → S → V` is smooth. -/
theorem smooth_comp_of_range {V R X T S M Y : Scheme.{u}} (F : V ⟶ R) (τ : X ⟶ R)
    (j : T ⟶ X) [IsOpenImmersion j] [Smooth (j ≫ τ)] (S₁ : S ⟶ V) (S₂ : S ⟶ X)
    (hS : IsPullback S₁ S₂ F τ) (ρ : M ⟶ S) [Smooth ρ] (e : Y ⟶ M) [IsOpenImmersion e]
    (hrange : Set.range (e ≫ ρ ≫ S₂) ⊆ Set.range j) :
    Smooth (e ≫ ρ ≫ S₁) := by
  have hH1 : IsPullback (pullback.fst S₂ j) (pullback.snd S₂ j) S₂ j :=
    IsPullback.of_hasPullback _ _
  have hpaste : IsPullback (pullback.fst S₂ j ≫ S₁) (pullback.snd S₂ j) F (j ≫ τ) :=
    hH1.paste_horiz hS
  have hZ : Smooth (pullback.fst S₂ j ≫ S₁) :=
    MorphismProperty.of_isPullback (P := @Smooth) hpaste.flip inferInstance
  let lft : pullback (ρ ≫ S₂) j ⟶ pullback S₂ j :=
    pullback.lift (pullback.fst _ _ ≫ ρ) (pullback.snd _ _)
      (by rw [Category.assoc, pullback.condition])
  have houter : IsPullback (lft ≫ pullback.snd S₂ j) (pullback.fst (ρ ≫ S₂) j) j (ρ ≫ S₂) := by
    have : lft ≫ pullback.snd S₂ j = pullback.snd (ρ ≫ S₂) j := pullback.lift_snd _ _ _
    rw [this]
    exact (IsPullback.of_hasPullback _ _).flip
  have hleft : IsPullback lft (pullback.fst (ρ ≫ S₂) j) (pullback.fst S₂ j) ρ :=
    IsPullback.of_right houter (pullback.lift_fst _ _ _) hH1.flip
  have hlft : Smooth lft := MorphismProperty.of_isPullback (P := @Smooth) hleft.flip inferInstance
  let l : Y ⟶ pullback (ρ ≫ S₂) j :=
    pullback.lift e (IsOpenImmersion.lift j (e ≫ ρ ≫ S₂) hrange)
      (by rw [IsOpenImmersion.lift_fac])
  have hl : l ≫ pullback.fst (ρ ≫ S₂) j = e := pullback.lift_fst _ _ _
  haveI : IsOpenImmersion l := by
    haveI : IsOpenImmersion (l ≫ pullback.fst (ρ ≫ S₂) j) := by rw [hl]; infer_instance
    exact IsOpenImmersion.of_comp l (pullback.fst (ρ ≫ S₂) j)
  have : e ≫ ρ ≫ S₁ = l ≫ lft ≫ (pullback.fst S₂ j ≫ S₁) := by
    have hlf : lft ≫ pullback.fst S₂ j = pullback.fst (ρ ≫ S₂) j ≫ ρ := pullback.lift_fst _ _ _
    rw [← Category.assoc lft, hlf, Category.assoc, ← Category.assoc l, hl]
  rw [this]
  infer_instance

end Geometry

lemma mem_support_comap_iff {M X : Scheme.{u}} (I : X.IdealSheafData) (p : M ⟶ X)
    (x : M) : x ∈ (I.comap p).support ↔ p x ∈ I.support := by
  rw [Scheme.IdealSheafData.support_comap]
  rfl


end Helpers_lem_tzn1_model_smooth_off_boundary
