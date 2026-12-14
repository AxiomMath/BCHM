module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_or_base_type_zero_locus`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_or_base_type_zero_locus` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_or_base_type_zero_locus

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry




lemma exists_range_mul_of_isIntegral {A L : Type*} [CommRing A] [Field L] (σ : A →+* L)
    {ι : Type*} (s : Finset ι) (z : ι → L) (hz : ∀ i ∈ s, IsIntegral σ.range (z i))
    (x : L) (hx0 : x ≠ 0) (hx : x ∈ Subring.closure (Set.range σ ∪ z '' ↑s)) :
    ∃ α : A, σ α ≠ 0 ∧ ∃ t ∈ Subring.closure (Set.range σ ∪ z '' ↑s), σ α = x * t := by
  classical
  set R : Subring L := σ.range with hR
  have hrange : Set.range (algebraMap R L) = Set.range σ := by
    ext y
    constructor
    · rintro ⟨⟨_, ⟨a, rfl⟩⟩, rfl⟩; exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩; exact ⟨⟨σ a, a, rfl⟩, rfl⟩
  set S : Subalgebra R L := Algebra.adjoin R (z '' ↑s) with hS
  have hSclos : (S : Set L) = Subring.closure (Set.range σ ∪ z '' ↑s) := by
    have := Algebra.adjoin_eq_ring_closure (R := R) (A := L) (z '' ↑s)
    rw [hrange] at this
    rw [← this]; rfl
  have hxS : x ∈ S := by rw [← SetLike.mem_coe, hSclos]; exact hx
  haveI : Algebra.IsIntegral R S := Algebra.IsIntegral.adjoin (by
    rintro _ ⟨i, hi, rfl⟩; exact hz i hi)
  let x' : S := ⟨x, hxS⟩
  have hx'0 : x' ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  have hne := Ideal.comap_ne_bot_of_integral_mem (R := R) (I := Ideal.span {x'}) hx'0
    (Ideal.subset_span rfl) (Algebra.IsIntegral.isIntegral x')
  obtain ⟨r, hr, hr0⟩ := (Submodule.ne_bot_iff _).mp hne
  obtain ⟨t', ht'⟩ := Ideal.mem_span_singleton'.mp hr
  obtain ⟨α, hα⟩ := r.2
  refine ⟨α, ?_, t'.1, ?_, ?_⟩
  · rw [hα]; exact fun h => hr0 (Subtype.ext h)
  · have : t'.1 ∈ (S : Set L) := t'.2
    rwa [hSclos] at this
  · have := congrArg Subtype.val ht'
    simp only [Subalgebra.coe_mul] at this
    rw [hα, mul_comm]
    exact this.symm

lemma exists_nonunit_germ_of_integral {X : Scheme.{u}} [IsIntegral X]
    {A : Type*} [CommRing A] (σ : A →+* Γ(X, ⊤))
    {ι : Type*} (s : Finset ι) (i₀ : ι) (hi₀ : i₀ ∈ s)
    (e : ι → Γ(X, ⊤)) (a b c : ι → A) (n : ι → ℕ) (hn : ∀ i ∈ s, 0 < n i)
    (hrel : ∀ i ∈ s, e i ^ n i * σ (b i) = e i₀ ^ n i * σ (c i))
    (hy₀ : ∃ y₀ : X, ∀ i ∈ s, IsUnit (X.presheaf.germ ⊤ y₀ trivial (e i)) ∧
      IsUnit (X.presheaf.germ ⊤ y₀ trivial (σ (b i))))
    (hG : ∑ i ∈ s, σ (a i) * e i ≠ 0) :
    ∃ α : A, σ α ≠ 0 ∧ ∀ y : X,
      (∀ i ∈ s, IsUnit (X.presheaf.germ ⊤ y trivial (e i)) ∧
        IsUnit (X.presheaf.germ ⊤ y trivial (σ (b i)))) →
      ¬ IsUnit (X.presheaf.germ ⊤ y trivial (∑ i ∈ s, σ (a i) * e i)) →
      ¬ IsUnit (X.presheaf.germ ⊤ y trivial (σ α)) := by
  classical
  obtain ⟨y₀, hy₀⟩ := hy₀
  haveI : Nonempty (⊤ : X.Opens) := ⟨⟨y₀, trivial⟩⟩
  set ε : Γ(X, ⊤) →+* X.functionField := (X.germToFunctionField ⊤).hom with hε
  have hεinj : Function.Injective ε := Scheme.germToFunctionField_injective X ⊤
  have hεgerm : ∀ (y : X) (f : Γ(X, ⊤)), ε f =
      algebraMap (X.presheaf.stalk y) X.functionField (X.presheaf.germ ⊤ y trivial f) := by
    intro y f
    exact (Scheme.algebraMap_germ_eq_germToFunctionField (X := X) (U := ⊤) trivial f).symm
  have hιinj : ∀ y : X, Function.Injective (algebraMap (X.presheaf.stalk y) X.functionField) :=
    fun y => IsFractionRing.injective (X.presheaf.stalk y) X.functionField
  set σL : A →+* X.functionField := ε.comp σ with hσL
  have hne : ∀ f : Γ(X, ⊤), IsUnit (X.presheaf.germ ⊤ y₀ trivial f) → ε f ≠ 0 := by
    intro f hf h0
    rw [hεgerm y₀ f] at h0
    have := hιinj y₀ (h0.trans (map_zero _).symm)
    exact hf.ne_zero this
  have he0 : ε (e i₀) ≠ 0 := hne _ (hy₀ i₀ hi₀).1
  have hbne : ∀ i ∈ s, σL (b i) ≠ 0 := fun i hi => hne _ (hy₀ i hi).2
  set B : A := ∏ j ∈ s, b j with hBdef
  have hB : σL B ≠ 0 := by
    rw [hBdef, map_prod]; exact Finset.prod_ne_zero_iff.mpr hbne
  let z : ι → X.functionField := fun i => σL (b i) * (ε (e i) / ε (e i₀))
  let ab : ι → A := fun i => a i * ∏ j ∈ s.erase i, b j
  let H : X.functionField := ∑ i ∈ s, σL (ab i) * z i
  have hsum : ∑ i ∈ s, σL (a i) * ε (e i) = ε (∑ i ∈ s, σ (a i) * e i) := by
    simp [map_sum, hσL]
  have hH : H = σL B * (∑ i ∈ s, σL (a i) * ε (e i)) / ε (e i₀) := by
    simp only [H, ab, z, map_mul]
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    have : σL B = σL (b i) * σL (∏ j ∈ s.erase i, b j) := by
      rw [← map_mul, hBdef, Finset.mul_prod_erase s b hi]
    rw [this]; ring
  have hz : ∀ i ∈ s, IsIntegral σL.range (z i) := by
    intro i hi
    refine IsIntegral.of_pow (hn i hi) ?_
    obtain ⟨m, hm⟩ : ∃ m, n i = m + 1 := ⟨n i - 1, by have := hn i hi; omega⟩
    have hr := congrArg ε (hrel i hi)
    simp only [map_mul, map_pow] at hr
    have key : z i ^ n i = σL (b i ^ m * c i) := by
      simp only [z, map_mul, map_pow, mul_pow, div_pow]
      have h1 : σL (b i) ≠ 0 := hbne i hi
      have h2 : ε (e i₀) ^ n i ≠ 0 := pow_ne_zero _ he0
      have hr' : ε (e i) ^ n i * σL (b i) = ε (e i₀) ^ n i * σL (c i) := hr
      rw [hm] at hr' h2 ⊢
      field_simp
      linear_combination (σL (b i))^ (m) * hr'
    rw [key]
    exact isIntegral_algebraMap (x := (⟨σL (b i ^ m * c i), _, rfl⟩ : σL.range))
  have hHmem : H ∈ Subring.closure (Set.range σL ∪ z '' ↑s) :=
    Subring.sum_mem _ fun i hi => Subring.mul_mem _
      (Subring.subset_closure (Or.inl ⟨_, rfl⟩))
      (Subring.subset_closure (Or.inr ⟨i, hi, rfl⟩))
  have hG' : ε (∑ i ∈ s, σ (a i) * e i) ≠ 0 := (map_ne_zero_iff ε hεinj).mpr hG
  have hH0 : H ≠ 0 := by
    rw [hH]; rw [hsum]
    exact div_ne_zero (mul_ne_zero hB hG') he0
  obtain ⟨α, hα0, t, ht, hαt⟩ := exists_range_mul_of_isIntegral σL s z hz H hH0 hHmem
  refine ⟨α, fun h => hα0 (by simp [hσL, h]), ?_⟩
  intro y hy hGy hunit
  set ιy := algebraMap (X.presheaf.stalk y) X.functionField with hιy
  obtain ⟨u, hu⟩ := (hy i₀ hi₀).1
  have hε0 : ε (e i₀) = ιy ↑u := by rw [hεgerm y, ← hu]
  have hu' : ιy ↑u * ιy ↑u⁻¹ = 1 := by rw [← map_mul]; simp
  have hinv : ιy ↑u⁻¹ = (ε (e i₀))⁻¹ := by
    rw [hε0]; exact eq_inv_of_mul_eq_one_right hu'
  have hrng : Subring.closure (Set.range σL ∪ z '' ↑s) ≤ ιy.range := by
    rw [Subring.closure_le]
    rintro _ (⟨a', rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨X.presheaf.germ ⊤ y trivial (σ a'), (hεgerm y (σ a')).symm⟩
    · refine ⟨X.presheaf.germ ⊤ y trivial (σ (b i)) *
        (X.presheaf.germ ⊤ y trivial (e i) * ↑u⁻¹), ?_⟩
      show ιy _ = σL (b i) * (ε (e i) / ε (e i₀))
      rw [map_mul, map_mul, hinv, ← hεgerm y (σ (b i)), ← hεgerm y (e i), div_eq_mul_inv]
      rfl
  obtain ⟨tY, htY⟩ := hrng ht
  have hsplit : ιy (X.presheaf.germ ⊤ y trivial (σ α)) =
      ιy (X.presheaf.germ ⊤ y trivial (σ B) *
        X.presheaf.germ ⊤ y trivial (∑ i ∈ s, σ (a i) * e i) * ↑u⁻¹ * tY) := by
    rw [← hεgerm]
    have : ε (σ α) = σL α := rfl
    rw [this, hαt, hH, hsum, ← htY]
    simp only [map_mul]
    rw [hinv, ← hεgerm y (σ B), ← hεgerm y (∑ i ∈ s, σ (a i) * e i)]
    have : σL B = ε (σ B) := rfl
    rw [this]; ring
  have := hιinj y hsplit
  rw [this] at hunit
  apply hGy
  have h2 : X.presheaf.germ ⊤ y trivial (σ B) *
        X.presheaf.germ ⊤ y trivial (∑ i ∈ s, σ (a i) * e i) * ↑u⁻¹ * tY =
      X.presheaf.germ ⊤ y trivial (∑ i ∈ s, σ (a i) * e i) *
        (X.presheaf.germ ⊤ y trivial (σ B) * ↑u⁻¹ * tY) := by ring
  rw [h2] at hunit
  exact isUnit_of_mul_isUnit_left hunit

lemma exists_sub_of_grothendieck {M : Type*} [AddCommMonoid M]
    (x : Algebra.GrothendieckAddGroup M) :
    ∃ a b : M, x = Algebra.GrothendieckAddGroup.of a - Algebra.GrothendieckAddGroup.of b := by
  induction x using AddLocalization.induction_on with
  | _ y =>
    refine ⟨y.1, (y.2 : M), ?_⟩
    have h : (Algebra.GrothendieckAddGroup.of y.1 -
        Algebra.GrothendieckAddGroup.of (y.2 : M) : Algebra.GrothendieckAddGroup M) =
        AddLocalization.mk y.1 (0 : (⊤ : AddSubmonoid M)) -
          AddLocalization.mk (y.2 : M) (0 : (⊤ : AddSubmonoid M)) := rfl
    rw [h, Algebra.GrothendieckAddGroup.mk_sub_mk]
    simp

lemma exists_add_eq_of_of_eq {M : Type*} [AddCommMonoid M] {x y : M}
    (h : Algebra.GrothendieckAddGroup.of x = Algebra.GrothendieckAddGroup.of y) :
    ∃ t : M, x + t = y + t := by
  have : AddLocalization.mk x (0 : (⊤ : AddSubmonoid M)) = AddLocalization.mk y 0 := h
  rw [AddLocalization.mk_eq_mk_iff, AddLocalization.r_iff_exists] at this
  obtain ⟨c, hc⟩ := this
  refine ⟨c, ?_⟩
  simpa [add_comm, add_left_comm] using hc

lemma exists_relation_of_nsmul_mem_range {P Q : Type*} [AddCommMonoid P] [AddCommMonoid Q]
    (θ : P →+ Q) {q q' : Q} {n : ℕ}
    (h : n • (Algebra.GrothendieckAddGroup.of q - Algebra.GrothendieckAddGroup.of q') ∈
      (Algebra.GrothendieckAddGroup.lift
        ((Algebra.GrothendieckAddGroup.of (M := Q)).comp θ)).range) :
    ∃ (a b : P) (t : Q), n • q + θ b + t = n • q' + θ a + t := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨a, b, rfl⟩ := exists_sub_of_grothendieck v
  have hl : ∀ p : P, Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := Q)).comp θ)
      (Algebra.GrothendieckAddGroup.of p) = Algebra.GrothendieckAddGroup.of (θ p) := by
    intro p
    have h1 := (Algebra.GrothendieckAddGroup.lift (M := P)
      (G := Algebra.GrothendieckAddGroup Q)).symm_apply_apply
      ((Algebra.GrothendieckAddGroup.of (M := Q)).comp θ)
    rw [Algebra.GrothendieckAddGroup.lift_symm_apply] at h1
    exact DFunLike.congr_fun h1 p
  rw [map_sub, hl, hl] at hv
  obtain ⟨t, ht⟩ := exists_add_eq_of_of_eq (M := Q) (x := n • q + θ b) (y := n • q' + θ a) (by
    simp only [map_add, map_nsmul]
    rw [← sub_eq_zero] at hv ⊢
    rw [smul_sub] at hv
    have : (n • Algebra.GrothendieckAddGroup.of q + Algebra.GrothendieckAddGroup.of (θ b)) -
      (n • Algebra.GrothendieckAddGroup.of q' + Algebra.GrothendieckAddGroup.of (θ a)) =
      -(Algebra.GrothendieckAddGroup.of (θ a) - Algebra.GrothendieckAddGroup.of (θ b) -
      (n • Algebra.GrothendieckAddGroup.of q - n • Algebra.GrothendieckAddGroup.of q')) := by abel
    rw [this, hv, neg_zero])
  exact ⟨a, b, t, ht⟩


lemma isUnit_germ_of_mem_range_torus {k : Type u} [Field k] {Q : Type u} [AddCommMonoid Q]
    (p : Spec (.of (AddMonoidAlgebra k Q)))
    (hp : p ∈ Set.range (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
      (Algebra.GrothendieckAddGroup.of (M := Q))))).base) (q : Q) :
    IsUnit ((Spec (.of (AddMonoidAlgebra k Q))).presheaf.germ ⊤ p trivial
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv (AddMonoidAlgebra.of' k Q q))) := by
  rw [← Scheme.mem_basicOpen (Spec (.of (AddMonoidAlgebra k Q))) (U := ⊤) _ p trivial,
    basicOpen_eq_of_affine]
  obtain ⟨p', rfl⟩ := hp
  change (PrimeSpectrum.comap (AddMonoidAlgebra.mapDomainRingHom k
    (Algebra.GrothendieckAddGroup.of (M := Q))) p') ∈
      PrimeSpectrum.basicOpen (AddMonoidAlgebra.of' k Q q)
  rw [PrimeSpectrum.mem_basicOpen]
  intro h
  have hu : IsUnit (AddMonoidAlgebra.mapDomainRingHom k
    (Algebra.GrothendieckAddGroup.of (M := Q)) (AddMonoidAlgebra.of' k Q q)) := by
    rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.of'_apply,
      AddMonoidAlgebra.mapDomain_single]
    refine IsUnit.of_mul_eq_one (AddMonoidAlgebra.single
      (-(Algebra.GrothendieckAddGroup.of q : Algebra.GrothendieckAddGroup Q)) 1) ?_
    rw [AddMonoidAlgebra.single_mul_single]
    simp
    rfl
  exact p'.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h hu)

lemma isUnit_germ_appTop_of_mem_range_torus {k : Type u} [Field k] {Q : Type u}
    [AddCommMonoid Q] {X : Scheme.{u}} (ρ : X ⟶ Spec (.of (AddMonoidAlgebra k Q))) (y : X)
    (hy : ρ y ∈ Set.range (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
      (Algebra.GrothendieckAddGroup.of (M := Q))))).base) (q : Q) :
    IsUnit (X.presheaf.germ ⊤ y trivial
      (ρ.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
        (AddMonoidAlgebra.of' k Q q)))) := by
  have h := Scheme.Hom.germ_stalkMap_apply ρ ⊤ y trivial
    ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv (AddMonoidAlgebra.of' k Q q))
  have hu := (isUnit_germ_of_mem_range_torus (ρ y) hy q).map (ρ.stalkMap y).hom
  exact h ▸ hu






lemma appTop_spec_map_inv {R S : CommRingCat} (f : R ⟶ S) (x : R) :
    (Spec.map f).appTop ((Scheme.ΓSpecIso R).inv x) = (Scheme.ΓSpecIso S).inv (f x) :=
  (congrArg (fun φ => φ.hom x) (Scheme.ΓSpecIso_inv_naturality f)).symm




lemma germ_appLE {X Y : Scheme.{u}} (G : X ⟶ Y) (U : Y.Opens) (V : X.Opens)
    (e : V ≤ G ⁻¹ᵁ U) (y : X) (hy : y ∈ V) (hGy : G y ∈ U) (s : Γ(Y, U)) :
    X.presheaf.germ V y hy (G.appLE U V e s) =
      G.stalkMap y (Y.presheaf.germ U (G y) hGy s) := by
  rw [Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.appLE]
  simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  rw [TopCat.Presheaf.germ_res_apply]

lemma isUnit_germ_appTop_map {X Y : Scheme.{u}} (G : X ⟶ Y) (y : X) (E : Γ(Y, ⊤)) :
    IsUnit (X.presheaf.germ ⊤ y trivial (G.appTop E)) ↔
      IsUnit (Y.presheaf.germ ⊤ (G y) trivial E) := by
  have h := Scheme.Hom.germ_stalkMap_apply G ⊤ y trivial E
  constructor
  · intro hu
    have hu' : IsUnit ((G.stalkMap y).hom (Y.presheaf.germ ⊤ (G y) trivial E)) := by
      rw [h]; exact hu
    exact isUnit_of_map_unit (G.stalkMap y).hom _ hu'
  · intro hu
    exact h ▸ hu.map (G.stalkMap y).hom

lemma not_isUnit_germ_zero (X : Scheme.{u}) (y : X) :
    ¬ IsUnit (X.presheaf.germ ⊤ y trivial (0 : Γ(X, ⊤))) := by
  rw [map_zero]
  exact not_isUnit_zero

lemma isUnit_of_isUnit_stalkMap {X Y : Scheme.{u}} (G : X ⟶ Y) (x : X)
    (a : Y.presheaf.stalk (G x)) (h : IsUnit ((G.stalkMap x).hom a)) : IsUnit a :=
  isUnit_of_map_unit (G.stalkMap x).hom a h

/-- The ring homomorphism pulling back sections of `B` over `V'` to the open subscheme `U₁`. -/
noncomputable def sectionPullback {Y B : Scheme.{u}} (F : Y ⟶ B) (U₁ : Y.Opens)
    (V' : B.Opens) (hU : U₁ ≤ F ⁻¹ᵁ V') : Γ(B, V') →+* Γ(U₁.toScheme, ⊤) :=
  ((U₁.ι ≫ F).appLE V' ⊤ (fun x _ => hU x.2)).hom

/-- The sum `∑ (F^* s_i) χ_i` as a section of `Y` over `U₁`. -/
noncomputable def sumSection {Y B : Scheme.{u}} (F : Y ⟶ B) (U₁ : Y.Opens)
    (V' : B.Opens) (hU : U₁ ≤ F ⁻¹ᵁ V') {ι : Type*} (S : Finset ι) (s : ι → Γ(B, V'))
    (E : ι → Γ(Y, ⊤)) : Γ(Y, U₁) :=
  ∑ i ∈ S, F.appLE V' U₁ hU (s i) * Y.presheaf.map (homOfLE (le_top : U₁ ≤ ⊤)).op (E i)




lemma lft_of_smooth {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] : LocallyOfFiniteType f :=
  inferInstance



lemma mem_finset_inf_opens {X : Type*} [TopologicalSpace X] {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (U : ι → TopologicalSpace.Opens X) (b : X) (h : ∀ i, b ∈ U i) :
    b ∈ S.inf U := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.inf_insert]
    exact ⟨h a, ih⟩

end Helpers_lem_tzn1_or_base_type_zero_locus
