module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_submanifold_derivations_lift_chart_lift`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_submanifold_derivations_lift_chart_lift` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_submanifold_derivations_lift_chart_lift

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite




noncomputable section



/-- The linear combination `∑ a_κ D_κ` of derivations of `𝒪_X` with coefficients global sections
of `𝒪_X`. -/
def lincomb {X S : Scheme.{u}} (g : X ⟶ S) {κ : Type*} [Fintype κ] (a : κ → Γ(X, ⊤))
    (D : κ → (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c) :
    (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c where
  d {Y} := AddMonoidHom.mk' (fun s => ∑ k, (X.presheaf.map (homOfLE le_top : Y.unop ⟶ ⊤).op (a k)) •
      (D k).d (X := Y) s) (fun s t => by
    simp [smul_add, Finset.sum_add_distrib])
  d_mul {Y} s t := by
    simp only [AddMonoidHom.mk'_apply]
    simp only [PresheafOfModulesOfCommRing.Derivation.d_mul, smul_add, Finset.sum_add_distrib,
      Finset.smul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ => smul_comm _ _ _
  d_map {Y Y'} h s := by
    simp only [AddMonoidHom.mk'_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h3 : X.presheaf.map h (X.presheaf.map (homOfLE le_top : Y.unop ⟶ ⊤).op (a k)) =
       X.presheaf.map (homOfLE le_top : Y'.unop ⟶ ⊤).op (a k) := by
      rw [← CommRingCat.comp_apply, ← X.presheaf.map_comp]; rfl
    rw [(D k).d_map h s]
    erw [PresheafOfModules.map_smul (PresheafOfModulesOfCommRing.unit X.presheaf)]
    exact congrArg (fun r => r • _) h3.symm
  d_app {Y} t := by
    simp only [AddMonoidHom.mk'_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [(D k).d_app t, smul_zero]

/-- A derivation of `𝒪_X`, viewed as a map on the rings of sections. -/
def dR {X S : Scheme.{u}} {g : X ⟶ S}
    (D : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c) (Y : (X.Opens)ᵒᵖ)
    (s : X.presheaf.obj Y) : X.presheaf.obj Y :=
  D.d (X := Y) s

theorem der_mul {X S : Scheme.{u}} {g : X ⟶ S}
    (D : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c) {Y : (X.Opens)ᵒᵖ}
    (a b : X.presheaf.obj Y) :
    dR D Y (a * b) = a * dR D Y b + b * dR D Y a :=
  D.d_mul a b

theorem lincomb_d {X S : Scheme.{u}} (g : X ⟶ S) {κ : Type*} [Fintype κ]
    (a : κ → Γ(X, ⊤))
    (D : κ → (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c)
    (Y : X.Opens) (s : X.presheaf.obj (op Y)) :
    dR (lincomb g a D) (op Y) s =
      ∑ k, X.presheaf.map (homOfLE le_top : Y ⟶ ⊤).op (a k) * dR (D k) (op Y) s := rfl

theorem res_top {X : Scheme.{u}} (a : Γ(X, ⊤)) :
    X.presheaf.map (homOfLE le_top : (⊤ : X.Opens) ⟶ ⊤).op a = a := by
  have : (homOfLE le_top : (⊤ : X.Opens) ⟶ ⊤).op = 𝟙 _ := rfl
  rw [this]
  erw [X.presheaf.map_id]
  rfl

theorem lincomb_d_top {X S : Scheme.{u}} (g : X ⟶ S) {κ : Type*} [Fintype κ]
    (a : κ → Γ(X, ⊤))
    (D : κ → (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c)
    (s : Γ(X, ⊤)) :
    dR (lincomb g a D) (op ⊤) s = ∑ k, a k * dR (D k) (op ⊤) s := by
  rw [lincomb_d]
  exact Finset.sum_congr rfl fun k _ => by rw [res_top]


/-- A combination of restrictions of derivations preserving `I ↦ I'` maps `I|_{U₀}` into
`I'|_{U₀}`. -/
theorem lincomb_mem {S X : Scheme.{u}} {g : X ⟶ S} {κ : Type*} [Fintype κ]
    (I I' : X.IdealSheafData)
    (D : κ → (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c)
    (hD : ∀ j, ∀ A : X.affineOpens, ∀ y ∈ I.ideal A, dR (D j) (op A.1) y ∈ I'.ideal A)
    (U₀ : X.Opens)
    (R : κ → (PresheafOfModulesOfCommRing.unit U₀.toScheme.presheaf).Derivation (U₀.ι ≫ g).c)
    (hR : ∀ (j : κ) (V : U₀.toScheme.Opens) (s : Γ(U₀.toScheme, V)),
      dR (R j) (op V) s =
        (U₀.ι.appIso V).hom (dR (D j) (op (U₀.ι ''ᵁ V)) ((U₀.ι.appIso V).inv s)))
    (a : κ → Γ(U₀.toScheme, ⊤)) (V : U₀.toScheme.affineOpens) (s : Γ(U₀.toScheme, V.1))
    (hs : s ∈ (I.comap U₀.ι).ideal V) :
    dR (lincomb (U₀.ι ≫ g) a R) (op V.1) s ∈ (I'.comap U₀.ι).ideal V := by
  have hA : IsAffineOpen (U₀.ι ''ᵁ V.1) := V.2.image_of_isOpenImmersion _
  have key : ∀ t : Γ(X, U₀.ι ''ᵁ V.1), t ∈ I'.ideal ⟨U₀.ι ''ᵁ V.1, hA⟩ →
      (U₀.ι.appIso V.1).hom t ∈ (I'.comap U₀.ι).ideal V := by
    intro t ht
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Ideal.mem_comap]
    erw [Iso.hom_inv_id_apply]
    exact ht
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Ideal.mem_comap] at hs
  rw [lincomb_d]
  refine Ideal.sum_mem _ fun j _ => ?_
  rw [hR]
  exact Ideal.mul_mem_left _ _ (key _ (hD j ⟨U₀.ι ''ᵁ V.1, hA⟩ _ hs))





theorem appLE_top_eq {S : Scheme.{u}} (V : S.Opens) (y : Γ(S, V)) (h : ⊤ ≤ V.ι ⁻¹ᵁ V) :
    V.ι.appLE V ⊤ h y = V.topIso.inv y := by
  rw [Scheme.Opens.topIso_inv]
  simp only [Scheme.Hom.appLE, Scheme.Opens.ι_app, CommRingCat.comp_apply,
    Scheme.Opens.toScheme_presheaf_map]
  erw [← S.presheaf.map_comp]
  rfl

theorem appLE_top_top {X Y : Scheme.{u}} (p : X ⟶ Y) (h : ⊤ ≤ p ⁻¹ᵁ ⊤) (x) :
    p.appLE ⊤ ⊤ h x = p.appTop x := by
  have : (homOfLE h).op = 𝟙 _ := rfl
  simp only [Scheme.Hom.appLE, CommRingCat.comp_apply, this]
  erw [X.presheaf.map_id]
  rfl

theorem le_pre_top {A B : Scheme.{u}} (p : A ⟶ B) : (⊤ : A.Opens) ≤ p ⁻¹ᵁ ⊤ :=
  fun _ _ => trivial

theorem restrict_topIso {X Y : Scheme.{u}} (g : Y ⟶ X) (U' : X.Opens) (a : Γ(X, U')) :
    (g ∣_ U').appTop (U'.topIso.inv a) = (g ⁻¹ᵁ U').topIso.inv (g.app U' a) := by
  have e : (g ∣_ U') ≫ U'.ι = (g ⁻¹ᵁ U').ι ≫ g := morphismRestrict_ι g U'
  have hU : (⊤ : (g ⁻¹ᵁ U').toScheme.Opens) ≤ (g ∣_ U') ⁻¹ᵁ ⊤ := le_pre_top _
  have hU2 : (⊤ : U'.toScheme.Opens) ≤ U'.ι ⁻¹ᵁ U' := by simp
  have hP2 : (⊤ : (g ⁻¹ᵁ U').toScheme.Opens) ≤ (g ⁻¹ᵁ U').ι ⁻¹ᵁ (g ⁻¹ᵁ U') := by simp
  have h1 := Scheme.Hom.appLE_comp_appLE (g ∣_ U') U'.ι U' ⊤ ⊤ hU2 hU
  have h2 := Scheme.Hom.appLE_comp_appLE (g ⁻¹ᵁ U').ι g U' (g ⁻¹ᵁ U') ⊤ le_rfl hP2
  have hc : ∀ (m m' : (g ⁻¹ᵁ U').toScheme ⟶ X) (hm : m = m') (h : ⊤ ≤ m ⁻¹ᵁ U')
      (h' : ⊤ ≤ m' ⁻¹ᵁ U'), Scheme.Hom.appLE m U' ⊤ h = Scheme.Hom.appLE m' U' ⊤ h' := by
    intro m m' hm; subst hm; intros; rfl
  have h3 := hc _ _ e (by simp) (by simp)
  have eL : (g ∣_ U').appTop (U'.topIso.inv a) =
      (g ∣_ U').appLE ⊤ ⊤ hU (U'.ι.appLE U' ⊤ hU2 a) := by
    rw [appLE_top_top, appLE_top_eq]
  have eR : (g ⁻¹ᵁ U').topIso.inv (g.app U' a) =
      (g ⁻¹ᵁ U').ι.appLE (g ⁻¹ᵁ U') ⊤ hP2 (g.appLE U' (g ⁻¹ᵁ U') le_rfl a) := by
    rw [appLE_top_eq, Scheme.Hom.app_eq_appLE]
  rw [eL, eR]
  have k1 := congrArg (fun F => F.hom a) h1
  have k2 := congrArg (fun F => F.hom a) h2
  have k3 := congrArg (fun F => F.hom a) h3
  simp only [CommRingCat.comp_apply] at k1 k2 k3
  exact k1.trans (k3.trans k2.symm)

theorem restrict_appTop {X Y : Scheme.{u}} (g : Y ⟶ X) (U' : X.Opens) (w : Γ(X, ⊤)) :
    (g ⁻¹ᵁ U').ι.appTop (g.appTop w) = (g ∣_ U').appTop (U'.ι.appTop w) := by
  have e : (g ∣_ U') ≫ U'.ι = (g ⁻¹ᵁ U').ι ≫ g := morphismRestrict_ι g U'
  have := congrArg (fun m => (Scheme.Hom.appTop m) w) e
  simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] using this.symm

theorem final_conv {X Y S : Scheme.{u}} (g : Y ⟶ X) (U' : X.Opens)
    {gP : (g ⁻¹ᵁ U').toScheme ⟶ S}
    (δbar : (PresheafOfModulesOfCommRing.unit (g ⁻¹ᵁ U').toScheme.presheaf).Derivation gP.c)
    {gU : U'.toScheme ⟶ S}
    (δ : (PresheafOfModulesOfCommRing.unit U'.toScheme.presheaf).Derivation gU.c)
    (h : ∀ a : Γ(U'.toScheme, ⊤), dR δbar (op ⊤) ((g ∣_ U').appTop a) =
      (g ∣_ U').appTop (dR δ (op ⊤) a)) (a : Γ(X, U')) :
    δbar.d (X := op ⊤) ((g ⁻¹ᵁ U').topIso.inv (g.app U' a)) =
      (g ⁻¹ᵁ U').topIso.inv (g.app U' (U'.topIso.hom (δ.d (X := op ⊤) (U'.topIso.inv a)))) := by
  have e1 := restrict_topIso g U' a
  have e2 := restrict_topIso g U' (U'.topIso.hom (δ.d (X := op ⊤) (U'.topIso.inv a)))
  have e3 : U'.topIso.inv (U'.topIso.hom (δ.d (X := op ⊤) (U'.topIso.inv a))) =
      δ.d (X := op ⊤) (U'.topIso.inv a) := Iso.hom_inv_id_apply _ _
  rw [← e1, ← e2]
  exact (h _).trans (congrArg (fun z => (g ∣_ U').appTop z) e3.symm)

/-- Lifting the coefficients of an expansion along the surjection of global sections of a closed
immersion into an affine scheme. -/
theorem lift_coeffs {U P T : Scheme.{u}} (ρ : P ⟶ U) [IsAffine U] [IsClosedImmersion ρ]
    {gU : U ⟶ T} {gP : P ⟶ T} {κ : Type*} [Fintype κ]
    (DU : κ → (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation gU.c)
    (DP : κ → (PresheafOfModulesOfCommRing.unit P.presheaf).Derivation gP.c)
    (hcompat : ∀ (j : κ) (a : Γ(U, ⊤)),
      dR (DP j) (op ⊤) (ρ.appTop a) = ρ.appTop (dR (DU j) (op ⊤) a))
    (δbar : (PresheafOfModulesOfCommRing.unit P.presheaf).Derivation gP.c) (b : κ → Γ(P, ⊤))
    (hexp : ∀ s : Γ(P, ⊤), dR δbar (op ⊤) s = ∑ j, b j * dR (DP j) (op ⊤) s) :
    ∃ bt : κ → Γ(U, ⊤), (∀ j, ρ.appTop (bt j) = b j) ∧ ∀ a : Γ(U, ⊤),
      dR δbar (op ⊤) (ρ.appTop a) = ρ.appTop (dR (lincomb gU bt DU) (op ⊤) a) := by
  have hsurj : Function.Surjective (ρ.appTop).hom :=
    Scheme.Hom.app_surjective ρ ⊤ (isAffineOpen_top U)
  choose bt hbt using fun j => hsurj (b j)
  refine ⟨bt, hbt, fun a => ?_⟩
  rw [hexp, lincomb_d_top, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, hbt, hcompat]


theorem finite_addMonoidHom {G : Type*} [AddCommGroup G] [AddGroup.FG G] (k : Type*)
    [Field k] : Module.Finite k (G →+ k) := by
  obtain ⟨S, hS, hfin⟩ := AddGroup.fg_iff.1 ‹AddGroup.FG G›
  haveI := hfin.fintype
  let L : (G →+ k) →ₗ[k] (S → k) :=
    { toFun := fun φ s => φ s
      map_add' := fun φ ψ => by ext s; rfl
      map_smul' := fun c φ => by ext s; rfl }
  have hL : Function.Injective L := by
    intro φ ψ h
    have hle : AddSubgroup.closure S ≤ AddMonoidHom.eqLocus φ ψ :=
      (AddSubgroup.closure_le _).2 fun s hs => congrFun h ⟨s, hs⟩
    ext x
    exact hle (by rw [hS]; trivial)
  exact Module.Finite.of_injective L hL








theorem comp3_appTop {X Y Z T : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ T)
    (y : Γ(T, ⊤)) : (a ≫ b ≫ c).appTop y = a.appTop (b.appTop (c.appTop y)) := by
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

theorem proj_compat {Y X M T : Scheme.{u}} {ι₁ ι₂ : Type u} (e : Y ⟶ X)
    (ψH : Y ⟶ 𝔸(ι₁; M)) (ψ : X ⟶ 𝔸(ι₂; M))
    (h : ψH ≫ (𝔸(ι₁; M) ↘ M) = e ≫ ψ ≫ (𝔸(ι₂; M) ↘ M)) (q : M ⟶ T) (y : Γ(T, ⊤)) :
    (ψH ≫ (𝔸(ι₁; M) ↘ M) ≫ q).appTop y = e.appTop ((ψ ≫ (𝔸(ι₂; M) ↘ M) ≫ q).appTop y) := by
  rw [← Category.assoc, h]
  simp only [Category.assoc]
  exact comp3_appTop e ψ _ y

theorem const_compat {Y X B' B'' : Scheme.{u}} (e : Y ⟶ X) (p : Y ⟶ B') (p' : X ⟶ B')
    (h : e ≫ p' = p) (s : B' ⟶ B'') (y : Γ(B'', ⊤)) :
    (p ≫ s).appTop y = e.appTop ((p' ≫ s).appTop y) := by
  rw [← h]
  simp only [Category.assoc]
  exact comp3_appTop e p' s y

/-- The index of the coordinate `z_{n+l}`. -/
def shiftIdx {m n : ℕ} (hn : n ≤ m) (l : Fin (m - n)) : Fin m :=
  Fin.cast (Nat.add_sub_cancel' hn) (Fin.natAdd n l)

theorem shiftIdx_val {m n : ℕ} (hn : n ≤ m) (l : Fin (m - n)) :
    (shiftIdx hn l).val = n + l.val := by
  simp [shiftIdx]

set_option maxHeartbeats 6400000 in


end

end Helpers_lem_tzn1_submanifold_derivations_lift_chart_lift
