module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_log_derivations_chart_base_change`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_log_derivations_chart_base_change` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_log_derivations_chart_base_change

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open KaehlerDifferential





section Algebra

/-- The ring homomorphism `t ↦ β t + E t ε` into the dual numbers over `C`, for a twisted
derivation `E`. -/
def dualHom {T C : Type*} [CommRing T] [CommRing C] (β : T →+* C) (E : T →+ C)
    (hE : ∀ x y, E (x * y) = β x * E y + β y * E x) : T →+* TrivSqZeroExt C C where
  toFun t := TrivSqZeroExt.inl (β t) + TrivSqZeroExt.inr (E t)
  map_one' := by
    have h1 : E 1 = 0 := by
      have := hE 1 1
      simpa using this
    ext <;> simp [h1]
  map_mul' x y := by
    ext
    · simp
    · simp [hE x y, mul_comm, add_comm]
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp [add_add_add_comm]

/-- Twisted derivations out of a pushout of rings are determined by their values on the two legs. -/
theorem eq_of_isPushout {Z X Y P : CommRingCat.{u}} {f : Z ⟶ X} {g : Z ⟶ Y}
    {inl : X ⟶ P} {inr : Y ⟶ P} (hP : IsPushout f g inl inr) {C : Type u} [CommRing C]
    (β : P →+* C) (E E' : P →+ C)
    (hE : ∀ x y, E (x * y) = β x * E y + β y * E x)
    (hE' : ∀ x y, E' (x * y) = β x * E' y + β y * E' x)
    (h1 : ∀ x, E (inl x) = E' (inl x)) (h2 : ∀ y, E (inr y) = E' (inr y)) : E = E' := by
  have key : CommRingCat.ofHom (dualHom β E hE) = CommRingCat.ofHom (dualHom β E' hE') := by
    apply hP.hom_ext
    · ext x
      · simp [dualHom]
      · simp [dualHom, h1]
    · ext y
      · simp [dualHom]
      · simp [dualHom, h2]
  ext t
  have := congrArg (fun φ => (φ.hom t).snd) key
  simpa [dualHom] using this

/-- A derivation of one leg of a pushout of rings, killing the base, extends to the pushout so
that it kills the other leg. -/
theorem exists_derivation_of_isPushout {Z X Y P : CommRingCat.{u}} {f : Z ⟶ X} {g : Z ⟶ Y}
    {inl : X ⟶ P} {inr : Y ⟶ P} (hP : IsPushout f g inl inr)
    (δ : Derivation ℤ Y Y) (hδ : ∀ z, δ (g z) = 0) :
    ∃ θ : Derivation ℤ P P, (∀ x, θ (inl x) = 0) ∧ ∀ y, θ (inr y) = inr (δ y) := by
  let h1 : X ⟶ CommRingCat.of (TrivSqZeroExt P P) :=
    CommRingCat.ofHom ((TrivSqZeroExt.inlHom P P).comp inl.hom)
  let k : Y ⟶ CommRingCat.of (TrivSqZeroExt P P) :=
    CommRingCat.ofHom (dualHom inr.hom (inr.hom.toAddMonoidHom.comp δ.toLinearMap.toAddMonoidHom)
      (fun a b => by simp [δ.leibniz, mul_comm, add_comm]))
  have w : f ≫ h1 = g ≫ k := by
    ext z
    · simp [h1, k, dualHom]
      have := congrArg (fun φ => φ.hom z) hP.w
      simpa using this
    · simp [h1, k, dualHom, hδ]
  let ψ := hP.desc h1 k w
  have hfst : ψ ≫ CommRingCat.ofHom (TrivSqZeroExt.fstHom ℤ P P).toRingHom = 𝟙 P := by
    apply hP.hom_ext
    · ext x; simp [ψ, h1]
    · ext y; simp [ψ, k, dualHom]
  have hψ : ∀ t, (ψ t).fst = t := fun t => by
    have := congrArg (fun φ => φ.hom t) hfst
    simpa using this
  have hinl : ∀ x, ψ (inl x) = TrivSqZeroExt.inl (inl x) := fun x =>
    congrArg (fun φ => φ.hom x) (hP.inl_desc h1 k w)
  have hinr : ∀ y, ψ (inr y) = TrivSqZeroExt.inl (inr y) + TrivSqZeroExt.inr (inr (δ y)) :=
    fun y => congrArg (fun φ => φ.hom y) (hP.inr_desc h1 k w)
  refine ⟨Derivation.mk' (AddMonoidHom.toIntLinearMap
    { toFun := fun t => (ψ t).snd
      map_zero' := by simp
      map_add' := fun a b => by simp }) (fun a b => ?_), fun x => ?_, fun y => ?_⟩
  · show (ψ (a * b)).snd = a • (ψ b).snd + b • (ψ a).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, hψ, hψ]
    simp [smul_eq_mul, mul_comm]
  · simp [hinl]
  · simp [hinr]


/-- Along an étale ring map `α : A → B`, every `ℤ`-derivation of `A` extends to `B`. -/
theorem exists_derivation_of_etale {A B : Type*} [CommRing A] [CommRing B] (α : A →+* B)
    (hα : α.Etale) (θ : Derivation ℤ A A) :
    ∃ D : Derivation ℤ B B, ∀ a, D (α a) = α (θ a) := by
  letI := α.toAlgebra
  haveI : Algebra.Etale A B := hα
  haveI : Algebra.FormallyEtale A B := inferInstance
  let θ'' : Derivation ℤ A B := (Algebra.linearMap A B).compDer θ
  have hb := KaehlerDifferential.isBaseChange_of_formallyEtale ℤ A B
  let g : Ω[A⁄ℤ] →ₗ[A] B := θ''.liftKaehlerDifferential
  refine ⟨(hb.lift g).compDer (KaehlerDifferential.D ℤ B), fun a => ?_⟩
  have := hb.lift_eq g (KaehlerDifferential.D ℤ A a)
  simp only [KaehlerDifferential.map_D] at this
  show hb.lift g (KaehlerDifferential.D ℤ B (algebraMap A B a)) = _
  rw [this]
  exact Derivation.liftKaehlerDifferential_comp_D θ'' a

/-- Along an étale ring map `α : A → B`, additive maps `B → C` satisfying the Leibniz rule
(twisted by `β : B → C`) are determined by their restriction to `A`. -/
theorem eq_of_etale {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] (α : A →+* B)
    (β : B →+* C)
    (hα : α.Etale) (D₁ D₂ : B →+ C) (h₁ : ∀ x y, D₁ (x * y) = β x * D₁ y + β y * D₁ x)
    (h₂ : ∀ x y, D₂ (x * y) = β x * D₂ y + β y * D₂ x)
    (h : ∀ a, D₁ (α a) = D₂ (α a)) : D₁ = D₂ := by
  letI := α.toAlgebra
  letI := β.toAlgebra
  letI : Algebra A C := (β.comp α).toAlgebra
  haveI : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.Etale A B := hα
  haveI : Algebra.FormallyEtale A B := inferInstance
  obtain ⟨E₁, hE₁⟩ : ∃ E : Derivation ℤ B C, ∀ b, E b = D₁ b :=
    ⟨Derivation.mk' D₁.toIntLinearMap (fun a b => by
      rw [Algebra.smul_def, Algebra.smul_def]; exact h₁ a b), fun _ => rfl⟩
  obtain ⟨E₂, hE₂⟩ : ∃ E : Derivation ℤ B C, ∀ b, E b = D₂ b :=
    ⟨Derivation.mk' D₂.toIntLinearMap (fun a b => by
      rw [Algebra.smul_def, Algebra.smul_def]; exact h₂ a b), fun _ => rfl⟩
  have hb := KaehlerDifferential.isBaseChange_of_formallyEtale ℤ A B
  have key : E₁.liftKaehlerDifferential = E₂.liftKaehlerDifferential := by
    apply hb.algHom_ext
    intro x
    have : ((E₁.liftKaehlerDifferential.restrictScalars A).comp (map ℤ ℤ A B)) =
      ((E₂.liftKaehlerDifferential.restrictScalars A).comp (map ℤ ℤ A B)) := by
      apply Derivation.liftKaehlerDifferential_unique
      ext a
      show E₁.liftKaehlerDifferential (map ℤ ℤ A B (D ℤ A a)) =
        E₂.liftKaehlerDifferential (map ℤ ℤ A B (D ℤ A a))
      rw [KaehlerDifferential.map_D, Derivation.liftKaehlerDifferential_comp_D,
        Derivation.liftKaehlerDifferential_comp_D, hE₁, hE₂]
      exact h a
    exact LinearMap.congr_fun this x
  ext b
  have := LinearMap.congr_fun key (KaehlerDifferential.D ℤ B b)
  rw [Derivation.liftKaehlerDifferential_comp_D, Derivation.liftKaehlerDifferential_comp_D, hE₁,
    hE₂] at this
  exact this

end Algebra

section Scheme

/-- The restriction map of the structure sheaf. -/
abbrev resMap {X : Scheme.{u}} {W W' : X.Opens} (h : W' ≤ W) :
    Γ(X, W) →+* Γ(X, W') :=
  (X.presheaf.map (homOfLE h).op).hom

theorem resMap_comp {X : Scheme.{u}} {W W' W'' : X.Opens} (h : W' ≤ W) (h' : W'' ≤ W')
    (s : Γ(X, W)) : resMap h' (resMap h s) = resMap (h'.trans h) s := by
  simp only [resMap]
  rw [← CommRingCat.comp_apply, ← X.presheaf.map_comp]
  rfl

theorem etale_res {X : Scheme.{u}} {W W' : X.Opens} (hW : IsAffineOpen W)
    (hW' : IsAffineOpen W') (h : W' ≤ W) : (resMap h).Etale := by
  have := HasRingHomProperty.appLE @Etale (𝟙 X) inferInstance ⟨W, hW⟩ ⟨W', hW'⟩
    (by simpa using h)
  convert this using 2
  simp [Scheme.Hom.appLE]
  exact (Category.id_comp _).symm

theorem resMap_appLE {U M : Scheme.{u}} (φ : U ⟶ M) {V : M.Opens} {W W' : U.Opens}
    (h : W ≤ φ ⁻¹ᵁ V) (h' : W' ≤ W) (a : Γ(M, V)) :
    resMap h' (φ.appLE V W h a) = φ.appLE V W' (h'.trans h) a := by
  simp only [resMap]
  rw [← CommRingCat.comp_apply]
  rw [Scheme.Hom.appLE_map]

theorem appLE_resMap {U M : Scheme.{u}} (φ : U ⟶ M) {V V' : M.Opens} {W : U.Opens}
    (h : W ≤ φ ⁻¹ᵁ V') (h' : V' ≤ V) (a : Γ(M, V)) :
    φ.appLE V' W h (resMap h' a) = φ.appLE V W (h.trans (φ.preimage_mono h')) a := by
  simp only [resMap]
  rw [← CommRingCat.comp_apply]
  rw [Scheme.Hom.map_appLE]

theorem exists_affine_nhd (X : Scheme.{u}) {O : X.Opens} {x : X} (hx : x ∈ O) :
    ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧ W ≤ O := by
  obtain ⟨W, hW, hxW, hWO⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens) hx
  exact ⟨W, hW, hxW, hWO⟩

theorem exists_affine_pair {U M : Scheme.{u}} (φ : U ⟶ M) {O : U.Opens} {P : M.Opens}
    {x : U} (hx : x ∈ O) (hxP : φ x ∈ P) :
    ∃ (V : M.Opens) (W : U.Opens), IsAffineOpen V ∧ IsAffineOpen W ∧ x ∈ W ∧ W ≤ O ∧ V ≤ P ∧
      W ≤ φ ⁻¹ᵁ V := by
  obtain ⟨V, hV, hxV, hVP⟩ := exists_affine_nhd M hxP
  obtain ⟨W, hW, hxW, hWO⟩ := exists_affine_nhd U (O := O ⊓ φ ⁻¹ᵁ V) ⟨hx, hxV⟩
  exact ⟨V, W, hV, hW, hxW, hWO.trans inf_le_left, hVP, hWO.trans inf_le_right⟩

/-- Sections of the structure sheaf that agree locally are equal. -/
theorem ext_of_local {X : Scheme.{u}} {W : X.Opens} {s t : Γ(X, W)}
    (h : ∀ x ∈ W, ∃ (W' : X.Opens) (hW' : W' ≤ W), x ∈ W' ∧ resMap hW' s = resMap hW' t) :
    s = t := by
  choose! W' hW' hx hst using h
  refine TopCat.Sheaf.eq_of_locally_eq' X.sheaf (fun x : W => W' x) W
    (fun x => homOfLE (hW' x x.2)) ?_ s t (fun x => hst x x.2)
  intro x hxW
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, hxW⟩, hx x hxW⟩

theorem le_preimage_top {Y X : Scheme.{u}} (f : Y ⟶ X) (W : Y.Opens) :
    W ≤ f ⁻¹ᵁ ⊤ := by simp

section Local

variable {X S Y Z : Scheme.{u}} {g : S ⟶ Z} {iX : X ⟶ Z} {p₁ : Y ⟶ S} {p₂ : Y ⟶ X}

/-- Over an affine open `V ⊆ S`, the ring of sections of `p₁⁻¹ V` is the pushout of `Γ(S, V)`
and `Γ(X, ⊤)` over `Γ(Z, ⊤)`. -/
theorem isPushout_preimage [IsAffine Z] [IsAffine X] (H : IsPullback p₂ p₁ iX g)
    {V : S.Opens} (hV : IsAffineOpen V) :
    IsPushout (iX.appLE ⊤ ⊤ (le_preimage_top iX ⊤)) (g.appLE ⊤ V (le_preimage_top g V))
      (p₂.appLE ⊤ (p₁ ⁻¹ᵁ V) (le_preimage_top p₂ _)) (p₁.appLE V (p₁ ⁻¹ᵁ V) le_rfl) := by
  have hUY : p₁ ⁻¹ᵁ V = p₂ ⁻¹ᵁ ⊤ ⊓ p₁ ⁻¹ᵁ V := by simp
  exact (isIso_pushoutSection_iff H (le_preimage_top g V) (le_preimage_top iX ⊤) hUY).mp
    (isIso_pushoutSection_of_isAffineOpen H (le_preimage_top g V) (le_preimage_top iX ⊤) hUY
      (isAffineOpen_top Z) hV (isAffineOpen_top X))

theorem isAffineOpen_preimage [IsAffine Z] [IsAffine X] (H : IsPullback p₂ p₁ iX g)
    {V : S.Opens} (hV : IsAffineOpen V) : IsAffineOpen (p₁ ⁻¹ᵁ V) := by
  have : IsAffineHom iX := inferInstance
  have : IsAffineHom p₁ := MorphismProperty.of_isPullback (P := @IsAffineHom) H this
  exact IsAffineHom.isAffine_preimage V hV

variable (p₁ p₂)

/-- `D` kills the sections pulled back from `Γ(S, V)`. -/
def IsKill (V : S.Opens) (W : Y.Opens) (h : W ≤ p₁ ⁻¹ᵁ V)
    (D : Derivation ℤ Γ(Y, W) Γ(Y, W)) : Prop :=
  ∀ s : Γ(S, V), D (p₁.appLE V W h s) = 0

/-- `D` is `d₀` on the sections pulled back from `Γ(X, ⊤)`. -/
def IsPi (d₀ : Derivation ℤ Γ(X, ⊤) Γ(X, ⊤)) (W : Y.Opens)
    (D : Derivation ℤ Γ(Y, W) Γ(Y, W)) : Prop :=
  ∀ x : Γ(X, ⊤), D (p₂.appLE ⊤ W (le_preimage_top p₂ W) x) =
    p₂.appLE ⊤ W (le_preimage_top p₂ W) (d₀ x)

/-- `D` is a local extension of `d₀` on `W`. -/
def IsExt (d₀ : Derivation ℤ Γ(X, ⊤) Γ(X, ⊤)) (W : Y.Opens)
    (D : Derivation ℤ Γ(Y, W) Γ(Y, W)) : Prop :=
  (∀ (V : S.Opens) (h : W ≤ p₁ ⁻¹ᵁ V), IsKill p₁ V W h D) ∧ IsPi p₂ d₀ W D

variable {p₁ p₂}

theorem exists_isKill_isPi [IsAffine Z] [IsAffine X] (H : IsPullback p₂ p₁ iX g)
    (d₀ : Derivation ℤ Γ(X, ⊤) Γ(X, ⊤))
    (hd₀ : ∀ z : Γ(Z, ⊤), d₀ (iX.appLE ⊤ ⊤ (le_preimage_top iX ⊤) z) = 0)
    {V : S.Opens} {W : Y.Opens} (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (h : W ≤ p₁ ⁻¹ᵁ V) :
    ∃ D : Derivation ℤ Γ(Y, W) Γ(Y, W), IsKill p₁ V W h D ∧ IsPi p₂ d₀ W D := by
  have hP := (isPushout_preimage H hV).flip
  obtain ⟨θ, hθ1, hθ2⟩ := exists_derivation_of_isPushout hP d₀ hd₀
  obtain ⟨D, hD⟩ := exists_derivation_of_etale (resMap h)
    (etale_res (isAffineOpen_preimage H hV) hW h) θ
  refine ⟨D, fun s => ?_, fun x => ?_⟩
  · have e := resMap_appLE p₁ (le_refl _) h s
    rw [← e, hD, hθ1, map_zero]
  · have e := resMap_appLE p₂ (le_preimage_top p₂ (p₁ ⁻¹ᵁ V)) h x
    rw [← e, hD, hθ2]
    exact resMap_appLE p₂ (le_preimage_top p₂ (p₁ ⁻¹ᵁ V)) h (d₀ x)

/-- Two local extensions, one on `W` and one on a smaller `W'`, are compatible with restriction. -/
theorem isExt_res_apply [IsAffine Z] [IsAffine X] (H : IsPullback p₂ p₁ iX g)
    {d₀ : Derivation ℤ Γ(X, ⊤) Γ(X, ⊤)} {V : S.Opens} {W W' : Y.Opens} (hV : IsAffineOpen V)
    (hW : IsAffineOpen W) (h : W ≤ p₁ ⁻¹ᵁ V) (h' : W' ≤ W)
    {D : Derivation ℤ Γ(Y, W) Γ(Y, W)} {D' : Derivation ℤ Γ(Y, W') Γ(Y, W')}
    (hD : IsKill p₁ V W h D ∧ IsPi p₂ d₀ W D)
    (hD' : IsKill p₁ V W' (h'.trans h) D' ∧ IsPi p₂ d₀ W' D') (s : Γ(Y, W)) :
    resMap h' (D s) = D' (resMap h' s) := by
  have hP := (isPushout_preimage H hV).flip
  have hα := etale_res (isAffineOpen_preimage H hV) hW h
  have key2 := eq_of_isPushout hP ((resMap h').comp (resMap h))
    (((resMap h').toAddMonoidHom.comp D.toLinearMap.toAddMonoidHom).comp
      (resMap h).toAddMonoidHom)
    ((D'.toLinearMap.toAddMonoidHom.comp (resMap h').toAddMonoidHom).comp
      (resMap h).toAddMonoidHom)
    (fun x y => by simp [D.leibniz]) (fun x y => by simp [D'.leibniz])
    (fun y => by
      show resMap h' (D (resMap h (p₁.appLE V (p₁ ⁻¹ᵁ V) le_rfl y))) =
        D' (resMap h' (resMap h (p₁.appLE V (p₁ ⁻¹ᵁ V) le_rfl y)))
      rw [resMap_appLE, hD.1 y, resMap_appLE, hD'.1 y]
      simp)
    (fun x => by
      show resMap h' (D (resMap h (p₂.appLE ⊤ (p₁ ⁻¹ᵁ V) (le_preimage_top p₂ _) x))) =
        D' (resMap h' (resMap h (p₂.appLE ⊤ (p₁ ⁻¹ᵁ V) (le_preimage_top p₂ _) x)))
      rw [resMap_appLE, hD.2 x, resMap_appLE, resMap_appLE, hD'.2 x])
  have key := eq_of_etale (resMap h) (resMap h') hα
    ((resMap h').toAddMonoidHom.comp D.toLinearMap.toAddMonoidHom)
    (D'.toLinearMap.toAddMonoidHom.comp (resMap h').toAddMonoidHom)
    (fun x y => by simp [D.leibniz]) (fun x y => by simp [D'.leibniz])
    (fun t => DFunLike.congr_fun key2 t)
  exact DFunLike.congr_fun key s

/-- Killing the sections over `V` implies killing the sections over a smaller affine open `V'`. -/
theorem isKill_of_le {V V' : S.Opens} {W : Y.Opens} (hV : IsAffineOpen V)
    (hV' : IsAffineOpen V') (hle : V' ≤ V) (h : W ≤ p₁ ⁻¹ᵁ V')
    {D : Derivation ℤ Γ(Y, W) Γ(Y, W)}
    (hD : IsKill p₁ V W (h.trans (p₁.preimage_mono hle)) D) : IsKill p₁ V' W h D := by
  have key := eq_of_etale (resMap hle) (p₁.appLE V' W h).hom (etale_res hV hV' hle)
    (D.toLinearMap.toAddMonoidHom.comp (p₁.appLE V' W h).hom.toAddMonoidHom)
    (0 : Γ(S, V') →+ Γ(Y, W))
    (fun x y => by simp [D.leibniz]) (fun x y => by simp)
    (fun a => by
      show D (p₁.appLE V' W h (resMap hle a)) = 0
      rw [appLE_resMap, hD])
  intro s
  exact DFunLike.congr_fun key s

/-- Local existence of an extension on an affine open lying over an affine open of `S`. -/
theorem exists_isExt [IsAffine Z] [IsAffine X] (H : IsPullback p₂ p₁ iX g)
    (d₀ : Derivation ℤ Γ(X, ⊤) Γ(X, ⊤))
    (hd₀ : ∀ z : Γ(Z, ⊤), d₀ (iX.appLE ⊤ ⊤ (le_preimage_top iX ⊤) z) = 0)
    {V : S.Opens} {W : Y.Opens} (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (h : W ≤ p₁ ⁻¹ᵁ V) : ∃ D : Derivation ℤ Γ(Y, W) Γ(Y, W), IsExt p₁ p₂ d₀ W D := by
  obtain ⟨D, hK, hπ⟩ := exists_isKill_isPi H d₀ hd₀ hV hW h
  refine ⟨D, fun V'' h'' s => ?_, hπ⟩
  apply ext_of_local
  intro y hy
  obtain ⟨V₃, W₃, hV₃, hW₃, hyW₃, hW₃W, hV₃P, hW₃V₃⟩ :=
    exists_affine_pair p₁ (O := W) (P := V ⊓ V'') hy ⟨h hy, h'' hy⟩
  obtain ⟨D₃, hK₃, hπ₃⟩ := exists_isKill_isPi H d₀ hd₀ hV hW₃ (hW₃W.trans h)
  refine ⟨W₃, hW₃W, hyW₃, ?_⟩
  rw [isExt_res_apply H hV hW h hW₃W ⟨hK, hπ⟩ ⟨hK₃, hπ₃⟩, resMap_appLE]
  have e := appLE_resMap p₁ hW₃V₃ (hV₃P.trans inf_le_right) s
  rw [← e, isKill_of_le hV hV₃ (hV₃P.trans inf_le_left) hW₃V₃ hK₃ _]
  simp

theorem isExt_res_apply' [IsAffine Z] [IsAffine X] (H : IsPullback p₂ p₁ iX g)
    {d₀ : Derivation ℤ Γ(X, ⊤) Γ(X, ⊤)} {V : S.Opens} {W W' : Y.Opens} (hV : IsAffineOpen V)
    (hW : IsAffineOpen W) (h : W ≤ p₁ ⁻¹ᵁ V) (h' : W' ≤ W)
    {D : Derivation ℤ Γ(Y, W) Γ(Y, W)} {D' : Derivation ℤ Γ(Y, W') Γ(Y, W')}
    (hD : IsExt p₁ p₂ d₀ W D) (hD' : IsExt p₁ p₂ d₀ W' D') (s : Γ(Y, W)) :
    resMap h' (D s) = D' (resMap h' s) :=
  isExt_res_apply H hV hW h h' ⟨hD.1 V h, hD.2⟩ ⟨hD'.1 V (h'.trans h), hD'.2⟩ s

/-- The two local facts about extensions that the gluing needs. -/
structure LocalData (p₁ : Y ⟶ S) (p₂ : Y ⟶ X) (d₀ : Derivation ℤ Γ(X, ⊤) Γ(X, ⊤)) :
    Prop where
  ex : ∀ {V : S.Opens} {W : Y.Opens}, IsAffineOpen V → IsAffineOpen W → W ≤ p₁ ⁻¹ᵁ V →
    ∃ D : Derivation ℤ Γ(Y, W) Γ(Y, W), IsExt p₁ p₂ d₀ W D
  res : ∀ {V : S.Opens} {W W' : Y.Opens}, IsAffineOpen V → IsAffineOpen W → (h : W ≤ p₁ ⁻¹ᵁ V) →
    (h' : W' ≤ W) → ∀ {D : Derivation ℤ Γ(Y, W) Γ(Y, W)} {D' : Derivation ℤ Γ(Y, W') Γ(Y, W')},
    IsExt p₁ p₂ d₀ W D → IsExt p₁ p₂ d₀ W' D' → ∀ s : Γ(Y, W), resMap h' (D s) = D' (resMap h' s)

theorem localData [IsAffine Z] [IsAffine X] (H : IsPullback p₂ p₁ iX g)
    (d₀ : Derivation ℤ Γ(X, ⊤) Γ(X, ⊤))
    (hd₀ : ∀ z : Γ(Z, ⊤), d₀ (iX.appLE ⊤ ⊤ (le_preimage_top iX ⊤) z) = 0) :
    LocalData p₁ p₂ d₀ :=
  ⟨fun hV hW h => exists_isExt H d₀ hd₀ hV hW h, by
    intro V W W' hV hW h h' D D' hD hD' s
    exact isExt_res_apply' H hV hW h h' hD hD' s⟩

end Local

section Global

variable {X S Y : Scheme.{u}} {p₁ : Y ⟶ S} {p₂ : Y ⟶ X} {d₀ : Derivation ℤ Γ(X, ⊤) Γ(X, ⊤)} (hL : LocalData p₁ p₂ d₀)

/-- `t` is the extension of the section `s ∈ Γ(Y, W)`: on every affine `W' ⊆ W` over an affine
open of `S`, the restriction of `t` is the value of any local extension on the restriction of
`s`. -/
def ExtRel (p₁ : Y ⟶ S) (p₂ : Y ⟶ X) (d₀ : Derivation ℤ Γ(X, ⊤) Γ(X, ⊤))
    (W : Y.Opens) (s t : Γ(Y, W)) : Prop :=
  ∀ (V : S.Opens) (W' : Y.Opens) (_ : IsAffineOpen V) (_ : IsAffineOpen W') (h1 : W' ≤ W)
    (_ : W' ≤ p₁ ⁻¹ᵁ V) (D : Derivation ℤ Γ(Y, W') Γ(Y, W')), IsExt p₁ p₂ d₀ W' D →
      resMap h1 t = D (resMap h1 s)

include hL in
theorem extRel_unique {W : Y.Opens} {s t t' : Γ(Y, W)}
    (h : ExtRel p₁ p₂ d₀ W s t) (h' : ExtRel p₁ p₂ d₀ W s t') : t = t' := by
  apply ext_of_local
  intro y hy
  obtain ⟨V, W', hV, hW', hyW', hW'W, -, hW'V⟩ :=
    exists_affine_pair p₁ (O := W) (P := ⊤) hy trivial
  obtain ⟨D, hD⟩ := hL.ex hV hW' hW'V
  exact ⟨W', hW'W, hyW', by
    rw [h V W' hV hW' hW'W hW'V D hD, h' V W' hV hW' hW'W hW'V D hD]⟩

include hL in
theorem extRel_exists (W : Y.Opens) (s : Γ(Y, W)) :
    ∃ t, ExtRel p₁ p₂ d₀ W s t := by
  have : ∀ x : W, ∃ (V : S.Opens) (W' : Y.Opens), IsAffineOpen V ∧ IsAffineOpen W' ∧
      (x : Y) ∈ W' ∧ W' ≤ W ∧ W' ≤ p₁ ⁻¹ᵁ V := fun x => by
    obtain ⟨V, W', hV, hW', h1, h2, -, h3⟩ :=
      exists_affine_pair p₁ (O := W) (P := ⊤) x.2 trivial
    exact ⟨V, W', hV, hW', h1, h2, h3⟩
  choose V W' hV hW' hx hWW hWV using this
  have hD : ∀ x : W, ∃ D, IsExt p₁ p₂ d₀ (W' x) D := fun x => hL.ex (hV x) (hW' x) (hWV x)
  choose D hD using hD
  let sf : ∀ x : W, Γ(Y, W' x) := fun x => D x (resMap (hWW x) s)
  have hcomp : TopCat.Presheaf.IsCompatible Y.presheaf W' sf := by
    intro x y
    show resMap inf_le_left (sf x) = resMap inf_le_right (sf y)
    apply ext_of_local
    intro z hz
    obtain ⟨V', W'', hV', hW'', hzW'', hW''le, -, hW''V'⟩ :=
      exists_affine_pair p₁ (O := W' x ⊓ W' y) (P := ⊤) hz trivial
    refine ⟨W'', hW''le, hzW'', ?_⟩
    obtain ⟨E, hE⟩ := hL.ex hV' hW'' hW''V'
    rw [resMap_comp, resMap_comp]
    simp only [sf]
    rw [hL.res (hV x) (hW' x) (hWV x) (hW''le.trans inf_le_left) (hD x) hE,
      hL.res (hV y) (hW' y) (hWV y) (hW''le.trans inf_le_right) (hD y) hE, resMap_comp,
      resMap_comp]
  obtain ⟨t, ht'⟩ : ∃ t : Γ(Y, W), ∀ x, resMap (hWW x) t = sf x := by
    obtain ⟨t, ht, -⟩ := TopCat.Sheaf.existsUnique_gluing' Y.sheaf W' W
      (fun x => homOfLE (hWW x)) (fun y hy => TopologicalSpace.Opens.mem_iSup.mpr
        ⟨⟨y, hy⟩, hx ⟨y, hy⟩⟩) sf hcomp
    exact ⟨t, ht⟩
  refine ⟨t, fun V' W'' hV' hW'' h1 h2 D' hD' => ?_⟩
  apply ext_of_local
  intro z hz
  obtain ⟨V₃, W₃, hV₃, hW₃, hzW₃, hW₃le, -, hW₃V₃⟩ :=
    exists_affine_pair p₁ (O := W'' ⊓ W' ⟨z, h1 hz⟩) (P := ⊤) ⟨hz, hx ⟨z, h1 hz⟩⟩ trivial
  refine ⟨W₃, hW₃le.trans inf_le_left, hzW₃, ?_⟩
  obtain ⟨E, hE⟩ := hL.ex hV₃ hW₃ hW₃V₃
  rw [resMap_comp, hL.res hV' hW'' h2 (hW₃le.trans inf_le_left) hD' hE, resMap_comp]
  have : resMap (hW₃le.trans inf_le_left |>.trans h1) t =
      resMap (hW₃le.trans inf_le_right) (resMap (hWW ⟨z, h1 hz⟩) t) := by
    rw [resMap_comp]
  rw [this, ht']
  simp only [sf]
  rw [hL.res (hV ⟨z, h1 hz⟩) (hW' ⟨z, h1 hz⟩) (hWV _) (hW₃le.trans inf_le_right) (hD _) hE,
    resMap_comp]

include hL in
theorem exists_unique_extRel (W : Y.Opens) (s : Γ(Y, W)) :
    ∃! t, ExtRel p₁ p₂ d₀ W s t := by
  obtain ⟨t, ht⟩ := extRel_exists hL W s
  exact ⟨t, ht, fun t' h' => extRel_unique hL h' ht⟩

/-- The extension of `d₀`, at one open. -/
noncomputable def extAt (W : Y.Opens) (s : Γ(Y, W)) : Γ(Y, W) :=
  (exists_unique_extRel hL W s).exists.choose

theorem extRel_extAt (W : Y.Opens) (s : Γ(Y, W)) :
    ExtRel p₁ p₂ d₀ W s (extAt hL W s) :=
  (exists_unique_extRel hL W s).exists.choose_spec

theorem eq_extAt_of_extRel {W : Y.Opens} {s t : Γ(Y, W)}
    (h : ExtRel p₁ p₂ d₀ W s t) : t = extAt hL W s :=
  extRel_unique hL h (extRel_extAt hL W s)

theorem extAt_add (W : Y.Opens) (s₁ s₂ : Γ(Y, W)) :
    extAt hL W (s₁ + s₂) = extAt hL W s₁ + extAt hL W s₂ := by
  symm
  apply eq_extAt_of_extRel
  intro V W' hV hW' h1 h2 D hD
  rw [map_add, map_add, map_add, extRel_extAt hL W s₁ V W' hV hW' h1 h2 D hD,
    extRel_extAt hL W s₂ V W' hV hW' h1 h2 D hD]

theorem extAt_mul (W : Y.Opens) (s₁ s₂ : Γ(Y, W)) :
    extAt hL W (s₁ * s₂) = s₁ * extAt hL W s₂ + s₂ * extAt hL W s₁ := by
  symm
  apply eq_extAt_of_extRel
  intro V W' hV hW' h1 h2 D hD
  rw [map_add, map_mul, map_mul, map_mul, extRel_extAt hL W s₁ V W' hV hW' h1 h2 D hD,
    extRel_extAt hL W s₂ V W' hV hW' h1 h2 D hD, D.leibniz, smul_eq_mul, smul_eq_mul]

theorem extAt_res {W W' : Y.Opens} (h : W' ≤ W) (s : Γ(Y, W)) :
    resMap h (extAt hL W s) = extAt hL W' (resMap h s) := by
  apply eq_extAt_of_extRel
  intro V W'' hV hW'' h1 h2 D hD
  rw [resMap_comp, resMap_comp]
  exact extRel_extAt hL W s V W'' hV hW'' (h1.trans h) h2 D hD

theorem extAt_pi (x : Γ(X, ⊤)) :
    extAt hL (p₂ ⁻¹ᵁ ⊤) (p₂.appLE ⊤ (p₂ ⁻¹ᵁ ⊤) le_rfl x) =
      p₂.appLE ⊤ (p₂ ⁻¹ᵁ ⊤) le_rfl (d₀ x) := by
  symm
  apply eq_extAt_of_extRel
  intro V W' hV hW' h1 h2 D hD
  rw [resMap_appLE, resMap_appLE]
  exact (hD.2 x).symm

theorem extAt_kill (V : S.Opens) (a : Γ(S, V)) :
    extAt hL (p₁ ⁻¹ᵁ V) (p₁.appLE V (p₁ ⁻¹ᵁ V) le_rfl a) = 0 := by
  symm
  apply eq_extAt_of_extRel
  intro V' W' hV' hW' h1 h2 D hD
  rw [resMap_appLE, hD.1 V h1 a, map_zero]

include hL in
theorem exists_derivation_of_localData :
    ∃ D : (PresheafOfModulesOfCommRing.unit Y.presheaf).Derivation p₁.c,
      ∀ x : Γ(X, ⊤), D.d (X := op ⊤) (p₂.appTop x) = p₂.appTop (d₀ x) := by
  refine ⟨{ d := fun {W} => AddMonoidHom.mk' (extAt hL W.unop) (extAt_add hL W.unop)
            d_mul := fun {W} a b => extAt_mul hL W.unop a b
            d_map := fun {W W'} g x => (extAt_res hL (leOfHom g.unop) x).symm
            d_app := fun {W} a => ?_ }, fun x => ?_⟩
  · show extAt hL (p₁ ⁻¹ᵁ W.unop) (p₁.app W.unop a) = 0
    rw [Scheme.Hom.app_eq_appLE]
    exact extAt_kill hL _ a
  · have := extAt_pi hL x
    rw [← Scheme.Hom.app_eq_appLE] at this
    exact this

end Global

end Scheme

end Helpers_lem_tzn1_log_derivations_chart_base_change
