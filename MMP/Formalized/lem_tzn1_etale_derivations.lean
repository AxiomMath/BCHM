module
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import MMP.Attr

/-!
# Derivations extend uniquely along étale morphisms

Let `f : M ⟶ S` be a morphism of schemes and `φ : U ⟶ M` an étale morphism. A derivation of
`𝒪_M` relative to `S` is a family of additive maps `δ : Γ(M, V) → Γ(M, V)`, one for each open
`V ⊆ M`, satisfying the Leibniz rule, commuting with restriction, and killing the sections pulled
back along `f` from `S`. Every such derivation extends uniquely to a derivation `δ_U` of `𝒪_U`
relative to `S`, in the sense that `δ_U (a ∘ φ) = δ a ∘ φ` for every local section `a` of `𝒪_M`.

Locally this is the statement that for an étale ring map `A → B` over a ring `R`, every
`R`-derivation of `A` extends uniquely to an `R`-derivation of `B`. This holds because
`B ⊗_A Ω[A⁄R] ≅ Ω[B⁄R]`. The local extensions glue by uniqueness.

## Main results

* `existsUnique_derivation_extension`: a derivation of `𝒪_M` relative to `S` extends
  uniquely along an étale morphism `U ⟶ M` to a derivation of `𝒪_U` relative to `S`.

## Implementation notes

* A derivation of `𝒪_M` relative to `f : M ⟶ S` is a `PresheafOfModulesOfCommRing.Derivation` of
  the structure presheaf into itself with respect to the ring maps `f.c`, so it vanishes on the
  image of `f.c`. For `S = Spec ℂ`, these are exactly the `ℂ`-derivations of `𝒪_M`, the setting
  of Abramovich–Temkin–Włodarczyk. The statement is proved over an arbitrary base scheme `S`.
* The compatibility `δ_U (a ∘ φ) = δ a ∘ φ` is imposed on sections `a ∈ Γ(M, V)` and their
  pullbacks to `Γ(U, φ ⁻¹ᵁ V)`. Since `δ_U` commutes with restriction, this already
  determines it on every smaller open.
* The proof only uses `ℤ`-derivations of rings of sections. On a pair of affine opens
  `W ⊆ φ ⁻¹ᵁ V` the extension is built from the isomorphism
  `Γ(U, W) ⊗ Ω[Γ(M, V)⁄ℤ] ≅ Ω[Γ(U, W)⁄ℤ]`, which holds because `Γ(M, V) → Γ(U, W)` is étale.
  The same isomorphism shows that two such extensions agree. Different pairs give the same local
  extension, because restriction maps between affine opens are étale, so the local extensions
  glue along the sheaf property of `𝒪_U`.

## References

* D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659
-/

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace MMP.Etale

section Algebra

open KaehlerDifferential

/-- Along an étale ring map `α : A → B`, every `ℤ`-derivation of `A` extends to `B`. -/
private theorem exists_derivation_of_etale {A B : Type*} [CommRing A] [CommRing B] (α : A →+* B)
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
private theorem eq_of_etale {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] (α : A →+* B)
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
  rwa [Derivation.liftKaehlerDifferential_comp_D, Derivation.liftKaehlerDifferential_comp_D, hE₁,
    hE₂] at this

/-- Along an étale ring map `α : A → B`, `ℤ`-derivations of `B` are determined by their
restriction to `A`. -/
private theorem derivation_eq_of_etale {A B : Type*} [CommRing A] [CommRing B] (α : A →+* B)
    (hα : α.Etale) (D₁ D₂ : Derivation ℤ B B) (h : ∀ a, D₁ (α a) = D₂ (α a)) : D₁ = D₂ := by
  have := eq_of_etale α (RingHom.id B) hα D₁.toLinearMap.toAddMonoidHom
    D₂.toLinearMap.toAddMonoidHom (fun x y => by simpa using D₁.leibniz x y)
    (fun x y => by simpa using D₂.leibniz x y) h
  ext b
  exact DFunLike.congr_fun this b

end Algebra

section Scheme

/-- The restriction map of the structure sheaf. -/
private abbrev resMap {X : Scheme.{u}} {W W' : X.Opens} (h : W' ≤ W) :
    Γ(X, W) →+* Γ(X, W') :=
  (X.presheaf.map (homOfLE h).op).hom

private theorem resMap_comp {X : Scheme.{u}} {W W' W'' : X.Opens} (h : W' ≤ W) (h' : W'' ≤ W')
    (s : Γ(X, W)) : resMap h' (resMap h s) = resMap (h'.trans h) s := by
  simp only [resMap]
  rw [← CommRingCat.comp_apply, ← X.presheaf.map_comp]
  rfl

private theorem etale_resMap {X : Scheme.{u}} {W W' : X.Opens} (hW : IsAffineOpen W)
    (hW' : IsAffineOpen W') (h : W' ≤ W) : (resMap h).Etale := by
  have := HasRingHomProperty.appLE @Etale (𝟙 X) inferInstance ⟨W, hW⟩ ⟨W', hW'⟩
    (by simpa using h)
  convert this using 2
  simp [Scheme.Hom.appLE]
  exact (Category.id_comp _).symm

private theorem etale_appLE {U M : Scheme.{u}} (φ : U ⟶ M) [Etale φ] {V : M.Opens}
    {W : U.Opens} (hV : IsAffineOpen V) (hW : IsAffineOpen W) (h : W ≤ φ ⁻¹ᵁ V) :
    (φ.appLE V W h).hom.Etale :=
  HasRingHomProperty.appLE @Etale φ inferInstance ⟨V, hV⟩ ⟨W, hW⟩ h

private theorem resMap_appLE {U M : Scheme.{u}} (φ : U ⟶ M) {V : M.Opens} {W W' : U.Opens}
    (h : W ≤ φ ⁻¹ᵁ V) (h' : W' ≤ W) (a : Γ(M, V)) :
    resMap h' (φ.appLE V W h a) = φ.appLE V W' (h'.trans h) a := by
  simp only [resMap]
  rw [← CommRingCat.comp_apply]
  rw [Scheme.Hom.appLE_map]

private theorem appLE_resMap {U M : Scheme.{u}} (φ : U ⟶ M) {V V' : M.Opens} {W : U.Opens}
    (h : W ≤ φ ⁻¹ᵁ V') (h' : V' ≤ V) (a : Γ(M, V)) :
    φ.appLE V' W h (resMap h' a) = φ.appLE V W (h.trans (φ.preimage_mono h')) a := by
  simp only [resMap]
  rw [← CommRingCat.comp_apply]
  rw [Scheme.Hom.map_appLE]

private theorem exists_affine_nhd (X : Scheme.{u}) {O : X.Opens} {x : X} (hx : x ∈ O) :
    ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧ W ≤ O := by
  obtain ⟨W, hW, hxW, hWO⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens) hx
  exact ⟨W, hW, hxW, hWO⟩

private theorem exists_affine_pair {U M : Scheme.{u}} (φ : U ⟶ M) {O : U.Opens} {P : M.Opens}
    {x : U} (hx : x ∈ O) (hxP : φ x ∈ P) :
    ∃ (V : M.Opens) (W : U.Opens), IsAffineOpen V ∧ IsAffineOpen W ∧ x ∈ W ∧ W ≤ O ∧ V ≤ P ∧
      W ≤ φ ⁻¹ᵁ V := by
  obtain ⟨V, hV, hxV, hVP⟩ := exists_affine_nhd M hxP
  obtain ⟨W, hW, hxW, hWO⟩ := exists_affine_nhd U (O := O ⊓ φ ⁻¹ᵁ V) ⟨hx, hxV⟩
  exact ⟨V, W, hV, hW, hxW, hWO.trans inf_le_left, hVP, hWO.trans inf_le_right⟩

/-- Sections of the structure sheaf that agree locally are equal. -/
private theorem ext_of_local {X : Scheme.{u}} {W : X.Opens} {s t : Γ(X, W)}
    (h : ∀ x ∈ W, ∃ (W' : X.Opens) (hW' : W' ≤ W), x ∈ W' ∧ resMap hW' s = resMap hW' t) :
    s = t := by
  choose! W' hW' hx hst using h
  refine TopCat.Sheaf.eq_of_locally_eq' X.sheaf (fun x : W => W' x) W
    (fun x => homOfLE (hW' x x.2)) ?_ s t (fun x => hst x x.2)
  intro x hxW
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, hxW⟩, hx x hxW⟩

section Local

variable {U M : Scheme.{u}} (φ : U ⟶ M)
  (δ : ∀ V : M.Opens, Derivation ℤ Γ(M, V) Γ(M, V))
  (hδ : ∀ {V V' : M.Opens} (h : V' ≤ V) (a : Γ(M, V)), resMap h (δ V a) = δ V' (resMap h a))

/-- `D` is a local extension of `δ` along `φ` on `W ⊆ φ ⁻¹ᵁ V`: it is a derivation of `Γ(U, W)`
with `D (a ∘ φ) = δ a ∘ φ` for `a ∈ Γ(M, V)`. -/
private def IsExt {V : M.Opens} {W : U.Opens} (h : W ≤ φ ⁻¹ᵁ V)
    (D : Derivation ℤ Γ(U, W) Γ(U, W)) : Prop :=
  ∀ a : Γ(M, V), D (φ.appLE V W h a) = φ.appLE V W h (δ V a)

private theorem exists_isExt [Etale φ] {V : M.Opens} {W : U.Opens} (hV : IsAffineOpen V)
    (hW : IsAffineOpen W) (h : W ≤ φ ⁻¹ᵁ V) : ∃ D, IsExt φ δ h D := by
  obtain ⟨D, hD⟩ :=
    exists_derivation_of_etale (φ.appLE V W h).hom (etale_appLE φ hV hW h) (δ V)
  exact ⟨D, hD⟩

private theorem isExt_res_apply [Etale φ] {V : M.Opens} {W W' : U.Opens}
    (hV : IsAffineOpen V) (hW : IsAffineOpen W) (h : W ≤ φ ⁻¹ᵁ V) (h' : W' ≤ W)
    {D : Derivation ℤ Γ(U, W) Γ(U, W)} {D' : Derivation ℤ Γ(U, W') Γ(U, W')}
    (hD : IsExt φ δ h D) (hD' : IsExt φ δ (h'.trans h) D') (s : Γ(U, W)) :
    resMap h' (D s) = D' (resMap h' s) := by
  have := eq_of_etale (φ.appLE V W h).hom (resMap h') (etale_appLE φ hV hW h)
    ((resMap h').toAddMonoidHom.comp D.toLinearMap.toAddMonoidHom)
    (D'.toLinearMap.toAddMonoidHom.comp (resMap h').toAddMonoidHom)
    (fun x y => by simp [D.leibniz])
    (fun x y => by simp [D'.leibniz])
    (fun a => by
      show resMap h' (D (φ.appLE V W h a)) = D' (resMap h' (φ.appLE V W h a))
      rw [hD, resMap_appLE, resMap_appLE, hD' a])
  exact DFunLike.congr_fun this s

private theorem isExt_unique [Etale φ] {V : M.Opens} {W : U.Opens} (hV : IsAffineOpen V)
    (hW : IsAffineOpen W) (h : W ≤ φ ⁻¹ᵁ V)
    {D D' : Derivation ℤ Γ(U, W) Γ(U, W)} (hD : IsExt φ δ h D) (hD' : IsExt φ δ h D') :
    D = D' :=
  derivation_eq_of_etale (φ.appLE V W h).hom (etale_appLE φ hV hW h) D D'
    (fun a => by rw [hD, hD'])

include hδ in
private theorem IsExt.of_le [Etale φ] {V V' : M.Opens} {W : U.Opens} (hV : IsAffineOpen V)
    (hV' : IsAffineOpen V') (hW : IsAffineOpen W) (hle : V' ≤ V) (h : W ≤ φ ⁻¹ᵁ V')
    {D : Derivation ℤ Γ(U, W) Γ(U, W)} (hD : IsExt φ δ (h.trans (φ.preimage_mono hle)) D) :
    IsExt φ δ h D := by
  have := eq_of_etale (resMap hle) (φ.appLE V' W h).hom (etale_resMap hV hV' hle)
    (D.toLinearMap.toAddMonoidHom.comp (φ.appLE V' W h).hom.toAddMonoidHom)
    (((φ.appLE V' W h).hom.toAddMonoidHom).comp (δ V').toLinearMap.toAddMonoidHom)
    (fun x y => by simp [D.leibniz])
    (fun x y => by simp [(δ V').leibniz])
    (fun a => by
      show D ((φ.appLE V' W h) (resMap hle a)) = (φ.appLE V' W h) (δ V' (resMap hle a))
      rw [appLE_resMap, hD, ← hδ hle, ← appLE_resMap φ h hle])
  intro a
  exact DFunLike.congr_fun this a

include hδ in
private theorem isExt_eq_of_two [Etale φ] {V₁ V₂ : M.Opens} {W : U.Opens}
    (hV₁ : IsAffineOpen V₁) (hV₂ : IsAffineOpen V₂) (hW : IsAffineOpen W)
    (h₁ : W ≤ φ ⁻¹ᵁ V₁) (h₂ : W ≤ φ ⁻¹ᵁ V₂)
    {D₁ D₂ : Derivation ℤ Γ(U, W) Γ(U, W)} (hD₁ : IsExt φ δ h₁ D₁) (hD₂ : IsExt φ δ h₂ D₂) :
    D₁ = D₂ := by
  ext s
  apply ext_of_local
  intro y hy
  obtain ⟨V, W', hV, hW', hyW', hW'W, hVP, hW'V⟩ :=
    exists_affine_pair φ (O := W) (P := V₁ ⊓ V₂) hy ⟨h₁ hy, h₂ hy⟩
  obtain ⟨E₁, hE₁⟩ := exists_isExt φ δ hV₁ hW' (hW'W.trans h₁)
  obtain ⟨E₂, hE₂⟩ := exists_isExt φ δ hV₂ hW' (hW'W.trans h₂)
  refine ⟨W', hW'W, hyW', ?_⟩
  rw [isExt_res_apply φ δ hV₁ hW h₁ hW'W hD₁ hE₁, isExt_res_apply φ δ hV₂ hW h₂ hW'W hD₂ hE₂]
  have e1 := IsExt.of_le φ δ hδ hV₁ hV hW' (hVP.trans inf_le_left) hW'V hE₁
  have e2 := IsExt.of_le φ δ hδ hV₂ hV hW' (hVP.trans inf_le_right) hW'V hE₂
  rw [isExt_unique φ δ hV hW' hW'V e1 e2]

/-- `t` is the extension of the section `s ∈ Γ(U, W)`: on every pair of affine opens
`W' ⊆ W ∩ φ ⁻¹ᵁ V`, the restriction of `t` is the value of any local extension on the
restriction of `s`. -/
private def ExtRel (W : U.Opens) (s t : Γ(U, W)) : Prop :=
  ∀ (V : M.Opens) (W' : U.Opens) (_ : IsAffineOpen V) (_ : IsAffineOpen W') (h1 : W' ≤ W)
    (h2 : W' ≤ φ ⁻¹ᵁ V) (D : Derivation ℤ Γ(U, W') Γ(U, W')), IsExt φ δ h2 D →
      resMap h1 t = D (resMap h1 s)

private theorem extRel_unique [Etale φ] {W : U.Opens} {s t t' : Γ(U, W)}
    (h : ExtRel φ δ W s t) (h' : ExtRel φ δ W s t') : t = t' := by
  apply ext_of_local
  intro y hy
  obtain ⟨V, W', hV, hW', hyW', hW'W, -, hW'V⟩ :=
    exists_affine_pair φ (O := W) (P := ⊤) hy trivial
  obtain ⟨D, hD⟩ := exists_isExt φ δ hV hW' hW'V
  exact ⟨W', hW'W, hyW', by
    rw [h V W' hV hW' hW'W hW'V D hD, h' V W' hV hW' hW'W hW'V D hD]⟩

include hδ in
private theorem extRel_exists [Etale φ] (W : U.Opens) (s : Γ(U, W)) :
    ∃ t, ExtRel φ δ W s t := by
  have : ∀ x : W, ∃ (V : M.Opens) (W' : U.Opens), IsAffineOpen V ∧ IsAffineOpen W' ∧
      (x : U) ∈ W' ∧ W' ≤ W ∧ W' ≤ φ ⁻¹ᵁ V := fun x => by
    obtain ⟨V, W', hV, hW', h1, h2, -, h3⟩ :=
      exists_affine_pair φ (O := W) (P := ⊤) x.2 trivial
    exact ⟨V, W', hV, hW', h1, h2, h3⟩
  choose V W' hV hW' hx hWW hWV using this
  have hD : ∀ x : W, ∃ D, IsExt φ δ (hWV x) D := fun x =>
    exists_isExt φ δ (hV x) (hW' x) (hWV x)
  choose D hD using hD
  let sf : ∀ x : W, Γ(U, W' x) := fun x => D x (resMap (hWW x) s)
  have hcomp : TopCat.Presheaf.IsCompatible U.presheaf W' sf := by
    intro x y
    show resMap inf_le_left (sf x) = resMap inf_le_right (sf y)
    apply ext_of_local
    intro z hz
    obtain ⟨V', W'', hV', hW'', hzW'', hW''le, -, hW''V'⟩ :=
      exists_affine_pair φ (O := W' x ⊓ W' y) (P := ⊤) hz trivial
    refine ⟨W'', hW''le, hzW'', ?_⟩
    obtain ⟨E₁, hE₁⟩ :=
      exists_isExt φ δ (hV x) hW'' ((hW''le.trans inf_le_left).trans (hWV x))
    obtain ⟨E₂, hE₂⟩ :=
      exists_isExt φ δ (hV y) hW'' ((hW''le.trans inf_le_right).trans (hWV y))
    rw [resMap_comp, resMap_comp]
    simp only [sf]
    rw [isExt_res_apply φ δ (hV x) (hW' x) (hWV x) _ (hD x) hE₁,
      isExt_res_apply φ δ (hV y) (hW' y) (hWV y) _ (hD y) hE₂, resMap_comp, resMap_comp]
    rw [isExt_eq_of_two φ δ hδ (hV x) (hV y) hW'' _ _ hE₁ hE₂]
  obtain ⟨t, ht'⟩ : ∃ t : Γ(U, W), ∀ x, resMap (hWW x) t = sf x := by
    obtain ⟨t, ht, -⟩ := TopCat.Sheaf.existsUnique_gluing' U.sheaf W' W
      (fun x => homOfLE (hWW x)) (fun y hy => TopologicalSpace.Opens.mem_iSup.mpr
        ⟨⟨y, hy⟩, hx ⟨y, hy⟩⟩) sf hcomp
    exact ⟨t, ht⟩
  refine ⟨t, fun V' W'' hV' hW'' h1 h2 D' hD' => ?_⟩
  apply ext_of_local
  intro z hz
  obtain ⟨V₃, W₃, hV₃, hW₃, hzW₃, hW₃le, -, hW₃V₃⟩ :=
    exists_affine_pair φ (O := W'' ⊓ W' ⟨z, h1 hz⟩) (P := ⊤) ⟨hz, hx ⟨z, h1 hz⟩⟩ trivial
  refine ⟨W₃, hW₃le.trans inf_le_left, hzW₃, ?_⟩
  obtain ⟨E₁, hE₁⟩ := exists_isExt φ δ (hV ⟨z, h1 hz⟩) hW₃
    ((hW₃le.trans inf_le_right).trans (hWV ⟨z, h1 hz⟩))
  obtain ⟨E₂, hE₂⟩ := exists_isExt φ δ hV' hW₃ ((hW₃le.trans inf_le_left).trans h2)
  rw [resMap_comp, isExt_res_apply φ δ hV' hW'' h2 _ hD' hE₂, resMap_comp]
  have : resMap (hW₃le.trans inf_le_left |>.trans h1) t =
      resMap (hW₃le.trans inf_le_right) (resMap (hWW ⟨z, h1 hz⟩) t) := by
    rw [resMap_comp]
  rw [this, ht']
  simp only [sf]
  rw [isExt_res_apply φ δ (hV ⟨z, h1 hz⟩) (hW' ⟨z, h1 hz⟩) (hWV _) _ (hD _) hE₁, resMap_comp,
    isExt_eq_of_two φ δ hδ (hV ⟨z, h1 hz⟩) hV' hW₃ _ _ hE₁ hE₂]

include hδ in
private theorem extRel_app [Etale φ] (V : M.Opens) (a : Γ(M, V)) :
    ExtRel φ δ (φ ⁻¹ᵁ V) (φ.appLE V (φ ⁻¹ᵁ V) le_rfl a)
      (φ.appLE V (φ ⁻¹ᵁ V) le_rfl (δ V a)) := by
  intro V' W' hV' hW' h1 h2 D hD
  rw [resMap_appLE, resMap_appLE]
  apply ext_of_local
  intro y hy
  obtain ⟨V'', W'', hV'', hW'', hyW'', hW''W', hV''P, hW''V''⟩ :=
    exists_affine_pair φ (O := W') (P := V ⊓ V') hy ⟨h1 hy, h2 hy⟩
  obtain ⟨E, hE⟩ := exists_isExt φ δ hV' hW'' (hW''W'.trans h2)
  refine ⟨W'', hW''W', hyW'', ?_⟩
  rw [isExt_res_apply φ δ hV' hW' h2 hW''W' hD hE, resMap_appLE, resMap_appLE,
    ← appLE_resMap φ hW''V'' (hV''P.trans inf_le_left),
    ← appLE_resMap φ hW''V'' (hV''P.trans inf_le_left),
    hδ, ← IsExt.of_le φ δ hδ hV' hV'' hW'' (hV''P.trans inf_le_right) hW''V'' hE]

include hδ in
private theorem existsUnique_extRel [Etale φ] (W : U.Opens) (s : Γ(U, W)) :
    ∃! t, ExtRel φ δ W s t := by
  obtain ⟨t, ht⟩ := extRel_exists φ δ hδ W s
  exact ⟨t, ht, fun t' h' => extRel_unique φ δ h' ht⟩

/-- The extension of `δ` along `φ`, at one open. -/
private noncomputable def extAt [Etale φ] (W : U.Opens) (s : Γ(U, W)) : Γ(U, W) :=
  (existsUnique_extRel φ δ hδ W s).exists.choose

private theorem extRel_extAt [Etale φ] (W : U.Opens) (s : Γ(U, W)) :
    ExtRel φ δ W s (extAt φ δ hδ W s) :=
  (existsUnique_extRel φ δ hδ W s).exists.choose_spec

private theorem eq_extAt_of_extRel [Etale φ] {W : U.Opens} {s t : Γ(U, W)}
    (h : ExtRel φ δ W s t) : t = extAt φ δ hδ W s :=
  extRel_unique φ δ h (extRel_extAt φ δ hδ W s)

private theorem extAt_add [Etale φ] (W : U.Opens) (s₁ s₂ : Γ(U, W)) :
    extAt φ δ hδ W (s₁ + s₂) = extAt φ δ hδ W s₁ + extAt φ δ hδ W s₂ := by
  symm
  apply eq_extAt_of_extRel
  intro V W' hV hW' h1 h2 D hD
  rw [map_add, map_add, map_add, extRel_extAt φ δ hδ W s₁ V W' hV hW' h1 h2 D hD,
    extRel_extAt φ δ hδ W s₂ V W' hV hW' h1 h2 D hD]

private theorem extAt_mul [Etale φ] (W : U.Opens) (s₁ s₂ : Γ(U, W)) :
    extAt φ δ hδ W (s₁ * s₂) = s₁ * extAt φ δ hδ W s₂ + s₂ * extAt φ δ hδ W s₁ := by
  symm
  apply eq_extAt_of_extRel
  intro V W' hV hW' h1 h2 D hD
  rw [map_add, map_mul, map_mul, map_mul, extRel_extAt φ δ hδ W s₁ V W' hV hW' h1 h2 D hD,
    extRel_extAt φ δ hδ W s₂ V W' hV hW' h1 h2 D hD, D.leibniz, smul_eq_mul, smul_eq_mul]

private theorem extAt_res [Etale φ] {W W' : U.Opens} (h : W' ≤ W) (s : Γ(U, W)) :
    resMap h (extAt φ δ hδ W s) = extAt φ δ hδ W' (resMap h s) := by
  apply eq_extAt_of_extRel
  intro V W'' hV hW'' h1 h2 D hD
  rw [resMap_comp, resMap_comp]
  exact extRel_extAt φ δ hδ W s V W'' hV hW'' (h1.trans h) h2 D hD

private theorem extAt_app [Etale φ] (V : M.Opens) (a : Γ(M, V)) :
    extAt φ δ hδ (φ ⁻¹ᵁ V) (φ.appLE V (φ ⁻¹ᵁ V) le_rfl a) =
      φ.appLE V (φ ⁻¹ᵁ V) le_rfl (δ V a) :=
  (eq_extAt_of_extRel φ δ hδ (extRel_app φ δ hδ V a)).symm

end Local

section Final

variable {C : Type*} [Category C] {X : Scheme.{u}} {S : Cᵒᵖ ⥤ CommRingCat} {F : C ⥤ X.Opens}
  {ψ : S ⟶ F.op ⋙ X.presheaf}

/-- A derivation of `𝒪_X` in the sense of presheaves of modules, as a family of `ℤ`-derivations
of the rings of sections. -/
private noncomputable def derAt (δ : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation ψ)
    (V : X.Opens) : Derivation ℤ Γ(X, V) Γ(X, V) :=
  Derivation.mk' (δ.d (X := op V)).toIntLinearMap (fun a b => δ.d_mul (X := op V) a b)

private theorem resMap_derAt (δ : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation ψ)
    {V V' : X.Opens} (h : V' ≤ V) (a : Γ(X, V)) :
    resMap h (derAt δ V a) = derAt δ V' (resMap h a) :=
  (δ.d_map (homOfLE h).op a).symm

end Final

end Scheme

/-- **Derivations extend uniquely along étale morphisms.** Let `f : M ⟶ S` be a morphism of
schemes and `φ : U ⟶ M` étale. Every derivation `δ` of `𝒪_M` relative to `S` has exactly one
extension to a derivation `δU` of `𝒪_U` relative to `S`. Here an extension means that
`δU (a ∘ φ) = δ a ∘ φ` for every open `V ⊆ M` and every section `a ∈ Γ(M, V)`. -/
@[mmp "lem_tzn1_etale_derivations"]
public theorem existsUnique_derivation_extension {U M S : Scheme.{u}} (φ : U ⟶ M) [Etale φ]
    (f : M ⟶ S) (δ : (PresheafOfModulesOfCommRing.unit M.presheaf).Derivation f.c) :
    ∃! δU : (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation (φ ≫ f).c,
      ∀ (V : M.Opens) (a : Γ(M, V)),
        δU.d (X := op (φ ⁻¹ᵁ V)) (φ.app V a) = φ.app V (δ.d (X := op V) a) := by
  have hδ : ∀ {V V' : M.Opens} (h : V' ≤ V) (a : Γ(M, V)),
      resMap h (derAt δ V a) = derAt δ V' (resMap h a) := fun h a => resMap_derAt δ h a
  have hP : ∀ (V : M.Opens) (a : Γ(M, V)), extAt φ (derAt δ) hδ (φ ⁻¹ᵁ V) (φ.app V a) =
      φ.app V (δ.d (X := op V) a) := fun V a => by
    have := extAt_app φ (derAt δ) hδ V a
    rwa [← Scheme.Hom.app_eq_appLE] at this
  refine ⟨{ d := fun {X} => AddMonoidHom.mk' (extAt φ (derAt δ) hδ X.unop)
              (extAt_add φ (derAt δ) hδ X.unop)
            d_mul := fun {X} a b => extAt_mul φ (derAt δ) hδ X.unop a b
            d_map := fun {X Y} g x => (extAt_res φ (derAt δ) hδ (leOfHom g.unop) x).symm
            d_app := fun {X} a => ?_ }, ?_, ?_⟩
  · show extAt φ (derAt δ) hδ (φ ⁻¹ᵁ (f ⁻¹ᵁ X.unop))
      (φ.app (f ⁻¹ᵁ X.unop) (f.c.app X a)) = 0
    have h0 : δ.d (X := op (f ⁻¹ᵁ X.unop)) (f.c.app X a) = 0 := δ.d_app a
    rw [hP, h0]
    exact map_zero (φ.app (f ⁻¹ᵁ X.unop)).hom
  · exact hP
  · intro δU' hδU'
    apply PresheafOfModulesOfCommRing.Derivation.ext
    ext X s
    show δU'.d (X := op X.unop) s = extAt φ (derAt δ) hδ X.unop s
    refine eq_extAt_of_extRel φ (derAt δ) hδ ?_
    intro V W' hV hW' h1 h2 D hD
    have hres : resMap h1 (δU'.d (X := op X.unop) s) = δU'.d (X := op W') (resMap h1 s) :=
      (δU'.d_map (homOfLE h1).op s).symm
    have hext : IsExt φ (derAt δ) h2 (derAt δU' W') := by
      intro a
      have e1 : ∀ b : Γ(M, V), φ.appLE V W' h2 b = resMap h2 (φ.app V b) := fun b => by
        rw [Scheme.Hom.app_eq_appLE, resMap_appLE]
      show δU'.d (X := op W') (φ.appLE V W' h2 a) = φ.appLE V W' h2 (δ.d (X := op V) a)
      have h3 : δU'.d (X := op W') (resMap h2 (φ.app V a)) =
          resMap h2 (δU'.d (X := op (φ ⁻¹ᵁ V)) (φ.app V a)) :=
        δU'.d_map (homOfLE h2).op _
      rw [e1 a, h3, hδU' V a]
      exact (e1 (δ.d (X := op V) a)).symm
    rw [hres, isExt_unique φ (derAt δ) hV hW' h2 hD hext]
    rfl

end MMP.Etale
