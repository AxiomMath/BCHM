module
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.Defs
public import MMP.AlgebraicGeometry.Morphisms.Etale.DerivationExtension
public import MMP.AlgebraicGeometry.Morphisms.Etale.OverField
import all MMP.AlgebraicGeometry.Morphisms.Etale.DerivationExtension
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.PerfectMorphism.Flat

/-!
# Logarithmic derivations along étale morphisms

Let `(W, D_W, f)` be a log smooth `B`-scheme (`IsLogSmoothOver`) and `φ : U ⟶ W` an étale
morphism, and give `U` the log smooth structure `(U, φ⁻¹(D_W)_red, φ ≫ f)` of
`IsLogSmoothOver.comp_of_smooth`. Let `Spec R ⊆ B`, `Spec A ⊆ f⁻¹(Spec R)` and
`Spec A' ⊆ φ⁻¹(Spec A)` be affine opens. Then the logarithmic derivations relative to `B` over
`Spec A'` are obtained from those over `Spec A` by base change along `A → A'`: the map
`𝒟_{W/B}(Spec A) ⊗_A A' → 𝒟_{U/B}(Spec A')`, `δ ⊗ a' ↦ a' ext(δ)`, is an isomorphism, where
`ext(δ)` is the extension of `δ` along `φ` (`Etale.existsUnique_derivation_extension`).

## Main results

* `IsLogSmoothOver.exists_linearEquiv_tensorProduct_logDerivations`: the logarithmic
  derivations relative to `B` commute with étale base change on affine opens.

## Implementation notes

* A section of `𝒟_{W/B}` over the open `Spec A` is a derivation `δ` of the open subscheme relative
  to `Spec A ↪ W ⟶ B` with `IsLogDerivation (D_W.comap ι) δ`. It is recorded by the
  `ℤ`-derivation of `A = Γ(W, Spec A)` it induces on global sections, through
  `Scheme.Opens.topIso`. On an affine scheme a derivation of the structure presheaf is determined
  by its value on global sections (derivations extend uniquely to localizations), and the global
  sections of logarithmic derivations form an `A`-submodule of `Derivation ℤ A A`. So
  `𝒟_{W/B}(Spec A)` is the `A`-span of these global derivations, and likewise for
  `𝒟_{U/B}(Spec A')` with the boundary `φ⁻¹(D_W)_red = (D_W.comap φ).radical`.
* The base change is written `A' ⊗[A] 𝒟_{W/B}(Spec A)`, the form in which it is an `A'`-module.
* The map `δ ⊗ a' ↦ a' ext(δ)` is pinned down by its values on `A ⊆ A'`: the image of `a' ⊗ δ`
  sends `α a` to `a' α(δ a)`, where `α : A → A'` is `φ.appLE`. Along the étale ring map `α`, a
  derivation of `A'` is determined by these values, and `ext(δ)` is the derivation with
  `ext(δ)(α a) = α(δ a)`.
* The statement keeps an affine open `Spec R ⊆ B` containing `f(Spec A)`, as in [ATW20].
* [ATW20] assumes `A` noetherian. Here `A` is noetherian and `Ω[A⁄R]` is finitely generated
  because the toroidal charts give finitely many jointly surjective étale `A`-algebras that are
  noetherian and of finite presentation over `R`; both properties descend along the resulting
  faithfully flat product.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW20]
-/

open CategoryTheory AlgebraicGeometry Opposite TensorProduct

universe u

namespace LogDerEtaleAux

/-! ### Ring-level base change of logarithmic derivations -/

section Algebra

open KaehlerDifferential

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]

/-- Derivations of `S` over `R` preserving the ideal `J`. -/
private def logSub (J : Ideal S) : Submodule S (Derivation R S S) where
  carrier := {d | ∀ x ∈ J, d x ∈ J}
  add_mem' := fun {a b} ha hb x hx => by
    simpa using J.add_mem (ha x hx) (hb x hx)
  zero_mem' := fun x hx => by simp
  smul_mem' := fun c d hd x hx => by
    simpa using J.mul_mem_left c (hd x hx)

private theorem mem_logSub_iff_of_span {ι : Type*} {g : ι → S} {J : Ideal S}
    (hJ : J = Ideal.span (Set.range g))
    {d : Derivation R S S} : d ∈ logSub R S J ↔ ∀ i, d (g i) ∈ J := by
  constructor
  · intro h i
    exact h _ (hJ ▸ Ideal.subset_span ⟨i, rfl⟩)
  · intro h x hx
    rw [hJ] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact h i
    | zero => simp
    | add x y hx' hy' ihx ihy =>
      rw [map_add]
      exact J.add_mem ihx ihy
    | smul c x hxm ihx =>
      have hxJ : x ∈ J := hJ ▸ hxm
      rw [smul_eq_mul, Derivation.leibniz]
      simp only [smul_eq_mul]
      exact J.add_mem (J.mul_mem_left _ ihx) (J.mul_mem_right _ hxJ)

/-- The map `κ` recording the values of a derivation on generators of `J` modulo `J`. -/
private noncomputable def kappa {n : ℕ} (J : Ideal S) (g : Fin n → S) :
    Derivation R S S →ₗ[S] (Fin n → S ⧸ J) where
  toFun d := fun i => Ideal.Quotient.mk J (d (g i))
  map_add' d e := by ext i; simp
  map_smul' c d := by
    ext i
    simp [Algebra.smul_def]

private theorem kappa_apply {n : ℕ} (J : Ideal S) (g : Fin n → S) (d : Derivation R S S)
    (i : Fin n) : kappa R S J g d i = Ideal.Quotient.mk J (d (g i)) := rfl

private theorem ker_kappa {n : ℕ} (J : Ideal S) (g : Fin n → S)
    (hJ : J = Ideal.span (Set.range g)) :
    LinearMap.ker (kappa R S J g) = logSub R S J := by
  ext d
  rw [LinearMap.mem_ker, mem_logSub_iff_of_span R S hJ, funext_iff]
  simp [kappa_apply, Ideal.Quotient.eq_zero_iff_mem]

/-- Restriction of scalars of a derivation to `ℤ`, as an `S`-linear map. -/
private def toInt : Derivation R S S →ₗ[S] Derivation ℤ S S where
  toFun d := d.restrictScalars ℤ
  map_add' d e := by ext; rfl
  map_smul' c d := by ext; rfl

private theorem toInt_injective : Function.Injective (toInt R S) := by
  intro d e h
  ext x
  exact congrArg (fun D : Derivation ℤ S S => D x) h

private theorem mem_map_toInt_iff (J : Ideal S) (d : Derivation ℤ S S) :
    d ∈ (logSub R S J).map (toInt R S) ↔
      (∀ r : R, d (algebraMap R S r) = 0) ∧ ∀ x ∈ J, d x ∈ J := by
  constructor
  · rintro ⟨d₀, hd₀, rfl⟩
    refine ⟨fun r => ?_, fun x hx => hd₀ x hx⟩
    exact d₀.map_algebraMap r
  · rintro ⟨hk, hJ⟩
    let d₀ : Derivation R S S :=
      { toLinearMap :=
          { toFun := d
            map_add' := d.map_add
            map_smul' := fun r x => by
              rw [Algebra.smul_def, RingHom.id_apply, Algebra.smul_def]
              have := d.leibniz (algebraMap R S r) x
              rw [hk r] at this
              simpa using this }
        map_one_eq_zero' := d.map_one_eq_zero
        leibniz' := fun a b => d.leibniz a b }
    exact ⟨d₀, hJ, rfl⟩

private theorem span_eq_map_toInt (J : Ideal S) (T : Set (Derivation ℤ S S))
    (hT : T = {d | (∀ r : R, d (algebraMap R S r) = 0) ∧ ∀ x ∈ J, d x ∈ J}) :
    Submodule.span S T = (logSub R S J).map (toInt R S) := by
  have : T = ((logSub R S J).map (toInt R S) : Set (Derivation ℤ S S)) := by
    rw [hT]; ext d
    exact (mem_map_toInt_iff R S J d).symm
  rw [this]
  exact Submodule.span_eq _

private theorem exists_linearEquiv_of_eq_map (J : Ideal S) {M : Submodule S (Derivation ℤ S S)}
    (h : M = (logSub R S J).map (toInt R S)) :
    ∃ ε : M ≃ₗ[S] logSub R S J,
      ∀ m : M, toInt R S (ε m : Derivation R S S) = (m : Derivation ℤ S S) :=
  ⟨(LinearEquiv.ofEq _ _ h) ≪≫ₗ (Submodule.equivMapOfInjective _ (toInt_injective R S) _).symm,
    fun m => by
      have := (Submodule.equivMapOfInjective _ (toInt_injective R S)
        (logSub R S J)).apply_symm_apply (LinearEquiv.ofEq _ _ h m)
      have h2 := congrArg Subtype.val this
      exact h2⟩

end Algebra

section Etale

open KaehlerDifferential

variable (R A A' : Type*) [CommRing R] [CommRing A] [CommRing A'] [Algebra R A] [Algebra A A']
  [Algebra R A'] [IsScalarTower R A A'] [Algebra.Etale A A'] [Module.FinitePresentation A Ω[A⁄R]]

/-- Hom-level base change. -/
private noncomputable def homEquiv :
    A' ⊗[A] (Ω[A⁄R] →ₗ[A] A) ≃ₗ[A'] (Ω[A'⁄R] →ₗ[A'] A') :=
  (Module.FinitePresentation.isBaseChange_map (R := A) (M := Ω[A⁄R]) (N := A) A').equiv ≪≫ₗ
    LinearEquiv.arrowCongr (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A A')
      (TensorProduct.AlgebraTensorModule.rid A A' A')

/-- Derivation-level base change. -/
private noncomputable def derEquiv :
    A' ⊗[A] Derivation R A A ≃ₗ[A'] Derivation R A' A' :=
  (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl A' A')
    (KaehlerDifferential.linearMapEquivDerivation R A).symm) ≪≫ₗ homEquiv R A A' ≪≫ₗ
    (KaehlerDifferential.linearMapEquivDerivation R A')

private theorem derEquiv_tmul (a' : A') (d : Derivation R A A) (a : A) :
    derEquiv R A A' (a' ⊗ₜ d) (algebraMap A A' a) = a' * algebraMap A A' (d a) := by
  simp only [derEquiv, homEquiv, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.congr_tmul]
  rw [KaehlerDifferential.linearMapEquivDerivation]
  simp [LinearEquiv.arrowCongr_apply]
  congr 1
  show ((tensorKaehlerEquivOfFormallyEtale R A A').arrowCongr
    (AlgebraTensorModule.rid A A' A') (LinearMap.baseChange A' d.liftKaehlerDifferential))
    (KaehlerDifferential.D R A' (algebraMap A A' a)) = _
  rw [LinearEquiv.arrowCongr_apply, tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
  simp [Algebra.algebraMap_eq_smul_one]

/-- Base change of the quotients `A ⧸ J` along `A → A'`, coordinatewise. -/
private noncomputable def quotPiEquiv (J : Ideal A) (n : ℕ) :
    A' ⊗[A] (Fin n → A ⧸ J) ≃ₗ[A'] (Fin n → A' ⧸ J.map (algebraMap A A')) :=
  (TensorProduct.piRight A A' A' (fun _ : Fin n => A ⧸ J)) ≪≫ₗ
    LinearEquiv.piCongrRight (fun _ =>
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot A' J).symm.toLinearEquiv)

private theorem kappa_derEquiv {n : ℕ} (J : Ideal A) (g : Fin n → A)
    (y : A' ⊗[A] Derivation R A A) :
    kappa R A' (J.map (algebraMap A A')) (fun i => algebraMap A A' (g i)) (derEquiv R A A' y) =
      quotPiEquiv A A' J n (TensorProduct.AlgebraTensorModule.lTensor A' A' (kappa R A J g) y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a' d =>
    ext i
    simp only [quotPiEquiv, kappa_apply, derEquiv_tmul, LinearEquiv.trans_apply,
      TensorProduct.AlgebraTensorModule.lTensor_tmul, TensorProduct.piRight_apply,
      TensorProduct.piRightHom_tmul, LinearEquiv.piCongrRight_apply]
    show _ = (Algebra.TensorProduct.quotIdealMapEquivTensorQuot A' J).symm
      (a' ⊗ₜ[A] Ideal.Quotient.mk J (d (g i)))
    rw [Algebra.TensorProduct.quotIdealMapEquivTensorQuot_symm_tmul, Algebra.smul_def, mul_comm]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem map_ker_lTensor_kappa {n : ℕ} (J : Ideal A) (g : Fin n → A) :
    Submodule.map (derEquiv R A A').toLinearMap
      (LinearMap.ker (TensorProduct.AlgebraTensorModule.lTensor A' A' (kappa R A J g))) =
    LinearMap.ker (kappa R A' (J.map (algebraMap A A')) (fun i => algebraMap A A' (g i))) := by
  ext x'
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : TensorProduct.AlgebraTensorModule.lTensor A' A' (kappa R A J g) y = 0 := hy
    show kappa R A' _ _ (derEquiv R A A' y) = 0
    rw [kappa_derEquiv, hy', map_zero]
  · intro hx
    have hx : kappa R A' (J.map (algebraMap A A')) (fun i => algebraMap A A' (g i)) x' = 0 := hx
    refine ⟨(derEquiv R A A').symm x', ?_, by simp⟩
    show TensorProduct.AlgebraTensorModule.lTensor A' A' (kappa R A J g)
      ((derEquiv R A A').symm x') = 0
    have h2 := kappa_derEquiv R A A' J g ((derEquiv R A A').symm x')
    rw [LinearEquiv.apply_symm_apply, hx] at h2
    exact (quotPiEquiv A A' J n).injective (by rw [← h2, map_zero])

private theorem exists_logEquiv (J : Ideal A) (hJ : J.FG) :
    ∃ e : A' ⊗[A] logSub R A J ≃ₗ[A'] logSub R A' (J.map (algebraMap A A')),
      ∀ (a' : A') (d : logSub R A J),
        ((e (a' ⊗ₜ d) : logSub R A' (J.map (algebraMap A A'))) : Derivation R A' A') =
          derEquiv R A A' (a' ⊗ₜ (d : Derivation R A A)) := by
  classical
  obtain ⟨n, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hJ
  have hg' : J = Ideal.span (Set.range g) := hg.symm
  have hJ'g : J.map (algebraMap A A') =
      Ideal.span (Set.range (fun i => algebraMap A A' (g i))) := by
    rw [hg', Ideal.map_span, ← Set.range_comp]; rfl
  let κ := kappa R A J g
  let κ' := kappa R A' (J.map (algebraMap A A')) (fun i => algebraMap A A' (g i))
  have hker : LinearMap.ker κ = logSub R A J := ker_kappa R A J g hg'
  have hker' : LinearMap.ker κ' = logSub R A' (J.map (algebraMap A A')) :=
    ker_kappa R A' _ _ hJ'g
  have hinj : Function.Injective
      (TensorProduct.AlgebraTensorModule.lTensor A' A' (LinearMap.ker κ).subtype) := by
    have := Module.Flat.lTensor_preserves_injective_linearMap (M := A')
      (LinearMap.ker κ).subtype (Submodule.injective_subtype _)
    exact fun x y hxy => this hxy
  have hrange : LinearMap.range
      (TensorProduct.AlgebraTensorModule.lTensor A' A' (LinearMap.ker κ).subtype) =
      LinearMap.ker (TensorProduct.AlgebraTensorModule.lTensor A' A' κ) :=
    (Module.Flat.ker_lTensor_eq A' A' κ).symm
  have hmap := map_ker_lTensor_kappa R A A' J g
  let e1 : A' ⊗[A] LinearMap.ker κ ≃ₗ[A'] LinearMap.ker
      (TensorProduct.AlgebraTensorModule.lTensor A' A' κ) :=
    (LinearEquiv.ofInjective _ hinj) ≪≫ₗ LinearEquiv.ofEq _ _ hrange
  let e2 : LinearMap.ker (TensorProduct.AlgebraTensorModule.lTensor A' A' κ) ≃ₗ[A']
      LinearMap.ker κ' :=
    (derEquiv R A A').submoduleMap _ ≪≫ₗ LinearEquiv.ofEq _ _ hmap
  let E : A' ⊗[A] LinearMap.ker κ ≃ₗ[A'] LinearMap.ker κ' := e1 ≪≫ₗ e2
  have hE : ∀ (a' : A') (d : LinearMap.ker κ), ((E (a' ⊗ₜ d) : LinearMap.ker κ') :
      Derivation R A' A') = derEquiv R A A' (a' ⊗ₜ (d : Derivation R A A)) :=
    fun _ _ => rfl
  rw [← hker, ← hker'] at *
  exact ⟨E, hE⟩

end Etale

/-! ### Realising global derivations by derivations of the structure presheaf -/

section Glue

open MMP.Etale

variable {X : Scheme.{u}} (hX : IsAffineOpen (⊤ : X.Opens)) (d : Derivation ℤ Γ(X, ⊤) Γ(X, ⊤))

/-- `D` is the local extension of the global derivation `d` to `W`. -/
private def IsExt' (W : X.Opens) (D : Derivation ℤ Γ(X, W) Γ(X, W)) : Prop :=
  ∀ p : Γ(X, ⊤), D (resMap (le_top : W ≤ ⊤) p) = resMap (le_top : W ≤ ⊤) (d p)

include hX in
private theorem exists_isExt' {W : X.Opens} (hW : IsAffineOpen W) : ∃ D, IsExt' d W D := by
  obtain ⟨D, hD⟩ :=
    exists_derivation_of_etale (resMap (le_top : W ≤ ⊤)) (etale_resMap hX hW le_top) d
  exact ⟨D, hD⟩

include hX in
private theorem isExt'_res {W W' : X.Opens} (hW : IsAffineOpen W) (h' : W' ≤ W)
    {D : Derivation ℤ Γ(X, W) Γ(X, W)} {D' : Derivation ℤ Γ(X, W') Γ(X, W')}
    (hD : IsExt' d W D) (hD' : IsExt' d W' D') (s : Γ(X, W)) :
    resMap h' (D s) = D' (resMap h' s) := by
  have := eq_of_etale (resMap (le_top : W ≤ ⊤)) (resMap h') (etale_resMap hX hW le_top)
    ((resMap h').toAddMonoidHom.comp D.toLinearMap.toAddMonoidHom)
    (D'.toLinearMap.toAddMonoidHom.comp (resMap h').toAddMonoidHom)
    (fun x y => by simp [D.leibniz])
    (fun x y => by simp [D'.leibniz])
    (fun p => by
      show resMap h' (D (resMap (le_top : W ≤ ⊤) p)) =
        D' (resMap h' (resMap (le_top : W ≤ ⊤) p))
      rw [hD, resMap_comp, resMap_comp]
      exact hD' p ▸ rfl)
  exact DFunLike.congr_fun this s

/-- `t` is the extension of `s ∈ Γ(X, W)`: on every affine `W' ≤ W` it is computed by the local
extension. -/
private def ExtRel' (W : X.Opens) (s t : Γ(X, W)) : Prop :=
  ∀ (W' : X.Opens) (_ : IsAffineOpen W') (h1 : W' ≤ W) (D : Derivation ℤ Γ(X, W') Γ(X, W')),
    IsExt' d W' D → resMap h1 t = D (resMap h1 s)

include hX in
private theorem extRel'_unique {W : X.Opens} {s t t' : Γ(X, W)}
    (h : ExtRel' d W s t) (h' : ExtRel' d W s t') : t = t' := by
  apply ext_of_local
  intro y hy
  obtain ⟨W', hW', hyW', hW'W⟩ := exists_affine_nhd X hy
  obtain ⟨D, hD⟩ := exists_isExt' hX d hW'
  exact ⟨W', hW'W, hyW', by rw [h W' hW' hW'W D hD, h' W' hW' hW'W D hD]⟩

include hX in
private theorem extRel'_exists (W : X.Opens) (s : Γ(X, W)) : ∃ t, ExtRel' d W s t := by
  have : ∀ x : W, ∃ W' : X.Opens, IsAffineOpen W' ∧ (x : X) ∈ W' ∧ W' ≤ W :=
    fun x => exists_affine_nhd X x.2
  choose W' hW' hx hWW using this
  have hD : ∀ x : W, ∃ D, IsExt' d (W' x) D := fun x => exists_isExt' hX d (hW' x)
  choose D hD using hD
  let sf : ∀ x : W, Γ(X, W' x) := fun x => D x (resMap (hWW x) s)
  have hcomp : TopCat.Presheaf.IsCompatible X.presheaf W' sf := by
    intro x y
    show resMap inf_le_left (sf x) = resMap inf_le_right (sf y)
    apply ext_of_local
    intro z hz
    obtain ⟨W'', hW'', hzW'', hW''le⟩ := exists_affine_nhd X hz
    refine ⟨W'', hW''le, hzW'', ?_⟩
    obtain ⟨E, hE⟩ := exists_isExt' hX d hW''
    rw [resMap_comp, resMap_comp]
    simp only [sf]
    rw [isExt'_res hX d (hW' x) (hW''le.trans inf_le_left) (hD x) hE,
      isExt'_res hX d (hW' y) (hW''le.trans inf_le_right) (hD y) hE, resMap_comp, resMap_comp]
  obtain ⟨t, ht'⟩ : ∃ t : Γ(X, W), ∀ x, resMap (hWW x) t = sf x := by
    obtain ⟨t, ht, -⟩ := TopCat.Sheaf.existsUnique_gluing' X.sheaf W' W
      (fun x => homOfLE (hWW x)) (fun y hy => TopologicalSpace.Opens.mem_iSup.mpr
        ⟨⟨y, hy⟩, hx ⟨y, hy⟩⟩) sf hcomp
    exact ⟨t, ht⟩
  refine ⟨t, fun V'' hV'' h1 D' hD' => ?_⟩
  apply ext_of_local
  intro z hz
  obtain ⟨W₃, hW₃, hzW₃, hW₃le⟩ := exists_affine_nhd X
    (O := V'' ⊓ W' ⟨z, h1 hz⟩) (x := z) ⟨hz, hx ⟨z, h1 hz⟩⟩
  refine ⟨W₃, hW₃le.trans inf_le_left, hzW₃, ?_⟩
  obtain ⟨E, hE⟩ := exists_isExt' hX d hW₃
  rw [resMap_comp, isExt'_res hX d hV'' (hW₃le.trans inf_le_left) hD' hE, resMap_comp]
  have : resMap ((hW₃le.trans inf_le_left).trans h1) t =
      resMap (hW₃le.trans inf_le_right) (resMap (hWW ⟨z, h1 hz⟩) t) := by
    rw [resMap_comp]
  rw [this, ht']
  simp only [sf]
  rw [isExt'_res hX d (hW' ⟨z, h1 hz⟩) (hW₃le.trans inf_le_right) (hD _) hE, resMap_comp]

include hX in
private theorem exists_unique_extRel' (W : X.Opens) (s : Γ(X, W)) : ∃! t, ExtRel' d W s t := by
  obtain ⟨t, ht⟩ := extRel'_exists hX d W s
  exact ⟨t, ht, fun t' h' => extRel'_unique hX d h' ht⟩

/-- The extension of `d` to the open `W`. -/
private noncomputable def extAt' (W : X.Opens) (s : Γ(X, W)) : Γ(X, W) :=
  (exists_unique_extRel' hX d W s).exists.choose

private theorem extRel'_extAt' (W : X.Opens) (s : Γ(X, W)) :
    ExtRel' d W s (extAt' hX d W s) :=
  (exists_unique_extRel' hX d W s).exists.choose_spec

private theorem eq_extAt'_of_extRel' {W : X.Opens} {s t : Γ(X, W)} (h : ExtRel' d W s t) :
    t = extAt' hX d W s :=
  extRel'_unique hX d h (extRel'_extAt' hX d W s)

private theorem extAt'_add (W : X.Opens) (s₁ s₂ : Γ(X, W)) :
    extAt' hX d W (s₁ + s₂) = extAt' hX d W s₁ + extAt' hX d W s₂ := by
  symm
  apply eq_extAt'_of_extRel'
  intro W' hW' h1 D hD
  rw [map_add, map_add, map_add, extRel'_extAt' hX d W s₁ W' hW' h1 D hD,
    extRel'_extAt' hX d W s₂ W' hW' h1 D hD]

private theorem extAt'_mul (W : X.Opens) (s₁ s₂ : Γ(X, W)) :
    extAt' hX d W (s₁ * s₂) = s₁ * extAt' hX d W s₂ + s₂ * extAt' hX d W s₁ := by
  symm
  apply eq_extAt'_of_extRel'
  intro W' hW' h1 D hD
  rw [map_add, map_mul, map_mul, map_mul, extRel'_extAt' hX d W s₁ W' hW' h1 D hD,
    extRel'_extAt' hX d W s₂ W' hW' h1 D hD, D.leibniz, smul_eq_mul, smul_eq_mul]

private theorem extAt'_res {W W' : X.Opens} (h : W' ≤ W) (s : Γ(X, W)) :
    resMap h (extAt' hX d W s) = extAt' hX d W' (resMap h s) := by
  apply eq_extAt'_of_extRel'
  intro V hV h1 D hD
  rw [resMap_comp, resMap_comp]
  exact extRel'_extAt' hX d W s V hV (h1.trans h) D hD

include hX in
private theorem extAt'_eq_of_isExt' {W : X.Opens} (hW : IsAffineOpen W)
    {D : Derivation ℤ Γ(X, W) Γ(X, W)} (hD : IsExt' d W D) (s : Γ(X, W)) :
    extAt' hX d W s = D s := by
  symm
  apply eq_extAt'_of_extRel'
  intro W' hW' h1 D' hD'
  exact isExt'_res hX d hW h1 hD hD' s

end Glue

section App

open MMP.Etale

variable {X T : Scheme.{u}} (hX : IsAffineOpen (⊤ : X.Opens)) (g : X ⟶ T) (R' : T.affineOpens)
  (hR : (⊤ : X.Opens) ≤ g ⁻¹ᵁ R'.1) (d : Derivation ℤ Γ(X, ⊤) Γ(X, ⊤))

include hX hR in
private theorem extAt'_app
    (hkill : ∀ r : Γ(T, R'.1), d (g.appLE R'.1 ⊤ hR r) = 0) (V' : T.Opens) (b : Γ(T, V')) :
    extAt' hX d (g ⁻¹ᵁ V') (g.app V' b) = 0 := by
  apply ext_of_local
  intro x hx
  have hgx : g x ∈ V' := hx
  have hR' : g x ∈ R'.1 := hR trivial
  obtain ⟨r, hrV, hxr⟩ := R'.2.exists_basicOpen_le (V := V') ⟨g x, hgx⟩ hR'
  obtain ⟨W'', hW'', hxW'', hW''le⟩ :=
    exists_affine_nhd X (O := g ⁻¹ᵁ (T.basicOpen r)) (x := x) hxr
  refine ⟨W'', hW''le.trans (g.preimage_mono hrV), hxW'', ?_⟩
  obtain ⟨D, hD⟩ := exists_isExt' hX d hW''
  rw [extAt'_res, extAt'_eq_of_isExt' hX d hW'' hD, map_zero]
  have hle : W'' ≤ g ⁻¹ᵁ T.basicOpen r := hW''le
  have hy : resMap (hW''le.trans (g.preimage_mono hrV)) (g.app V' b) =
      (g.appLE (T.basicOpen r) W'' hle).hom (resMap hrV b) := by
    rw [Scheme.Hom.app_eq_appLE, resMap_appLE, appLE_resMap]
  haveI := R'.2.isLocalization_basicOpen r
  obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, hab⟩ := IsLocalization.surj (Submonoid.powers r) (resMap hrV b)
  have hψ : ∀ c : Γ(T, R'.1), (g.appLE (T.basicOpen r) W'' hle).hom
      (algebraMap Γ(T, R'.1) Γ(T, T.basicOpen r) c) =
      resMap (le_top : W'' ≤ ⊤) (g.appLE R'.1 ⊤ hR c) := by
    intro c
    have : algebraMap Γ(T, R'.1) Γ(T, T.basicOpen r) c = resMap (T.basicOpen_le r) c := rfl
    rw [this, appLE_resMap, resMap_appLE]
  have hDc : ∀ c : Γ(T, R'.1), D ((g.appLE (T.basicOpen r) W'' hle).hom
      (algebraMap Γ(T, R'.1) Γ(T, T.basicOpen r) c)) = 0 := by
    intro c
    rw [hψ, hD, hkill, map_zero]
  have hu : IsUnit ((g.appLE (T.basicOpen r) W'' hle).hom
      (algebraMap Γ(T, R'.1) Γ(T, T.basicOpen r) (r ^ n))) :=
    (IsLocalization.map_units Γ(T, T.basicOpen r) (⟨r ^ n, n, rfl⟩ : Submonoid.powers r)).map _
  have key := congrArg (g.appLE (T.basicOpen r) W'' hle).hom hab
  rw [map_mul] at key
  rw [hy]
  have hl := D.leibniz ((g.appLE (T.basicOpen r) W'' hle).hom (resMap hrV b))
    ((g.appLE (T.basicOpen r) W'' hle).hom (algebraMap Γ(T, R'.1) Γ(T, T.basicOpen r) (r ^ n)))
  rw [key, hDc, hDc (r ^ n)] at hl
  simp only [smul_zero, zero_add, smul_eq_mul, mul_zero] at hl
  exact (hu.mul_right_eq_zero).1 hl.symm

private theorem resMap_refl' (W : X.Opens) (s : Γ(X, W)) :
    resMap (le_refl W) s = s := by
  simp [resMap]

include hX hR in
/-- A global derivation of an affine scheme killing the image of an affine open of the base is the
value on global sections of a derivation of the structure presheaf relative to `g`. -/
private theorem exists_presheafDerivation
    (hkill : ∀ r : Γ(T, R'.1), d (g.appLE R'.1 ⊤ hR r) = 0) (I : X.IdealSheafData)
    (hI : ∀ x ∈ I.ideal ⟨⊤, hX⟩, d x ∈ I.ideal ⟨⊤, hX⟩) :
    ∃ δ : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c,
      (∀ s, δ.d (X := op ⊤) s = d s) ∧
      (∀ (W : X.Opens) (_ : IsAffineOpen W) (D : Derivation ℤ Γ(X, W) Γ(X, W)),
        IsExt' d W D → ∀ s, δ.d (X := op W) s = D s) ∧ MMP.IsLogDerivation I δ := by
  let δ : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c :=
    { d := fun {W} => AddMonoidHom.mk' (extAt' hX d W.unop) (extAt'_add hX d W.unop)
      d_mul := fun {W} a b => extAt'_mul hX d W.unop a b
      d_map := fun {W W'} f x => (extAt'_res hX d (leOfHom f.unop) x).symm
      d_app := fun {V} b => extAt'_app hX g R' hR d hkill V.unop b }
  have hδ : ∀ (W : X.Opens) (_ : IsAffineOpen W) (D : Derivation ℤ Γ(X, W) Γ(X, W)),
      IsExt' d W D → ∀ s, δ.d (X := op W) s = D s :=
    fun W hW D hD s => extAt'_eq_of_isExt' hX d hW hD s
  refine ⟨δ, ?_, hδ, ?_⟩
  · intro s
    exact hδ ⊤ hX d (fun p => by rw [resMap_refl', resMap_refl']) s
  · intro V a ha
    obtain ⟨D, hD⟩ := exists_isExt' hX d V.2
    show δ.d (X := op V.1) a ∈ I.ideal V
    rw [hδ V.1 V.2 D hD]
    have key : ∀ a' : Γ(X, V.1), a' ∈ I.ideal V → D a' ∈ I.ideal V := by
      intro a' ha'
      rw [← I.map_ideal (U := V) (V := ⟨⊤, hX⟩) (show V.1 ≤ ⊤ from le_top)] at ha' ⊢
      induction ha' using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j, hj, rfl⟩ := hx
        show D (resMap (le_top : V.1 ≤ ⊤) j) ∈ _
        rw [hD]
        exact Ideal.mem_map_of_mem _ (hI j hj)
      | zero => rw [map_zero]; exact Ideal.zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ hx hy
      | smul c x hxm hx =>
        change D (c * x) ∈ _
        rw [D.leibniz]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ c hx) (Ideal.mul_mem_right _ _ hxm)
    exact key a ha

include hR in
private theorem presheafDerivation_kills
    (δ : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c) (r : Γ(T, R'.1)) :
    δ.d (X := op ⊤) (g.appLE R'.1 ⊤ hR r) = 0 := by
  have h1 : g.appLE R'.1 ⊤ hR r = resMap hR (g.app R'.1 r) := by
    rw [Scheme.Hom.app_eq_appLE, resMap_appLE]
  rw [h1]
  have := δ.d_map (homOfLE hR).op (g.app R'.1 r)
  have h2 := δ.d_app (X := op R'.1) r
  show δ.d (resMap hR (g.app R'.1 r)) = 0
  refine this.trans ?_
  have h3 : δ.d (g.app R'.1 r) = 0 := h2
  rw [h3]
  exact map_zero _

/-- Transport of a `ℤ`-derivation along a ring isomorphism. -/
private def conjDer {P Q : Type*} [CommRing P] [CommRing Q] (e : P ≃+* Q) (d : Derivation ℤ P P) :
    Derivation ℤ Q Q :=
  Derivation.mk'
    { toFun := fun q => e (d (e.symm q))
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp }
    (fun a b => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, RingEquiv.symm_apply_apply,
        Derivation.leibniz, smul_eq_mul, map_add, RingEquiv.apply_symm_apply])

private theorem conjDer_apply {P Q : Type*} [CommRing P] [CommRing Q] (e : P ≃+* Q)
    (d : Derivation ℤ P P) (q : Q) : conjDer e d q = e (d (e.symm q)) := rfl

include hX hR in
/-- The derivations of the ring of global sections of an affine scheme `X` over an affine open of
the base that come from logarithmic derivations of the structure presheaf. -/
private theorem exists_presheafDerivation_iff {Q : CommRingCat.{u}} (E : Γ(X, ⊤) ≅ Q)
    (I : X.IdealSheafData) (d : Derivation ℤ Q Q) :
    (∃ δ : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c,
      MMP.IsLogDerivation I δ ∧ ∀ a, d a = E.hom (δ.d (X := op ⊤) (E.inv a))) ↔
    ((∀ r : Γ(T, R'.1), d (E.hom (g.appLE R'.1 ⊤ hR r)) = 0) ∧
      ∀ x ∈ (I.ideal ⟨⊤, hX⟩).map E.hom.hom, d x ∈ (I.ideal ⟨⊤, hX⟩).map E.hom.hom) := by
  let e : Γ(X, ⊤) ≃+* Q := E.commRingCatIsoToRingEquiv
  have hsurj : Function.Surjective E.hom.hom := (ConcreteCategory.bijective_of_isIso E.hom).2
  constructor
  · rintro ⟨δ, hδ, hd⟩
    refine ⟨fun r => ?_, fun x hx => ?_⟩
    · have h0 := presheafDerivation_kills g R' hR δ r
      rw [hd, Iso.hom_inv_id_apply]
      have h0' : δ.d (X := op ⊤) (g.appLE R'.1 ⊤ hR r) = (0 : Γ(X, ⊤)) := h0
      exact (congrArg (fun y : Γ(X, ⊤) => E.hom y) h0').trans (map_zero _)
    · have hmem : ∀ y ∈ I.ideal ⟨⊤, hX⟩, δ.d (X := op ⊤) y ∈ I.ideal ⟨⊤, hX⟩ :=
        fun y hy => hδ ⟨⊤, hX⟩ y hy
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, hj, rfl⟩ := hy
        rw [hd]
        show E.hom (δ.d (E.inv (E.hom j))) ∈ _
        rw [Iso.hom_inv_id_apply]
        exact Ideal.mem_map_of_mem _ (hmem j hj)
      | zero => rw [map_zero]; exact Ideal.zero_mem _
      | add y z _ _ hy hz => rw [map_add]; exact Ideal.add_mem _ hy hz
      | smul c y hym hy =>
        change d (c * y) ∈ _
        rw [d.leibniz]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ c hy) (Ideal.mul_mem_right _ _ hym)
  · rintro ⟨hk, hJ⟩
    obtain ⟨δ, h1, -, h3⟩ := exists_presheafDerivation hX g R' hR (conjDer e.symm d)
      (fun r => by
        show E.inv (d (E.hom (g.appLE R'.1 ⊤ hR r))) = 0
        rw [hk, map_zero])
      I (fun x hx => by
        show E.inv (d (E.hom x)) ∈ I.ideal ⟨⊤, hX⟩
        obtain ⟨z, hz, hz'⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).1
          (hJ (E.hom x) (Ideal.mem_map_of_mem _ hx))
        rw [← hz', Iso.hom_inv_id_apply]
        exact hz)
    refine ⟨δ, h3, fun a => ?_⟩
    rw [h1]
    show d a = E.hom (E.inv (d (E.hom (E.inv a))))
    rw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]

end App

/-! ### Finiteness from the toroidal charts -/

section Descent

open KaehlerDifferential

/-- Descent of noetherianity and of finiteness of the Kähler differentials along a finite
jointly surjective family of étale algebras. -/
private theorem desc {R₀ A : Type u} [CommRing R₀] [CommRing A] [Algebra R₀ A]
    {ι : Type u} [Fintype ι] (C : ι → Type u) [∀ j, CommRing (C j)] [∀ j, Algebra A (C j)]
    [∀ j, Algebra R₀ (C j)] [∀ j, IsScalarTower R₀ A (C j)]
    [∀ j, Algebra.Etale A (C j)] [∀ j, IsNoetherianRing (C j)]
    [∀ j, Algebra.FinitePresentation R₀ (C j)]
    (hcov : ∀ p : PrimeSpectrum A, ∃ j, p ∈ Set.range (PrimeSpectrum.comap (algebraMap A (C j)))) :
    IsNoetherianRing A ∧ Module.Finite A Ω[A⁄R₀] := by
  classical
  have hflat : Module.Flat A (∀ j, C j) := by
    have : Module.Flat A (DirectSum ι C) := inferInstance
    exact Module.Flat.of_linearEquiv (DirectSum.linearEquivFunOnFintype A ι C).symm
  have hsurj : Function.Surjective (PrimeSpectrum.comap (algebraMap A (∀ j, C j))) := by
    intro p
    obtain ⟨j, q, hq⟩ := hcov p
    refine ⟨(q).comap (Pi.evalRingHom C j), ?_⟩
    rw [← hq]
    rfl
  haveI : Module.FaithfullyFlat A (∀ j, C j) := Module.FaithfullyFlat.of_comap_surjective hsurj
  haveI : Algebra.FormallyEtale A (∀ j, C j) :=
    (Algebra.FormallyEtale.pi_iff C).2 fun j => inferInstance
  haveI : IsNoetherianRing (∀ j, C j) := inferInstance
  haveI : Algebra.FinitePresentation R₀ (∀ j, C j) := Algebra.FinitePresentation.pi C
  refine ⟨?_, ?_⟩
  · have h : IsNoetherian (∀ j, C j) ((∀ j, C j) ⊗[A] A) :=
      isNoetherian_of_linearEquiv
        (TensorProduct.AlgebraTensorModule.rid A (∀ j, C j) (∀ j, C j)).symm
    exact Submodule.IsNoetherian.of_isNoetherian_tensorProduct_of_faithfullyFlat h
  · haveI : Module.Finite (∀ j, C j) Ω[(∀ j, C j)⁄R₀] := inferInstance
    haveI : Module.Finite (∀ j, C j) ((∀ j, C j) ⊗[A] Ω[A⁄R₀]) :=
      Module.Finite.equiv (tensorKaehlerEquivOfFormallyEtale R₀ A (∀ j, C j)).symm
    exact Module.Finite.of_finite_tensorProduct_of_faithfullyFlat (∀ j, C j)

end Descent

section Charts

open CategoryTheory.Limits

variable {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
  {DB : MMP.Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}

private theorem chart_ringHom_fp (c : MMP.ToroidalChartOverBase sB DB f DW w) :
    (AddMonoidAlgebra.mapDomainRingHom k c.θ).FinitePresentation := by
  haveI : AddMonoid.FG c.Q := inferInstance
  have h1 : Algebra.FiniteType k (AddMonoidAlgebra k c.Q) := inferInstance
  have h2 : (algebraMap k (AddMonoidAlgebra k c.Q)).FiniteType :=
    RingHom.finiteType_algebraMap.2 h1
  have h3 : (AddMonoidAlgebra.mapDomainRingHom k c.θ).FiniteType := by
    refine RingHom.FiniteType.of_comp_finiteType
      (f := algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) ?_
    have : (AddMonoidAlgebra.mapDomainRingHom k c.θ).comp
        (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) =
        algebraMap k (AddMonoidAlgebra k c.Q) :=
      (AddMonoidAlgebra.mapDomainAlgHom k k c.θ).comp_algebraMap
    rw [this]; exact h2
  haveI : IsNoetherianRing (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) :=
    inferInstanceAs (IsNoetherianRing (MvPolynomial (ULift.{u} (Fin c.r)) k))
  exact (RingHom.FinitePresentation.of_finiteType).1 h3

private theorem chart_lfp (c : MMP.ToroidalChartOverBase sB DB f DW w) :
    LocallyOfFinitePresentation (c.φ ≫ f) := by
  haveI := c.etale_φ
  haveI := c.etale_ψ
  haveI : LocallyOfFinitePresentation
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2 (chart_ringHom_fp c)
  rw [← c.pr_comp_ψ]
  infer_instance

private instance snd_lft {V X Y : Scheme.{u}} (u : V ⟶ X) (g : Y ⟶ X) [Smooth u] :
    LocallyOfFiniteType (pullback.snd u g) := by
  haveI : LocallyOfFiniteType u := inferInstance
  infer_instance

private theorem lft_chain {U P Z S : Scheme.{u}} {N : Type u} [Finite N] (ψ : U ⟶ 𝔸(N; P))
    [Etale ψ] (a : P ⟶ Z) [LocallyOfFiniteType a] (z : Z ⟶ S) [LocallyOfFiniteType z] :
    LocallyOfFiniteType (ψ ≫ (𝔸(N; P) ↘ P) ≫ a ≫ z) := by
  infer_instance

private theorem chart_isLocallyNoetherian (c : MMP.ToroidalChartOverBase sB DB f DW w) :
    IsLocallyNoetherian c.U := by
  haveI := c.etale_φ
  haveI := c.etale_ψ
  haveI := c.isBaseChart.smooth
  haveI : AddMonoid.FG c.Q := inferInstance
  haveI h1 : Algebra.FiniteType k (AddMonoidAlgebra k c.Q) := inferInstance
  haveI : LocallyOfFiniteType
      (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k c.Q)))) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
      (RingHom.finiteType_algebraMap.2 h1)
  haveI : IsLocallyNoetherian (Spec (CommRingCat.of k)) := inferInstance
  let s : c.U ⟶ Spec (CommRingCat.of k) := c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫
    pullback.snd (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
        fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
        CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶ Γ(c.V.toScheme, ⊤)))
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))) ≫
    Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k c.Q)))
  haveI : LocallyOfFiniteType s := lft_chain c.ψ _ _
  exact LocallyOfFiniteType.isLocallyNoetherian s

end Charts

section Cover

open KaehlerDifferential

private theorem comap_primeIdealOf {X Y : Scheme.{u}} (φ : X ⟶ Y) {V : Y.Opens} {W : X.Opens}
    (hV : IsAffineOpen V) (hW : IsAffineOpen W) (h : W ≤ φ ⁻¹ᵁ V) (u : W) :
    PrimeSpectrum.comap (φ.appLE V W h).hom (hW.primeIdealOf u) =
      hV.primeIdealOf ⟨φ u, h u.2⟩ := by
  apply hV.fromSpec.isOpenEmbedding.injective
  rw [hV.fromSpec_primeIdealOf]
  have e : ((Spec.map (φ.appLE V W h)) ≫ hV.fromSpec).base (hW.primeIdealOf u) =
      (hW.fromSpec ≫ φ).base (hW.primeIdealOf u) := by
    rw [IsAffineOpen.SpecMap_appLE_fromSpec φ hV hW h]
  have e2 : hW.fromSpec (hW.primeIdealOf u) = u := hW.fromSpec_primeIdealOf u
  calc hV.fromSpec (PrimeSpectrum.comap (φ.appLE V W h).hom (hW.primeIdealOf u))
      = ((Spec.map (φ.appLE V W h)) ≫ hV.fromSpec).base (hW.primeIdealOf u) := rfl
    _ = (hW.fromSpec ≫ φ).base (hW.primeIdealOf u) := e
    _ = φ (hW.fromSpec (hW.primeIdealOf u)) := rfl
    _ = φ u := by rw [e2]

private theorem isOpenMap_of_etale {X Y : Scheme.{u}} (f : X ⟶ Y) (h : Etale f) :
    IsOpenMap f.base := by
  haveI := h
  haveI : Flat f := inferInstance
  haveI : LocallyOfFinitePresentation f := inferInstance
  haveI : UniversallyOpen f := UniversallyOpen.of_flat f
  exact f.isOpenMap

private theorem primeIdealOf_fromSpec {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (p : PrimeSpectrum Γ(X, U)) (hp : hU.fromSpec p ∈ U) :
    hU.primeIdealOf ⟨hU.fromSpec p, hp⟩ = p :=
  hU.fromSpec.isOpenEmbedding.injective (hU.fromSpec_primeIdealOf ⟨hU.fromSpec p, hp⟩)

private theorem fromSpec_mem {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (p : PrimeSpectrum Γ(X, U)) : hU.fromSpec p ∈ U := by
  have h : hU.fromSpec p ∈ Set.range hU.fromSpec := ⟨p, rfl⟩
  rw [hU.range_fromSpec] at h
  exact h

variable {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
  {DB : MMP.Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}

private theorem exists_chart_affine (hW : MMP.IsLogSmoothOver sB DB f DW) (A : W.affineOpens) :
    ∀ w : A.1, ∃ (c : MMP.ToroidalChartOverBase sB DB f DW w) (u : c.U)
      (C : c.U.Opens), IsAffineOpen C ∧ u ∈ C ∧ C ≤ c.φ ⁻¹ᵁ A.1 ∧ c.φ u = w := by
  intro w
  obtain ⟨c⟩ := hW.nonempty_toroidalChartOverBase w
  obtain ⟨u, hu⟩ := c.mem_range
  have hu' : u ∈ c.φ ⁻¹ᵁ A.1 := by
    show c.φ u ∈ A.1
    rw [show c.φ u = (w : W) from hu]
    exact w.2
  obtain ⟨C, hC, huC, hCsub⟩ := exists_isAffineOpen_mem_and_subset hu'
  exact ⟨c, u, C, hC, huC, hCsub, hu⟩

/-- The ring of sections over an affine open of a log smooth scheme is noetherian, and its Kähler
differentials over the sections of an affine open of the base are finitely generated. -/
private theorem finiteness (hW : MMP.IsLogSmoothOver sB DB f DW) (R : B.affineOpens)
    (A : W.affineOpens) (hA : A.1 ≤ f ⁻¹ᵁ R.1) :
    letI : Algebra Γ(B, R.1) Γ(W, A.1) := (f.appLE R.1 A.1 hA).hom.toAlgebra
    IsNoetherianRing Γ(W, A.1) ∧ Module.Finite Γ(W, A.1) Ω[Γ(W, A.1)⁄Γ(B, R.1)] := by
  letI : Algebra Γ(B, R.1) Γ(W, A.1) := (f.appLE R.1 A.1 hA).hom.toAlgebra
  choose c u C haff huC hle hu using exists_chart_affine hW A
  let S : A.1 → Set W := fun w => (c w).φ.base '' ((C w : Set (c w).U))
  have hopen : ∀ w, IsOpen (S w) := fun w =>
    isOpenMap_of_etale (c w).φ (c w).etale_φ _ (C w).isOpen
  have hcov : (A.1 : Set W) ⊆ ⋃ w, S w := by
    intro x hx
    exact Set.mem_iUnion.2 ⟨⟨x, hx⟩, u ⟨x, hx⟩, huC ⟨x, hx⟩, hu ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ := IsCompact.elim_finite_subcover A.2.isCompact S hopen hcov
  let C' : t → Type u := fun j => Γ((c j.1).U, C j.1)
  letI : ∀ j : t, Algebra Γ(W, A.1) (C' j) := fun j =>
    ((c j.1).φ.appLE A.1 (C j.1) (hle j.1)).hom.toAlgebra
  letI : ∀ j : t, Algebra Γ(B, R.1) (C' j) := fun j =>
    (algebraMap Γ(W, A.1) (C' j)).comp (algebraMap Γ(B, R.1) Γ(W, A.1)) |>.toAlgebra
  haveI : ∀ j : t, IsScalarTower Γ(B, R.1) Γ(W, A.1) (C' j) := fun j =>
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : ∀ j : t, Algebra.Etale Γ(W, A.1) (C' j) := fun j => by
    exact RingHom.Etale.toAlgebra (HasRingHomProperty.appLE @Etale (c j.1).φ (c j.1).etale_φ
      ⟨A.1, A.2⟩ ⟨C j.1, haff j.1⟩ (hle j.1))
  haveI : ∀ j : t, IsNoetherianRing (C' j) := fun j => by
    haveI := chart_isLocallyNoetherian (c j.1)
    exact IsLocallyNoetherian.component_noetherian ⟨C j.1, haff j.1⟩
  haveI : ∀ j : t, Algebra.FinitePresentation Γ(B, R.1) (C' j) := fun j => by
    have hle' : C j.1 ≤ ((c j.1).φ ≫ f) ⁻¹ᵁ R.1 :=
      (hle j.1).trans (((c j.1).φ).preimage_mono hA)
    haveI := chart_lfp (c j.1)
    have := HasRingHomProperty.appLE @LocallyOfFinitePresentation ((c j.1).φ ≫ f) inferInstance
      ⟨R.1, R.2⟩ ⟨C j.1, haff j.1⟩ hle'
    have e : (((c j.1).φ ≫ f).appLE R.1 (C j.1) hle').hom =
        ((c j.1).φ.appLE A.1 (C j.1) (hle j.1)).hom.comp (f.appLE R.1 A.1 hA).hom := by
      rw [← Scheme.Hom.appLE_comp_appLE (c j.1).φ f R.1 A.1 (C j.1) hA (hle j.1)]
      rfl
    rwa [e] at this
  refine desc (R₀ := Γ(B, R.1)) (A := Γ(W, A.1)) (ι := t) C' ?_
  intro p
  have hpA : A.2.fromSpec p ∈ A.1 := fromSpec_mem A.2 p
  have hx : A.2.fromSpec p ∈ ⋃ i ∈ t, S i := ht hpA
  simp only [Set.mem_iUnion] at hx
  obtain ⟨i, hi, u', hu'C, hu'φ⟩ := hx
  refine ⟨⟨i, hi⟩, (haff i).primeIdealOf ⟨u', hu'C⟩, ?_⟩
  have h1 := comap_primeIdealOf (c i).φ A.2 (haff i) (hle i) ⟨u', hu'C⟩
  have h2 : (A.2.primeIdealOf ⟨(c i).φ u', (hle i) hu'C⟩) = p := by
    have := primeIdealOf_fromSpec A.2 p hpA
    rw [← this]
    congr 1
    exact Subtype.ext hu'φ
  exact h1.trans h2

end Cover

/-! ### Reducedness and comparison of ideals -/

section Ideals

open CategoryTheory.Limits

/-- Étale morphisms over a field have reduced source. -/
private lemma isReduced_of_etale_field {K : Type u} [Field K] {F : Scheme.{u}}
    (s : F ⟶ Spec (.of K)) [Etale s] : IsReduced F := by
  haveI : ∀ y : F, _root_.IsReduced (F.presheaf.stalk y) := fun y => by
    obtain ⟨K', _, _, _, _, j, hj, hr, -⟩ :=
      MMP.Etale.exists_isOpenImmersion_spec_field_of_etale s y
    obtain ⟨s0, hs0⟩ : y ∈ Set.range j := by rw [hr]; rfl
    subst hs0
    haveI : _root_.IsReduced ((Spec (.of K')).presheaf.stalk s0) := inferInstance
    haveI : IsIso (j.stalkMap s0) := (IsOpenImmersion.iff_isIso_stalkMap.1 hj).2 s0
    exact isReduced_of_injective (j.stalkMap s0).hom
      (ConcreteCategory.bijective_of_isIso (j.stalkMap s0)).1
  exact isReduced_of_isReduced_stalk F

/-- Étale over a reduced locally noetherian scheme implies reduced. -/
private lemma isReduced_of_etale {T Z : Scheme.{u}} (m : T ⟶ Z) [Etale m] [IsReduced Z]
    [IsLocallyNoetherian Z] : IsReduced T := by
  haveI : GeometricallyReduced m := ⟨fun K _ y Z' fst snd hP => by
    haveI : Etale snd := MorphismProperty.of_isPullback hP inferInstance
    exact isReduced_of_etale_field snd⟩
  exact GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian m

/-- The extension of a radical ideal of a noetherian ring along an étale map is radical. -/
private theorem isRadical_map_of_etale {A A' : Type u} [CommRing A] [CommRing A']
    [Algebra A A'] [IsNoetherianRing A] [Algebra.Etale A A'] (J : Ideal A) (hJ : J.IsRadical) :
    (J.map (algebraMap A A')).IsRadical := by
  rw [Ideal.isRadical_iff_quotient_reduced] at hJ ⊢
  haveI : Algebra.Etale (A ⧸ J) (A' ⧸ J.map (algebraMap A A')) :=
    Algebra.Etale.of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor A' J).symm
  haveI : Etale (Spec.map (CommRingCat.ofHom
      (algebraMap (A ⧸ J) (A' ⧸ J.map (algebraMap A A'))))) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).2 (RingHom.etale_algebraMap.2 inferInstance)
  haveI : IsReduced (Spec (CommRingCat.of (A ⧸ J))) := inferInstance
  haveI : IsLocallyNoetherian (Spec (CommRingCat.of (A ⧸ J))) := inferInstance
  have := isReduced_of_etale (Spec.map (CommRingCat.ofHom
      (algebraMap (A ⧸ J) (A' ⧸ J.map (algebraMap A A')))))
  exact (affine_isReduced_iff (CommRingCat.of (A' ⧸ J.map (algebraMap A A')))).1 this

private theorem appLE_topIso {X T : Scheme.{u}} (h : X ⟶ T) (U : X.Opens) {R' : T.Opens}
    (hU : U ≤ h ⁻¹ᵁ R') (hU' : (⊤ : U.toScheme.Opens) ≤ (U.ι ≫ h) ⁻¹ᵁ R') (r : Γ(T, R')) :
    U.topIso.hom ((U.ι ≫ h).appLE R' ⊤ hU' r) = h.appLE R' U hU r := by
  have e1 : (U.ι ≫ h).appLE R' ⊤ hU' = h.appLE R' U hU ≫ U.ι.appLE U ⊤ (by simp) :=
    (Scheme.Hom.appLE_comp_appLE U.ι h R' U ⊤ hU (by simp)).symm
  have e2 : U.ι.appLE U ⊤ (by simp) = U.topIso.inv := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    rfl
  rw [e1, e2, CommRingCat.comp_apply]
  exact Iso.inv_hom_id_apply U.topIso _

private theorem ideal_comap_ι_top {W : Scheme.{u}} (I : W.IdealSheafData) (A : W.affineOpens) :
    ((I.comap A.1.ι).ideal ⟨⊤, isAffineOpen_top _⟩).map A.1.topIso.hom.hom = I.ideal A := by
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Scheme.Opens.ι_appIso]
  have h : A.1 ≤ A.1.ι ''ᵁ ⊤ := by simp
  have key := I.map_ideal (U := A)
    (V := ⟨A.1.ι ''ᵁ ⊤, (isAffineOpen_top _).image_of_isOpenImmersion A.1.ι⟩) h
  refine Eq.trans ?_ key
  have e : A.1.topIso.hom.hom = (W.presheaf.map (homOfLE h).op).hom := by
    rw [Scheme.Opens.topIso_hom]
    rfl
  rw [e]
  rfl

private theorem isRadical_ideal_of_isReduced {W : Scheme.{u}} (I : W.IdealSheafData)
    (hI : IsReduced I.subscheme) (A : W.affineOpens) : (I.ideal A).IsRadical := by
  have e : I = I.radical := by
    have h1 := Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme I I.support rfl
    exact h1.trans (Scheme.IdealSheafData.vanishingIdeal_support (I := I))
  have h2 := I.radical_ideal A
  rw [← e] at h2
  exact Ideal.radical_eq_iff.1 h2.symm

end Ideals

section Main

/-- The set of global derivations coming from logarithmic derivations of an affine open `U`
relative to `h ≫ ι`, described algebraically. -/
private theorem span_set_eq {X T : Scheme.{u}} (h : X ⟶ T) (R' : T.affineOpens)
    (U : X.affineOpens) (hU : U.1 ≤ h ⁻¹ᵁ R'.1) (I : X.IdealSheafData) :
    {d : Derivation ℤ Γ(X, U.1) Γ(X, U.1) |
      ∃ δ : (PresheafOfModulesOfCommRing.unit U.1.toScheme.presheaf).Derivation (U.1.ι ≫ h).c,
        MMP.IsLogDerivation (I.comap U.1.ι) δ ∧
          ∀ a, d a = U.1.topIso.hom (δ.d (X := op ⊤) (U.1.topIso.inv a))} =
    {d | (∀ r : Γ(T, R'.1), d (h.appLE R'.1 U.1 hU r) = 0) ∧
      ∀ x ∈ I.ideal U, d x ∈ I.ideal U} := by
  haveI : IsAffine U.1.toScheme := U.2
  have hR : (⊤ : U.1.toScheme.Opens) ≤ (U.1.ι ≫ h) ⁻¹ᵁ R'.1 := fun x _ => hU x.2
  ext d
  simp only [Set.mem_setOf_eq]
  rw [exists_presheafDerivation_iff (isAffineOpen_top U.1.toScheme) (U.1.ι ≫ h) R' hR
    U.1.topIso (I.comap U.1.ι) d]
  refine and_congr (forall_congr' fun r => ?_) ?_
  · rw [appLE_topIso h U.1 hU hR r]
  · rw [ideal_comap_ι_top I U]

end Main

end LogDerEtaleAux

namespace MMP

/-- **Logarithmic derivations along étale maps.** Let `(W, D_W, f)` be a log smooth `B`-scheme,
`φ : U ⟶ W` étale, and give `U` the boundary `φ⁻¹(D_W)_red` and structure morphism `φ ≫ f`. For
affine opens `Spec R ⊆ B`, `Spec A ⊆ f⁻¹(Spec R)` and `Spec A' ⊆ φ⁻¹(Spec A)`, the map
`A' ⊗_A 𝒟_{W/B}(Spec A) → 𝒟_{U/B}(Spec A')`, `a' ⊗ δ ↦ a' ext(δ)`, is an isomorphism. Here the
logarithmic derivations over an affine open are recorded by the derivations they induce on the
ring of sections. -/
@[mmp "lem_tzn1_log_derivations_etale"]
public theorem IsLogSmoothOver.exists_linearEquiv_tensorProduct_logDerivations {k : Type u}
    [Field k] {B W U : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW) (φ : U ⟶ W) [Etale φ]
    (R : B.affineOpens) (A : W.affineOpens) (hA : A.1 ≤ f ⁻¹ᵁ R.1)
    (A' : U.affineOpens) (hA' : A'.1 ≤ φ ⁻¹ᵁ A.1) :
    letI : Algebra Γ(W, A.1) Γ(U, A'.1) := (φ.appLE A.1 A'.1 hA').hom.toAlgebra
    let MW : Submodule Γ(W, A.1) (Derivation ℤ Γ(W, A.1) Γ(W, A.1)) := Submodule.span _
      {d | ∃ δ : (PresheafOfModulesOfCommRing.unit A.1.toScheme.presheaf).Derivation
          (A.1.ι ≫ f).c,
        IsLogDerivation (DW.comap A.1.ι) δ ∧
          ∀ a, d a = A.1.topIso.hom (δ.d (X := op ⊤) (A.1.topIso.inv a))}
    let MU : Submodule Γ(U, A'.1) (Derivation ℤ Γ(U, A'.1) Γ(U, A'.1)) := Submodule.span _
      {d | ∃ δ : (PresheafOfModulesOfCommRing.unit A'.1.toScheme.presheaf).Derivation
          (A'.1.ι ≫ (φ ≫ f)).c,
        IsLogDerivation ((DW.comap φ).radical.comap A'.1.ι) δ ∧
          ∀ a, d a = A'.1.topIso.hom (δ.d (X := op ⊤) (A'.1.topIso.inv a))}
    ∃ e : Γ(U, A'.1) ⊗[Γ(W, A.1)] MW ≃ₗ[Γ(U, A'.1)] MU,
      ∀ (a' : Γ(U, A'.1)) (d : MW) (a : Γ(W, A.1)),
        (e (a' ⊗ₜ d) : Derivation ℤ Γ(U, A'.1) Γ(U, A'.1)) (algebraMap _ _ a) =
          a' * algebraMap _ _ ((d : Derivation ℤ Γ(W, A.1) Γ(W, A.1)) a) := by
  intro MW MU
  letI inst : Algebra Γ(W, A.1) Γ(U, A'.1) := (φ.appLE A.1 A'.1 hA').hom.toAlgebra
  letI instR : Algebra Γ(B, R.1) Γ(W, A.1) := (f.appLE R.1 A.1 hA).hom.toAlgebra
  letI instR' : Algebra Γ(B, R.1) Γ(U, A'.1) :=
    ((algebraMap Γ(W, A.1) Γ(U, A'.1)).comp (algebraMap Γ(B, R.1) Γ(W, A.1))).toAlgebra
  haveI : IsScalarTower Γ(B, R.1) Γ(W, A.1) Γ(U, A'.1) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨hNoeth, hFin⟩ := LogDerEtaleAux.finiteness hW R A hA
  haveI : IsNoetherianRing Γ(W, A.1) := hNoeth
  haveI : Module.Finite Γ(W, A.1) Ω[Γ(W, A.1)⁄Γ(B, R.1)] := hFin
  haveI : Module.FinitePresentation Γ(W, A.1) Ω[Γ(W, A.1)⁄Γ(B, R.1)] :=
    Module.finitePresentation_of_finite _ _
  haveI : Algebra.Etale Γ(W, A.1) Γ(U, A'.1) :=
    RingHom.Etale.toAlgebra
      (HasRingHomProperty.appLE @Etale φ inferInstance ⟨A.1, A.2⟩ ⟨A'.1, A'.2⟩ hA')
  have hJrad : (DW.ideal A).IsRadical :=
    LogDerEtaleAux.isRadical_ideal_of_isReduced DW hW.isReduced A
  have hJfg : (DW.ideal A).FG := IsNoetherian.noetherian _
  obtain ⟨e, he⟩ := LogDerEtaleAux.exists_logEquiv Γ(B, R.1) Γ(W, A.1) Γ(U, A'.1)
    (DW.ideal A) hJfg
  have hMW : MW = (LogDerEtaleAux.logSub Γ(B, R.1) Γ(W, A.1) (DW.ideal A)).map
      (LogDerEtaleAux.toInt Γ(B, R.1) Γ(W, A.1)) :=
    LogDerEtaleAux.span_eq_map_toInt _ _ _ _ (LogDerEtaleAux.span_set_eq f R A hA DW)
  have hRU : A'.1 ≤ (φ ≫ f) ⁻¹ᵁ R.1 := hA'.trans (φ.preimage_mono hA)
  have hideal : ((DW.comap φ).radical).ideal A' =
      (DW.ideal A).map (algebraMap Γ(W, A.1) Γ(U, A'.1)) := by
    rw [Scheme.IdealSheafData.radical_ideal, Stacks.IdealSheaf.ideal_comap_appLE DW φ A A' hA']
    exact Ideal.radical_eq_iff.2 (LogDerEtaleAux.isRadical_map_of_etale _ hJrad)
  have hr : ∀ r : Γ(B, R.1), ((φ ≫ f).appLE R.1 A'.1 hRU) r =
      algebraMap Γ(B, R.1) Γ(U, A'.1) r := fun r => by
    rw [← Scheme.Hom.appLE_comp_appLE φ f R.1 A.1 A'.1 hA hA']
    rfl
  have hMU : MU = (LogDerEtaleAux.logSub Γ(B, R.1) Γ(U, A'.1)
      ((DW.ideal A).map (algebraMap Γ(W, A.1) Γ(U, A'.1)))).map
      (LogDerEtaleAux.toInt Γ(B, R.1) Γ(U, A'.1)) := by
    refine LogDerEtaleAux.span_eq_map_toInt _ _ _ _ ?_
    have h1 := LogDerEtaleAux.span_set_eq (φ ≫ f) R A' hRU ((DW.comap φ).radical)
    refine h1.trans ?_
    ext d
    simp only [Set.mem_setOf_eq, hideal, hr]
  obtain ⟨eW, hdW⟩ := LogDerEtaleAux.exists_linearEquiv_of_eq_map Γ(B, R.1) Γ(W, A.1)
    (DW.ideal A) hMW
  obtain ⟨eU, hεU⟩ := LogDerEtaleAux.exists_linearEquiv_of_eq_map Γ(B, R.1) Γ(U, A'.1)
    ((DW.ideal A).map (algebraMap Γ(W, A.1) Γ(U, A'.1))) hMU
  have hdU : ∀ y : LogDerEtaleAux.logSub Γ(B, R.1) Γ(U, A'.1)
      ((DW.ideal A).map (algebraMap Γ(W, A.1) Γ(U, A'.1))),
      ((eU.symm y : MU) : Derivation ℤ Γ(U, A'.1) Γ(U, A'.1)) =
        LogDerEtaleAux.toInt Γ(B, R.1) Γ(U, A'.1)
          (y : Derivation Γ(B, R.1) Γ(U, A'.1) Γ(U, A'.1)) := fun y => by
    rw [← hεU (eU.symm y), LinearEquiv.apply_symm_apply]
  refine ⟨(TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl _ _) eW) ≪≫ₗ e ≪≫ₗ
    eU.symm, ?_⟩
  intro a' d a
  simp only [LinearEquiv.trans_apply, TensorProduct.AlgebraTensorModule.congr_tmul,
    LinearEquiv.refl_apply]
  rw [hdU]
  have h1 : ((e (a' ⊗ₜ eW d) : LogDerEtaleAux.logSub Γ(B, R.1) Γ(U, A'.1)
      ((DW.ideal A).map (algebraMap Γ(W, A.1) Γ(U, A'.1)))) :
      Derivation Γ(B, R.1) Γ(U, A'.1) Γ(U, A'.1)) =
      LogDerEtaleAux.derEquiv Γ(B, R.1) Γ(W, A.1) Γ(U, A'.1)
        (a' ⊗ₜ (eW d : Derivation Γ(B, R.1) Γ(W, A.1) Γ(W, A.1))) := he a' (eW d)
  have h3 : ((eW d : Derivation Γ(B, R.1) Γ(W, A.1) Γ(W, A.1)) a) =
      (d : Derivation ℤ Γ(W, A.1) Γ(W, A.1)) a :=
    congrArg (fun D : Derivation ℤ Γ(W, A.1) Γ(W, A.1) => D a) (hdW d)
  show ((e (a' ⊗ₜ eW d) : Derivation Γ(B, R.1) Γ(U, A'.1) Γ(U, A'.1))) (algebraMap _ _ a) = _
  rw [h1, LogDerEtaleAux.derEquiv_tmul, h3]

end MMP
