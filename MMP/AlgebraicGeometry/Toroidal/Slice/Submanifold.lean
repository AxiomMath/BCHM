module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.DiagonalizableAction.HomogeneousSections
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.Defs
public import MMP.AlgebraicGeometry.Toroidal.Action.TorusAction
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.Defs
public import MMP.AlgebraicGeometry.DiagonalizableAction.StableIdealHomogeneous
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.RelativeParametersJacobianCriterion
import all MMP.AlgebraicGeometry.Toroidal.Submanifold.Defs
import all MMP.AlgebraicGeometry.Toroidal.Torification.IdealTrivialFreeLocus
import all MMP.AlgebraicGeometry.Morphisms.DerivationBaseChange
import all MMP.AlgebraicGeometry.Toroidal.LogDerivation.ChartCoordWeight

/-!
# Slices of torus actions are submanifolds

Let the diagonalizable group `T = Spec k[M]` (for a split torus, `M = X(T)` is its character
group) act on a log smooth `B`-scheme `(W, D_W, f)` (`IsLogAction`) with `W = Spec R` affine. Let
`χ_1, …, χ_n ∈ M` be linearly independent and let `f_1, …, f_n ∈ R^×` be units with `f_i`
homogeneous of degree `χ_i` (`homogeneousSections`). Then the closed subscheme
`S = V(f_1 - 1, …, f_n - 1)` of `W` is a `B`-submanifold of codimension `n`
(`IsSubmanifoldOverBase`).

Indeed, linear independence gives linear forms `ξ_k` on `M` with values in `k` and
`ξ_k(χ_j) = δ_{kj}`, and the Euler derivations `𝓔_k(a) = ξ_k(χ) a` for `a ∈ R_χ` are logarithmic
derivations relative to `B` with `𝓔_k(f_j - 1) = δ_{kj} f_j`. Their Jacobian determinant
`∏_j f_j` is `1` at every point of `S`, so the `f_j - 1` are relative parameters there, and they
generate the ideal of `S`.

## Main results

* `isSubmanifoldOverBase_ofIdealTop_span_sub_one`: the slice `V(f_1 - 1, …, f_n - 1)` is a
  `B`-submanifold of codimension `n`.

## Implementation notes

* The affine scheme `W = Spec R` is an arbitrary scheme with `IsAffine W`, and `R = Γ(W, ⊤)`. The
  closed subscheme `V(f_1 - 1, …, f_n - 1)` is the ideal sheaf
  `AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop` of the ideal `(f_1 - 1, …, f_n - 1)`.
* The action is a `CategoryTheory.ModObj` structure of `Spec k[M]` on `W`, viewed over `Spec k`
  through `f ≫ sB`, and `IsLogAction` says that it is an action on the log `B`-scheme
  `(W, D_W, f)`.
* Abramovich and Karu treat the torus over `ℂ`, `M = ℤⁿ`. Here `M` is any commutative group and `k`
  any field of characteristic zero: `ℤ`-linear independence of the `χ_i` in `M` gives
  independence in `M ⊗ ℚ`, hence the forms `ξ_k`. Characteristic zero is needed: in
  characteristic `p`, for `𝔾ₘ` acting on `W = 𝔾ₘ` by `t · x = t^p x`, the unit `x^p` has degree
  `p²` but `V(x^p - 1)` is not reduced.
* The Euler derivations are constructed on the `T`-stable affine open `D(h) ⊆ f⁻¹ V'`, `h`
  homogeneous, `V' ⊆ B` affine, around each point of `S`. Such a neighbourhood exists because the
  scheme-theoretic preimage of `B ∖ V'` is `T`-stable, hence has a homogeneous ideal. On `D(h)`
  the Euler operator is a derivation of `Γ(D(h), 𝒪)` killing the pullbacks of `Γ(V', 𝒪_B)`, and
  it extends to a derivation of the structure sheaf relative to `B` by base change along
  `D(h) → V'`.
* That `(B, D_B)` is an SNC base is not used.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
* [J. Włodarczyk, *Cobordant blow-ups*], arXiv:2203.03090
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite

universe u

namespace MMP

namespace SliceAux

/-! ### Linear forms -/

/-- Linear forms dual to a `ℤ`-linearly independent family, with values in a field of
characteristic zero. -/
private theorem exists_forms {k : Type u} [Field k] [CharZero k] {M : Type u} [AddCommGroup M] {n : ℕ}
    (χ : Fin n → M) (hχ : LinearIndependent ℤ χ) :
    ∃ ξ : Fin n → (M →+ k), ∀ i j, ξ i (χ j) = if i = j then 1 else 0 := by
  classical
  letI : DivisibleBy k ℤ :=
    { div := fun a m => ((m : k)⁻¹) * a
      div_zero := fun a => by simp
      div_cancel := fun {m} a hm => by
        have : (m : k) ≠ 0 := by exact_mod_cast hm
        rw [zsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ this, one_mul] }
  haveI : Module.Injective ℤ k := Module.Baer.injective (Module.Baer.of_divisible k)
  let g : (Fin n → ℤ) →ₗ[ℤ] M := Fintype.linearCombination ℤ χ
  have hg : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    exact funext ((Fintype.linearIndependent_iff.1 hχ) v
      (by simpa [g, Fintype.linearCombination_apply] using hv))
  have key : ∀ i : Fin n, ∃ ξ : M →ₗ[ℤ] k, ∀ v : Fin n → ℤ, ξ (g v) = (v i : k) := by
    intro i
    let h : (Fin n → ℤ) →ₗ[ℤ] k :=
      (Int.castAddHom k).toIntLinearMap ∘ₗ (LinearMap.proj i)
    obtain ⟨ξ, hξ⟩ := Module.Injective.extension_property ℤ k (Fin n → ℤ) M g hg h
    exact ⟨ξ, fun v => by simpa [h] using LinearMap.congr_fun hξ v⟩
  choose ξ hξ using key
  refine ⟨fun i => (ξ i).toAddMonoidHom, fun i j => ?_⟩
  have : χ j = g (Pi.single j 1) := by simp [g, Fintype.linearCombination_apply]
  show ξ i (χ j) = _
  rw [this, hξ]
  by_cases h : i = j
  · subst h; simp
  · simp [Pi.single_apply, Ne.symm h, h]

/-! ### Euler operators of a graded ring -/

section Euler

variable {R K : Type*} [CommRing R] [CommRing K] {M : Type*} [AddCommMonoid M] [DecidableEq M]

private theorem induction_homogeneous {𝒜 : M → AddSubgroup R} (hI : DirectSum.IsInternal 𝒜)
    {P : R → Prop} (h0 : P 0) (hh : ∀ χ a, a ∈ 𝒜 χ → P a)
    (hadd : ∀ a b, P a → P b → P (a + b)) (a : R) : P a := by
  obtain ⟨d, rfl⟩ := hI.2 a
  induction d using DirectSum.induction_on with
  | zero => simpa using h0
  | of χ x => rw [DirectSum.coeAddMonoidHom_of]; exact hh χ _ x.2
  | add x y hx hy => rw [map_add]; exact hadd _ _ hx hy

private theorem exists_euler (c : K →+* R) (ξ : M →+ K) (𝒜 : M → AddSubgroup R)
    (hI : DirectSum.IsInternal 𝒜)
    (hmul : ∀ (χ ψ : M) (s t : R), s ∈ 𝒜 χ → t ∈ 𝒜 ψ → s * t ∈ 𝒜 (χ + ψ)) :
    ∃ E : R →+ R, (∀ x y, E (x * y) = x * E y + y * E x) ∧
      ∀ χ a, a ∈ 𝒜 χ → E a = c (ξ χ) * a := by
  let e : (DirectSum M fun i => 𝒜 i) ≃+ R := AddEquiv.ofBijective _ hI
  let φ : ∀ χ, 𝒜 χ →+ R := fun χ => (AddMonoidHom.mulLeft (c (ξ χ))).comp (𝒜 χ).subtype
  let E : R →+ R := (DirectSum.toAddMonoid φ).comp e.symm.toAddMonoidHom
  have hv : ∀ χ a, a ∈ 𝒜 χ → E a = c (ξ χ) * a := by
    intro χ a ha
    have : e.symm a = DirectSum.of (fun i => 𝒜 i) χ ⟨a, ha⟩ := by
      rw [AddEquiv.symm_apply_eq]
      exact (DirectSum.coeAddMonoidHom_of 𝒜 χ ⟨a, ha⟩).symm
    show DirectSum.toAddMonoid φ (e.symm a) = _
    rw [this, DirectSum.toAddMonoid_of]
    rfl
  refine ⟨E, ?_, hv⟩
  have hhom : ∀ (χ : M) (x : R), x ∈ 𝒜 χ → ∀ y, E (x * y) = x * E y + y * E x := by
    intro χ x hx y
    refine induction_homogeneous hI (P := fun y => E (x * y) = x * E y + y * E x) ?_ ?_ ?_ y
    · simp
    · intro ψ y hy
      rw [hv _ _ (hmul χ ψ x y hx hy), hv _ _ hy, hv _ _ hx, map_add ξ, map_add c]
      ring
    · intro a b ha hb
      rw [mul_add, map_add, ha, hb, map_add]
      ring
  intro x y
  refine induction_homogeneous hI (P := fun x => E (x * y) = x * E y + y * E x) ?_ ?_ ?_ x
  · simp
  · intro χ x hx
    show E (x * y) = _
    rw [hhom χ x hx y]
  · intro a b ha hb
    rw [add_mul, map_add, ha, hb, map_add]
    ring

private theorem euler_mem {𝒜 : M → AddSubgroup R} (c : K →+* R) (ξ : M →+ K) {E : R →+ R}
    (hE : ∀ x y, E (x * y) = x * E y + y * E x) (hv : ∀ χ a, a ∈ 𝒜 χ → E a = c (ξ χ) * a)
    (J : Ideal R) (hJ : J = Ideal.span (⋃ χ, (J : Set R) ∩ 𝒜 χ)) : ∀ r ∈ J, E r ∈ J := by
  intro r hr
  have hr' : r ∈ Ideal.span (⋃ χ, (J : Set R) ∩ 𝒜 χ) := hJ ▸ hr
  clear hr
  induction hr' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨χ, hxJ, hx𝒜⟩ := Set.mem_iUnion.1 hx
    rw [hv χ x hx𝒜]
    exact J.mul_mem_left _ hxJ
  | zero => simp
  | add x y hx hy ihx ihy => rw [map_add]; exact J.add_mem ihx ihy
  | smul a x hx ih =>
    have hxJ : x ∈ J := hJ ▸ hx
    rw [smul_eq_mul, hE]
    exact J.add_mem (J.mul_mem_left _ ih) (J.mul_mem_right _ hxJ)

private theorem euler_restrict {R' : Type*} [CommRing R'] (c : K →+* R) (c' : K →+* R') (ρ : R →+* R')
    (hρ : ∀ κ, ρ (c κ) = c' κ) (ξ : M →+ K) {𝒜 : M → AddSubgroup R} {𝒜' : M → AddSubgroup R'}
    (hI : DirectSum.IsInternal 𝒜) {E : R →+ R} {E' : R' →+ R'}
    (hv : ∀ χ a, a ∈ 𝒜 χ → E a = c (ξ χ) * a) (hv' : ∀ χ a, a ∈ 𝒜' χ → E' a = c' (ξ χ) * a)
    (hρA : ∀ χ a, a ∈ 𝒜 χ → ρ a ∈ 𝒜' χ) (a : R) : E' (ρ a) = ρ (E a) := by
  refine induction_homogeneous hI (P := fun a => E' (ρ a) = ρ (E a)) ?_ ?_ ?_ a
  · simp
  · intro χ a ha
    rw [hv' χ _ (hρA χ a ha), hv χ a ha, map_mul, hρ]
  · intro a b ha hb
    rw [map_add, map_add, map_add, map_add, ha, hb]

end Euler

/-! ### Sheaf derivations from ring derivations -/

private theorem appLE_eqToHom_aux {B W : Scheme.{u}} (f : W ⟶ B) {U₁ U : B.Opens} {V₁ V : W.Opens}
    (hU : U₁ = U) (hV : V₁ = V) (e : V₁ ≤ f ⁻¹ᵁ U₁) (e' : V ≤ f ⁻¹ᵁ U) (z : Γ(B, U₁)) :
    W.presheaf.map (eqToHom (congrArg op hV)) (f.appLE U₁ V₁ e z) =
      f.appLE U V e' (B.presheaf.map (eqToHom (congrArg op hU)) z) := by
  subst hU hV
  simp

private theorem topIso_resLE {B W : Scheme.{u}} (f : W ⟶ B) {V' : B.Opens} {W₀ : W.Opens}
    (hle : W₀ ≤ f ⁻¹ᵁ V')
    (z : Γ(V'.toScheme, ⊤)) :
    W₀.topIso.hom ((f.resLE V' W₀ hle).appLE ⊤ ⊤
      (BaseChangeDerivation.le_preimage_top _ ⊤) z) =
      f.appLE V' W₀ hle (V'.topIso.hom z) := by
  rw [Scheme.Hom.resLE_appLE]
  simp only [Scheme.Opens.topIso_hom, eqToHom_op, ConcreteCategory.comp_apply]
  exact appLE_eqToHom_aux f (Scheme.Opens.ι_image_top V') (Scheme.Opens.ι_image_top W₀) _ _ z

/-- A derivation of the ring of sections over an affine open `W₀ ⊆ f⁻¹ V'` (`V'` affine) killing
the pullbacks of the sections of `V'` extends to a derivation of `𝒪_{W₀}` relative to
`W₀ ↪ W ⟶ B`. -/
private theorem exists_sheaf_derivation {B W : Scheme.{u}} (f : W ⟶ B) {V' : B.Opens}
    (hV' : IsAffineOpen V') {W₀ : W.Opens} (hW₀ : IsAffineOpen W₀) (hle : W₀ ≤ f ⁻¹ᵁ V')
    (d : Γ(W, W₀) →+ Γ(W, W₀)) (hd : ∀ x y, d (x * y) = x * d y + y * d x)
    (hkill : ∀ b : Γ(B, V'), d (f.appLE V' W₀ hle b) = 0) :
    ∃ δ : (PresheafOfModulesOfCommRing.unit W₀.toScheme.presheaf).Derivation (W₀.ι ≫ f).c,
      ∀ x : Γ(W, W₀), δ.d (X := op ⊤) (W₀.topIso.inv x) = W₀.topIso.inv (d x) := by
  haveI : IsAffine W₀.toScheme := hW₀
  haveI : IsAffine V'.toScheme := hV'
  let e : Γ(W₀.toScheme, ⊤) ≃+* Γ(W, W₀) := W₀.topIso.commRingCatIsoToRingEquiv
  let d₀ : Derivation ℤ Γ(W₀.toScheme, ⊤) Γ(W₀.toScheme, ⊤) :=
    Derivation.mk' (AddMonoidHom.toIntLinearMap
      { toFun := fun x => e.symm (d (e x))
        map_zero' := by simp
        map_add' := fun a b => by simp }) (fun a b => by
      show e.symm (d (e (a * b))) = a • e.symm (d (e b)) + b • e.symm (d (e a))
      simp [hd, smul_eq_mul])
  let f₀ : W₀.toScheme ⟶ V'.toScheme := f.resLE V' W₀ hle
  have hf₀ : f₀ ≫ V'.ι = W₀.ι ≫ f := Scheme.Hom.resLE_comp_ι f hle
  have H : IsPullback (𝟙 W₀.toScheme) f₀ f₀ (𝟙 V'.toScheme) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  have hd₀ : ∀ z : Γ(V'.toScheme, ⊤),
      d₀ (f₀.appLE ⊤ ⊤ (BaseChangeDerivation.le_preimage_top _ ⊤) z) = 0 := by
    intro z
    show e.symm (d (e _)) = 0
    have : e (f₀.appLE ⊤ ⊤ (BaseChangeDerivation.le_preimage_top _ ⊤) z) =
        f.appLE V' W₀ hle (V'.topIso.hom z) := topIso_resLE f hle z
    rw [this, hkill, map_zero]
  obtain ⟨D, hD⟩ := BaseChangeDerivation.exists_derivation_of_localData
    (BaseChangeDerivation.localData H d₀ hd₀)
  obtain ⟨D', hD'⟩ := ChartExistence.exists_derivation_comp f₀ V'.ι (W₀.ι ≫ f) hf₀ D
  refine ⟨D', fun x => ?_⟩
  rw [hD']
  have h1 := hD (W₀.topIso.inv x)
  have h2 : ∀ y : Γ(W₀.toScheme, ⊤),
      (ConcreteCategory.hom (Scheme.Hom.appTop (𝟙 W₀.toScheme))) y = y := fun y => by
    rw [Scheme.Hom.id_appTop]; rfl
  rw [h2, h2] at h1
  rw [h1]
  show e.symm (d (e (W₀.topIso.inv x))) = _
  have : e (W₀.topIso.inv x) = x := W₀.topIso.inv_hom_id_apply x
  rw [this]
  rfl

private theorem ι_appTop_eq {W : Scheme.{u}} (W₀ : W.Opens) (a : Γ(W, ⊤)) :
    W₀.ι.appTop a = W₀.topIso.inv (W.presheaf.map (homOfLE le_top).op a) := by
  rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_inv]
  erw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

private theorem isLogDerivation_of_euler {B W : Scheme.{u}} [IsAffine W] (f : W ⟶ B)
    (DW : W.IdealSheafData) (W₀ : W.Opens)
    (E : Γ(W, ⊤) →+ Γ(W, ⊤))
    (hE : ∀ a ∈ DW.ideal ⟨⊤, isAffineOpen_top W⟩, E a ∈ DW.ideal ⟨⊤, isAffineOpen_top W⟩)
    (d : Γ(W, W₀) →+ Γ(W, W₀))
    (hdE : ∀ a, d (W.presheaf.map (homOfLE le_top).op a) =
      W.presheaf.map (homOfLE le_top).op (E a))
    (δ : (PresheafOfModulesOfCommRing.unit W₀.toScheme.presheaf).Derivation (W₀.ι ≫ f).c)
    (hδ : ∀ x : Γ(W, W₀), δ.d (X := op ⊤) (W₀.topIso.inv x) = W₀.topIso.inv (d x)) :
    IsLogDerivation (DW.comap W₀.ι) δ := by
  refine ChartExistence.d_mem_ideal_comap_affine W₀.ι DW E hE δ ?_
  intro a
  rw [ι_appTop_eq, ι_appTop_eq, hδ, hdE]

/-! ### Euler operators on stable affine opens -/

/-- The structure map `k → Γ(X, U)` of a `k`-scheme `X`. -/
private noncomputable def kU {k : Type u} [Field k] (X : Over (Spec (.of k))) (U : X.left.Opens) :
    k →+* Γ(X.left, U) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ X.hom.appTop ≫ X.left.presheaf.map (homOfLE le_top).op).hom

private theorem kU_res {k : Type u} [Field k] (X : Over (Spec (.of k))) {U V : X.left.Opens} (h : U ≤ V)
    (a : k) : X.left.presheaf.map (homOfLE h).op (kU X V a) = kU X U a := by
  simp only [kU, CommRingCat.hom_comp, RingHom.comp_apply]
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

section

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] [DecidableEq M]
  {X : Over (Spec (.of k))} [ModObj (Gm k M) X]

private theorem exists_euler_open {U : X.left.Opens} (hU : IsAffineOpen U)
    (hst : (actL (M := M) X) ⁻¹ᵁ U = (prL (M := M) X) ⁻¹ᵁ U) (ξ : M →+ k) :
    ∃ E : Γ(X.left, U) →+ Γ(X.left, U), (∀ x y, E (x * y) = x * E y + y * E x) ∧
      ∀ χ a, a ∈ homogeneousSections χ X U → E a = kU X U (ξ χ) * a := by
  obtain ⟨hI, hmul, -⟩ := isInternal_homogeneousSections (X := X) hU hst
  exact exists_euler (kU X U) ξ (fun χ => homogeneousSections χ X U) hI hmul

end

/-! ### Stable ideals are homogeneous -/

section affineStable

private theorem ideal_preimage_top {S P : Scheme.{u}} [IsAffine S] [IsAffine P] (k : P ⟶ S)
    (J : P.IdealSheafData) :
    J.ideal ⟨k ⁻¹ᵁ ⊤, (isAffineOpen_top S).preimage k⟩ = J.ideal ⟨⊤, isAffineOpen_top P⟩ := by
  congr 1

private theorem ofIdealTop_ideal_top {P : Scheme.{u}} [IsAffine P] (J : Ideal Γ(P, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop J).ideal ⟨⊤, isAffineOpen_top P⟩ = J := by
  rw [Scheme.IdealSheafData.ofIdealTop_ideal]
  simp

/-- If two morphisms between affine schemes pull back an ideal sheaf to the same ideal sheaf,
then the ideal generated by its global sections is the same for both. -/
private theorem stable_aux {S P : Scheme.{u}} [IsAffine S] [IsAffine P] (I' : S.IdealSheafData)
    (f g : P ⟶ S) (h : I'.comap f = I'.comap g) :
    (I'.ideal ⟨⊤, isAffineOpen_top S⟩).map f.appTop.hom ≤
      (I'.ideal ⟨⊤, isAffineOpen_top S⟩).map g.appTop.hom := by
  have h1 : I' ≤ (I'.comap f).map f := Scheme.IdealSheafData.le_map_comap I' f
  have h1' : I'.ideal ⟨⊤, isAffineOpen_top S⟩ ≤
      ((I'.comap f).map f).ideal ⟨⊤, isAffineOpen_top S⟩ :=
    h1 ⟨⊤, isAffineOpen_top S⟩
  rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom, ideal_preimage_top] at h1'
  have h2 : (I'.comap g) ≤ Scheme.IdealSheafData.ofIdealTop
      ((I'.ideal ⟨⊤, isAffineOpen_top S⟩).map g.appTop.hom) := by
    rw [← Scheme.IdealSheafData.le_map_iff_comap_le]
    apply Scheme.IdealSheafData.le_of_isAffine
    show I'.ideal ⟨⊤, isAffineOpen_top S⟩ ≤
      ((Scheme.IdealSheafData.ofIdealTop _).map g).ideal ⟨⊤, isAffineOpen_top S⟩
    rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom, ideal_preimage_top, ofIdealTop_ideal_top]
    exact Ideal.le_comap_map
  rw [h] at h1'
  have h3 := h2 ⟨⊤, isAffineOpen_top P⟩
  rw [ofIdealTop_ideal_top] at h3
  exact (Ideal.map_le_iff_le_comap.2 h1').trans h3

end affineStable

section

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] [DecidableEq M]
  {X : Over (Spec (.of k))} [ModObj (Gm k M) X] {U : X.left.Opens} (hU : IsAffineOpen U)
  [Algebra k Γ(X.left, U)]
  (hcomp : hU.fromSpec ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k Γ(X.left, U))))
  (hst : (actL (M := M) X) ⁻¹ᵁ U = (prL (M := M) X) ⁻¹ᵁ U)

private theorem mem_ideal_iff {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (I : X.IdealSheafData) (a : Γ(X, U)) :
    a ∈ I.ideal ⟨U, hU⟩ ↔ (Scheme.ΓSpecIso Γ(X, U)).inv a ∈
      (I.comap hU.fromSpec).ideal ⟨⊤, isAffineOpen_top _⟩ := by
  haveI := hU.isOpenImmersion_fromSpec
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Ideal.mem_comap]
  have himg : hU.fromSpec ''ᵁ ⊤ = U := by
    rw [Scheme.Hom.image_top_eq_opensRange]
    ext x
    exact Set.ext_iff.1 hU.range_fromSpec x
  have hle : U ≤ hU.fromSpec ''ᵁ ⊤ := himg.symm.le
  set r : Γ(X, hU.fromSpec ''ᵁ ⊤) ⟶ Γ(X, U) := X.presheaf.map (homOfLE hle).op with hrdef
  have hr : r ≫ (Scheme.ΓSpecIso Γ(X, U)).inv = (Scheme.Hom.appIso hU.fromSpec ⊤).hom := by
    have e1' : (⊤ : (Spec Γ(X, U)).Opens) ≤ hU.fromSpec ⁻¹ᵁ U := by
      rw [hU.fromSpec_preimage_self]
    rw [Scheme.Hom.appIso_hom', hrdef, ← appLE_fromSpec hU e1']
    exact Scheme.Hom.map_appLE hU.fromSpec e1' (homOfLE hle).op
  have hrinj : Function.Injective r := by
    intro x y hxy
    have h2 : (Scheme.Hom.appIso hU.fromSpec ⊤).hom x =
        (Scheme.Hom.appIso hU.fromSpec ⊤).hom y := by
      rw [← hr]
      exact congrArg (Scheme.ΓSpecIso Γ(X, U)).inv hxy
    exact (ConcreteCategory.bijective_of_isIso (Scheme.Hom.appIso hU.fromSpec ⊤).hom).1 h2
  have hβ : ∀ y : Γ(X, U), r ((Scheme.Hom.appIso hU.fromSpec ⊤).inv
      ((Scheme.ΓSpecIso Γ(X, U)).inv y)) = y := by
    intro y
    have h1 : (Scheme.ΓSpecIso Γ(X, U)).inv (r ((Scheme.Hom.appIso hU.fromSpec ⊤).inv
        ((Scheme.ΓSpecIso Γ(X, U)).inv y))) = (Scheme.ΓSpecIso Γ(X, U)).inv y := by
      have := congr($(hr) ((Scheme.Hom.appIso hU.fromSpec ⊤).inv
        ((Scheme.ΓSpecIso Γ(X, U)).inv y)))
      rw [CommRingCat.comp_apply] at this
      rw [this]
      exact congr($((Scheme.Hom.appIso hU.fromSpec ⊤).inv_hom_id)
        ((Scheme.ΓSpecIso Γ(X, U)).inv y))
    exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso Γ(X, U)).inv).1 h1
  have hsurj : Function.Surjective r.hom := fun y =>
    ⟨(Scheme.Hom.appIso hU.fromSpec ⊤).inv ((Scheme.ΓSpecIso Γ(X, U)).inv y), hβ y⟩
  have hmap := Scheme.IdealSheafData.map_ideal (I := I) (U := ⟨U, hU⟩)
    (V := ⟨_, (isAffineOpen_top (Spec Γ(X, U))).image_of_isOpenImmersion hU.fromSpec⟩) hle
  constructor
  · intro ha
    rw [← hmap] at ha
    obtain ⟨b, hb, hba⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).1 ha
    have : b = (Scheme.Hom.appIso hU.fromSpec ⊤).inv ((Scheme.ΓSpecIso Γ(X, U)).inv a) :=
      hrinj (hba.trans (hβ a).symm)
    rw [this] at hb
    exact hb
  · intro hb
    rw [← hmap, ← hβ a]
    exact Ideal.mem_map_of_mem _ hb

include hcomp hst in
private theorem comap_stable (I : X.left.IdealSheafData)
    (hI : I.comap (actL (M := M) X) = I.comap (prL (M := M) X)) :
    (I.comap hU.fromSpec).comap (smulLeft hU hcomp hst) =
      (I.comap hU.fromSpec).comap (snd (Gm k M) (Xa X U)).left := by
  have e1 := (Scheme.IdealSheafData.comap_comp I (smulLeft hU hcomp hst) hU.fromSpec).symm
  have e2 := (Scheme.IdealSheafData.comap_comp I (snd (Gm k M) (Xa X U)).left hU.fromSpec).symm
  have e3 : I.comap (smulLeft hU hcomp hst ≫ hU.fromSpec) =
      I.comap ((Gm k M ◁ ιa hU hcomp).left ≫ actL (M := M) X) := by
    rw [smulLeft_fac hU hcomp hst]
  have e5 : I.comap ((snd (Gm k M) (Xa X U)).left ≫ hU.fromSpec) =
      I.comap ((Gm k M ◁ ιa hU hcomp).left ≫ prL (M := M) X) := by
    rw [κ_snd hU hcomp]
  have e4 := Scheme.IdealSheafData.comap_comp I (Gm k M ◁ ιa hU hcomp).left (actL (M := M) X)
  have e4' := Scheme.IdealSheafData.comap_comp I (Gm k M ◁ ιa hU hcomp).left (prL (M := M) X)
  exact e1.trans (e3.trans (e4.trans ((congrArg
    (fun J => J.comap (Gm k M ◁ ιa hU hcomp).left) hI).trans
    (e4'.symm.trans (e5.symm.trans e2.symm)))))

end

section

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] [DecidableEq M]
  {X : Over (Spec (.of k))} [ModObj (Gm k M) X]

/-- A stable ideal sheaf on an affine `k`-scheme with an action of `Spec k[M]` has homogeneous
global ideal. -/
private theorem ideal_stable_span [IsAffine X.left] (J : X.left.IdealSheafData)
    (hJ : J.comap (actL (M := M) X) = J.comap (prL (M := M) X)) :
    J.ideal ⟨⊤, isAffineOpen_top X.left⟩ = Ideal.span (⋃ χ : M,
      ((J.ideal ⟨⊤, isAffineOpen_top X.left⟩ : Ideal Γ(X.left, ⊤)) : Set Γ(X.left, ⊤)) ∩
        (homogeneousSections χ X ⊤ : Set Γ(X.left, ⊤))) := by
  have hU : IsAffineOpen (⊤ : X.left.Opens) := isAffineOpen_top X.left
  have hst : (actL (M := M) X) ⁻¹ᵁ ⊤ = (prL (M := M) X) ⁻¹ᵁ ⊤ := by simp
  letI : Algebra k Γ(X.left, ⊤) := (algHom hU).toAlgebra
  have hcomp : hU.fromSpec ≫ X.hom =
      Spec.map (CommRingCat.ofHom (algebraMap k Γ(X.left, ⊤))) := fromSpec_comp_hom hU
  letI := modObjA hU hcomp hst
  haveI : IsAffine (Gm k M ⊗ Xa X ⊤).left := by
    haveI : IsAffine (Xa X ⊤).left := inferInstanceAs (IsAffine (Spec (.of Γ(X.left, ⊤))))
    haveI : IsAffineHom (Gm k M).hom := inferInstanceAs
      (IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M)))))
    haveI : IsAffineHom (snd (Gm k M) (Xa X ⊤)).left := by
      rw [Over.snd_left]
      exact MorphismProperty.of_isPullback (P := @IsAffineHom)
        (IsPullback.of_hasPullback (Gm k M).hom (Xa X ⊤).hom) inferInstance
    exact isAffine_of_isAffineHom (snd (Gm k M) (Xa X ⊤)).left
  set I := J.ideal ⟨⊤, hU⟩ with hI
  have hJJ' : I.map (Scheme.ΓSpecIso (.of Γ(X.left, ⊤))).inv.hom =
      (J.comap hU.fromSpec).ideal ⟨⊤, isAffineOpen_top _⟩ := by
    have : I = ((J.comap hU.fromSpec).ideal ⟨⊤, isAffineOpen_top _⟩).comap
        (Scheme.ΓSpecIso (.of Γ(X.left, ⊤))).inv.hom :=
      Ideal.ext fun a => mem_ideal_iff hU J a
    rw [this]
    exact Ideal.map_comap_of_surjective _ (ConcreteCategory.bijective_of_isIso _).2 _
  have hmc : ∀ {B C D : CommRingCat.{u}} (f : B ⟶ C) (g : C ⟶ D) (J : Ideal B),
      J.map (f ≫ g).hom = (J.map f.hom).map g.hom :=
    fun f g J => (Ideal.map_map f.hom g.hom).symm
  have hle : ∀ g₁ g₂ : (Gm k M ⊗ Xa X ⊤).left ⟶ Spec (.of Γ(X.left, ⊤)),
      (J.comap hU.fromSpec).comap g₁ = (J.comap hU.fromSpec).comap g₂ →
      I.map ((Scheme.ΓSpecIso (.of Γ(X.left, ⊤))).inv ≫ g₁.appTop).hom ≤
        I.map ((Scheme.ΓSpecIso (.of Γ(X.left, ⊤))).inv ≫ g₂.appTop).hom := by
    intro g₁ g₂ h
    have this := stable_aux (J.comap hU.fromSpec) g₁ g₂ h
    calc _ = (I.map (Scheme.ΓSpecIso (.of Γ(X.left, ⊤))).inv.hom).map g₁.appTop.hom := hmc _ _ _
      _ = ((J.comap hU.fromSpec).ideal ⟨⊤, isAffineOpen_top _⟩).map g₁.appTop.hom :=
          congrArg (fun J : Ideal _ => J.map g₁.appTop.hom) hJJ'
      _ ≤ ((J.comap hU.fromSpec).ideal ⟨⊤, isAffineOpen_top _⟩).map g₂.appTop.hom := this
      _ = (I.map (Scheme.ΓSpecIso (.of Γ(X.left, ⊤))).inv.hom).map g₂.appTop.hom :=
          (congrArg (fun J : Ideal _ => J.map g₂.appTop.hom) hJJ').symm
      _ = _ := (hmc _ _ _).symm
  have hc := comap_stable hU hcomp hst J hJ
  have heq : I.map ((Scheme.ΓSpecIso (.of Γ(X.left, ⊤))).inv ≫
      (ModObj.smul (M := Gm k M) (X := Xa X ⊤)).left.appTop).hom =
      I.map ((Scheme.ΓSpecIso (.of Γ(X.left, ⊤))).inv ≫
        (snd (Gm k M) (Xa X ⊤)).left.appTop).hom :=
    le_antisymm (hle _ _ hc) (hle _ _ hc.symm)
  have key := (map_smul_eq_map_snd_iff_eq_span_homogeneousSections (k := k) (M := M)
    (A := Γ(X.left, ⊤)) I).1 heq
  refine key.trans ?_
  congr 1
  ext r
  simp only [Set.mem_iUnion, Set.mem_inter_iff, SetLike.mem_coe]
  refine exists_congr fun χ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine (cmp hU hcomp hst χ _).2 ?_
    have h2 : (Scheme.ΓSpecIso (.of Γ(X.left, ⊤))).inv
        ((CommRingCat.Hom.hom (Scheme.ΓSpecIso (.of Γ(X.left, ⊤))).hom).toAddMonoidHom s) = s :=
      ConcreteCategory.congr_hom (Iso.hom_inv_id (Scheme.ΓSpecIso (.of Γ(X.left, ⊤)))) s
    rw [h2]
    exact hs
  · intro hr
    refine ⟨(Scheme.ΓSpecIso (.of Γ(X.left, ⊤))).inv r, (cmp hU hcomp hst χ r).1 hr, ?_⟩
    exact ConcreteCategory.congr_hom (Iso.inv_hom_id (Scheme.ΓSpecIso (.of Γ(X.left, ⊤)))) r

end

/-! ### Homogeneous neighbourhoods -/

private theorem restr_top_injective' {P : Scheme.{u}} (U : P.Opens) (hU : U = ⊤) :
    Function.Injective (P.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) := by
  subst hU
  have : (homOfLE (le_top : (⊤ : P.Opens) ≤ ⊤)) = 𝟙 _ := rfl
  rw [this, op_id, P.presheaf.map_id]
  exact fun _ _ h => h

section

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] [DecidableEq M]
  {X : Over (Spec (.of k))} [ModObj (Gm k M) X]

private theorem appTop_eq_of_mem {χ : M} {s : Γ(X.left, ⊤)} (hs : s ∈ homogeneousSections χ X ⊤) :
    (actL (M := M) X).appTop s =
      (fst (Gm k M) X).left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
        (AddMonoidAlgebra.of' k M χ)) * (prL (M := M) X).appTop s := by
  have h1 := (mem_iff (M := M) (Y := X) χ ⊤ s).1 hs
  have hO : actL (M := M) X ⁻¹ᵁ ⊤ ⊓ prL (M := M) X ⁻¹ᵁ ⊤ = ⊤ := by simp
  apply restr_top_injective' _ hO
  rw [map_mul]
  exact h1

private theorem isUnit_of'_appTop (χ : M) :
    IsUnit ((fst (Gm k M) X).left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
        (AddMonoidAlgebra.of' k M χ))) := by
  have hu : IsUnit (AddMonoidAlgebra.of' k M χ) := by
    refine ⟨⟨AddMonoidAlgebra.of' k M χ, AddMonoidAlgebra.of' k M (-χ), ?_, ?_⟩, rfl⟩
    · simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single]; rfl
    · simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single]; rfl
  exact (hu.map (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv.hom).map _

private theorem stable_basicOpen {h : Γ(X.left, ⊤)} {χ : M} (hh : h ∈ homogeneousSections χ X ⊤) :
    (actL (M := M) X) ⁻¹ᵁ X.left.basicOpen h = (prL (M := M) X) ⁻¹ᵁ X.left.basicOpen h := by
  rw [Scheme.preimage_basicOpen, Scheme.preimage_basicOpen]
  have h1 := appTop_eq_of_mem hh
  show (Gm k M ⊗ X).left.basicOpen ((actL (M := M) X).appTop h) =
    (Gm k M ⊗ X).left.basicOpen ((prL (M := M) X).appTop h)
  rw [h1, Scheme.basicOpen_mul, Scheme.basicOpen_of_isUnit _ (isUnit_of'_appTop χ), top_inf_eq]

private theorem pullback_mem_hs_zero {B : Scheme.{u}} (f : X.left ⟶ B)
    (hf : actL (M := M) X ≫ f = prL (M := M) X ≫ f) {V' : B.Opens} {W₀ : X.left.Opens}
    (hle : W₀ ≤ f ⁻¹ᵁ V') (b : Γ(B, V')) :
    f.appLE V' W₀ hle b ∈ homogeneousSections (0 : M) X W₀ := by
  rw [mem_iff (M := M) (Y := X) 0 W₀]
  have e1 := congr($(Scheme.Hom.appLE_comp_appLE (actL (M := M) X) f V' W₀
    (actL (M := M) X ⁻¹ᵁ W₀ ⊓ prL (M := M) X ⁻¹ᵁ W₀) hle inf_le_left) b)
  have e2 := congr($(Scheme.Hom.appLE_comp_appLE (prL (M := M) X) f V' W₀
    (actL (M := M) X ⁻¹ᵁ W₀ ⊓ prL (M := M) X ⁻¹ᵁ W₀) hle inf_le_right) b)
  rw [CommRingCat.comp_apply] at e1 e2
  have key : ∀ (e : (actL (M := M) X ⁻¹ᵁ W₀ ⊓ prL (M := M) X ⁻¹ᵁ W₀) ≤
        (actL (M := M) X ≫ f) ⁻¹ᵁ V')
      (e' : (actL (M := M) X ⁻¹ᵁ W₀ ⊓ prL (M := M) X ⁻¹ᵁ W₀) ≤ (prL (M := M) X ≫ f) ⁻¹ᵁ V'),
      Scheme.Hom.appLE (actL (M := M) X ≫ f) V'
        (actL (M := M) X ⁻¹ᵁ W₀ ⊓ prL (M := M) X ⁻¹ᵁ W₀) e b =
      Scheme.Hom.appLE (prL (M := M) X ≫ f) V'
        (actL (M := M) X ⁻¹ᵁ W₀ ⊓ prL (M := M) X ⁻¹ᵁ W₀) e' b := fun e e' => by
    rw [appLE_congr_hom hf V' _ e e']
  have hc : (Gm k M ⊗ X).left.presheaf.map (homOfLE (le_top :
      actL (M := M) X ⁻¹ᵁ W₀ ⊓ prL (M := M) X ⁻¹ᵁ W₀ ≤ ⊤)).op
      ((fst (Gm k M) X).left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
        (AddMonoidAlgebra.of' k M 0))) = 1 := by
    have : AddMonoidAlgebra.of' k M 0 = 1 := by
      simp [AddMonoidAlgebra.of'_apply]; rfl
    rw [this, map_one]
    erw [map_one]
    rw [map_one]
  rw [e1, e2, hc, one_mul]
  exact key _ _

private theorem exists_homogeneous_nhd [IsAffine X.left] {B : Scheme.{u}} (f : X.left ⟶ B)
    (hf : actL (M := M) X ≫ f = prL (M := M) X ≫ f) {V' : B.Opens} (w : X.left)
    (hw : f w ∈ V') :
    ∃ (χ : M) (h : Γ(X.left, ⊤)), h ∈ homogeneousSections χ X ⊤ ∧ w ∈ X.left.basicOpen h ∧
      X.left.basicOpen h ≤ f ⁻¹ᵁ V' := by
  have hU := isAffineOpen_top X.left
  let Z : TopologicalSpace.Closeds B := ⟨(V' : Set B)ᶜ, V'.2.isClosed_compl⟩
  let J : X.left.IdealSheafData := (Scheme.IdealSheafData.vanishingIdeal Z).comap f
  have hJ : J.comap (actL (M := M) X) = J.comap (prL (M := M) X) := by
    show ((Scheme.IdealSheafData.vanishingIdeal Z).comap f).comap _ =
      ((Scheme.IdealSheafData.vanishingIdeal Z).comap f).comap _
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hf]
  have hspan := ideal_stable_span J hJ
  have hsupp : ∀ z : X.left, z ∈ J.support ↔ f z ∉ V' := by
    intro z
    have h1 : J.support = (Scheme.IdealSheafData.vanishingIdeal Z).support.preimage f.continuous :=
      Scheme.IdealSheafData.support_comap _ f
    have h2 : z ∈ J.support ↔ f z ∈ ((Scheme.IdealSheafData.vanishingIdeal Z).support :
        Set B) := by
      rw [h1]; rfl
    rw [h2, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hzl : ∀ z : X.left, z ∈ J.support ↔
      z ∈ X.left.zeroLocus ((J.ideal ⟨⊤, hU⟩ : Ideal Γ(X.left, ⊤)) : Set Γ(X.left, ⊤)) :=
    fun z => Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨⊤, hU⟩) trivial
  have hwJ : w ∉ J.support := by
    rw [hsupp]; exact not_not.2 hw
  rw [hzl, Scheme.mem_zeroLocus_iff] at hwJ
  have hex : ∃ (χ : M) (h : Γ(X.left, ⊤)), h ∈ J.ideal ⟨⊤, hU⟩ ∧ h ∈ homogeneousSections χ X ⊤ ∧
      w ∈ X.left.basicOpen h := by
    by_contra hcon
    have hcon' : ∀ (χ : M) (h : Γ(X.left, ⊤)), h ∈ J.ideal ⟨⊤, hU⟩ →
        h ∈ homogeneousSections χ X ⊤ → w ∉ X.left.basicOpen h :=
      fun χ h h1 h2 h3 => hcon ⟨χ, h, h1, h2, h3⟩
    apply hwJ
    intro g hg hwg
    have hker : J.ideal ⟨⊤, hU⟩ ≤ RingHom.ker (X.left.evaluation ⊤ w trivial).hom := by
      rw [hspan]
      refine Ideal.span_le.2 ?_
      intro h hh
      obtain ⟨χ, hhJ, hh𝒜⟩ := Set.mem_iUnion.1 hh
      rw [SetLike.mem_coe, RingHom.mem_ker]
      exact (Scheme.evaluation_eq_zero_iff_notMem_basicOpen X.left (U := ⊤) w trivial h).2
        (hcon' χ h hhJ hh𝒜)
    have := hker hg
    rw [RingHom.mem_ker] at this
    exact (Scheme.evaluation_eq_zero_iff_notMem_basicOpen X.left (U := ⊤) w trivial g).1
      this hwg
  obtain ⟨χ, h, hhJ, hh𝒜, hwh⟩ := hex
  refine ⟨χ, h, hh𝒜, hwh, ?_⟩
  intro z hz
  by_contra hzf
  have hzJ : z ∈ J.support := (hsupp z).2 hzf
  rw [hzl, Scheme.mem_zeroLocus_iff] at hzJ
  exact hzJ h hhJ hz

/-- The slice, for an action on an arbitrary affine `k`-scheme. -/
private theorem isSubmanifoldOverBase_of_euler [CharZero k] {B : Scheme.{u}} [IsAffine X.left]
    (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : X.left ⟶ B)
    (DW : X.left.IdealSheafData) (hW : IsLogSmoothOver sB DB f DW)
    (hf : actL (M := M) X ≫ f = prL (M := M) X ≫ f)
    (hDW : DW.comap (actL (M := M) X) = DW.comap (prL (M := M) X))
    {n : ℕ} (χ : Fin n → M) (hχ : LinearIndependent ℤ χ) (u : Fin n → Γ(X.left, ⊤)ˣ)
    (hu : ∀ i, ((u i : Γ(X.left, ⊤)) ∈ homogeneousSections (χ i) X ⊤)) :
    IsSubmanifoldOverBase sB DB f DW
      (Scheme.IdealSheafData.ofIdealTop
        (Ideal.span (Set.range fun i ↦ (u i : Γ(X.left, ⊤)) - 1))) n := by
  classical
  refine fun w hw => ?_
  have hU := isAffineOpen_top X.left
  obtain ⟨ξ, hξ⟩ := exists_forms (k := k) χ hχ
  obtain ⟨V', hV'aff, hfwV', -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := f w) (U := (⊤ : B.Opens)) trivial
  obtain ⟨χ0, h, hh, hwh, hhle⟩ := exists_homogeneous_nhd (X := X) f hf w hfwV'
  let W₀ : X.left.Opens := X.left.basicOpen h
  have hw0 : w ∈ W₀ := hwh
  have hW₀ : IsAffineOpen W₀ := hU.basicOpen h
  have hstW₀ : (actL (M := M) X) ⁻¹ᵁ W₀ = (prL (M := M) X) ⁻¹ᵁ W₀ := stable_basicOpen hh
  have hstTop : (actL (M := M) X) ⁻¹ᵁ ⊤ = (prL (M := M) X) ⁻¹ᵁ ⊤ := by simp
  obtain ⟨hI, hmul, hone⟩ := isInternal_homogeneousSections (X := X) hU hstTop
  have hEex : ∀ i, ∃ E : Γ(X.left, ⊤) →+ Γ(X.left, ⊤),
      (∀ x y, E (x * y) = x * E y + y * E x) ∧
      ∀ χ a, a ∈ homogeneousSections χ X ⊤ → E a = kU X ⊤ (ξ i χ) * a :=
    fun i => exists_euler_open hU hstTop (ξ i)
  have hE₀ex : ∀ i, ∃ E : Γ(X.left, W₀) →+ Γ(X.left, W₀),
      (∀ x y, E (x * y) = x * E y + y * E x) ∧
      ∀ χ a, a ∈ homogeneousSections χ X W₀ → E a = kU X W₀ (ξ i χ) * a :=
    fun i => exists_euler_open hW₀ hstW₀ (ξ i)
  choose E hEmul hEv using hEex
  choose E₀ hE₀mul hE₀v using hE₀ex
  let res : Γ(X.left, ⊤) →+* Γ(X.left, W₀) :=
    (X.left.presheaf.map (homOfLE (le_top : W₀ ≤ ⊤)).op).hom
  have hcompat : ∀ i a, E₀ i (res a) = res (E i a) := fun i a =>
    euler_restrict (kU X ⊤) (kU X W₀) res (fun κ => kU_res X le_top κ) (ξ i) hI (hEv i) (hE₀v i)
      (fun χ a ha => res_mem_homogeneousSections χ X le_top ha) a
  have hkill : ∀ i (b : Γ(B, V')), E₀ i (f.appLE V' W₀ hhle b) = 0 := by
    intro i b
    rw [hE₀v i 0 _ (pullback_mem_hs_zero f hf hhle b), map_zero, map_zero, zero_mul]
  have hδex : ∀ i, ∃ δ : (PresheafOfModulesOfCommRing.unit W₀.toScheme.presheaf).Derivation
      (W₀.ι ≫ f).c, ∀ x : Γ(X.left, W₀), δ.d (X := op ⊤) (W₀.topIso.inv x) =
        W₀.topIso.inv (E₀ i x) :=
    fun i => exists_sheaf_derivation f hV'aff hW₀ hhle (E₀ i) (hE₀mul i) (hkill i)
  choose δ hδ using hδex
  have hDWspan := ideal_stable_span DW hDW
  have hEJ : ∀ i, ∀ a ∈ DW.ideal ⟨⊤, hU⟩, E i a ∈ DW.ideal ⟨⊤, hU⟩ := fun i =>
    euler_mem (kU X ⊤) (ξ i) (hEmul i) (hEv i) _ hDWspan
  have hlog : ∀ i, IsLogDerivation (DW.comap W₀.ι) (δ i) := fun i =>
    isLogDerivation_of_euler f DW W₀ (E i) (hEJ i) (E₀ i) (fun a => hcompat i a) (δ i) (hδ i)
  -- the parameters
  let I : Ideal Γ(X.left, ⊤) := Ideal.span (Set.range fun i ↦ (u i : Γ(X.left, ⊤)) - 1)
  let t : Fin n → Γ(X.left, W₀) := fun j => res ((u j : Γ(X.left, ⊤)) - 1)
  have hw' : w ∈ X.left.zeroLocus (I : Set Γ(X.left, ⊤)) := by
    have := Scheme.IdealSheafData.coe_support_ofIdealTop I
    rw [← this]
    exact hw
  rw [Scheme.mem_zeroLocus_iff] at hw'
  have hev : ∀ j, X.left.evaluation W₀ w hw0 (t j) = 0 := by
    intro j
    rw [Scheme.evaluation_eq_zero_iff_notMem_basicOpen]
    have h1 := hw' ((u j : Γ(X.left, ⊤)) - 1) (Ideal.subset_span ⟨j, rfl⟩)
    have h2 : X.left.basicOpen (t j) = W₀ ⊓ X.left.basicOpen ((u j : Γ(X.left, ⊤)) - 1) :=
      Scheme.basicOpen_res X.left _ _
    rw [h2]
    exact fun h3 => h1 h3.2
  have hresu : ∀ j, X.left.evaluation W₀ w hw0 (res (u j : Γ(X.left, ⊤))) = 1 := by
    intro j
    have : res (u j : Γ(X.left, ⊤)) = t j + 1 := by
      show _ = res _ + 1
      rw [map_sub, map_one, sub_add_cancel]
    rw [this, map_add, hev, map_one, zero_add]
  have hE1 : ∀ i, E i 1 = 0 := by
    intro i
    rw [hEv i 0 _ hone, map_zero, map_zero, zero_mul]
  have hEu : ∀ i j, E i ((u j : Γ(X.left, ⊤)) - 1) =
      if i = j then (u j : Γ(X.left, ⊤)) else 0 := by
    intro i j
    rw [map_sub, hEv i (χ j) _ (hu j), hE1, sub_zero, hξ]
    split_ifs
    · simp
    · simp
  have hmat : (Matrix.of fun i j => ((δ i).d (X := op ⊤) (W₀.topIso.inv (t j)) :
        Γ(W₀.toScheme, ⊤)) : Matrix (Fin n) (Fin n) Γ(W₀.toScheme, ⊤)) =
      Matrix.diagonal (fun j => W₀.topIso.inv (res (u j : Γ(X.left, ⊤)))) := by
    ext i j
    rw [Matrix.diagonal_apply]
    show (δ i).d (X := op ⊤) (W₀.topIso.inv (t j)) = _
    rw [hδ i (t j)]
    show W₀.topIso.inv (E₀ i (res _)) = _
    rw [hcompat, hEu]
    split_ifs with hij
    · subst hij; rfl
    · rw [map_zero (f := res)]
      exact map_zero W₀.topIso.inv.hom
  have hdet : X.left.evaluation W₀ w hw0 (W₀.topIso.hom (Matrix.det (R := Γ(W₀.toScheme, ⊤))
      (Matrix.of fun i j ↦ (δ i).d (X := op ⊤) (W₀.topIso.inv (t j))))) ≠ 0 := by
    rw [hmat, Matrix.det_diagonal]
    let φ : Γ(W₀.toScheme, ⊤) →+* X.left.residueField w :=
      (X.left.evaluation W₀ w hw0).hom.comp W₀.topIso.hom.hom
    have hφ : ∀ j, φ (W₀.topIso.inv (res (u j : Γ(X.left, ⊤)))) = 1 := fun j => by
      show X.left.evaluation W₀ w hw0 (W₀.topIso.hom (W₀.topIso.inv _)) = 1
      rw [W₀.topIso.inv_hom_id_apply]; exact hresu j
    show φ (∏ j, W₀.topIso.inv (res (u j : Γ(X.left, ⊤)))) ≠ 0
    rw [map_prod]
    simp only [hφ, Finset.prod_const_one]
    exact one_ne_zero
  have hparam := IsRelativeParameters.of_det_derivation_ne_zero sB DB f DW hW W₀ hw0 t hev δ hlog
    hdet
  refine ⟨⟨⊤, hU⟩, trivial, fun i => (u i : Γ(X.left, ⊤)) - 1, ?_, ?_⟩
  · have : (fun i => X.left.presheaf.germ ⊤ w trivial ((u i : Γ(X.left, ⊤)) - 1)) =
        fun j => X.left.presheaf.germ W₀ w hw0 (t j) := by
      funext j
      exact (X.left.presheaf.germ_res_apply (homOfLE (le_top : W₀ ≤ ⊤)) w hw0 _).symm
    exact this ▸ hparam
  · exact ofIdealTop_ideal_top I

end

end SliceAux

/-- **The slice is a submanifold.** Let `Spec k[M]` act on the log smooth `B`-scheme
`(W, D_W, f)` with `W` affine, let `χ_1, …, χ_n ∈ M` be linearly independent and let
`u_1, …, u_n ∈ Γ(W, ⊤)ˣ` with `u_i` homogeneous of degree `χ_i`. Then `V(u_1 - 1, …, u_n - 1)` is
a `B`-submanifold of `W` of codimension `n`. -/
@[mmp "lem_tzn1_qt_slice_submanifold"]
public theorem isSubmanifoldOverBase_ofIdealTop_span_sub_one {k : Type u} [Field k] [CharZero k]
    {M : Type u} [AddCommGroup M] {B W : Scheme.{u}} [IsAffine W] (sB : B ⟶ Spec (.of k))
    (DB : Mori.Divisor B) (f : W ⟶ B) (DW : W.IdealSheafData) (hW : IsLogSmoothOver sB DB f DW)
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) (Over.mk (f ≫ sB))]
    (hact : IsLogAction ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) sB f DW)
    {n : ℕ} (χ : Fin n → M) (hχ : LinearIndependent ℤ χ) (u : Fin n → Γ(W, ⊤)ˣ)
    (hu : ∀ i, ((u i : Γ(W, ⊤)) ∈ homogeneousSections (χ i) (Over.mk (f ≫ sB)) ⊤)) :
    IsSubmanifoldOverBase sB DB f DW
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range fun i ↦ (u i : Γ(W, ⊤)) - 1)))
      n := by
  classical
  haveI : IsAffine (Over.mk (f ≫ sB)).left := ‹IsAffine W›
  exact SliceAux.isSubmanifoldOverBase_of_euler (X := Over.mk (f ≫ sB)) sB DB f DW hW
    hact.smul_comp hact.comap_eq χ hχ u hu

end MMP
