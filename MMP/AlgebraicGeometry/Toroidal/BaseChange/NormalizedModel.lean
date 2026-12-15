module
public import Mathlib
public import MMP.Attr
import all MMP.Formalized.lem_tzn1_base_change_chart_integral_closure
public import MMP.Formalized.lem_tzn1_base_change_chart_localized_pushout
public import MMP.Formalized.lem_tzn1_base_change_chart_torsion_split
public import MMP.Formalized.def_tzn1_base_change_chart_saturated_pushout
public import MMP.Formalized.def_tzn1_toric_monoid

/-!
# The normalized model of a base change

Let `Q` be a toric monoid, `θ : ℕ^I → Q` a homomorphism with `θᵍᵖ` injective and `ϑ : ℕ^I → ℕ^J`,
`e_i ↦ (a_{ij})_j`, a homomorphism. Let `Γ = (ℤ^J ⊕ Qᵍᵖ) / {(ϑᵍᵖ c, -θᵍᵖ c)}`, `Γ_t` its torsion
subgroup and `(Q'', θ'', ι)` the saturated pushout of `(θ, ϑ)` (`saturatedPushout`). For every
character `κ` of `Γ_t` with values in `k` let `κ̃ : Γ → kˣ` extend `κ`, with `κ̃([(y, 0)]) = 1` for
`y ∈ ℤ^J`.

Let `V̂ = Spec R` be of finite type over `k`, `v_j ∈ R` such that `v : V̂ → 𝔸^J` is smooth,
`ε_i ∈ Rˣ` and `λ : Qᵍᵖ → Rˣ` a homomorphism with `λ(θ(e_i)) = ε_i`. Let
`Y = V̂ ×_{𝔸^I} 𝔸_Q × 𝔸^σ`, formed with `(ε_i ∏_j v_j^{a_{ij}})_i : V̂ → 𝔸^I` and with `θ`, and
`Y° ⊆ Y` the open subset where `∏_j v_j` is invertible. Then the normalization of the closure of
`Y°` in `Y` is the disjoint union over the characters `κ` of `Γ_t` of copies of
`V̂ ×_{𝔸^J} 𝔸_{Q''} × 𝔸^σ` (formed with `v` and `θ''`), the `κ`-th copy mapping to `Y` by the
morphism that pulls back `a ∈ R`, `χ^q` (`q ∈ Q`) and `z_j` to `a`, `λ(q) κ̃(q) χ^{ι(q)}` and
`z_j`, where `κ̃(q) = κ̃([(0, q)])`.

## Main results

* `exists_sigma_iso_normalization_of_saturatedPushout`: the normalization of the closure of `Y°` in
  `Y` is the disjoint union of the copies of `V̂ ×_{𝔸^J} 𝔸_{Q''} × 𝔸^σ`, with the stated maps to
  `Y`.

## Implementation notes

* `ℕ^I` is `I →₀ ℕ`, `𝔸^I = Spec k[ℕ^I]`, and `ℤ^J` is `Algebra.GrothendieckAddGroup (J →₀ ℕ)`. The
  basis vector `e_i` is `Finsupp.single i 1` and `a_{ij} = ϑ(e_i)_j`. Abramovich–Karu take
  `I = Fin r`, `J = Fin r''` and `σ = Fin m`; here `I`, `σ` are arbitrary and `J` is finite.
* The group `Γ` is written out as the quotient used in the body of `saturatedPushout`. The
  characters `κ : Γ_t → kˣ` and their extensions `κ̃ : Γ → kˣ` are additive characters
  `AddChar (AddCommGroup.torsion Γ) k` and `AddChar Γ k`, and the family of extensions is a map
  `κ'` with `κ' κ t = κ t` on `Γ_t`. The homomorphism `λ` is a monoid homomorphism
  `Multiplicative Qᵍᵖ →* Rˣ`.
* The model `V̂ ×_{𝔸^I} 𝔸_Q × 𝔸^σ` is the relative affine space `𝔸(σ; V̂ ×_{𝔸^I} 𝔸_Q)`, whose
  coordinates `AlgebraicGeometry.AffineSpace.coord` are the `z_j`, and the morphism `V̂ → 𝔸^I` is
  `Spec.map` of the `k`-algebra map `x_i ↦ ε_i ∏_j v_j^{a_{ij}}`. The monomial `χ^q` on the model
  is the pullback of `AddMonoidAlgebra.of' k Q q` along the projection to `𝔸_Q`; `κ̃(q) χ^{ι(q)}`
  is the pullback of `AddMonoidAlgebra.single (ι q) (κ̃ q)`.
* `Y°` is the basic open of the pullback of `∏_j v_j` to `Y`. The normalization of the closure of
  `Y°` in `Y` is the relative normalization `AlgebraicGeometry.Scheme.Hom.normalization` of the
  inclusion `Y° → Y`: `Y°` is normal (after twisting by `λ` it is a smooth base change of
  `Spec k[M]` for a monoid `M ⊆ Γ` that is saturated and contains `Γ_t`), so the integral closure
  of `𝒪_Y` in `𝒪_{Y°}` is the normalization of the closure of `Y°`.
* The disjoint union is the coproduct `∐` in schemes, and the `κ`-th copy maps to `Y` through the
  coproduct inclusion, the isomorphism and `Scheme.Hom.fromNormalization`. This morphism is
  described by its composite with the projection to `V̂`, by the pullbacks of the monomials `χ^q`
  and by the pullbacks of the coordinates `z_j`; these determine it.
* Abramovich–Karu work over `ℂ`; here `k` is algebraically closed of characteristic zero.
* The proof twists by `λ` to identify the affine coordinate ring of the model with the
  `k[ℕ^J]`-base change of `A = k[ℕ^J] ⊗_{k[ℕ^I]} k[Q]`. The integral closure of `A` in `A[v⁻¹]`,
  `v = χ^{e_1 + ⋯ + e_n} ⊗ 1`, is `∏_κ k[Q'']`: it is identified with the integral closure of the
  image `Ā` of `A` in `k[Γ]` in its total ring of fractions
  (`exists_algEquiv_integralClosure_fractionRing_range`). Normalization commutes with the smooth
  base change `Spec R → 𝔸^J` and with adjoining the variables `z_j`
  (`TensorProduct.toIntegralClosure_bijective_of_smooth`,
  `TensorProduct.toIntegralClosure_mvPolynomial_bijective`).

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Algebra (GrothendieckAddGroup)
open scoped AddMonoidAlgebra TensorProduct

universe u

namespace MMP

namespace IntClosAux

namespace Cfg

open AddMonoidAlgebra

variable {k : Type*} [Field k] {Γ : Type*} [AddCommGroup Γ] [IsAlgClosed k] [CharZero k]
  [Finite (AddCommGroup.torsion Γ)] (C : Cfg k Γ) [IsDomain k[C.Sbar]]
  [IsIntegrallyClosed k[C.Sbar]]

private theorem exists_mul_eq_of_isIntegral (y : FractionRing C.Abar)
    (hy : IsIntegral C.Abar y) :
    ∃ (m : ℕ) (b : C.Abar), algebraMap C.Abar (FractionRing C.Abar)
      ⟨single (m • C.u) (1 : k),
        (C.hA _).2 (single_mem_supported' (C.Q0.nsmul_mem C.hu m) 1)⟩ * y =
      algebraMap C.Abar (FractionRing C.Abar) b := by
  classical
  choose r hr using fun κ => C.exists_eq_of_isIntegral y hy κ
  obtain ⟨a, ha, hπa⟩ := (C.bij (C.Sbar : Set (Γ ⧸ AddCommGroup.torsion Γ))).surjOn
    (show (fun κ => incl k C.Sbar (r κ)) ∈ Set.univ.pi fun _ ↦
      (supported k k (C.Sbar : Set (Γ ⧸ AddCommGroup.torsion Γ)) :
        Set k[Γ ⧸ AddCommGroup.torsion Γ]) from
      Set.mem_univ_pi.2 fun κ => (mem_range_incl _ _).1 ⟨r κ, rfl⟩)
  obtain ⟨m, hm⟩ := C.toData.exists_mul_mem_supported a ha
  have hmu : (single (m • C.u) (1 : k) : k[Γ]) ∈ C.Abar :=
    (C.hA _).2 (single_mem_supported' (C.Q0.nsmul_mem C.hu m) 1)
  have hb : (single (m • C.u) (1 : k) : k[Γ]) * a ∈ C.Abar := (C.hA _).2 (hm m le_rfl)
  refine ⟨m, ⟨_, hb⟩, ?_⟩
  rw [← sub_eq_zero]
  apply C.eq_zero_of_theta
  intro κ
  have key : C.psi κ ⟨_, hmu⟩ * r κ = C.psi κ ⟨_, hb⟩ := by
    apply incl_injective C.Sbar
    rw [map_mul, C.incl_psi, C.incl_psi]
    show splitMap C.κ' (single (m • C.u) (1 : k)) κ * incl k C.Sbar (r κ) =
      splitMap C.κ' (single (m • C.u) (1 : k) * a) κ
    rw [map_mul, Pi.mul_apply, hπa]
  rw [map_sub, map_mul, theta_algebraMap, theta_algebraMap, ← hr κ, ← map_mul, ← map_sub, key,
    sub_self, map_zero]

end Cfg

end IntClosAux

namespace TzModelAux

/-! ### Scheme-level: normalization and finite coproducts of affine schemes -/

private theorem exists_iso_sigma_normalization {X Y : Scheme.{u}} [IsAffine Y] (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f]
    {ι : Type u} [Finite ι] (Z : ι → Scheme.{u}) [∀ i, IsAffine (Z i)] (h : ∀ i, Z i ⟶ Y)
    (ℰ : letI := (f.app ⊤).hom.toAlgebra
      integralClosure Γ(Y, ⊤) Γ(X, f ⁻¹ᵁ ⊤) ≃+* ((i : ι) → Γ(Z i, ⊤)))
    (hℰ : ∀ y : Γ(Y, ⊤), ∀ i, (letI := (f.app ⊤).hom.toAlgebra
      ℰ (algebraMap Γ(Y, ⊤) (integralClosure Γ(Y, ⊤) Γ(X, f ⁻¹ᵁ ⊤)) y)) i = (h i).appTop y) :
    ∃ e : (∐ Z) ≅ f.normalization, ∀ i, Sigma.ι Z i ≫ e.hom ≫ f.fromNormalization = h i := by
  classical
  letI := (f.app ⊤).hom.toAlgebra
  let i₀ : f.normalizationOpenCover.I₀ := ⟨⊤, isAffineOpen_top Y⟩
  haveI : IsOpenImmersion (f.normalizationOpenCover.f i₀) :=
    f.normalizationOpenCover.map_prop _
  haveI : IsIso (f.normalizationOpenCover.f i₀) := by
    apply isIso_of_isOpenImmersion_of_opensRange_eq_top
    have := f.fromNormalization_preimage i₀
    have h2 : (Scheme.Hom.fromNormalization f) ⁻¹ᵁ (⊤ : Y.Opens) = ⊤ := Scheme.Hom.preimage_top _
    exact this.symm.trans h2
  let e1 : (∐ Z) ≅ ∐ (fun i => Spec Γ(Z i, ⊤)) := Sigma.mapIso (fun i => (Z i).isoSpec)
  let e2 : (∐ fun i => Spec Γ(Z i, ⊤)) ≅ Spec (CommRingCat.of ((i : ι) → Γ(Z i, ⊤))) :=
    asIso (sigmaSpec (fun i => Γ(Z i, ⊤)))
  let ℰ' : (CommRingCat.of (integralClosure Γ(Y, ⊤) Γ(X, f ⁻¹ᵁ ⊤))) ⟶
      CommRingCat.of ((i : ι) → Γ(Z i, ⊤)) := CommRingCat.ofHom ℰ.toRingHom
  haveI : IsIso (Spec.map ℰ') := by
    have : IsIso ℰ' := (ℰ.toCommRingCatIso).isIso_hom
    infer_instance
  let e3 : Spec (CommRingCat.of ((i : ι) → Γ(Z i, ⊤))) ≅
      Spec (CommRingCat.of (integralClosure Γ(Y, ⊤) Γ(X, f ⁻¹ᵁ ⊤))) := asIso (Spec.map ℰ')
  let e4 := asIso (f.normalizationOpenCover.f i₀)
  have hc : f.normalizationOpenCover.f i₀ ≫ f.fromNormalization =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, ⊤)
        (integralClosure Γ(Y, ⊤) Γ(X, f ⁻¹ᵁ ⊤)))) ≫ Y.isoSpec.inv := by
    rw [f.ι_fromNormalization i₀]
    congr 1
    exact IsAffineOpen.fromSpec_top
  refine ⟨e1 ≪≫ e2 ≪≫ e3 ≪≫ e4, fun i => ?_⟩
  have h1 : Sigma.ι Z i ≫ e1.hom ≫ e2.hom = (Z i).isoSpec.hom ≫
      Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun i => Γ(Z i, ⊤)) i)) := by
    simp only [e1, e2, asIso_hom]
    simp
  have h2 : (CommRingCat.ofHom (algebraMap Γ(Y, ⊤)
        (integralClosure Γ(Y, ⊤) Γ(X, f ⁻¹ᵁ ⊤))) ≫ ℰ' ≫
          CommRingCat.ofHom (Pi.evalRingHom (fun i => Γ(Z i, ⊤)) i)) = (h i).appTop := by
    ext y
    exact hℰ y i
  simp only [Iso.trans_hom, Category.assoc]
  have h3 : e3.hom ≫ e4.hom ≫ f.fromNormalization =
      Spec.map ℰ' ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, ⊤)
        (integralClosure Γ(Y, ⊤) Γ(X, f ⁻¹ᵁ ⊤)))) ≫ Y.isoSpec.inv := by
    simp only [e3, e4, asIso_hom]
    exact congrArg (fun t => Spec.map ℰ' ≫ t) hc
  calc Sigma.ι Z i ≫ e1.hom ≫ e2.hom ≫ e3.hom ≫ e4.hom ≫ f.fromNormalization
      = (Sigma.ι Z i ≫ e1.hom ≫ e2.hom) ≫ (e3.hom ≫ e4.hom ≫ f.fromNormalization) := by simp
    _ = (Z i).isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun i => Γ(Z i, ⊤)) i)) ≫
        Spec.map ℰ' ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, ⊤)
        (integralClosure Γ(Y, ⊤) Γ(X, f ⁻¹ᵁ ⊤)))) ≫ Y.isoSpec.inv := by
      rw [h1, h3, Category.assoc]
    _ = (Z i).isoSpec.hom ≫ Spec.map ((CommRingCat.ofHom (algebraMap Γ(Y, ⊤)
        (integralClosure Γ(Y, ⊤) Γ(X, f ⁻¹ᵁ ⊤))) ≫ ℰ' ≫
          CommRingCat.ofHom (Pi.evalRingHom (fun i => Γ(Z i, ⊤)) i))) ≫ Y.isoSpec.inv := by
      simp only [Spec.map_comp, Category.assoc]
    _ = h i := by
      rw [h2, ← cancel_mono Y.isoSpec.hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, Scheme.isoSpec_hom, Scheme.isoSpec_hom, ← Scheme.toSpecΓ_naturality]

/-- A morphism between affine schemes is determined by its map on global sections. -/
private theorem eq_isoSpec_comp {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] (g : X ⟶ Y) :
    g = X.isoSpec.hom ≫ Spec.map g.appTop ≫ Y.isoSpec.inv := by
  rw [← cancel_mono Y.isoSpec.hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Scheme.isoSpec_hom, Scheme.isoSpec_hom, ← Scheme.toSpecΓ_naturality]

/-- The morphism of affine schemes with given map on global sections. -/
private noncomputable def homOfRingHom {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (H : Γ(Y, ⊤) ⟶ Γ(X, ⊤)) : X ⟶ Y :=
  X.isoSpec.hom ≫ Spec.map H ≫ Y.isoSpec.inv

private theorem homOfRingHom_appTop {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (H : Γ(Y, ⊤) ⟶ Γ(X, ⊤)) : (homOfRingHom H).appTop = H := by
  have h := eq_isoSpec_comp (homOfRingHom H)
  have h2 : Spec.map H = Spec.map (homOfRingHom H).appTop := by
    have : X.isoSpec.hom ≫ Spec.map H ≫ Y.isoSpec.inv =
        X.isoSpec.hom ≫ Spec.map (homOfRingHom H).appTop ≫ Y.isoSpec.inv := h
    simpa using this
  exact Spec.map_injective h2 |>.symm

/-- Morphisms into an affine scheme `Spec R` are determined by their maps on `R`. -/
private theorem hom_ext_toSpec {X : Scheme.{u}} {R : CommRingCat.{u}} {f g : X ⟶ Spec R}
    (h : ∀ r : R, f.appTop ((Scheme.ΓSpecIso R).inv r) = g.appTop ((Scheme.ΓSpecIso R).inv r)) :
    f = g := by
  apply ext_to_Spec
  ext r
  exact h r

/-! ### Small algebraic facts -/

private theorem finite_addChar {k T : Type*} [Field k] [AddCommGroup T] [Finite T] :
    Finite (AddChar T k) := by
  have h := linearIndependent_monoidHom (Multiplicative T) k
  have h2 := h.comp (fun κ : AddChar T k => AddChar.toMonoidHomEquiv κ)
    AddChar.toMonoidHomEquiv.injective
  haveI : Finite (Multiplicative T) := inferInstanceAs (Finite T)
  exact h2.finite

private theorem mapDomain_algebraMap {k M N : Type*} [CommSemiring k] [AddCommMonoid M] [AddCommMonoid N]
    (f : M →+ N) (c : k) :
    AddMonoidAlgebra.mapDomainRingHom k f (algebraMap k k[M] c) = algebraMap k k[N] c := by
  simp [AddMonoidAlgebra.coe_algebraMap, AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.mapDomain_single]

private theorem eval₂Hom_algebraMap {k σ R : Type*} [CommSemiring k] [CommSemiring R] [Algebra k R]
    (g : σ → R) (c : k) :
    (MvPolynomial.eval₂Hom (algebraMap k R) g : MvPolynomial σ k →+* R)
      (algebraMap k k[σ →₀ ℕ] c) = algebraMap k R c :=
  MvPolynomial.eval₂Hom_C (algebraMap k R) g c

private theorem evalV_single {k J R : Type*} [CommSemiring k] [CommRing R] [Algebra k R] [Fintype J]
    (v : J → R) (w : J →₀ ℕ) :
    (MvPolynomial.eval₂Hom (algebraMap k R) v : MvPolynomial J k →+* R)
      (MvPolynomial.monomial w 1) = ∏ j, v j ^ w j := by
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, map_one, one_mul,
    Finsupp.prod_fintype _ _ (fun j => pow_zero _)]

section KR

open AddMonoidAlgebra

private theorem hKR_of_generators {k : Type*} [CommSemiring k] {I J Q : Type*} [AddCommMonoid Q]
    {R : Type*} [CommRing R] (θ : (I →₀ ℕ) →+ Q) (ϑ : (I →₀ ℕ) →+ (J →₀ ℕ))
    (φu : k[I →₀ ℕ] →+* R) (φv : k[J →₀ ℕ] →+* R) (χQ : Multiplicative Q →* Rˣ)
    (hgen : ∀ i : I, φu (single (Finsupp.single i 1) (1 : k)) =
      (χQ (Multiplicative.ofAdd (θ (Finsupp.single i 1))) : R) *
        φv (single (ϑ (Finsupp.single i 1)) (1 : k))) (p : I →₀ ℕ) :
    φu (single p (1 : k)) = (χQ (Multiplicative.ofAdd (θ p)) : R) * φv (single (ϑ p) (1 : k)) := by
  have hadd : ∀ f g : I →₀ ℕ,
      φu (single f (1 : k)) = (χQ (Multiplicative.ofAdd (θ f)) : R) * φv (single (ϑ f) (1 : k)) →
      φu (single g (1 : k)) = (χQ (Multiplicative.ofAdd (θ g)) : R) * φv (single (ϑ g) (1 : k)) →
      φu (single (f + g) (1 : k)) =
        (χQ (Multiplicative.ofAdd (θ (f + g))) : R) * φv (single (ϑ (f + g)) (1 : k)) := by
    intro f g hf hg
    have e1 : (single (f + g) (1 : k) : k[I →₀ ℕ]) = single f 1 * single g 1 := by
      rw [single_mul_single, one_mul]
    have e2 : (single (ϑ (f + g)) (1 : k) : k[J →₀ ℕ]) = single (ϑ f) 1 * single (ϑ g) 1 := by
      rw [map_add, single_mul_single, one_mul]
    rw [e1, e2, map_mul, map_mul, hf, hg, map_add, ofAdd_add, map_mul, Units.val_mul]
    ring
  induction p using Finsupp.induction_linear with
  | zero =>
    simp [← AddMonoidAlgebra.one_def]
  | add f g hf hg => exact hadd f g hf hg
  | single a b =>
    induction b with
    | zero => simp [← AddMonoidAlgebra.one_def]
    | succ b ih =>
      have : (Finsupp.single a (b + 1) : I →₀ ℕ) = Finsupp.single a b + Finsupp.single a 1 := by
        rw [← Finsupp.single_add]
      rw [this]
      exact hadd _ _ ih (hgen a)

end KR

/-! ### The base case: the integral closure of `A` in `A[v⁻¹]` -/

private theorem mapDomain_comm_aux {k M N L : Type*} [CommSemiring k] [AddCommMonoid M]
    [AddCommMonoid N] [AddCommMonoid L] (f : N →+ L) (g : M →+ N) (h : M →+ L)
    (hfg : ∀ x, f (g x) = h x) (r : k[M]) :
    AddMonoidAlgebra.mapDomainAlgHom k k f (AddMonoidAlgebra.mapDomainRingHom k g r) =
      AddMonoidAlgebra.mapDomainRingHom k h r := by
  have : f.comp g = h := AddMonoidHom.ext hfg
  rw [← this, AddMonoidAlgebra.mapDomainRingHom_comp]
  rfl

section P1

variable {k : Type u} [Field k] {P Q ι : Type u} [AddCommMonoid P] [AddCommMonoid Q]
  (θ : P →+ Q) (ϑ : P →+ (ι →₀ ℕ))

/-- The group `Γ`. -/
private abbrev GamG := IntClosAux.Gam θ ϑ

/-- `P → Γ`. -/
private noncomputable def rhoP : P →+ GamG θ ϑ :=
  (QuotientAddGroup.mk' _).comp
    ((AddMonoidHom.inl _ _).comp (GrothendieckAddGroup.of.comp ϑ))

private theorem rhoP_eq (p : P) :
    rhoP θ ϑ p = QuotientAddGroup.mk (GrothendieckAddGroup.of (ϑ p), 0) :=
  rfl

/-- `ℕ^ι → Γ`. -/
private noncomputable def fIota : (ι →₀ ℕ) →+ GamG θ ϑ :=
  (QuotientAddGroup.mk' _).comp ((AddMonoidHom.inl _ _).comp GrothendieckAddGroup.of)

/-- `Q → Γ`. -/
private noncomputable def fQ : Q →+ GamG θ ϑ :=
  (QuotientAddGroup.mk' _).comp ((AddMonoidHom.inr _ _).comp GrothendieckAddGroup.of)

private theorem fIota_apply (y : ι →₀ ℕ) :
    fIota θ ϑ y = QuotientAddGroup.mk (GrothendieckAddGroup.of y, 0) := rfl

private theorem fQ_apply (q : Q) :
    fQ θ ϑ q = QuotientAddGroup.mk (0, GrothendieckAddGroup.of q) := rfl

private theorem fQ_theta (p : P) : fQ θ ϑ (θ p) = rhoP θ ϑ p := by
  rw [fQ_apply, rhoP_eq, QuotientAddGroup.eq]
  refine ⟨GrothendieckAddGroup.of p, ?_⟩
  simp only [AddMonoidHom.prod_apply, IntClosAux.lift_of_apply', AddMonoidHom.comp_apply,
    AddMonoidHom.neg_apply]
  ext <;> simp

private theorem fIota_theta (p : P) : fIota θ ϑ (ϑ p) = rhoP θ ϑ p := rfl

/-- `k[Γ]` as a `k[P]`-algebra. -/
private noncomputable abbrev algGam : Algebra k[P] k[GamG θ ϑ] :=
  (AddMonoidAlgebra.mapDomainRingHom k (rhoP θ ϑ)).toAlgebra

section Phi

variable [Algebra k[P] k[ι →₀ ℕ]] [Algebra k[P] k[Q]] [IsScalarTower k k[P] k[ι →₀ ℕ]]
  [IsScalarTower k k[P] k[Q]]

attribute [local instance] algGam in
private theorem isScalarTower_algGam : IsScalarTower k k[P] k[GamG θ ϑ] :=
  IsScalarTower.of_algebraMap_eq fun c => by
    simp [RingHom.algebraMap_toAlgebra, algGam]

attribute [local instance] algGam in
/-- The `k[P]`-algebra map `k[ℕ^ι] → k[Γ]`. -/
private noncomputable def phiL
    (hϑ : algebraMap k[P] k[ι →₀ ℕ] = AddMonoidAlgebra.mapDomainRingHom k ϑ) :
    k[ι →₀ ℕ] →ₐ[k[P]] k[GamG θ ϑ] :=
  { (AddMonoidAlgebra.mapDomainAlgHom k k (fIota θ ϑ)).toRingHom with
    commutes' := fun r => by
      simp only [AlgHom.toRingHom_eq_coe, RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe,
        MonoidHom.toOneHom_coe, MonoidHom.coe_coe, RingHom.coe_coe, RingHom.algebraMap_toAlgebra,
        algGam]
      rw [hϑ]
      exact mapDomain_comm_aux _ _ _ (fIota_theta θ ϑ) r }

attribute [local instance] algGam in
/-- The `k[P]`-algebra map `k[Q] → k[Γ]`. -/
private noncomputable def phiR
    (hθ : algebraMap k[P] k[Q] = AddMonoidAlgebra.mapDomainRingHom k θ) :
    k[Q] →ₐ[k[P]] k[GamG θ ϑ] :=
  { (AddMonoidAlgebra.mapDomainAlgHom k k (fQ θ ϑ)).toRingHom with
    commutes' := fun r => by
      simp only [AlgHom.toRingHom_eq_coe, RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe,
        MonoidHom.toOneHom_coe, MonoidHom.coe_coe, RingHom.coe_coe, RingHom.algebraMap_toAlgebra,
        algGam]
      rw [hθ]
      exact mapDomain_comm_aux _ _ _ (fQ_theta θ ϑ) r }

attribute [local instance] algGam in
/-- The map `A → k[Γ]`, `χ^y ⊗ χ^q ↦ χ^{[(y, q)]}`. -/
private noncomputable def phiHom
    (hϑ : algebraMap k[P] k[ι →₀ ℕ] = AddMonoidAlgebra.mapDomainRingHom k ϑ)
    (hθ : algebraMap k[P] k[Q] = AddMonoidAlgebra.mapDomainRingHom k θ) :
    k[ι →₀ ℕ] ⊗[k[P]] k[Q] →ₐ[k] k[GamG θ ϑ] :=
  haveI := isScalarTower_algGam (k := k) θ ϑ
  (Algebra.TensorProduct.productMap (phiL θ ϑ hϑ) (phiR θ ϑ hθ)).restrictScalars k

attribute [local instance] algGam in
private theorem phiHom_tmul
    (hϑ : algebraMap k[P] k[ι →₀ ℕ] = AddMonoidAlgebra.mapDomainRingHom k ϑ)
    (hθ : algebraMap k[P] k[Q] = AddMonoidAlgebra.mapDomainRingHom k θ) (y : ι →₀ ℕ) (q : Q) :
    phiHom θ ϑ hϑ hθ ((AddMonoidAlgebra.single y (1 : k) : k[ι →₀ ℕ]) ⊗ₜ[k[P]]
        (AddMonoidAlgebra.single q (1 : k) : k[Q])) =
      AddMonoidAlgebra.single
        (QuotientAddGroup.mk (GrothendieckAddGroup.of y, GrothendieckAddGroup.of q)) 1 := by
  haveI := isScalarTower_algGam (k := k) θ ϑ
  show phiL θ ϑ hϑ _ * phiR θ ϑ hθ _ = _
  show AddMonoidAlgebra.mapDomainAlgHom k k (fIota θ ϑ) _ *
    AddMonoidAlgebra.mapDomainAlgHom k k (fQ θ ϑ) _ = _
  simp only [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single,
    AddMonoidAlgebra.single_mul_single, one_mul]
  congr 1
  rw [fIota_apply, fQ_apply, ← QuotientAddGroup.mk_add]
  simp

end Phi

end P1

section Misc

private theorem isIntegralElem_comp_surj {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Nontrivial S] (rr : R →+* S) (hs : Function.Surjective rr) (g : S →+* T) (y : T)
    (h : g.IsIntegralElem y) : (g.comp rr).IsIntegralElem y := by
  obtain ⟨p, hp, hp0⟩ := h
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic
    ((Polynomial.lifts_iff_coeff_lifts p).2 (fun n => hs _)) hp
  refine ⟨q, hqm, ?_⟩
  rw [← hp0, ← hq]
  simp [Polynomial.eval₂_map]

private theorem isUnit_single_group {k : Type*} [Semiring k] {G : Type*} [AddCommGroup G] (g : G) :
    IsUnit (AddMonoidAlgebra.single g (1 : k)) :=
  ⟨⟨AddMonoidAlgebra.single g 1, AddMonoidAlgebra.single (-g) 1, by
      rw [AddMonoidAlgebra.single_mul_single]; simp [AddMonoidAlgebra.one_def],
    by rw [AddMonoidAlgebra.single_mul_single]; simp [AddMonoidAlgebra.one_def]⟩, rfl⟩

end Misc

section Main

open AddMonoidAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {P Q ι : Type u} [AddCommMonoid P]
  [AddCommMonoid Q] [IsToricAddMonoid Q] [Fintype ι] (θ : P →+ Q) (ϑ : P →+ (ι →₀ ℕ))
  [Algebra k[P] k[ι →₀ ℕ]] [Algebra k[P] k[Q]]
  [IsScalarTower k k[P] k[ι →₀ ℕ]] [IsScalarTower k k[P] k[Q]]
  (hϑ : algebraMap k[P] k[ι →₀ ℕ] = AddMonoidAlgebra.mapDomainRingHom k ϑ)
  (hθ : algebraMap k[P] k[Q] = AddMonoidAlgebra.mapDomainRingHom k θ)

/-- The element `v = χ^{e_1 + ⋯ + e_n} ⊗ 1` of `A`. -/
private noncomputable def vElt : k[ι →₀ ℕ] ⊗[k[P]] k[Q] :=
  (single (∑ i, Finsupp.single i 1 : ι →₀ ℕ) (1 : k) : k[ι →₀ ℕ]) ⊗ₜ[k[P]] (1 : k[Q])

private theorem phiHom_vElt :
    phiHom θ ϑ hϑ hθ (vElt (k := k) (P := P) (Q := Q) (ι := ι)) =
      single (IntClosAux.uu θ ϑ) (1 : k) := by
  have := phiHom_tmul θ ϑ hϑ hθ (∑ i, Finsupp.single i 1 : ι →₀ ℕ) (0 : Q)
  rw [← AddMonoidAlgebra.one_def] at this
  exact this

/-- The localization `A[v⁻¹]`. -/
private abbrev D0Ty : Type _ := Localization.Away (vElt (k := k) (P := P) (Q := Q) (ι := ι))

private theorem isUnit_phi_vElt : IsUnit (phiHom θ ϑ hϑ hθ vElt) := by
  rw [phiHom_vElt]
  exact isUnit_single_group _

/-- The map `A[v⁻¹] → k[Γ]`. -/
private noncomputable def phiLoc : D0Ty (k := k) (P := P) (Q := Q) (ι := ι) →ₐ[k] k[GamG θ ϑ] :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (vElt (k := k) (P := P) (Q := Q) (ι := ι)))
    (f := phiHom θ ϑ hϑ hθ) (fun y => by
      obtain ⟨n, hn⟩ := y.2
      rw [← hn, map_pow]
      exact (isUnit_phi_vElt θ ϑ hϑ hθ).pow n)

private theorem phiLoc_algebraMap (a : k[ι →₀ ℕ] ⊗[k[P]] k[Q]) :
    phiLoc θ ϑ hϑ hθ (algebraMap _ (D0Ty (k := k) (P := P) (Q := Q) (ι := ι)) a) =
      phiHom θ ϑ hϑ hθ a := by
  simp [phiLoc, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]

private theorem phiLoc_injective :
    Function.Injective (phiLoc θ ϑ hϑ hθ (k := k) (P := P) (Q := Q) (ι := ι)) := by
  have := injective_localizationAway_tensorProduct_addMonoidAlgebra (k := k) θ ϑ hϑ hθ
    (phiLoc θ ϑ hϑ hθ) (fun y q =>
      (phiLoc_algebraMap θ ϑ hϑ hθ _).trans (phiHom_tmul θ ϑ hϑ hθ y q))
  exact this

private theorem rangeRestrict_vElt_mem_nzd :
    (phiHom θ ϑ hϑ hθ).rangeRestrict vElt ∈ nonZeroDivisors (phiHom θ ϑ hϑ hθ).range := by
  rw [mem_nonZeroDivisors_iff]
  have key : ∀ x : (phiHom θ ϑ hϑ hθ).range,
      x * (phiHom θ ϑ hϑ hθ).rangeRestrict vElt = 0 → x = 0 := by
    intro x hx
    apply Subtype.ext
    have h1 := congrArg Subtype.val hx
    exact ((isUnit_phi_vElt θ ϑ hϑ hθ).mul_left_eq_zero).1 h1
  exact ⟨fun x hx => key x (by rwa [mul_comm]), key⟩

/-- `A[v⁻¹] → Frac Ā`. -/
private noncomputable def xi : D0Ty (k := k) (P := P) (Q := Q) (ι := ι) →ₐ[k]
    FractionRing (phiHom θ ϑ hϑ hθ).range :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (vElt (k := k) (P := P) (Q := Q) (ι := ι)))
    (f := (IsScalarTower.toAlgHom k (phiHom θ ϑ hϑ hθ).range
      (FractionRing (phiHom θ ϑ hϑ hθ).range)).comp (phiHom θ ϑ hϑ hθ).rangeRestrict)
    (fun y => by
      obtain ⟨n, hn⟩ := y.2
      rw [← hn]
      simp only [AlgHom.comp_apply, map_pow]
      exact (IsLocalization.map_units (FractionRing (phiHom θ ϑ hϑ hθ).range)
        ⟨_, rangeRestrict_vElt_mem_nzd θ ϑ hϑ hθ⟩).pow n)

private theorem xi_algebraMap (a : k[ι →₀ ℕ] ⊗[k[P]] k[Q]) :
    xi θ ϑ hϑ hθ (algebraMap _ (D0Ty (k := k) (P := P) (Q := Q) (ι := ι)) a) =
      algebraMap (phiHom θ ϑ hϑ hθ).range (FractionRing (phiHom θ ϑ hϑ hθ).range)
        ((phiHom θ ϑ hϑ hθ).rangeRestrict a) := by
  simp [xi, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]

private theorem xi_injective :
    Function.Injective (xi θ ϑ hϑ hθ (k := k) (P := P) (Q := Q) (ι := ι)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (S := D0Ty (k := k) (P := P) (Q := Q) (ι := ι))
    (Submonoid.powers (vElt (k := k) (P := P) (Q := Q) (ι := ι))) x
  have h1 : xi θ ϑ hϑ hθ (algebraMap _ (D0Ty (k := k) (P := P) (Q := Q) (ι := ι)) a) = 0 := by
    rw [← hs, map_mul, hx, zero_mul]
  rw [xi_algebraMap] at h1
  have h2 : (phiHom θ ϑ hϑ hθ).rangeRestrict a = 0 :=
    IsFractionRing.injective (phiHom θ ϑ hϑ hθ).range
      (FractionRing (phiHom θ ϑ hϑ hθ).range) (by rw [h1, map_zero])
  have h3 : phiHom θ ϑ hϑ hθ a = 0 := congrArg Subtype.val h2
  have h4 : algebraMap _ (D0Ty (k := k) (P := P) (Q := Q) (ι := ι)) a = 0 := by
    apply phiLoc_injective θ ϑ hϑ hθ
    rw [phiLoc_algebraMap, h3, map_zero]
  have h5 : x * algebraMap (k[ι →₀ ℕ] ⊗[k[P]] k[Q])
      (D0Ty (k := k) (P := P) (Q := Q) (ι := ι)) (s : k[ι →₀ ℕ] ⊗[k[P]] k[Q]) = 0 := by
    rw [hs]; exact h4
  exact (IsUnit.mul_left_eq_zero (IsLocalization.map_units
    (D0Ty (k := k) (P := P) (Q := Q) (ι := ι)) s)).1 h5

private theorem phiHom_vElt_pow (m : ℕ) :
    phiHom θ ϑ hϑ hθ (vElt (k := k) (P := P) (Q := Q) (ι := ι) ^ m) =
      single (m • IntClosAux.uu θ ϑ) (1 : k) := by
  rw [map_pow, phiHom_vElt, single_pow, one_pow]

/-- The restriction of `ξ` to integral closures. -/
private noncomputable def xiIC : integralClosure (k[ι →₀ ℕ] ⊗[k[P]] k[Q])
      (D0Ty (k := k) (P := P) (Q := Q) (ι := ι)) →ₐ[k]
    integralClosure (phiHom θ ϑ hϑ hθ).range (FractionRing (phiHom θ ϑ hϑ hθ).range) where
  toFun x := ⟨xi θ ϑ hϑ hθ x.1, by
    haveI : Nontrivial (phiHom θ ϑ hϑ hθ).range := inferInstance
    rw [mem_integralClosure_iff]
    exact IsIntegral.map_of_comp_eq (phiHom θ ϑ hϑ hθ).rangeRestrict.toRingHom
      (xi θ ϑ hϑ hθ).toRingHom (RingHom.ext fun a => (xi_algebraMap θ ϑ hϑ hθ a).symm)
      ((mem_integralClosure_iff _ _).1 x.2)⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ _ _)
  commutes' c := Subtype.ext (by
    show xi θ ϑ hϑ hθ (algebraMap k _ c) = algebraMap k _ c
    exact (xi θ ϑ hϑ hθ).commutes c)

private theorem xiIC_injective :
    Function.Injective (xiIC θ ϑ hϑ hθ (k := k) (P := P) (Q := Q) (ι := ι)) := by
  intro x y hxy
  exact Subtype.ext (xi_injective θ ϑ hϑ hθ (congrArg Subtype.val hxy))

private theorem xiIC_algebraMap (a : k[ι →₀ ℕ] ⊗[k[P]] k[Q]) :
    xiIC θ ϑ hϑ hθ (algebraMap _ (integralClosure (k[ι →₀ ℕ] ⊗[k[P]] k[Q])
      (D0Ty (k := k) (P := P) (Q := Q) (ι := ι))) a) =
      algebraMap (phiHom θ ϑ hϑ hθ).range
        (integralClosure (phiHom θ ϑ hϑ hθ).range (FractionRing (phiHom θ ϑ hϑ hθ).range))
        ((phiHom θ ϑ hϑ hθ).rangeRestrict a) :=
  Subtype.ext (xi_algebraMap θ ϑ hϑ hθ a)

private theorem isIntegral_of_xi (x : D0Ty (k := k) (P := P) (Q := Q) (ι := ι))
    (h : IsIntegral (phiHom θ ϑ hϑ hθ).range (xi θ ϑ hϑ hθ x)) :
    IsIntegral (k[ι →₀ ℕ] ⊗[k[P]] k[Q]) x := by
  haveI : Nontrivial (phiHom θ ϑ hϑ hθ).range := inferInstance
  have e1 : (xi θ ϑ hϑ hθ).toRingHom.comp
      (algebraMap (k[ι →₀ ℕ] ⊗[k[P]] k[Q]) (D0Ty (k := k) (P := P) (Q := Q) (ι := ι))) =
      (algebraMap (phiHom θ ϑ hϑ hθ).range (FractionRing (phiHom θ ϑ hϑ hθ).range)).comp
        (phiHom θ ϑ hϑ hθ).rangeRestrict.toRingHom :=
    RingHom.ext fun a => xi_algebraMap θ ϑ hϑ hθ a
  have h2 := isIntegralElem_comp_surj (phiHom θ ϑ hϑ hθ).rangeRestrict.toRingHom
    ((phiHom θ ϑ hϑ hθ).rangeRestrict_surjective)
    (algebraMap (phiHom θ ϑ hϑ hθ).range (FractionRing (phiHom θ ϑ hϑ hθ).range))
    (xi θ ϑ hϑ hθ x) h
  rw [← e1] at h2
  exact RingHom.IsIntegralElem.of_map (xi_injective θ ϑ hϑ hθ) h2

private theorem exists_mul_eq_of_isIntegral_range
    (κ' : AddChar (AddCommGroup.torsion (GamG θ ϑ)) k → AddChar (GamG θ ϑ) k)
    (hκ' : ∀ κ (t : AddCommGroup.torsion (GamG θ ϑ)), κ' κ t = κ t)
    (y : FractionRing (phiHom θ ϑ hϑ hθ).range)
    (hy : IsIntegral (phiHom θ ϑ hϑ hθ).range y) :
    ∃ (m : ℕ) (b : (phiHom θ ϑ hϑ hθ).range),
      algebraMap (phiHom θ ϑ hϑ hθ).range (FractionRing (phiHom θ ϑ hϑ hθ).range)
        ((phiHom θ ϑ hϑ hθ).rangeRestrict (vElt ^ m)) * y =
      algebraMap (phiHom θ ϑ hϑ hθ).range (FractionRing (phiHom θ ϑ hϑ hθ).range) b := by
  classical
  haveI : AddMonoid.FG Q := inferInstance
  haveI : AddMonoid.FG (ι →₀ ℕ) := AddCommMonoid.fg_of_wellQuasiOrderedLE
  haveI hfg : AddGroup.FG (IntClosAux.Gam θ ϑ) := inferInstance
  haveI : Finite (AddCommGroup.torsion (IntClosAux.Gam θ ϑ)) := IntClosAux.finite_torsion _
  have hφ := phiHom_tmul θ ϑ hϑ hθ (k := k)
  have h := satSub_domain_closed (k := k) θ ϑ
  let D : IntClosAux.Data (IntClosAux.Gam θ ϑ) :=
    { Q0 := IntClosAux.q0 θ ϑ
      u := IntClosAux.uu θ ϑ
      Sbar := IntClosAux.satSub θ ϑ
      hu := IntClosAux.uu_mem θ ϑ
      hstar := IntClosAux.hstar_gam θ ϑ
      hS := IntClosAux.mem_satSub_iff θ ϑ }
  haveI : IsDomain k[D.Sbar] := h.1
  haveI : IsIntegrallyClosed k[D.Sbar] := h.2
  let C : IntClosAux.Cfg k (IntClosAux.Gam θ ϑ) :=
    ⟨D, κ', hκ', (phiHom θ ϑ hϑ hθ).range,
      fun a => IntClosAux.mem_range_iff θ ϑ _ hφ a⟩
  obtain ⟨m, b, hmb⟩ := IntClosAux.Cfg.exists_mul_eq_of_isIntegral C y hy
  refine ⟨m, b, ?_⟩
  have : (phiHom θ ϑ hϑ hθ).rangeRestrict (vElt ^ m) =
      ⟨single (m • C.u) (1 : k), (C.hA _).2
        (IntClosAux.single_mem_supported' (C.Q0.nsmul_mem C.hu m) 1)⟩ :=
    Subtype.ext (phiHom_vElt_pow θ ϑ hϑ hθ m)
  rw [this]
  exact hmb

set_option maxHeartbeats 2000000 in
private theorem xiIC_surjective
    (κ' : AddChar (AddCommGroup.torsion (GamG θ ϑ)) k → AddChar (GamG θ ϑ) k)
    (hκ' : ∀ κ (t : AddCommGroup.torsion (GamG θ ϑ)), κ' κ t = κ t) :
    Function.Surjective (xiIC θ ϑ hϑ hθ (k := k) (P := P) (Q := Q) (ι := ι)) := by
  intro y
  have hy : IsIntegral (phiHom θ ϑ hϑ hθ).range y.1 := (mem_integralClosure_iff _ _).1 y.2
  obtain ⟨m, b, hmb'⟩ := exists_mul_eq_of_isIntegral_range θ ϑ hϑ hθ κ' hκ' y.1 hy
  obtain ⟨a, rfl⟩ := (phiHom θ ϑ hϑ hθ).rangeRestrict_surjective b
  have hW := IsLocalization.map_units (FractionRing (phiHom θ ϑ hϑ hθ).range)
    (⟨(phiHom θ ϑ hϑ hθ).rangeRestrict (vElt ^ m), by
      rw [map_pow]; exact pow_mem (rangeRestrict_vElt_mem_nzd θ ϑ hϑ hθ) m⟩ :
      nonZeroDivisors (phiHom θ ϑ hϑ hθ).range)
  let x : D0Ty (k := k) (P := P) (Q := Q) (ι := ι) :=
    IsLocalization.mk' _ a (⟨vElt ^ m, m, rfl⟩ : Submonoid.powers vElt)
  have hxi : xi θ ϑ hϑ hθ x = y.1 := by
    have hsp := IsLocalization.mk'_spec (D0Ty (k := k) (P := P) (Q := Q) (ι := ι)) a
      (⟨vElt ^ m, m, rfl⟩ : Submonoid.powers vElt)
    have h1 := congrArg (xi θ ϑ hϑ hθ) hsp
    rw [map_mul, xi_algebraMap, xi_algebraMap] at h1
    refine (hW.mul_right_inj).1 ?_
    exact (mul_comm _ _).trans (h1.trans hmb'.symm)
  exact ⟨⟨x, (mem_integralClosure_iff _ _).2
    (isIntegral_of_xi θ ϑ hϑ hθ x (hxi ▸ hy))⟩, Subtype.ext hxi⟩

include hϑ hθ

set_option maxHeartbeats 1000000 in
/-- **The normalization of `A` in `A[v⁻¹]`.** The integral closure of `A = k[ℕ^ι] ⊗_{k[P]} k[Q]`
in `A[v⁻¹]` is isomorphic to `∏_κ k[Q'']`, `χ^y ⊗ χ^q` going to
`(κ̃([(y, q)]) χ^{θ''(y) + ι(q)})_κ`. -/
private theorem exists_algEquiv_integralClosure_localizationAway
    (κ' : AddChar (AddCommGroup.torsion (GamG θ ϑ)) k → AddChar (GamG θ ϑ) k)
    (hκ' : ∀ κ (t : AddCommGroup.torsion (GamG θ ϑ)), κ' κ t = κ t) :
    ∃ E0 : integralClosure (k[ι →₀ ℕ] ⊗[k[P]] k[Q])
        (D0Ty (k := k) (P := P) (Q := Q) (ι := ι)) ≃ₐ[k]
        (AddChar (AddCommGroup.torsion (GamG θ ϑ)) k → k[(saturatedPushout θ ϑ).pt]),
      ∀ (y : ι →₀ ℕ) (q : Q),
        E0 (algebraMap (k[ι →₀ ℕ] ⊗[k[P]] k[Q])
            (integralClosure (k[ι →₀ ℕ] ⊗[k[P]] k[Q])
              (D0Ty (k := k) (P := P) (Q := Q) (ι := ι)))
          ((single y (1 : k) : k[ι →₀ ℕ]) ⊗ₜ[k[P]] (single q (1 : k) : k[Q]))) =
          fun κ ↦ single ((saturatedPushout θ ϑ).inr.hom y + (saturatedPushout θ ϑ).inl.hom q)
            (κ' κ (QuotientAddGroup.mk (GrothendieckAddGroup.of y, GrothendieckAddGroup.of q))) := by
  classical
  haveI : AddMonoid.FG Q := inferInstance
  haveI : AddMonoid.FG (ι →₀ ℕ) := AddCommMonoid.fg_of_wellQuasiOrderedLE
  haveI hfg : AddGroup.FG (IntClosAux.Gam θ ϑ) := inferInstance
  haveI : Finite (AddCommGroup.torsion (IntClosAux.Gam θ ϑ)) := IntClosAux.finite_torsion _
  haveI : Finite ι := inferInstance
  obtain ⟨e, he⟩ := exists_algEquiv_integralClosure_fractionRing_range (k := k) θ ϑ hϑ hθ
    (phiHom θ ϑ hϑ hθ) (phiHom_tmul θ ϑ hϑ hθ) κ' hκ'
  refine ⟨(AlgEquiv.ofBijective (xiIC θ ϑ hϑ hθ)
    ⟨xiIC_injective θ ϑ hϑ hθ, xiIC_surjective θ ϑ hϑ hθ κ' hκ'⟩).trans e, fun y q => ?_⟩
  rw [AlgEquiv.trans_apply]
  show e (xiIC θ ϑ hϑ hθ _) = _
  rw [xiIC_algebraMap]
  exact he y q

end Main

/-! ### The twist by `λ` -/

private theorem tensor_ringHom_ext {R A B C : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [CommSemiring C] [Algebra R A] [Algebra R B] {f g : A ⊗[R] B →+* C}
    (h1 : ∀ a, f (a ⊗ₜ[R] 1) = g (a ⊗ₜ[R] 1)) (h2 : ∀ b, f (1 ⊗ₜ[R] b) = g (1 ⊗ₜ[R] b)) :
    f = g := by
  refine RingHom.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    have : a ⊗ₜ[R] b = (a ⊗ₜ[R] (1 : B)) * ((1 : A) ⊗ₜ[R] b) := by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [this, map_mul, map_mul, h1, h2]
  | add x y hx hy => simp [hx, hy]

private theorem exists_tensor_algHom {k R0 A B W : Type*} [CommRing k] [CommRing R0] [CommRing A]
    [CommRing B] [CommRing W] [Algebra k R0] [Algebra R0 A] [Algebra R0 B] [Algebra k A]
    [Algebra k B] [Algebra k W] [IsScalarTower k R0 A] [IsScalarTower k R0 B]
    (f1 : A →ₐ[k] W) (f2 : B →ₐ[k] W)
    (h : ∀ x : R0, f1 (algebraMap R0 A x) = f2 (algebraMap R0 B x)) :
    ∃ F : A ⊗[R0] B →ₐ[k] W, ∀ a b, F (a ⊗ₜ[R0] b) = f1 a * f2 b := by
  letI : Algebra R0 W := (f1.toRingHom.comp (algebraMap R0 A)).toAlgebra
  haveI : IsScalarTower k R0 W := IsScalarTower.of_algebraMap_eq fun c => by
    simp only [RingHom.algebraMap_toAlgebra, RingHom.coe_comp, Function.comp_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← IsScalarTower.algebraMap_apply k R0 A c]
    exact (f1.commutes c).symm
  let F1 : A →ₐ[R0] W := { f1.toRingHom with commutes' := fun x => rfl }
  let F2 : B →ₐ[R0] W := { f2.toRingHom with commutes' := fun x => (h x).symm }
  exact ⟨(Algebra.TensorProduct.productMap F1 F2).restrictScalars k, fun a b =>
    Algebra.TensorProduct.productMap_apply_tmul F1 F2 a b⟩

/-- The `k`-algebra map `A ⊗_{R0} B → W` induced by compatible `k`-algebra maps. -/
private noncomputable def tensorAlg {k R0 A B W : Type*} [CommRing k] [CommRing R0] [CommRing A]
    [CommRing B] [CommRing W] [Algebra k R0] [Algebra R0 A] [Algebra R0 B] [Algebra k A]
    [Algebra k B] [Algebra k W] [IsScalarTower k R0 A] [IsScalarTower k R0 B]
    (f1 : A →ₐ[k] W) (f2 : B →ₐ[k] W)
    (h : ∀ x : R0, f1 (algebraMap R0 A x) = f2 (algebraMap R0 B x)) : A ⊗[R0] B →ₐ[k] W :=
  Classical.choose (exists_tensor_algHom f1 f2 h)

private theorem tensorAlg_tmul {k R0 A B W : Type*} [CommRing k] [CommRing R0] [CommRing A]
    [CommRing B] [CommRing W] [Algebra k R0] [Algebra R0 A] [Algebra R0 B] [Algebra k A]
    [Algebra k B] [Algebra k W] [IsScalarTower k R0 A] [IsScalarTower k R0 B]
    (f1 : A →ₐ[k] W) (f2 : B →ₐ[k] W)
    (h : ∀ x : R0, f1 (algebraMap R0 A x) = f2 (algebraMap R0 B x)) (a : A) (b : B) :
    tensorAlg f1 f2 h (a ⊗ₜ[R0] b) = f1 a * f2 b :=
  Classical.choose_spec (exists_tensor_algHom f1 f2 h) a b

section Twist

open AddMonoidAlgebra

variable {k : Type u} [Field k] {I J Q : Type u} [AddCommMonoid Q]
  (θ : (I →₀ ℕ) →+ Q) (ϑ : (I →₀ ℕ) →+ (J →₀ ℕ))
  {R : Type u} [CommRing R] [Algebra k R]
  [Algebra k[I →₀ ℕ] k[J →₀ ℕ]] [Algebra k[I →₀ ℕ] k[Q]]
  [IsScalarTower k k[I →₀ ℕ] k[J →₀ ℕ]] [IsScalarTower k k[I →₀ ℕ] k[Q]]
  [Algebra k[I →₀ ℕ] R] [IsScalarTower k k[I →₀ ℕ] R]
  [Algebra k[J →₀ ℕ] R] [IsScalarTower k k[J →₀ ℕ] R]

/-- The ring `(k[ℕ^J] ⊗_{k[ℕ^I]} k[Q]) ⊗_{k[ℕ^J]} R`. -/
private abbrev TwS : Type u := (k[J →₀ ℕ] ⊗[k[I →₀ ℕ]] k[Q]) ⊗[k[J →₀ ℕ]] R

/-- The monoid homomorphism `q ↦ (1 ⊗ χ^q) ⊗ χ(q)`. -/
private noncomputable def twistMon (χ : Multiplicative Q →* Rˣ) :
    Multiplicative Q →* TwS (k := k) (I := I) (J := J) (Q := Q) (R := R) where
  toFun q :=
    (Algebra.TensorProduct.includeRight (R := k[I →₀ ℕ]) (A := k[J →₀ ℕ])
        (single (Multiplicative.toAdd q) (1 : k))) ⊗ₜ[k[J →₀ ℕ]] (χ q : R)
  map_one' := by
    simp [AddMonoidAlgebra.one_def]
    rfl
  map_mul' a b := by
    simp only [toAdd_mul, ← single_mul_single, one_mul, map_mul, Units.val_mul]
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    simp [single_mul_single]

/-- The `k`-algebra map `k[Q] → TwS`, `χ^q ↦ (1 ⊗ χ^q) ⊗ χ(q)`. -/
private noncomputable def twistQ (χ : Multiplicative Q →* Rˣ) :
    k[Q] →ₐ[k] TwS (k := k) (I := I) (J := J) (Q := Q) (R := R) :=
  AddMonoidAlgebra.lift k _ Q (twistMon χ)

private theorem twistQ_single (χ : Multiplicative Q →* Rˣ) (q : Q) :
    twistQ (k := k) (I := I) (J := J) (R := R) χ (single q 1) =
      (Algebra.TensorProduct.includeRight (R := k[I →₀ ℕ]) (A := k[J →₀ ℕ])
        (single q (1 : k))) ⊗ₜ[k[J →₀ ℕ]] (χ (Multiplicative.ofAdd q) : R) := by
  rw [twistQ, AddMonoidAlgebra.lift_single]
  simp [twistMon]

private theorem algebraMap_single_theta
    (hθ : algebraMap k[I →₀ ℕ] k[Q] = AddMonoidAlgebra.mapDomainRingHom k θ) (p : I →₀ ℕ) :
    algebraMap k[I →₀ ℕ] k[Q] (single p (1 : k)) = single (θ p) (1 : k) := by
  rw [hθ]
  simp [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]

private theorem algebraMap_single_theta'
    (hϑ : algebraMap k[I →₀ ℕ] k[J →₀ ℕ] = AddMonoidAlgebra.mapDomainRingHom k ϑ) (p : I →₀ ℕ) :
    algebraMap k[I →₀ ℕ] k[J →₀ ℕ] (single p (1 : k)) = single (ϑ p) (1 : k) := by
  rw [hϑ]
  simp [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]

private theorem twistQ_algebraMap (χ : Multiplicative Q →* Rˣ)
    (hKR : ∀ p : I →₀ ℕ, algebraMap k[I →₀ ℕ] R (single p (1 : k)) =
      (χ (Multiplicative.ofAdd (θ p)) : R) * algebraMap k[J →₀ ℕ] R (single (ϑ p) (1 : k)))
    (hϑ : algebraMap k[I →₀ ℕ] k[J →₀ ℕ] = AddMonoidAlgebra.mapDomainRingHom k ϑ)
    (hθ : algebraMap k[I →₀ ℕ] k[Q] = AddMonoidAlgebra.mapDomainRingHom k θ)
    (x : k[I →₀ ℕ]) :
    twistQ (k := k) (I := I) (J := J) (R := R) χ (algebraMap k[I →₀ ℕ] k[Q] x) =
      (Algebra.TensorProduct.includeRight (R := k[J →₀ ℕ])
        (A := k[J →₀ ℕ] ⊗[k[I →₀ ℕ]] k[Q]) (B := R)) (algebraMap k[I →₀ ℕ] R x) := by
  have key : (twistQ (k := k) (I := I) (J := J) (R := R) χ).comp
      (IsScalarTower.toAlgHom k k[I →₀ ℕ] k[Q]) =
      ((Algebra.TensorProduct.includeRight (R := k[J →₀ ℕ])
        (A := k[J →₀ ℕ] ⊗[k[I →₀ ℕ]] k[Q]) (B := R)).restrictScalars k).comp
        (IsScalarTower.toAlgHom k k[I →₀ ℕ] R) := by
    refine AddMonoidAlgebra.algHom_ext (fun p => ?_) (Subsingleton.elim _ _)
    show twistQ (k := k) (I := I) (J := J) (R := R) χ (algebraMap k[I →₀ ℕ] k[Q] (single p 1)) =
      (Algebra.TensorProduct.includeRight (R := k[J →₀ ℕ])
        (A := k[J →₀ ℕ] ⊗[k[I →₀ ℕ]] k[Q]) (B := R)) (algebraMap k[I →₀ ℕ] R (single p 1))
    have h1 : (Algebra.TensorProduct.includeRight (R := k[I →₀ ℕ]) (A := k[J →₀ ℕ])
        (single (θ p) (1 : k) : k[Q])) =
        algebraMap k[J →₀ ℕ] (k[J →₀ ℕ] ⊗[k[I →₀ ℕ]] k[Q]) (single (ϑ p) (1 : k)) := by
      rw [Algebra.TensorProduct.includeRight_apply, ← algebraMap_single_theta θ hθ,
        ← Algebra.TensorProduct.tmul_one_eq_one_tmul, algebraMap_single_theta' ϑ hϑ]
      simp [Algebra.TensorProduct.algebraMap_apply]
    rw [algebraMap_single_theta θ hθ, twistQ_single, hKR p, map_mul, h1,
      Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, Algebra.smul_def]
    rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_comm]
  exact congrArg (fun f => f x) key

/-- Two `k`-algebra homomorphisms out of `W ⊗_{k[ℕ^I]} k[Q]` agree if they agree on `w ⊗ 1` and on
`1 ⊗ χ^q`. -/
private theorem algHom_ext_tensor_Q {W C : Type*} [CommRing W] [Algebra k W] [Algebra k[I →₀ ℕ] W]
    [IsScalarTower k k[I →₀ ℕ] W] [CommRing C] [Algebra k C]
    {f g : W ⊗[k[I →₀ ℕ]] k[Q] →ₐ[k] C}
    (h1 : ∀ w, f (w ⊗ₜ[k[I →₀ ℕ]] 1) = g (w ⊗ₜ[k[I →₀ ℕ]] 1))
    (h2 : ∀ q : Q, f (1 ⊗ₜ[k[I →₀ ℕ]] single q (1 : k)) = g (1 ⊗ₜ[k[I →₀ ℕ]] single q (1 : k))) :
    f = g := by
  apply AlgHom.toRingHom_injective
  apply tensor_ringHom_ext h1
  intro b
  induction b using AddMonoidAlgebra.induction_on with
  | of m => exact h2 m
  | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
  | smul r x hx =>
    have : (1 : W) ⊗ₜ[k[I →₀ ℕ]] (r • x) = r • ((1 : W) ⊗ₜ[k[I →₀ ℕ]] x) := by
      rw [TensorProduct.tmul_smul]
    change f (1 ⊗ₜ (r • x)) = g (1 ⊗ₜ (r • x))
    rw [this, map_smul, map_smul]
    exact congrArg (r • ·) hx

/-- The twisting map `R ⊗_{k[ℕ^I]} k[Q] → TwS`, `r ⊗ χ^q ↦ (1 ⊗ χ^q) ⊗ r χ(q)`. -/
private noncomputable def twistPsi (χ : Multiplicative Q →* Rˣ)
    (hKR : ∀ p : I →₀ ℕ, algebraMap k[I →₀ ℕ] R (single p (1 : k)) =
      (χ (Multiplicative.ofAdd (θ p)) : R) * algebraMap k[J →₀ ℕ] R (single (ϑ p) (1 : k)))
    (hϑ : algebraMap k[I →₀ ℕ] k[J →₀ ℕ] = AddMonoidAlgebra.mapDomainRingHom k ϑ)
    (hθ : algebraMap k[I →₀ ℕ] k[Q] = AddMonoidAlgebra.mapDomainRingHom k θ) :
    R ⊗[k[I →₀ ℕ]] k[Q] →ₐ[k] TwS (k := k) (I := I) (J := J) (Q := Q) (R := R) :=
  tensorAlg (R0 := k[I →₀ ℕ])
    ((Algebra.TensorProduct.includeRight (R := k[J →₀ ℕ])
      (A := k[J →₀ ℕ] ⊗[k[I →₀ ℕ]] k[Q]) (B := R)).restrictScalars k)
    (twistQ (k := k) (I := I) (J := J) (R := R) χ)
    (fun x => (twistQ_algebraMap θ ϑ χ hKR hϑ hθ x).symm)

private theorem twistPsi_tmul (χ : Multiplicative Q →* Rˣ) hKR hϑ hθ (r : R) (q : k[Q]) :
    twistPsi θ ϑ χ hKR hϑ hθ (r ⊗ₜ[k[I →₀ ℕ]] q) =
      Algebra.TensorProduct.includeRight (R := k[J →₀ ℕ])
        (A := k[J →₀ ℕ] ⊗[k[I →₀ ℕ]] k[Q]) (B := R) r *
      twistQ (k := k) (I := I) (J := J) (R := R) χ q :=
  tensorAlg_tmul _ _ _ r q

/-- The monoid homomorphism `q ↦ χ(q)⁻¹ ⊗ χ^q`. -/
private noncomputable def untwistMon (χ : Multiplicative Q →* Rˣ) :
    Multiplicative Q →* R ⊗[k[I →₀ ℕ]] k[Q] where
  toFun q := ((χ q)⁻¹ : Rˣ).val ⊗ₜ[k[I →₀ ℕ]] (single (Multiplicative.toAdd q) (1 : k) : k[Q])
  map_one' := by
    simp [AddMonoidAlgebra.one_def]
    rfl
  map_mul' a b := by
    simp [Algebra.TensorProduct.tmul_mul_tmul, single_mul_single, mul_comm]

/-- The `k`-algebra map `k[Q] → T`, `χ^q ↦ χ(q)⁻¹ ⊗ χ^q`. -/
private noncomputable def untwistQ (χ : Multiplicative Q →* Rˣ) :
    k[Q] →ₐ[k] R ⊗[k[I →₀ ℕ]] k[Q] :=
  AddMonoidAlgebra.lift k _ Q (untwistMon (k := k) (I := I) (R := R) χ)

private theorem untwistQ_single (χ : Multiplicative Q →* Rˣ) (q : Q) :
    untwistQ (k := k) (I := I) (R := R) χ (single q 1) =
      ((χ (Multiplicative.ofAdd q))⁻¹ : Rˣ).val ⊗ₜ[k[I →₀ ℕ]] (single q (1 : k) : k[Q]) := by
  rw [untwistQ, AddMonoidAlgebra.lift_single]
  simp [untwistMon]

/-- The `k`-algebra map `k[ℕ^J] → T`, `s ↦ s(v) ⊗ 1`. -/
private noncomputable def untwistS : k[J →₀ ℕ] →ₐ[k] R ⊗[k[I →₀ ℕ]] k[Q] :=
  (Algebra.TensorProduct.includeLeft (R := k[I →₀ ℕ]) (S := k) (A := R) (B := k[Q])).comp
    (IsScalarTower.toAlgHom k k[J →₀ ℕ] R)

private theorem untwist_compat (χ : Multiplicative Q →* Rˣ)
    (hKR : ∀ p : I →₀ ℕ, algebraMap k[I →₀ ℕ] R (single p (1 : k)) =
      (χ (Multiplicative.ofAdd (θ p)) : R) * algebraMap k[J →₀ ℕ] R (single (ϑ p) (1 : k)))
    (hϑ : algebraMap k[I →₀ ℕ] k[J →₀ ℕ] = AddMonoidAlgebra.mapDomainRingHom k ϑ)
    (hθ : algebraMap k[I →₀ ℕ] k[Q] = AddMonoidAlgebra.mapDomainRingHom k θ)
    (x : k[I →₀ ℕ]) :
    untwistS (k := k) (I := I) (J := J) (Q := Q) (R := R) (algebraMap k[I →₀ ℕ] k[J →₀ ℕ] x) =
      untwistQ (k := k) (I := I) (R := R) χ (algebraMap k[I →₀ ℕ] k[Q] x) := by
  have key : (untwistS (k := k) (I := I) (J := J) (Q := Q) (R := R)).comp
      (IsScalarTower.toAlgHom k k[I →₀ ℕ] k[J →₀ ℕ]) =
      (untwistQ (k := k) (I := I) (R := R) χ).comp (IsScalarTower.toAlgHom k k[I →₀ ℕ] k[Q]) := by
    refine AddMonoidAlgebra.algHom_ext (fun p => ?_) (Subsingleton.elim _ _)
    show untwistS (k := k) (I := I) (J := J) (Q := Q) (R := R)
        (algebraMap k[I →₀ ℕ] k[J →₀ ℕ] (single p 1)) =
      untwistQ (k := k) (I := I) (R := R) χ (algebraMap k[I →₀ ℕ] k[Q] (single p 1))
    rw [algebraMap_single_theta' ϑ hϑ, algebraMap_single_theta θ hθ, untwistQ_single]
    have h1 : (algebraMap k[J →₀ ℕ] R (single (ϑ p) (1 : k))) =
        ((χ (Multiplicative.ofAdd (θ p)))⁻¹ : Rˣ).val * algebraMap k[I →₀ ℕ] R (single p (1 : k)) := by
      rw [hKR p, ← mul_assoc, Units.inv_mul, one_mul]
    have h2 : untwistS (k := k) (I := I) (J := J) (Q := Q) (R := R) (single (ϑ p) (1 : k)) =
        (algebraMap k[J →₀ ℕ] R (single (ϑ p) (1 : k))) ⊗ₜ[k[I →₀ ℕ]] (1 : k[Q]) := rfl
    rw [h2, h1]
    calc (((χ (Multiplicative.ofAdd (θ p)))⁻¹ : Rˣ).val *
          algebraMap k[I →₀ ℕ] R (single p (1 : k))) ⊗ₜ[k[I →₀ ℕ]] (1 : k[Q])
        = (((χ (Multiplicative.ofAdd (θ p)))⁻¹ : Rˣ).val ⊗ₜ[k[I →₀ ℕ]] (1 : k[Q])) *
          (algebraMap k[I →₀ ℕ] R (single p (1 : k)) ⊗ₜ[k[I →₀ ℕ]] (1 : k[Q])) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      _ = (((χ (Multiplicative.ofAdd (θ p)))⁻¹ : Rˣ).val ⊗ₜ[k[I →₀ ℕ]] (1 : k[Q])) *
          ((1 : R) ⊗ₜ[k[I →₀ ℕ]] (single (θ p) (1 : k) : k[Q])) := by
          rw [Algebra.TensorProduct.tmul_one_eq_one_tmul, algebraMap_single_theta θ hθ]
      _ = ((χ (Multiplicative.ofAdd (θ p)))⁻¹ : Rˣ).val ⊗ₜ[k[I →₀ ℕ]]
          (single (θ p) (1 : k) : k[Q]) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  exact congrArg (fun f => f x) key

/-- The map `A0 → T`, `s ⊗ χ^q ↦ s(v) χ(q)⁻¹ ⊗ χ^q`. -/
private noncomputable def untwistA (χ : Multiplicative Q →* Rˣ)
    (hKR : ∀ p : I →₀ ℕ, algebraMap k[I →₀ ℕ] R (single p (1 : k)) =
      (χ (Multiplicative.ofAdd (θ p)) : R) * algebraMap k[J →₀ ℕ] R (single (ϑ p) (1 : k)))
    (hϑ : algebraMap k[I →₀ ℕ] k[J →₀ ℕ] = AddMonoidAlgebra.mapDomainRingHom k ϑ)
    (hθ : algebraMap k[I →₀ ℕ] k[Q] = AddMonoidAlgebra.mapDomainRingHom k θ) :
    (k[J →₀ ℕ] ⊗[k[I →₀ ℕ]] k[Q]) →ₐ[k] R ⊗[k[I →₀ ℕ]] k[Q] :=
  tensorAlg (R0 := k[I →₀ ℕ]) (untwistS (k := k) (I := I) (J := J) (Q := Q) (R := R))
    (untwistQ (k := k) (I := I) (R := R) χ) (untwist_compat θ ϑ χ hKR hϑ hθ)

/-- The inverse twisting map `TwS → T`. -/
private noncomputable def twistPhi (χ : Multiplicative Q →* Rˣ)
    (hKR : ∀ p : I →₀ ℕ, algebraMap k[I →₀ ℕ] R (single p (1 : k)) =
      (χ (Multiplicative.ofAdd (θ p)) : R) * algebraMap k[J →₀ ℕ] R (single (ϑ p) (1 : k)))
    (hϑ : algebraMap k[I →₀ ℕ] k[J →₀ ℕ] = AddMonoidAlgebra.mapDomainRingHom k ϑ)
    (hθ : algebraMap k[I →₀ ℕ] k[Q] = AddMonoidAlgebra.mapDomainRingHom k θ) :
    TwS (k := k) (I := I) (J := J) (Q := Q) (R := R) →ₐ[k] R ⊗[k[I →₀ ℕ]] k[Q] :=
  tensorAlg (R0 := k[J →₀ ℕ]) (untwistA θ ϑ χ hKR hϑ hθ)
    (Algebra.TensorProduct.includeLeft (R := k[I →₀ ℕ]) (S := k) (A := R) (B := k[Q]))
    (fun s => by
      have h1 : algebraMap k[J →₀ ℕ] (k[J →₀ ℕ] ⊗[k[I →₀ ℕ]] k[Q]) s =
          s ⊗ₜ[k[I →₀ ℕ]] (1 : k[Q]) := by
        simp [Algebra.TensorProduct.algebraMap_apply]
      rw [h1]
      unfold untwistA
      rw [tensorAlg_tmul, map_one, mul_one]
      rfl)

private theorem untwistA_tmul (χ : Multiplicative Q →* Rˣ) hKR hϑ hθ (s : k[J →₀ ℕ]) (q : k[Q]) :
    untwistA θ ϑ χ hKR hϑ hθ (s ⊗ₜ[k[I →₀ ℕ]] q) =
      untwistS (k := k) (I := I) (J := J) (Q := Q) (R := R) s *
        untwistQ (k := k) (I := I) (R := R) χ q :=
  tensorAlg_tmul _ _ _ s q

private theorem twistPhi_tmul (χ : Multiplicative Q →* Rˣ) hKR hϑ hθ (a : k[J →₀ ℕ] ⊗[k[I →₀ ℕ]] k[Q])
    (r : R) :
    twistPhi θ ϑ χ hKR hϑ hθ (a ⊗ₜ[k[J →₀ ℕ]] r) =
      untwistA θ ϑ χ hKR hϑ hθ a * (r ⊗ₜ[k[I →₀ ℕ]] (1 : k[Q])) :=
  tensorAlg_tmul _ _ _ a r

/-- Two `k`-algebra homomorphisms out of `TwS` agree if they agree on the generators. -/
private theorem algHom_ext_TwS {C : Type*} [CommRing C] [Algebra k C]
    {f g : TwS (k := k) (I := I) (J := J) (Q := Q) (R := R) →ₐ[k] C}
    (h1 : ∀ s : k[J →₀ ℕ], f ((s ⊗ₜ[k[I →₀ ℕ]] (1 : k[Q])) ⊗ₜ[k[J →₀ ℕ]] (1 : R)) =
      g ((s ⊗ₜ[k[I →₀ ℕ]] (1 : k[Q])) ⊗ₜ[k[J →₀ ℕ]] (1 : R)))
    (h2 : ∀ q : Q, f (((1 : k[J →₀ ℕ]) ⊗ₜ[k[I →₀ ℕ]] (single q (1 : k) : k[Q])) ⊗ₜ[k[J →₀ ℕ]]
        (1 : R)) =
      g (((1 : k[J →₀ ℕ]) ⊗ₜ[k[I →₀ ℕ]] (single q (1 : k) : k[Q])) ⊗ₜ[k[J →₀ ℕ]] (1 : R)))
    (h3 : ∀ r : R, f ((1 : k[J →₀ ℕ] ⊗[k[I →₀ ℕ]] k[Q]) ⊗ₜ[k[J →₀ ℕ]] r) =
      g ((1 : k[J →₀ ℕ] ⊗[k[I →₀ ℕ]] k[Q]) ⊗ₜ[k[J →₀ ℕ]] r)) :
    f = g := by
  apply AlgHom.toRingHom_injective
  apply tensor_ringHom_ext (R := k[J →₀ ℕ])
  · intro a
    have := algHom_ext_tensor_Q (k := k) (I := I) (Q := Q)
      (f := f.comp (Algebra.TensorProduct.includeLeft (R := k[J →₀ ℕ]) (S := k)
        (A := k[J →₀ ℕ] ⊗[k[I →₀ ℕ]] k[Q]) (B := R)))
      (g := g.comp (Algebra.TensorProduct.includeLeft (R := k[J →₀ ℕ]) (S := k)
        (A := k[J →₀ ℕ] ⊗[k[I →₀ ℕ]] k[Q]) (B := R)))
      h1 h2
    exact congrArg (fun F => F a) this
  · exact h3

private theorem untwistS_apply (s : k[J →₀ ℕ]) :
    untwistS (k := k) (I := I) (J := J) (Q := Q) (R := R) s =
      (algebraMap k[J →₀ ℕ] R s) ⊗ₜ[k[I →₀ ℕ]] (1 : k[Q]) := rfl

private theorem twist_one_tmul_one (s : k[J →₀ ℕ]) :
    ((s ⊗ₜ[k[I →₀ ℕ]] (1 : k[Q])) ⊗ₜ[k[J →₀ ℕ]] (1 : R)) =
      (1 : k[J →₀ ℕ] ⊗[k[I →₀ ℕ]] k[Q]) ⊗ₜ[k[J →₀ ℕ]] (algebraMap k[J →₀ ℕ] R s) := by
  rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul]
  simp [Algebra.TensorProduct.algebraMap_apply]

section Inverse

variable (χ : Multiplicative Q →* Rˣ)
    (hKR : ∀ p : I →₀ ℕ, algebraMap k[I →₀ ℕ] R (single p (1 : k)) =
      (χ (Multiplicative.ofAdd (θ p)) : R) * algebraMap k[J →₀ ℕ] R (single (ϑ p) (1 : k)))
    (hϑ : algebraMap k[I →₀ ℕ] k[J →₀ ℕ] = AddMonoidAlgebra.mapDomainRingHom k ϑ)
    (hθ : algebraMap k[I →₀ ℕ] k[Q] = AddMonoidAlgebra.mapDomainRingHom k θ)

/-- The twist is a left inverse. -/
private theorem twistPsi_comp_twistPhi :
    (twistPsi θ ϑ χ hKR hϑ hθ).comp (twistPhi θ ϑ χ hKR hϑ hθ) =
      AlgHom.id k (TwS (k := k) (I := I) (J := J) (Q := Q) (R := R)) := by
  refine algHom_ext_TwS (k := k) (I := I) (J := J) (Q := Q) (R := R) ?_ ?_ ?_
  · intro s
    rw [AlgHom.comp_apply, twistPhi_tmul, untwistA_tmul, AlgHom.id_apply, twist_one_tmul_one,
      untwistS_apply, map_one, mul_one, ← Algebra.TensorProduct.one_def, mul_one,
      twistPsi_tmul, map_one, mul_one]
    rfl
  · intro q
    rw [AlgHom.comp_apply, twistPhi_tmul, untwistA_tmul, AlgHom.id_apply]
    rw [← Algebra.TensorProduct.one_def, mul_one]
    have : (untwistS (k := k) (I := I) (J := J) (Q := Q) (R := R)) 1 = 1 := map_one _
    rw [this, one_mul, untwistQ_single, twistPsi_tmul, twistQ_single,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [Units.inv_mul]
    rfl
  · intro r
    rw [AlgHom.comp_apply, twistPhi_tmul, AlgHom.id_apply, map_one, one_mul, twistPsi_tmul,
      map_one, mul_one]
    rfl

private theorem twistPhi_comp_twistPsi :
    (twistPhi θ ϑ χ hKR hϑ hθ).comp (twistPsi θ ϑ χ hKR hϑ hθ) =
      AlgHom.id k (R ⊗[k[I →₀ ℕ]] k[Q]) := by
  refine algHom_ext_tensor_Q (k := k) (I := I) (Q := Q) (W := R) ?_ ?_
  · intro r
    rw [AlgHom.comp_apply, twistPsi_tmul, map_one, mul_one, AlgHom.id_apply,
      Algebra.TensorProduct.includeRight_apply, twistPhi_tmul, map_one, one_mul]
  · intro q
    rw [AlgHom.comp_apply, twistPsi_tmul, map_one, one_mul, twistQ_single, AlgHom.id_apply,
      Algebra.TensorProduct.includeRight_apply, twistPhi_tmul, untwistA_tmul]
    have : (untwistS (k := k) (I := I) (J := J) (Q := Q) (R := R)) 1 = 1 := map_one _
    rw [this, one_mul, untwistQ_single, Algebra.TensorProduct.tmul_mul_tmul, mul_one, Units.inv_mul]

/-- The twisting isomorphism `R ⊗_{k[ℕ^I]} k[Q] ≃ (k[ℕ^J] ⊗_{k[ℕ^I]} k[Q]) ⊗_{k[ℕ^J]} R`. -/
private noncomputable def twistEquiv :
    R ⊗[k[I →₀ ℕ]] k[Q] ≃ₐ[k] TwS (k := k) (I := I) (J := J) (Q := Q) (R := R) :=
  AlgEquiv.ofAlgHom (twistPsi θ ϑ χ hKR hϑ hθ) (twistPhi θ ϑ χ hKR hϑ hθ)
    (twistPsi_comp_twistPhi θ ϑ χ hKR hϑ hθ) (twistPhi_comp_twistPsi θ ϑ χ hKR hϑ hθ)

private theorem twistEquiv_tmul_one (r : R) :
    twistEquiv θ ϑ χ hKR hϑ hθ (r ⊗ₜ[k[I →₀ ℕ]] (1 : k[Q])) =
      (1 : k[J →₀ ℕ] ⊗[k[I →₀ ℕ]] k[Q]) ⊗ₜ[k[J →₀ ℕ]] r := by
  show twistPsi θ ϑ χ hKR hϑ hθ (r ⊗ₜ[k[I →₀ ℕ]] (1 : k[Q])) = _
  rw [twistPsi_tmul, map_one, mul_one, Algebra.TensorProduct.includeRight_apply]

private theorem twistEquiv_one_tmul_single (q : Q) :
    twistEquiv θ ϑ χ hKR hϑ hθ ((1 : R) ⊗ₜ[k[I →₀ ℕ]] (single q (1 : k) : k[Q])) =
      (((1 : k[J →₀ ℕ]) ⊗ₜ[k[I →₀ ℕ]] (single q (1 : k) : k[Q])) ⊗ₜ[k[J →₀ ℕ]]
        (χ (Multiplicative.ofAdd q) : R)) := by
  show twistPsi θ ϑ χ hKR hϑ hθ ((1 : R) ⊗ₜ[k[I →₀ ℕ]] (single q (1 : k) : k[Q])) = _
  rw [twistPsi_tmul, map_one, one_mul, twistQ_single, Algebra.TensorProduct.includeRight_apply]

private theorem twistEquiv_symm_algebraMap_one (s : k[J →₀ ℕ]) :
    (twistEquiv θ ϑ χ hKR hϑ hθ).symm ((s ⊗ₜ[k[I →₀ ℕ]] (1 : k[Q])) ⊗ₜ[k[J →₀ ℕ]] (1 : R)) =
      (algebraMap k[J →₀ ℕ] R s) ⊗ₜ[k[I →₀ ℕ]] (1 : k[Q]) := by
  show twistPhi θ ϑ χ hKR hϑ hθ _ = _
  rw [twistPhi_tmul, untwistA_tmul, map_one, mul_one, ← Algebra.TensorProduct.one_def, mul_one,
    untwistS_apply]

end Inverse

end Twist

/-! ### Global sections of the models -/

section DL

variable {R0 R1 R2 : Type u} [CommRing R0] [CommRing R1] [CommRing R2] [Algebra R0 R1]
  [Algebra R0 R2] (σ : Type u)

/-- The fibre product `Spec R1 ×_{Spec R0} Spec R2`. -/
private noncomputable abbrev pullbackSpec (R0 R1 R2 : Type u) [CommRing R0] [CommRing R1] [CommRing R2]
    [Algebra R0 R1] [Algebra R0 R2] : Scheme.{u} :=
  pullback (Spec.map (CommRingCat.ofHom (algebraMap R0 R1)))
    (Spec.map (CommRingCat.ofHom (algebraMap R0 R2)))

/-- The scheme isomorphism `𝔸(σ; Spec R1 ×_{Spec R0} Spec R2) ≅ Spec (R1 ⊗ R2)[σ]`. -/
private noncomputable def affineSpacePBIso :
    𝔸(σ; pullbackSpec R0 R1 R2) ≅ Spec (CommRingCat.of (MvPolynomial σ (R1 ⊗[R0] R2))) where
  hom := AffineSpace.map σ (pullbackSpecIso R0 R1 R2).hom ≫
    (AffineSpace.SpecIso σ (CommRingCat.of (R1 ⊗[R0] R2))).hom
  inv := (AffineSpace.SpecIso σ (CommRingCat.of (R1 ⊗[R0] R2))).inv ≫
    AffineSpace.map σ (pullbackSpecIso R0 R1 R2).inv
  hom_inv_id := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← AffineSpace.map_comp, Iso.hom_inv_id,
      AffineSpace.map_id]
  inv_hom_id := by
    rw [Category.assoc, ← AffineSpace.map_comp_assoc, Iso.inv_hom_id, AffineSpace.map_id,
      Category.id_comp, Iso.inv_hom_id]

private theorem affineSpacePBIso_hom_comp {Z : Scheme.{u}}
    (m : Spec (CommRingCat.of (R1 ⊗[R0] R2)) ⟶ Z) :
    (affineSpacePBIso (R0 := R0) (R1 := R1) (R2 := R2) σ).hom ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : R1 ⊗[R0] R2 →+* _)) ≫ m =
    (𝔸(σ; pullbackSpec R0 R1 R2) ↘ pullbackSpec R0 R1 R2) ≫ (pullbackSpecIso R0 R1 R2).hom ≫ m := by
  have h1 : (AffineSpace.SpecIso σ (CommRingCat.of (R1 ⊗[R0] R2))).hom ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : R1 ⊗[R0] R2 →+* _)) =
      𝔸(σ; Spec (CommRingCat.of (R1 ⊗[R0] R2))) ↘ Spec (CommRingCat.of (R1 ⊗[R0] R2)) := by
    have := AffineSpace.SpecIso_inv_over (n := σ) (CommRingCat.of (R1 ⊗[R0] R2))
    exact (congrArg ((AffineSpace.SpecIso σ (CommRingCat.of (R1 ⊗[R0] R2))).hom ≫ ·)
      this.symm).trans (Iso.hom_inv_id_assoc _ _)
  calc _ = AffineSpace.map σ (pullbackSpecIso R0 R1 R2).hom ≫
        ((AffineSpace.SpecIso σ (CommRingCat.of (R1 ⊗[R0] R2))).hom ≫
          Spec.map (CommRingCat.ofHom (MvPolynomial.C : R1 ⊗[R0] R2 →+* _))) ≫ m := by
        simp only [affineSpacePBIso, Category.assoc]
    _ = AffineSpace.map σ (pullbackSpecIso R0 R1 R2).hom ≫
        (𝔸(σ; Spec (CommRingCat.of (R1 ⊗[R0] R2))) ↘ Spec (CommRingCat.of (R1 ⊗[R0] R2))) ≫
        m := by rw [h1]
    _ = _ := by rw [← Category.assoc, AffineSpace.map_over, Category.assoc]

private theorem affineSpacePBIso_inv_appTop_coord (j : σ) :
    (affineSpacePBIso (R0 := R0) (R1 := R1) (R2 := R2) σ).inv.appTop
      (AffineSpace.coord (pullbackSpec R0 R1 R2) j) =
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial σ (R1 ⊗[R0] R2)))).inv (MvPolynomial.X j) := by
  have h := AffineSpace.SpecIso_inv_appTop_coord (n := σ) (CommRingCat.of (R1 ⊗[R0] R2)) j
  have h2 := AffineSpace.map_appTop_coord (n := σ) (pullbackSpecIso R0 R1 R2).inv j
  show (Scheme.Hom.appTop ((AffineSpace.SpecIso σ (CommRingCat.of (R1 ⊗[R0] R2))).inv ≫
    AffineSpace.map σ (pullbackSpecIso R0 R1 R2).inv)) (AffineSpace.coord (pullbackSpec R0 R1 R2) j) = _
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, h2, h]

private theorem appTop_specMap_ΓSpecIso_inv {R S : CommRingCat.{u}} (g : R ⟶ S) (x : R) :
    (Spec.map g).appTop ((Scheme.ΓSpecIso R).inv x) = (Scheme.ΓSpecIso S).inv (g x) :=
  (RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_inv_naturality g)) x).symm

/-- The ring isomorphism `(R1 ⊗ R2)[σ] ≃ Γ(𝔸(σ; Spec R1 ×_{Spec R0} Spec R2), ⊤)`. -/
private noncomputable def affineSpacePBΓ :
    MvPolynomial σ (R1 ⊗[R0] R2) ≃+* Γ(𝔸(σ; pullbackSpec R0 R1 R2), ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial σ (R1 ⊗[R0] R2)))).symm ≪≫
    Scheme.Γ.mapIso (affineSpacePBIso (R0 := R0) (R1 := R1) (R2 := R2) σ).op
    ).commRingCatIsoToRingEquiv

private theorem affineSpacePBΓ_apply (x : MvPolynomial σ (R1 ⊗[R0] R2)) :
    affineSpacePBΓ (R0 := R0) (R1 := R1) (R2 := R2) σ x =
      (affineSpacePBIso (R0 := R0) (R1 := R1) (R2 := R2) σ).hom.appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial σ (R1 ⊗[R0] R2)))).inv x) := rfl

private instance isAffine_affineSpacePB : IsAffine 𝔸(σ; pullbackSpec R0 R1 R2) :=
  haveI := (affineSpacePBIso (R0 := R0) (R1 := R1) (R2 := R2) σ).isIso_hom
  IsAffine.of_isIso (affineSpacePBIso (R0 := R0) (R1 := R1) (R2 := R2) σ).hom

private theorem affineSpacePBΓ_C_left (r : R1) :
    affineSpacePBΓ (R0 := R0) (R1 := R1) (R2 := R2) σ (MvPolynomial.C (r ⊗ₜ[R0] 1)) =
      (((𝔸(σ; pullbackSpec R0 R1 R2) ↘ pullbackSpec R0 R1 R2) ≫ pullback.fst _ _).appTop)
        ((Scheme.ΓSpecIso (CommRingCat.of R1)).inv r) := by
  have hR : ((𝔸(σ; pullbackSpec R0 R1 R2) ↘ pullbackSpec R0 R1 R2) ≫ pullback.fst _ _) =
      (affineSpacePBIso (R0 := R0) (R1 := R1) (R2 := R2) σ).hom ≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.C : R1 ⊗[R0] R2 →+* _)) ≫
        Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) := by
    rw [affineSpacePBIso_hom_comp, pullbackSpecIso_hom_fst]
  rw [hR, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ← Spec.map_comp,
    appTop_specMap_ΓSpecIso_inv, affineSpacePBΓ_apply]
  rfl

private theorem affineSpacePBΓ_C_right (s : R2) :
    affineSpacePBΓ (R0 := R0) (R1 := R1) (R2 := R2) σ (MvPolynomial.C (1 ⊗ₜ[R0] s)) =
      (((𝔸(σ; pullbackSpec R0 R1 R2) ↘ pullbackSpec R0 R1 R2) ≫ pullback.snd _ _).appTop)
        ((Scheme.ΓSpecIso (CommRingCat.of R2)).inv s) := by
  have hR : ((𝔸(σ; pullbackSpec R0 R1 R2) ↘ pullbackSpec R0 R1 R2) ≫ pullback.snd _ _) =
      (affineSpacePBIso (R0 := R0) (R1 := R1) (R2 := R2) σ).hom ≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.C : R1 ⊗[R0] R2 →+* _)) ≫
        Spec.map (CommRingCat.ofHom
          ((Algebra.TensorProduct.includeRight : R2 →ₐ[R0] R1 ⊗[R0] R2) :
            R2 →+* R1 ⊗[R0] R2)) := by
    rw [affineSpacePBIso_hom_comp, pullbackSpecIso_hom_snd]
  rw [hR, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ← Spec.map_comp,
    appTop_specMap_ΓSpecIso_inv, affineSpacePBΓ_apply]
  rfl

private theorem affineSpacePBΓ_X (j : σ) :
    affineSpacePBΓ (R0 := R0) (R1 := R1) (R2 := R2) σ (MvPolynomial.X j) =
      AffineSpace.coord (pullbackSpec R0 R1 R2) j := by
  have h := affineSpacePBIso_inv_appTop_coord (R0 := R0) (R1 := R1) (R2 := R2) σ j
  have h2 : (affineSpacePBIso (R0 := R0) (R1 := R1) (R2 := R2) σ).hom.appTop
      ((affineSpacePBIso (R0 := R0) (R1 := R1) (R2 := R2) σ).inv.appTop
        (AffineSpace.coord (pullbackSpec R0 R1 R2) j)) = AffineSpace.coord (pullbackSpec R0 R1 R2) j := by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]
    rfl
  rw [affineSpacePBΓ_apply, ← h, h2]

end DL

/-! ### Base change of the polynomial ring -/

section KL

variable {S0 A0 R K N : Type*} [CommRing S0] [CommRing A0] [CommRing R] [CommRing K]
  [CommRing N] [Algebra A0 N] (σ : Type*)

private theorem rTensor_tmul_C [Algebra A0 K] (k : K) (n : N) :
    MvPolynomial.rTensorAlgEquiv (R := A0) (S := K) (N := N) (σ := σ)
      (k ⊗ₜ[A0] (MvPolynomial.C n)) = MvPolynomial.C (k ⊗ₜ[A0] n) := by
  classical
  ext d
  rw [MvPolynomial.coeff_rTensorAlgEquiv_tmul, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
  split_ifs <;> simp

private theorem rTensor_one_tmul_X [Algebra A0 K] (j : σ) :
    MvPolynomial.rTensorAlgEquiv (R := A0) (S := K) (N := N) (σ := σ)
      ((1 : K) ⊗ₜ[A0] (MvPolynomial.X j)) = MvPolynomial.X j := by
  classical
  ext d
  rw [MvPolynomial.coeff_rTensorAlgEquiv_tmul, MvPolynomial.coeff_X', MvPolynomial.coeff_X']
  split_ifs <;> simp [Algebra.TensorProduct.one_def]

variable [Algebra S0 A0] [Algebra S0 R] [Algebra S0 K] [Algebra A0 K] [IsScalarTower S0 A0 K]

/-- The comparison isomorphism `(A0 ⊗_{S0} R)[σ] ⊗_{A0} K ≃ (R ⊗_{S0} K)[σ]`. -/
private noncomputable def kBaseChange :
    MvPolynomial σ (A0 ⊗[S0] R) ⊗[A0] K ≃+* MvPolynomial σ (R ⊗[S0] K) :=
  ((Algebra.TensorProduct.comm A0 (MvPolynomial σ (A0 ⊗[S0] R)) K).toRingEquiv.trans
    (MvPolynomial.rTensorAlgEquiv (R := A0) (S := K) (N := A0 ⊗[S0] R) (σ := σ)).toRingEquiv).trans
    (MvPolynomial.mapEquiv σ
      ((Algebra.TensorProduct.cancelBaseChange S0 A0 K K R).toRingEquiv.trans
        (Algebra.TensorProduct.comm S0 K R).toRingEquiv))

private theorem kBaseChange_C (a : A0) (r : R) :
    kBaseChange (S0 := S0) (A0 := A0) (R := R) (K := K) σ
      (MvPolynomial.C (a ⊗ₜ[S0] r) ⊗ₜ[A0] (1 : K)) =
      MvPolynomial.C (r ⊗ₜ[S0] (algebraMap A0 K a)) := by
  simp [kBaseChange, rTensor_tmul_C]
  rw [← Algebra.algebraMap_eq_smul_one]

private theorem kBaseChange_X (j : σ) :
    kBaseChange (S0 := S0) (A0 := A0) (R := R) (K := K) σ
      (MvPolynomial.X j ⊗ₜ[A0] (1 : K)) = MvPolynomial.X j := by
  simp [kBaseChange, rTensor_one_tmul_X]

end KL

/-! ### The integral closure after base change -/

section AT

variable {A : Type*} [CommRing A] {D : Type*} [CommRing D] [Algebra A D]

private theorem exists_algEquiv_integralClosure_pi (a : A) [IsLocalization.Away a D]
    {C : Type*} [CommRing C] [Algebra A C]
    (hC : Function.Bijective (TensorProduct.toIntegralClosure A C D))
    {D' : Type*} [CommRing D'] [Algebra C D'] [IsLocalization.Away (algebraMap A C a) D']
    {ι : Type*} [Finite ι] (K : ι → Type*) [∀ i, CommRing (K i)] [∀ i, Algebra A (K i)]
    (E0 : integralClosure A D ≃ₐ[A] (∀ i, K i)) :
    ∃ ℰ : integralClosure C D' ≃ₐ[C] (∀ i, C ⊗[A] K i),
      ∀ c : C, ℰ (algebraMap C (integralClosure C D') c) = fun i => c ⊗ₜ[A] (1 : K i) := by
  classical
  haveI := Fintype.ofFinite ι
  let τ := AlgEquiv.ofBijective _ hC
  let σ1 : C ⊗[A] integralClosure A D ≃ₐ[C] C ⊗[A] (∀ i, K i) :=
    Algebra.TensorProduct.congr (AlgEquiv.refl) E0
  let σ2 : C ⊗[A] (∀ i, K i) ≃ₐ[C] (∀ i, C ⊗[A] K i) :=
    Algebra.TensorProduct.piRight A C C K
  let e3 : C ⊗[A] D ≃ₐ[C] D' :=
    IsLocalization.algEquiv (Submonoid.powers (algebraMap A C a)) _ _
  let σ3 : integralClosure C (C ⊗[A] D) ≃ₐ[C] integralClosure C D' := e3.mapIntegralClosure
  refine ⟨σ3.symm.trans (τ.symm.trans (σ1.trans σ2)), fun c => ?_⟩
  rw [AlgEquiv.commutes]
  funext i
  simp [Algebra.TensorProduct.algebraMap_apply]

private theorem toIntegralClosure_bijective_mvPolynomial_tensor_smooth {S0 R' : Type*} [CommRing S0]
    [Algebra S0 A] [CommRing R'] [Algebra S0 R'] [Algebra.Smooth S0 R'] (σ : Type*)
    (B : Type*) [CommRing B] [Algebra A B] :
    Function.Bijective (TensorProduct.toIntegralClosure A (MvPolynomial σ (A ⊗[S0] R')) B) := by
  haveI : Algebra.Smooth A (A ⊗[S0] R') := inferInstance
  exact TensorProduct.toIntegralClosure_bijective_of_tower
    (TensorProduct.toIntegralClosure_bijective_of_smooth)
    (TensorProduct.toIntegralClosure_mvPolynomial_bijective)

end AT

section Transport

/-- The integral closure does not depend on the base ring up to isomorphism of base rings. -/
private def integralClosureEquivOfRingEquiv {C C' D : Type*} [CommRing C] [CommRing C'] [CommRing D]
    [Algebra C D] [Algebra C' D] (α : C ≃+* C') (h : ∀ c, algebraMap C D c = algebraMap C' D (α c)) :
    integralClosure C D ≃+* integralClosure C' D where
  toFun x := ⟨x.1, by
    have := IsIntegral.map_of_comp_eq (α : C →+* C') (RingHom.id D)
      (RingHom.ext fun c => (h c).symm) ((mem_integralClosure_iff _ _).1 x.2)
    exact (mem_integralClosure_iff _ _).2 this⟩
  invFun x := ⟨x.1, by
    have := IsIntegral.map_of_comp_eq (α.symm : C' →+* C) (RingHom.id D)
      (RingHom.ext fun c => by
        simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply]
        rw [h]; simp) ((mem_integralClosure_iff _ _).1 x.2)
    exact (mem_integralClosure_iff _ _).2 this⟩
  left_inv x := rfl
  right_inv x := rfl
  map_mul' x y := rfl
  map_add' x y := rfl

end Transport

section ASM

variable {A : Type*} [CommRing A] {D : Type*} [CommRing D] [Algebra A D]

private theorem exists_ringEquiv_integralClosure_pi (a : A) [IsLocalization.Away a D]
    {C : Type*} [CommRing C] [Algebra A C]
    (hC : Function.Bijective (TensorProduct.toIntegralClosure A C D))
    {Γy : Type*} [CommRing Γy] (αC : C ≃+* Γy)
    {D' : Type*} [CommRing D'] [Algebra Γy D'] (s : Γy) [IsLocalization.Away s D']
    (hs : αC (algebraMap A C a) = s)
    {ι : Type*} [Finite ι] (K : ι → Type*) [∀ i, CommRing (K i)] [∀ i, Algebra A (K i)]
    (E0 : integralClosure A D ≃ₐ[A] (∀ i, K i))
    {Γz : ι → Type*} [∀ i, CommRing (Γz i)] (β : ∀ i, C ⊗[A] K i ≃+* Γz i) :
    ∃ ℰ : integralClosure Γy D' ≃+* (∀ i, Γz i),
      ∀ (y : Γy) (i : ι), ℰ (algebraMap Γy (integralClosure Γy D') y) i =
        β i ((αC.symm y) ⊗ₜ[A] (1 : K i)) := by
  letI : Algebra C D' := ((algebraMap Γy D').comp (αC : C →+* Γy)).toAlgebra
  haveI : IsLocalization.Away (algebraMap A C a) D' := by
    refine IsLocalization.of_ringEquiv_left (R := C) (S := Γy) (K := D') αC
      (M₁ := Submonoid.powers s) (M₂ := Submonoid.powers (algebraMap A C a)) ?_ (fun x => rfl)
    rw [Submonoid.map_powers]
    exact congrArg Submonoid.powers hs
  obtain ⟨ℰ0, hℰ0⟩ := exists_algEquiv_integralClosure_pi (D' := D') a hC K E0
  let T : integralClosure Γy D' ≃+* integralClosure C D' :=
    integralClosureEquivOfRingEquiv αC.symm (fun y => by
      simp [RingHom.algebraMap_toAlgebra])
  refine ⟨T.trans (ℰ0.toRingEquiv.trans (RingEquiv.piCongrRight β)), fun y i => ?_⟩
  have h1 : T (algebraMap Γy (integralClosure Γy D') y) =
      algebraMap C (integralClosure C D') (αC.symm y) :=
    Subtype.ext (by
      show algebraMap Γy D' y = algebraMap C D' (αC.symm y)
      simp [RingHom.algebraMap_toAlgebra])
  simp only [RingEquiv.trans_apply, h1]
  show β i ((ℰ0 (algebraMap C (integralClosure C D') (αC.symm y))) i) = _
  rw [hℰ0]

end ASM

/-! ### The family of copies -/

/-- `K` with the `A`-algebra structure given by `ψ i`. -/
private def KK {ι A K : Type*} [CommRing A] [CommRing K] (_ : ι → A →+* K) (_ : ι) : Type _ := K

private instance {ι A K : Type*} [CommRing A] [CommRing K] (ψ : ι → A →+* K) (i : ι) :
    CommRing (KK ψ i) := inferInstanceAs (CommRing K)

private instance {ι A K : Type*} [CommRing A] [CommRing K] (ψ : ι → A →+* K) (i : ι) :
    Algebra A (KK ψ i) := (ψ i).toAlgebra

private instance KK.algebraOfAlgebra {ι A K S : Type*} [CommRing A] [CommRing K] [CommRing S] [Algebra S K]
    (ψ : ι → A →+* K) (i : ι) : Algebra S (KK ψ i) := inferInstanceAs (Algebra S K)

end TzModelAux

end MMP

open MMP.TzModelAux in
set_option maxHeartbeats 4000000 in
/-- **The normalized model of a base change.** The normalization of `Y₀ → Y` is the disjoint union,
over the characters `κ` of the torsion subgroup `Γ_t`, of copies of
`𝔸(σ; V̂ ×_{𝔸^J} 𝔸_{Q''})`; the `κ`-th copy maps over `Spec R`, pulls `χ^q` back to
`χ(q) · χ^{ι(q)}` with the coefficient `κ̃(q)`, and fixes the coordinates `z_j`. -/
@[mmp "lem_tzn1_base_change_chart_model"]
public theorem MMP.exists_sigma_iso_normalization_of_saturatedPushout {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {I J : Type u} [Fintype J] {Q : Type u} [AddCommMonoid Q]
    [IsToricAddMonoid Q] (θ : (I →₀ ℕ) →+ Q)
    (hθ : Function.Injective
      (GrothendieckAddGroup.lift ((GrothendieckAddGroup.of (M := Q)).comp θ)))
    (ϑ : (I →₀ ℕ) →+ (J →₀ ℕ))
    (κ' : AddChar (AddCommGroup.torsion ((GrothendieckAddGroup (J →₀ ℕ) × GrothendieckAddGroup Q) ⧸
        ((GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp ϑ)).prod
          (-GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp θ))).range)) k →
      AddChar ((GrothendieckAddGroup (J →₀ ℕ) × GrothendieckAddGroup Q) ⧸
        ((GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp ϑ)).prod
          (-GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp θ))).range) k)
    (hκ' : ∀ κ (t : AddCommGroup.torsion _), κ' κ t = κ t)
    (hκ'_inl : ∀ κ (y : GrothendieckAddGroup (J →₀ ℕ)), κ' κ (QuotientAddGroup.mk (y, 0)) = 1)
    (R : Type u) [CommRing R] [Algebra k R] [Algebra.FiniteType k R] (v : J → R)
    (hv : AlgebraicGeometry.Smooth
      (Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (algebraMap k R) v) :
        CommRingCat.of (AddMonoidAlgebra k (J →₀ ℕ)) ⟶ CommRingCat.of R)))
    (ε : I → Rˣ) (χ : Multiplicative (GrothendieckAddGroup Q) →* Rˣ)
    (hχ : ∀ i, χ (Multiplicative.ofAdd (GrothendieckAddGroup.of (θ (Finsupp.single i 1)))) = ε i)
    (σ : Type u) :
    let φu : CommRingCat.of (AddMonoidAlgebra k (I →₀ ℕ)) ⟶ CommRingCat.of R :=
      CommRingCat.ofHom (MvPolynomial.eval₂Hom (algebraMap k R)
        fun i ↦ ↑(ε i) * ∏ j, v j ^ ϑ (Finsupp.single i 1) j)
    let φθ : CommRingCat.of (AddMonoidAlgebra k (I →₀ ℕ)) ⟶
        CommRingCat.of (AddMonoidAlgebra k Q) :=
      CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)
    let φv : CommRingCat.of (AddMonoidAlgebra k (J →₀ ℕ)) ⟶ CommRingCat.of R :=
      CommRingCat.ofHom (MvPolynomial.eval₂Hom (algebraMap k R) v)
    let φθ'' : CommRingCat.of (AddMonoidAlgebra k (J →₀ ℕ)) ⟶
        CommRingCat.of (AddMonoidAlgebra k (saturatedPushout θ ϑ).pt) :=
      CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k (saturatedPushout θ ϑ).inr.hom)
    let Y := 𝔸(σ; pullback (Spec.map φu) (Spec.map φθ))
    let Y'' := 𝔸(σ; pullback (Spec.map φv) (Spec.map φθ''))
    let pR : Y ⟶ Spec (.of R) := (𝔸(σ; _) ↘ _) ≫ pullback.fst (Spec.map φu) (Spec.map φθ)
    let pQ : Y ⟶ Spec (.of (AddMonoidAlgebra k Q)) :=
      (𝔸(σ; _) ↘ _) ≫ pullback.snd (Spec.map φu) (Spec.map φθ)
    let pR'' : Y'' ⟶ Spec (.of R) := (𝔸(σ; _) ↘ _) ≫ pullback.fst (Spec.map φv) (Spec.map φθ'')
    let pQ'' : Y'' ⟶ Spec (.of (AddMonoidAlgebra k (saturatedPushout θ ϑ).pt)) :=
      (𝔸(σ; _) ↘ _) ≫ pullback.snd (Spec.map φv) (Spec.map φθ'')
    let Y₀ := Y.basicOpen (pR.appTop ((Scheme.ΓSpecIso (.of R)).inv (∏ j, v j)))
    ∃ e : (∐ fun _ : AddChar (AddCommGroup.torsion
          ((GrothendieckAddGroup (J →₀ ℕ) × GrothendieckAddGroup Q) ⧸
            ((GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp ϑ)).prod
              (-GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp θ))).range)) k ↦ Y'') ≅
        Y₀.ι.normalization,
      ∀ κ, Sigma.ι (fun _ ↦ Y'') κ ≫ e.hom ≫ Y₀.ι.fromNormalization ≫ pR = pR'' ∧
        (∀ q : Q, (Sigma.ι (fun _ ↦ Y'') κ ≫ e.hom ≫ Y₀.ι.fromNormalization).appTop
            (pQ.appTop
              ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv (AddMonoidAlgebra.of' k Q q))) =
          pR''.appTop ((Scheme.ΓSpecIso (.of R)).inv
              ↑(χ (Multiplicative.ofAdd (GrothendieckAddGroup.of q)))) *
            pQ''.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (saturatedPushout θ ϑ).pt))).inv
              (AddMonoidAlgebra.single ((saturatedPushout θ ϑ).inl.hom q)
                (κ' κ (QuotientAddGroup.mk (0, GrothendieckAddGroup.of q)))))) ∧
        ∀ j : σ, (Sigma.ι (fun _ ↦ Y'') κ ≫ e.hom ≫ Y₀.ι.fromNormalization).appTop
            (AffineSpace.coord _ j) = AffineSpace.coord _ j := by
  classical
  intro φu φθ φv φθ'' Y Y'' pR pQ pR'' pQ'' Y₀
  letI algIS : Algebra k[I →₀ ℕ] k[J →₀ ℕ] := (AddMonoidAlgebra.mapDomainRingHom k ϑ).toAlgebra
  letI algIQ : Algebra k[I →₀ ℕ] k[Q] := (AddMonoidAlgebra.mapDomainRingHom k θ).toAlgebra
  letI algIR : Algebra k[I →₀ ℕ] R := φu.hom.toAlgebra
  letI algSR : Algebra k[J →₀ ℕ] R := φv.hom.toAlgebra
  letI algSK : Algebra k[J →₀ ℕ] k[(saturatedPushout θ ϑ).pt] :=
    (AddMonoidAlgebra.mapDomainRingHom k (saturatedPushout θ ϑ).inr.hom).toAlgebra
  have hϑA : algebraMap k[I →₀ ℕ] k[J →₀ ℕ] = AddMonoidAlgebra.mapDomainRingHom k ϑ := rfl
  have hθA : algebraMap k[I →₀ ℕ] k[Q] = AddMonoidAlgebra.mapDomainRingHom k θ := rfl
  haveI : IsScalarTower k k[I →₀ ℕ] k[J →₀ ℕ] :=
    IsScalarTower.of_algebraMap_eq fun c => (mapDomain_algebraMap ϑ c).symm
  haveI : IsScalarTower k k[I →₀ ℕ] k[Q] :=
    IsScalarTower.of_algebraMap_eq fun c => (mapDomain_algebraMap θ c).symm
  haveI : IsScalarTower k k[I →₀ ℕ] R :=
    IsScalarTower.of_algebraMap_eq fun c =>
      (eval₂Hom_algebraMap (fun i ↦ ↑(ε i) * ∏ j, v j ^ ϑ (Finsupp.single i 1) j) c).symm
  haveI : IsScalarTower k k[J →₀ ℕ] R :=
    IsScalarTower.of_algebraMap_eq fun c => (eval₂Hom_algebraMap v c).symm
  haveI : Algebra.Smooth k[J →₀ ℕ] R := by
    have := hv
    rw [HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Smooth)] at this
    exact this
  let χQ : Multiplicative Q →* Rˣ :=
    χ.comp (AddMonoidHom.toMultiplicative GrothendieckAddGroup.of)
  have hKR : ∀ p : I →₀ ℕ, algebraMap k[I →₀ ℕ] R (AddMonoidAlgebra.single p (1 : k)) =
      (χQ (Multiplicative.ofAdd (θ p)) : R) *
        algebraMap k[J →₀ ℕ] R (AddMonoidAlgebra.single (ϑ p) (1 : k)) := by
    intro p
    refine hKR_of_generators θ ϑ φu.hom φv.hom χQ (fun i => ?_) p
    have h1 : φu.hom (AddMonoidAlgebra.single (Finsupp.single i 1) (1 : k)) =
        ↑(ε i) * ∏ j, v j ^ ϑ (Finsupp.single i 1) j :=
      MvPolynomial.eval₂Hom_X' _ _ i
    have h2 : φv.hom (AddMonoidAlgebra.single (ϑ (Finsupp.single i 1)) (1 : k)) =
        ∏ j, v j ^ ϑ (Finsupp.single i 1) j := evalV_single v _
    rw [h1, h2]
    have : (χQ (Multiplicative.ofAdd (θ (Finsupp.single i 1))) : R) = ε i :=
      congrArg Units.val (hχ i)
    rw [this]
  obtain ⟨E0, hE0⟩ := exists_algEquiv_integralClosure_localizationAway θ ϑ hϑA hθA κ' hκ'
  haveI : AddMonoid.FG Q := inferInstance
  haveI : AddMonoid.FG (J →₀ ℕ) := AddCommMonoid.fg_of_wellQuasiOrderedLE
  haveI : AddGroup.FG (GamG θ ϑ) := inferInstance
  haveI : Finite (AddCommGroup.torsion (GamG θ ϑ)) := IntClosAux.finite_torsion _
  haveI hKfin : Finite (AddChar (AddCommGroup.torsion (GamG θ ϑ)) k) := finite_addChar
  let ψk : AddChar (AddCommGroup.torsion (GamG θ ϑ)) k →
      (k[J →₀ ℕ] ⊗[k[I →₀ ℕ]] k[Q]) →ₐ[k] k[(saturatedPushout θ ϑ).pt] := fun κ =>
    (Pi.evalAlgHom k (fun _ : AddChar (AddCommGroup.torsion (GamG θ ϑ)) k =>
      k[(saturatedPushout θ ϑ).pt]) κ).comp
      (E0.toAlgHom.comp (IsScalarTower.toAlgHom k (k[J →₀ ℕ] ⊗[k[I →₀ ℕ]] k[Q])
        (integralClosure (k[J →₀ ℕ] ⊗[k[I →₀ ℕ]] k[Q])
          (D0Ty (k := k) (P := I →₀ ℕ) (Q := Q) (ι := J)))))
  let ψ : AddChar (AddCommGroup.torsion (GamG θ ϑ)) k →
      (k[J →₀ ℕ] ⊗[k[I →₀ ℕ]] k[Q]) →+* k[(saturatedPushout θ ϑ).pt] := fun κ => (ψk κ).toRingHom
  have hψ1 : ∀ κ (y : J →₀ ℕ) (q : Q),
      ψ κ ((AddMonoidAlgebra.single y (1 : k) : k[J →₀ ℕ]) ⊗ₜ[k[I →₀ ℕ]]
        (AddMonoidAlgebra.single q (1 : k) : k[Q])) =
      AddMonoidAlgebra.single ((saturatedPushout θ ϑ).inr.hom y + (saturatedPushout θ ϑ).inl.hom q)
        (κ' κ (QuotientAddGroup.mk (GrothendieckAddGroup.of y, GrothendieckAddGroup.of q))) :=
    fun κ y q => congrFun (hE0 y q) κ
  have hψS : ∀ κ (s : k[J →₀ ℕ]),
      ψ κ (algebraMap k[J →₀ ℕ] (k[J →₀ ℕ] ⊗[k[I →₀ ℕ]] k[Q]) s) =
        algebraMap k[J →₀ ℕ] k[(saturatedPushout θ ϑ).pt] s := by
    intro κ s
    have key : (ψk κ).comp (IsScalarTower.toAlgHom k k[J →₀ ℕ] (k[J →₀ ℕ] ⊗[k[I →₀ ℕ]] k[Q])) =
        AddMonoidAlgebra.mapDomainAlgHom k k (saturatedPushout θ ϑ).inr.hom := by
      refine AddMonoidAlgebra.algHom_ext (fun y => ?_) (Subsingleton.elim _ _)
      have h1 : algebraMap k[J →₀ ℕ] (k[J →₀ ℕ] ⊗[k[I →₀ ℕ]] k[Q]) (AddMonoidAlgebra.single y 1) =
          (AddMonoidAlgebra.single y (1 : k) : k[J →₀ ℕ]) ⊗ₜ[k[I →₀ ℕ]]
            (AddMonoidAlgebra.single (0 : Q) (1 : k) : k[Q]) := by
        rw [Algebra.TensorProduct.algebraMap_apply, ← AddMonoidAlgebra.one_def]
        rfl
      show ψ κ (algebraMap k[J →₀ ℕ] (k[J →₀ ℕ] ⊗[k[I →₀ ℕ]] k[Q]) (AddMonoidAlgebra.single y 1)) = _
      rw [h1, hψ1]
      simp [hκ'_inl]
    exact congrArg (fun F => F s) key
  haveI hKtower : ∀ κ : AddChar (AddCommGroup.torsion (GamG θ ϑ)) k,
      IsScalarTower k[J →₀ ℕ] (k[J →₀ ℕ] ⊗[k[I →₀ ℕ]] k[Q]) (KK ψ κ) :=
    fun κ => IsScalarTower.of_algebraMap_eq fun s => (hψS κ s).symm
  let E0' : integralClosure (k[J →₀ ℕ] ⊗[k[I →₀ ℕ]] k[Q])
      (D0Ty (k := k) (P := I →₀ ℕ) (Q := Q) (ι := J)) ≃ₐ[k[J →₀ ℕ] ⊗[k[I →₀ ℕ]] k[Q]]
      ((κ : AddChar (AddCommGroup.torsion (GamG θ ϑ)) k) → KK ψ κ) :=
    AlgEquiv.ofRingEquiv
      (f := (E0.toRingEquiv : _ ≃+*
        ((κ : AddChar (AddCommGroup.torsion (GamG θ ϑ)) k) → KK ψ κ)))
      (fun a => funext fun κ => rfl)
  have hC := toIntegralClosure_bijective_mvPolynomial_tensor_smooth
    (A := k[J →₀ ℕ] ⊗[k[I →₀ ℕ]] k[Q]) (S0 := k[J →₀ ℕ]) (R' := R) σ
    (D0Ty (k := k) (P := I →₀ ℕ) (Q := Q) (ι := J))
  let αY : MvPolynomial σ (R ⊗[k[I →₀ ℕ]] k[Q]) ≃+* Γ(Y, ⊤) :=
    affineSpacePBΓ (R0 := k[I →₀ ℕ]) (R1 := R) (R2 := k[Q]) σ
  let αZ : MvPolynomial σ (R ⊗[k[J →₀ ℕ]] k[(saturatedPushout θ ϑ).pt]) ≃+* Γ(Y'', ⊤) :=
    affineSpacePBΓ (R0 := k[J →₀ ℕ]) (R1 := R) (R2 := k[(saturatedPushout θ ϑ).pt]) σ
  let τ : MvPolynomial σ (R ⊗[k[I →₀ ℕ]] k[Q]) ≃+*
      MvPolynomial σ (TwS (k := k) (I := I) (J := J) (Q := Q) (R := R)) :=
    MvPolynomial.mapEquiv σ (twistEquiv θ ϑ χQ hKR hϑA hθA).toRingEquiv
  let αC : MvPolynomial σ (TwS (k := k) (I := I) (J := J) (Q := Q) (R := R)) ≃+* Γ(Y, ⊤) :=
    τ.symm.trans αY
  have hs : αC (algebraMap (k[J →₀ ℕ] ⊗[k[I →₀ ℕ]] k[Q])
      (MvPolynomial σ (TwS (k := k) (I := I) (J := J) (Q := Q) (R := R)))
      (vElt (k := k) (P := I →₀ ℕ) (Q := Q) (ι := J))) =
      pR.appTop ((Scheme.ΓSpecIso (.of R)).inv (∏ j, v j)) := by
    have hprod : algebraMap k[J →₀ ℕ] R
        (AddMonoidAlgebra.single (∑ i : J, Finsupp.single i 1 : J →₀ ℕ) (1 : k)) = ∏ j, v j := by
      have := evalV_single (k := k) v (∑ i : J, Finsupp.single i 1 : J →₀ ℕ)
      refine this.trans (Finset.prod_congr rfl fun j _ => ?_)
      simp [Finsupp.finset_sum_apply, Finsupp.single_apply]
    have hx : algebraMap (k[J →₀ ℕ] ⊗[k[I →₀ ℕ]] k[Q])
        (MvPolynomial σ (TwS (k := k) (I := I) (J := J) (Q := Q) (R := R)))
        (vElt (k := k) (P := I →₀ ℕ) (Q := Q) (ι := J)) =
        MvPolynomial.C (((AddMonoidAlgebra.single (∑ i : J, Finsupp.single i 1 : J →₀ ℕ) (1 : k) :
          k[J →₀ ℕ]) ⊗ₜ[k[I →₀ ℕ]] (1 : k[Q])) ⊗ₜ[k[J →₀ ℕ]] (1 : R)) := by
      rw [MvPolynomial.algebraMap_apply]
      simp [Algebra.TensorProduct.algebraMap_apply, vElt]
    have h2 : αC (MvPolynomial.C (((AddMonoidAlgebra.single
        (∑ i : J, Finsupp.single i 1 : J →₀ ℕ) (1 : k) : k[J →₀ ℕ]) ⊗ₜ[k[I →₀ ℕ]] (1 : k[Q])) ⊗ₜ[k[J →₀ ℕ]]
          (1 : R))) =
        αY (MvPolynomial.C ((twistEquiv θ ϑ χQ hKR hϑA hθA).symm
          (((AddMonoidAlgebra.single (∑ i : J, Finsupp.single i 1 : J →₀ ℕ) (1 : k) :
            k[J →₀ ℕ]) ⊗ₜ[k[I →₀ ℕ]] (1 : k[Q])) ⊗ₜ[k[J →₀ ℕ]] (1 : R)))) := by
      simp [αC, τ, MvPolynomial.mapEquiv_symm, MvPolynomial.mapEquiv_apply]
    rw [hx, h2, twistEquiv_symm_algebraMap_one]
    have h3 := affineSpacePBΓ_C_left (R0 := k[I →₀ ℕ]) (R1 := R) (R2 := k[Q]) σ
      (algebraMap k[J →₀ ℕ] R (AddMonoidAlgebra.single (∑ i : J, Finsupp.single i 1 : J →₀ ℕ) (1 : k)))
    exact h3.trans (congrArg (fun x => pR.appTop ((Scheme.ΓSpecIso (.of R)).inv x)) hprod)
  letI algYD : Algebra Γ(Y, ⊤) Γ(Y₀.toScheme, Y₀.ι ⁻¹ᵁ ⊤) := (Y₀.ι.app ⊤).hom.toAlgebra
  haveI hLoc : IsLocalization.Away (pR.appTop ((Scheme.ΓSpecIso (.of R)).inv (∏ j, v j)))
      Γ(Y₀.toScheme, Y₀.ι ⁻¹ᵁ ⊤) := Γ_restrict_isLocalization Y _
  let β : ∀ κ : AddChar (AddCommGroup.torsion (GamG θ ϑ)) k,
      MvPolynomial σ (TwS (k := k) (I := I) (J := J) (Q := Q) (R := R)) ⊗[k[J →₀ ℕ] ⊗[k[I →₀ ℕ]] k[Q]]
        KK ψ κ ≃+* Γ(Y'', ⊤) := fun κ => by
    haveI := hKtower κ
    exact (kBaseChange (S0 := k[J →₀ ℕ]) (A0 := k[J →₀ ℕ] ⊗[k[I →₀ ℕ]] k[Q]) (R := R)
      (K := KK ψ κ) σ).trans αZ
  obtain ⟨ℰ, hℰ⟩ := exists_ringEquiv_integralClosure_pi
    (A := k[J →₀ ℕ] ⊗[k[I →₀ ℕ]] k[Q]) (D := D0Ty (k := k) (P := I →₀ ℕ) (Q := Q) (ι := J))
    (vElt (k := k) (P := I →₀ ℕ) (Q := Q) (ι := J)) hC αC
    (D' := Γ(Y₀.toScheme, Y₀.ι ⁻¹ᵁ ⊤))
    (pR.appTop ((Scheme.ΓSpecIso (.of R)).inv (∏ j, v j))) hs
    (fun κ : AddChar (AddCommGroup.torsion (GamG θ ϑ)) k => KK ψ κ) E0'
    (Γz := fun _ => Γ(Y'', ⊤)) β
  haveI hYaff : IsAffine Y := isAffine_affineSpacePB (R0 := k[I →₀ ℕ]) (R1 := R) (R2 := k[Q]) σ
  haveI hY''aff : IsAffine Y'' :=
    isAffine_affineSpacePB (R0 := k[J →₀ ℕ]) (R1 := R)
      (R2 := k[(saturatedPushout θ ϑ).pt]) σ
  let Hκ : AddChar (AddCommGroup.torsion (GamG θ ϑ)) k → (Γ(Y, ⊤) →+* Γ(Y'', ⊤)) := fun κ =>
    (β κ).toRingHom.comp
      ((Algebra.TensorProduct.includeLeftRingHom (R := k[J →₀ ℕ] ⊗[k[I →₀ ℕ]] k[Q])
        (A := MvPolynomial σ (TwS (k := k) (I := I) (J := J) (Q := Q) (R := R)))
        (B := KK ψ κ)).comp αC.symm.toRingHom)
  have hHκ : ∀ κ y, Hκ κ y = β κ ((αC.symm y) ⊗ₜ[k[J →₀ ℕ] ⊗[k[I →₀ ℕ]] k[Q]]
      (1 : KK ψ κ)) := fun κ y => rfl
  let hκ : AddChar (AddCommGroup.torsion (GamG θ ϑ)) k → (Y'' ⟶ Y) := fun κ =>
    homOfRingHom (CommRingCat.ofHom (Hκ κ))
  have hκapp : ∀ κ (y : Γ(Y, ⊤)), (hκ κ).appTop y = Hκ κ y := fun κ y =>
    congrArg (fun f => f.hom y) (homOfRingHom_appTop (X := Y'') (Y := Y)
      (CommRingCat.ofHom (Hκ κ)))
  obtain ⟨e, he⟩ := exists_iso_sigma_normalization Y₀.ι
    (fun _ : AddChar (AddCommGroup.torsion (GamG θ ϑ)) k => Y'') hκ ℰ
    (fun y κ => by rw [hκapp, hHκ]; exact hℰ y κ)
  have hαC : ∀ x, αC.symm (αY x) = τ x := fun x => by simp [αC]
  have hτC : ∀ n, τ (MvPolynomial.C n) =
      MvPolynomial.C (twistEquiv θ ϑ χQ hKR hϑA hθA n) := fun n => by
    simp [τ, MvPolynomial.mapEquiv_apply]
  have hτX : ∀ j : σ, τ (MvPolynomial.X j) = MvPolynomial.X j := fun j => by
    simp [τ, MvPolynomial.mapEquiv_apply]
  have hβC : ∀ (κ : AddChar (AddCommGroup.torsion (GamG θ ϑ)) k) (a : k[J →₀ ℕ] ⊗[k[I →₀ ℕ]] k[Q])
      (r' : R), β κ (MvPolynomial.C (a ⊗ₜ[k[J →₀ ℕ]] r') ⊗ₜ[k[J →₀ ℕ] ⊗[k[I →₀ ℕ]] k[Q]]
        (1 : KK ψ κ)) =
      αZ (MvPolynomial.C (r' ⊗ₜ[k[J →₀ ℕ]] (algebraMap (k[J →₀ ℕ] ⊗[k[I →₀ ℕ]] k[Q]) (KK ψ κ) a))) := by
    intro κ a r'
    haveI := hKtower κ
    exact congrArg αZ (kBaseChange_C (S0 := k[J →₀ ℕ]) (A0 := k[J →₀ ℕ] ⊗[k[I →₀ ℕ]] k[Q])
      (R := R) (K := KK ψ κ) σ a r')
  have hβX : ∀ (κ : AddChar (AddCommGroup.torsion (GamG θ ϑ)) k) (j : σ),
      β κ (MvPolynomial.X j ⊗ₜ[k[J →₀ ℕ] ⊗[k[I →₀ ℕ]] k[Q]] (1 : KK ψ κ)) =
      AffineSpace.coord (pullback (Spec.map φv) (Spec.map φθ'')) j := by
    intro κ j
    haveI := hKtower κ
    exact (congrArg αZ (kBaseChange_X (S0 := k[J →₀ ℕ]) (A0 := k[J →₀ ℕ] ⊗[k[I →₀ ℕ]] k[Q])
      (R := R) (K := KK ψ κ) σ j)).trans (affineSpacePBΓ_X (R0 := k[J →₀ ℕ]) (R1 := R)
      (R2 := k[(saturatedPushout θ ϑ).pt]) σ j)
  refine ⟨e, fun κ => ⟨?_, fun q => ?_, fun j => ?_⟩⟩
  · have h1 : Sigma.ι (fun _ : AddChar (AddCommGroup.torsion (GamG θ ϑ)) k => Y'') κ ≫ e.hom ≫
        Y₀.ι.fromNormalization ≫ pR = hκ κ ≫ pR := by
      rw [← he κ]; simp only [Category.assoc]
    rw [h1]
    apply hom_ext_toSpec
    intro r
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hκapp]
    have e1 : pR.appTop ((Scheme.ΓSpecIso (.of R)).inv r) =
        αY (MvPolynomial.C (r ⊗ₜ[k[I →₀ ℕ]] (1 : k[Q]))) := (affineSpacePBΓ_C_left _ r).symm
    have e4 : pR''.appTop ((Scheme.ΓSpecIso (.of R)).inv r) =
        αZ (MvPolynomial.C (r ⊗ₜ[k[J →₀ ℕ]] (1 : k[(saturatedPushout θ ϑ).pt]))) :=
      (affineSpacePBΓ_C_left _ r).symm
    rw [e1, hHκ, hαC, hτC, twistEquiv_tmul_one, hβC, map_one, e4]
    rfl
  · rw [he κ, hκapp]
    have e1 : pQ.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
        (AddMonoidAlgebra.of' k Q q)) =
        αY (MvPolynomial.C ((1 : R) ⊗ₜ[k[I →₀ ℕ]] (AddMonoidAlgebra.single q (1 : k) : k[Q]))) :=
      (affineSpacePBΓ_C_right _ _).symm
    rw [e1, hHκ, hαC, hτC, twistEquiv_one_tmul_single]
    have e3 : algebraMap (k[J →₀ ℕ] ⊗[k[I →₀ ℕ]] k[Q]) (KK ψ κ)
        ((1 : k[J →₀ ℕ]) ⊗ₜ[k[I →₀ ℕ]] (AddMonoidAlgebra.single q (1 : k) : k[Q])) =
        AddMonoidAlgebra.single ((saturatedPushout θ ϑ).inl.hom q)
          (κ' κ (QuotientAddGroup.mk (0, GrothendieckAddGroup.of q))) := by
      have := hψ1 κ 0 q
      rw [← AddMonoidAlgebra.one_def] at this
      simp only [map_zero, zero_add] at this
      exact this
    have eR : pR''.appTop ((Scheme.ΓSpecIso (.of R)).inv
        ↑(χ (Multiplicative.ofAdd (GrothendieckAddGroup.of q)))) =
        αZ (MvPolynomial.C ((↑(χ (Multiplicative.ofAdd (GrothendieckAddGroup.of q))) : R) ⊗ₜ[k[J →₀ ℕ]]
          (1 : k[(saturatedPushout θ ϑ).pt]))) := (affineSpacePBΓ_C_left _ _).symm
    have eQ : pQ''.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (saturatedPushout θ ϑ).pt))).inv
        (AddMonoidAlgebra.single ((saturatedPushout θ ϑ).inl.hom q)
          (κ' κ (QuotientAddGroup.mk (0, GrothendieckAddGroup.of q))))) =
        αZ (MvPolynomial.C ((1 : R) ⊗ₜ[k[J →₀ ℕ]] (AddMonoidAlgebra.single
          ((saturatedPushout θ ϑ).inl.hom q)
          (κ' κ (QuotientAddGroup.mk (0, GrothendieckAddGroup.of q))) :
          k[(saturatedPushout θ ϑ).pt]))) := (affineSpacePBΓ_C_right _ _).symm
    rw [eR, eQ, ← map_mul, ← MvPolynomial.C_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul]
    exact (hβC κ _ _).trans (congrArg (fun x => αZ (MvPolynomial.C
      (((χ (Multiplicative.ofAdd (GrothendieckAddGroup.of q))) : R) ⊗ₜ[k[J →₀ ℕ]] x))) e3)
  · rw [he κ, hκapp]
    have e1 : (AffineSpace.coord (pullback (Spec.map φu) (Spec.map φθ)) j : Γ(Y, ⊤)) =
        αY (MvPolynomial.X j) := (affineSpacePBΓ_X _ j).symm
    rw [e1, hHκ, hαC, hτX, hβX]
