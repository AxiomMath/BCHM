module
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.LogSmooth
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.EtaleBaseChange
public import MMP.RingTheory.Derivation.Radical
import all MMP.AlgebraicGeometry.Toroidal.LogDerivation.EtaleBaseChange

/-!
# Derivations preserving a `B`-submanifold along étale maps

Let `H` be a `B`-submanifold of a log smooth `B`-scheme `(W, D_W, f)`, with boundary
`D_H = (D_W ∩ H)_red` and structure morphism `f|_H`. Let `Spec R ⊆ B` and
`Spec A ⊆ f⁻¹(Spec R)` be affine opens, `I = 𝓘_H(Spec A)`, `A_H = A / I`, and let
`N(A) ⊆ 𝒟_{W/B}(Spec A)` be the logarithmic derivations with `δ(I) ⊆ I`. Each `δ ∈ N(A)` induces
a logarithmic derivation `ρ(δ) = δ_H ∈ 𝒟_{H/B}(Spec A_H)`.

Let `φ : U ⟶ W` be étale, `U_H = U ×_W H` with its étale projection `φ_H : U_H ⟶ H`, and give
`U` and `U_H` the log smooth structures pulled back along `φ` and `φ_H`. For an affine open
`Spec A' ⊆ φ⁻¹(Spec A)`, with `A'_H = A' / IA'` and `N(A') ⊆ 𝒟_{U/B}(Spec A')` defined by
`δ'(IA') ⊆ IA'`, all of these data commute with the base change `A → A'`:
`A' ⊗_A N(A) ≅ N(A')`, `A'_H ⊗_{A_H} 𝒟_{H/B}(Spec A_H) ≅ 𝒟_{U_H/B}(Spec A'_H)`, the map
`ρ' : N(A') → 𝒟_{U_H/B}(Spec A'_H)`, `δ' ↦ δ'_H`, is the base change of `ρ`, and hence the
cokernel of `ρ'` is the base change of the cokernel of `ρ`.

## Main results

* `IsSubmanifoldOverBase.exists_linearEquiv_tensorProduct_logDerivations`: logarithmic
  derivations preserving a `B`-submanifold, the logarithmic derivations of the submanifold, and
  the cokernel of the induced-derivation map commute with étale base change on affine opens.

## Implementation notes

* Sections of `𝒟` over an affine open are recorded, as in
  `IsLogSmoothOver.exists_linearEquiv_tensorProduct_logDerivations`, by the `ℤ`-derivations of
  the ring of sections which they induce through `Scheme.Opens.topIso`; the module of sections
  is the span of these. The condition `δ(I) ⊆ I` is imposed on the derivation of
  `A = Γ(W, Spec A)`, with `I = H.ideal A`, and `δ'(IA') ⊆ IA'` on the derivation of `A'`, with
  `IA'` the extension of `I` along `φ.appLE : A → A'`.
* `U_H` is the fibre product `pullback φ H.subschemeι`, `φ_H` its second projection, and
  `Spec A'_H` the preimage of `Spec A'` under the first projection (a closed immersion). The
  boundary of `U_H` is `φ_H⁻¹(D_H)_red`, as in `IsLogSmoothOver.comp_of_smooth`. The rings `A_H`
  and `A'_H` are the rings of sections `Γ(H, H.subschemeι ⁻¹ᵁ Spec A)` and
  `Γ(U_H, pr₁ ⁻¹ᵁ Spec A')`, which are `A / I` and `A' / IA'`.
* The extension maps `ext` along the étale `φ` and `φ_H` are pinned down by their values on the
  base: the image of `a' ⊗ δ` sends `a ∈ A` to `a' · δ(a)`. A derivation `e` of `A_H` is the
  induced derivation `δ_H` of `δ` when `e(ā) = \overline{δ a}` for all `a ∈ A`, and likewise for
  `A'_H`.
* The image of `ρ` is written as the `A_H`-span of the induced derivations, and similarly for
  `ρ'`. The cokernel `coker(ρ) ⊗_A A'` is written `A'_H ⊗_{A_H} coker(ρ)`, which is the same
  module since `coker(ρ)` is an `A_H`-module and `A'_H = A_H ⊗_A A'`; the isomorphism is the
  natural one, `ā' ⊗ [e] ↦ [ā' · ext(e)]`.
* The statement is over an arbitrary ground field `k` of characteristic zero; characteristic zero
  is what the induced derivations need in order to be logarithmic along `D_H`
  (`existsUnique_logDerivation_subscheme`).

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

open CategoryTheory AlgebraicGeometry Opposite TensorProduct Limits

universe u

namespace MMP

namespace SubBCAux

/-! ### Étale uniqueness and right exactness -/

private theorem twisted_eq {A A' A'H : Type*} [CommRing A] [CommRing A'] [CommRing A'H]
    [Algebra A A'] [Algebra.Etale A A'] (π : A' →+* A'H) (D₁ : Derivation ℤ A'H A'H)
    (D₂ : Derivation ℤ A' A')
    (h : ∀ a : A, D₁ (π (algebraMap A A' a)) = π (D₂ (algebraMap A A' a))) (x : A') :
    D₁ (π x) = π (D₂ x) := by
  have := MMP.Etale.eq_of_etale (algebraMap A A') π (RingHom.etale_algebraMap.2 inferInstance)
    (D₁.toLinearMap.toAddMonoidHom.comp π.toAddMonoidHom)
    (π.toAddMonoidHom.comp D₂.toLinearMap.toAddMonoidHom)
    (fun x y => by simp [D₁.leibniz, add_comm])
    (fun x y => by simp [D₂.leibniz, add_comm])
    h
  exact DFunLike.congr_fun this x

/-- Right exactness of the tensor product, `S`-linearly: `S ⊗ (M ⧸ N) ≃ (S ⊗ M) ⧸ (S ⊗ N)`. -/
private noncomputable def quotTensorEquiv {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] (N : Submodule R M) :
    S ⊗[R] (M ⧸ N) ≃ₗ[S]
      (S ⊗[R] M) ⧸ LinearMap.range (AlgebraTensorModule.lTensor S S N.subtype) :=
  have hsurj : Function.Surjective (AlgebraTensorModule.lTensor S S N.mkQ) := by
    intro y
    have := LinearMap.lTensor_surjective (R := R) S (g := N.mkQ) N.mkQ_surjective y
    obtain ⟨x, hx⟩ := this
    exact ⟨x, by rw [AlgebraTensorModule.coe_lTensor]; exact hx⟩
  have hker : LinearMap.ker (AlgebraTensorModule.lTensor S S N.mkQ) =
      LinearMap.range (AlgebraTensorModule.lTensor S S N.subtype) := by
    have hex := lTensor_exact S (LinearMap.exact_subtype_mkQ N) N.mkQ_surjective
    ext y
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    simp only [AlgebraTensorModule.coe_lTensor]
    exact (hex y).trans (by rfl)
  ((Submodule.quotEquivOfEq _ _ hker.symm).trans
    ((AlgebraTensorModule.lTensor S S N.mkQ).quotKerEquivOfSurjective hsurj)).symm

private theorem quotTensorEquiv_tmul {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] (N : Submodule R M) (s : S) (m : M) :
    quotTensorEquiv (S := S) N (s ⊗ₜ Submodule.Quotient.mk m) =
      Submodule.Quotient.mk (s ⊗ₜ m) := by
  rw [quotTensorEquiv, LinearEquiv.symm_apply_eq]
  rfl

/-- The algebraic core of the comparison of the modules of induced derivations and of their
cokernels. -/
private theorem core {A A' AH A'H : Type*} [CommRing A] [CommRing A'] [CommRing AH]
    [CommRing A'H] [Algebra A A'] [Algebra AH A'H] [Algebra.Etale A A']
    (πA : A →+* AH) (πA' : A' →+* A'H) (hπA' : Function.Surjective πA')
    (hcomm : ∀ a, algebraMap AH A'H (πA a) = πA' (algebraMap A A' a))
    (NW : Submodule A (Derivation ℤ A A)) (NU : Submodule A' (Derivation ℤ A' A'))
    (MH : Submodule AH (Derivation ℤ AH AH)) (MUH : Submodule A'H (Derivation ℤ A'H A'H))
    (e₁ : A' ⊗[A] NW ≃ₗ[A'] NU) (e₂ : A'H ⊗[AH] MH ≃ₗ[A'H] MUH)
    (h₁ : ∀ (a' : A') (d : NW) (a : A),
      ((e₁ (a' ⊗ₜ d) : NU) : Derivation ℤ A' A') (algebraMap A A' a) =
        a' * algebraMap A A' ((d : Derivation ℤ A A) a))
    (h₂ : ∀ (a' : A'H) (e : MH) (a : AH),
      ((e₂ (a' ⊗ₜ e) : MUH) : Derivation ℤ A'H A'H) (algebraMap AH A'H a) =
        a' * algebraMap AH A'H ((e : Derivation ℤ AH AH) a))
    (hind : ∀ d ∈ NW, ∃ e ∈ MH, ∀ a, e (πA a) = πA (d a)) :
    let RH : Submodule AH MH := Submodule.span _
      {e | ∃ d ∈ NW, ∀ a, (e : Derivation ℤ AH AH) (πA a) = πA (d a)}
    let RUH : Submodule A'H MUH := Submodule.span _
      {e | ∃ d ∈ NU, ∀ a, (e : Derivation ℤ A'H A'H) (πA' a) = πA' (d a)}
    ∃ e₃ : A'H ⊗[AH] (MH ⧸ RH) ≃ₗ[A'H] (MUH ⧸ RUH),
      (∀ d' ∈ NU, ∃ e ∈ MUH, ∀ a', e (πA' a') = πA' (d' a')) ∧
      (∀ (a' : A') (d : NW) (e : MH),
        (∀ a, (e : Derivation ℤ AH AH) (πA a) = πA ((d : Derivation ℤ A A) a)) →
        ∀ x, (e₂ (πA' a' ⊗ₜ e) : Derivation ℤ A'H A'H) (πA' x) =
          πA' ((e₁ (a' ⊗ₜ d) : Derivation ℤ A' A') x)) ∧
      (∀ (a' : A'H) (e : MH),
        e₃ (a' ⊗ₜ Submodule.Quotient.mk e) = Submodule.Quotient.mk (e₂ (a' ⊗ₜ e))) := by
  intro RH RUH
  have clause4 : ∀ (a' : A') (d : NW) (e : MH),
      (∀ a, (e : Derivation ℤ AH AH) (πA a) = πA ((d : Derivation ℤ A A) a)) →
      ∀ x, (e₂ (πA' a' ⊗ₜ e) : Derivation ℤ A'H A'H) (πA' x) =
        πA' ((e₁ (a' ⊗ₜ d) : Derivation ℤ A' A') x) := by
    intro a' d e he x
    refine twisted_eq (A := A) πA' _ _ ?_ x
    intro a
    rw [← hcomm, h₂, he, hcomm, h₁, map_mul]
  let S : Submodule A'H (A'H ⊗[AH] MH) :=
    LinearMap.range (AlgebraTensorModule.lTensor A'H A'H RH.subtype)
  have key : ∀ y : A' ⊗[A] NW, ∃ z ∈ S, ∀ x,
      (e₂ z : Derivation ℤ A'H A'H) (πA' x) = πA' ((e₁ y : Derivation ℤ A' A') x) := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨0, S.zero_mem, fun x => by simp⟩
    | tmul a' d =>
      obtain ⟨ê, hê, hêd⟩ := hind d d.2
      refine ⟨πA' a' ⊗ₜ ⟨ê, hê⟩, ⟨πA' a' ⊗ₜ ⟨⟨ê, hê⟩, Submodule.subset_span ⟨d, d.2, hêd⟩⟩, ?_⟩,
        clause4 a' d ⟨ê, hê⟩ hêd⟩
      simp
    | add y₁ y₂ h₁' h₂' =>
      obtain ⟨z₁, hz₁, hz₁'⟩ := h₁'
      obtain ⟨z₂, hz₂, hz₂'⟩ := h₂'
      refine ⟨z₁ + z₂, S.add_mem hz₁ hz₂, fun x => ?_⟩
      simp only [map_add, Submodule.coe_add, Derivation.add_apply]
      rw [hz₁', hz₂']
  have hRH : ∀ r ∈ RH, ∀ a' : A'H, e₂ (a' ⊗ₜ r) ∈ RUH := by
    intro r hr
    induction hr using Submodule.span_induction with
    | mem r hr =>
      intro a'
      obtain ⟨d, hd, hdr⟩ := hr
      obtain ⟨a'', rfl⟩ := hπA' a'
      refine Submodule.subset_span ⟨((e₁ (a'' ⊗ₜ ⟨d, hd⟩) : NU) : Derivation ℤ A' A'),
        (e₁ (a'' ⊗ₜ ⟨d, hd⟩)).2, ?_⟩
      intro x
      exact clause4 a'' ⟨d, hd⟩ r hdr x
    | zero => intro a'; simp
    | add r₁ r₂ _ _ h₁' h₂' =>
      intro a'
      rw [tmul_add, map_add]
      exact RUH.add_mem (h₁' a') (h₂' a')
    | smul c r _ ih =>
      intro a'
      rw [← TensorProduct.smul_tmul]
      exact ih _
  have hS1 : S.map (e₂ : A'H ⊗[AH] MH →ₗ[A'H] MUH) ≤ RUH := by
    rintro _ ⟨z, ⟨y, rfl⟩, rfl⟩
    show e₂ (AlgebraTensorModule.lTensor A'H A'H RH.subtype y) ∈ RUH
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a' r =>
      simp only [AlgebraTensorModule.lTensor_tmul, Submodule.subtype_apply]
      exact hRH r r.2 a'
    | add y₁ y₂ h₁' h₂' => rw [map_add, map_add]; exact RUH.add_mem h₁' h₂'
  have hS2 : RUH ≤ S.map (e₂ : A'H ⊗[AH] MH →ₗ[A'H] MUH) := by
    refine Submodule.span_le.2 ?_
    rintro e ⟨d', hd', hd'e⟩
    obtain ⟨y, hy⟩ := e₁.surjective ⟨d', hd'⟩
    obtain ⟨z, hzS, hz⟩ := key y
    refine ⟨z, hzS, ?_⟩
    apply Subtype.ext
    apply Derivation.ext
    intro x'
    obtain ⟨x, rfl⟩ := hπA' x'
    have : ((e₁ y : NU) : Derivation ℤ A' A') = d' := congrArg Subtype.val hy
    rw [hd'e, ← this, ← hz]
    rfl
  have hSU : S.map (e₂ : A'H ⊗[AH] MH →ₗ[A'H] MUH) = RUH := le_antisymm hS1 hS2
  refine ⟨quotTensorEquiv RH ≪≫ₗ Submodule.Quotient.equiv S RUH e₂ hSU, ?_, clause4, ?_⟩
  · intro d' hd'
    obtain ⟨y, hy⟩ := e₁.surjective ⟨d', hd'⟩
    obtain ⟨z, -, hz⟩ := key y
    refine ⟨(e₂ z : Derivation ℤ A'H A'H), (e₂ z).2, fun x => ?_⟩
    have : ((e₁ y : NU) : Derivation ℤ A' A') = d' := congrArg Subtype.val hy
    rw [hz, this]
  · intro a' e
    simp [quotTensorEquiv_tmul]

/-! ### Base change of logarithmic derivations preserving two ideals -/

section LogInf

open LogDerEtaleAux KaehlerDifferential

/-- Base change of a kernel along a flat algebra, compatible with an identification of the
base changes of source and target. -/
private theorem exists_kerEquiv {A A' M M' N N' : Type*} [CommRing A] [CommRing A'] [Algebra A A']
    [Module.Flat A A'] [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A' M']
    [AddCommGroup N] [Module A N] [AddCommGroup N'] [Module A' N']
    (κ : M →ₗ[A] N) (κ' : M' →ₗ[A'] N') (Φ : A' ⊗[A] M ≃ₗ[A'] M') (Ψ : A' ⊗[A] N ≃ₗ[A'] N')
    (comm : ∀ y, κ' (Φ y) = Ψ (AlgebraTensorModule.lTensor A' A' κ y)) :
    ∃ E : A' ⊗[A] LinearMap.ker κ ≃ₗ[A'] LinearMap.ker κ',
      ∀ (a' : A') (d : LinearMap.ker κ),
        ((E (a' ⊗ₜ d) : LinearMap.ker κ') : M') = Φ (a' ⊗ₜ (d : M)) := by
  have hinj : Function.Injective
      (AlgebraTensorModule.lTensor A' A' (LinearMap.ker κ).subtype) := by
    have := Module.Flat.lTensor_preserves_injective_linearMap (M := A')
      (LinearMap.ker κ).subtype (Submodule.injective_subtype _)
    intro x y hxy
    apply this
    exact hxy
  have hrange : LinearMap.range
      (AlgebraTensorModule.lTensor A' A' (LinearMap.ker κ).subtype) =
      LinearMap.ker (AlgebraTensorModule.lTensor A' A' κ) :=
    (Module.Flat.ker_lTensor_eq A' A' κ).symm
  have hmap : Submodule.map Φ.toLinearMap
      (LinearMap.ker (AlgebraTensorModule.lTensor A' A' κ)) = LinearMap.ker κ' := by
    ext x'
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : AlgebraTensorModule.lTensor A' A' κ y = 0 := hy
      show κ' (Φ y) = 0
      rw [comm, hy', map_zero]
    · intro hx
      have hx : κ' x' = 0 := hx
      refine ⟨Φ.symm x', ?_, by simp⟩
      show AlgebraTensorModule.lTensor A' A' κ (Φ.symm x') = 0
      have h2 := comm (Φ.symm x')
      rw [LinearEquiv.apply_symm_apply, hx] at h2
      exact Ψ.injective (by rw [← h2, map_zero])
  let e1 : A' ⊗[A] LinearMap.ker κ ≃ₗ[A'] LinearMap.ker
      (AlgebraTensorModule.lTensor A' A' κ) :=
    (LinearEquiv.ofInjective _ hinj) ≪≫ₗ LinearEquiv.ofEq _ _ hrange
  let e2 : LinearMap.ker (AlgebraTensorModule.lTensor A' A' κ) ≃ₗ[A'] LinearMap.ker κ' :=
    Φ.submoduleMap _ ≪≫ₗ LinearEquiv.ofEq _ _ hmap
  exact ⟨e1 ≪≫ₗ e2, fun a' d => rfl⟩

variable (R A A' : Type*) [CommRing R] [CommRing A] [CommRing A'] [Algebra R A] [Algebra A A']
  [Algebra R A'] [IsScalarTower R A A'] [Algebra.Etale A A'] [Module.FinitePresentation A Ω[A⁄R]]

/-- The values of a derivation on a family of elements, modulo a family of ideals. -/
private noncomputable def kappaFam {ι : Type*} (J : ι → Ideal A) (g : ι → A) :
    Derivation R A A →ₗ[A] (∀ i, A ⧸ J i) where
  toFun d := fun i => Ideal.Quotient.mk (J i) (d (g i))
  map_add' d e := by ext i; simp
  map_smul' c d := by
    ext i
    simp [Algebra.smul_def]

private theorem exists_logEquiv_inf (J₁ J₂ : Ideal A) (hJ₁ : J₁.FG) (hJ₂ : J₂.FG) :
    ∃ e : A' ⊗[A] ↥(logSub R A J₁ ⊓ logSub R A J₂) ≃ₗ[A']
        ↥(logSub R A' (J₁.map (algebraMap A A')) ⊓ logSub R A' (J₂.map (algebraMap A A'))),
      ∀ (a' : A') (d : ↥(logSub R A J₁ ⊓ logSub R A J₂)),
        ((e (a' ⊗ₜ d) : ↥(logSub R A' (J₁.map (algebraMap A A')) ⊓
            logSub R A' (J₂.map (algebraMap A A')))) : Derivation R A' A') =
          derEquiv R A A' (a' ⊗ₜ (d : Derivation R A A)) := by
  classical
  obtain ⟨n₁, g₁, hg₁⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hJ₁
  obtain ⟨n₂, g₂, hg₂⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hJ₂
  let ι := Fin n₁ ⊕ Fin n₂
  let g : ι → A := Sum.elim g₁ g₂
  let J : ι → Ideal A := Sum.elim (fun _ => J₁) (fun _ => J₂)
  let J' : ι → Ideal A' := fun i => (J i).map (algebraMap A A')
  let g' : ι → A' := fun i => algebraMap A A' (g i)
  let κ := kappaFam R A J g
  let κ' := kappaFam R A' J' g'
  let Ψ : A' ⊗[A] (∀ i, A ⧸ J i) ≃ₗ[A'] (∀ i, A' ⧸ J' i) :=
    (TensorProduct.piRight A A' A' (fun i => A ⧸ J i)) ≪≫ₗ
      LinearEquiv.piCongrRight (fun i =>
        (Algebra.TensorProduct.quotIdealMapEquivTensorQuot A' (J i)).symm.toLinearEquiv)
  have comm : ∀ y, κ' (derEquiv R A A' y) =
      Ψ (TensorProduct.AlgebraTensorModule.lTensor A' A' κ y) := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a' d =>
      ext i
      simp only [κ', Ψ, g', kappaFam, LinearMap.coe_mk, AddHom.coe_mk, derEquiv_tmul,
        LinearEquiv.trans_apply, TensorProduct.AlgebraTensorModule.lTensor_tmul,
        TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul,
        LinearEquiv.piCongrRight_apply]
      show _ = (Algebra.TensorProduct.quotIdealMapEquivTensorQuot A' (J i)).symm
        (a' ⊗ₜ[A] Ideal.Quotient.mk (J i) (d (g i)))
      rw [Algebra.TensorProduct.quotIdealMapEquivTensorQuot_symm_tmul, Algebra.smul_def, mul_comm]
      rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  have hker : LinearMap.ker κ = logSub R A J₁ ⊓ logSub R A J₂ := by
    ext d
    rw [LinearMap.mem_ker, Submodule.mem_inf, mem_logSub_iff_of_span R A hg₁.symm,
      mem_logSub_iff_of_span R A hg₂.symm, funext_iff]
    simp only [κ, kappaFam, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Sum.forall
  have hker' : LinearMap.ker κ' = logSub R A' (J₁.map (algebraMap A A')) ⊓
      logSub R A' (J₂.map (algebraMap A A')) := by
    ext d
    have h1 : J₁.map (algebraMap A A') =
        Ideal.span (Set.range (fun i => algebraMap A A' (g₁ i))) := by
      rw [← hg₁, Ideal.map_span, ← Set.range_comp]; rfl
    have h2 : J₂.map (algebraMap A A') =
        Ideal.span (Set.range (fun i => algebraMap A A' (g₂ i))) := by
      rw [← hg₂, Ideal.map_span, ← Set.range_comp]; rfl
    rw [LinearMap.mem_ker, Submodule.mem_inf, mem_logSub_iff_of_span R A' h1,
      mem_logSub_iff_of_span R A' h2, funext_iff]
    simp only [κ', kappaFam, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Sum.forall
  obtain ⟨E, hE⟩ := exists_kerEquiv κ κ' (derEquiv R A A') Ψ comm
  rw [← hker, ← hker']
  exact ⟨E, hE⟩

private theorem exists_equiv_map_toInt (K : Submodule A (Derivation R A A))
    (K' : Submodule A' (Derivation R A' A')) (e : A' ⊗[A] K ≃ₗ[A'] K')
    (he : ∀ (a' : A') (d : K), ((e (a' ⊗ₜ d) : K') : Derivation R A' A') =
      derEquiv R A A' (a' ⊗ₜ (d : Derivation R A A)))
    (NW : Submodule A (Derivation ℤ A A)) (NU : Submodule A' (Derivation ℤ A' A'))
    (hNW : NW = K.map (toInt R A)) (hNU : NU = K'.map (toInt R A')) :
    ∃ e₁ : A' ⊗[A] NW ≃ₗ[A'] NU, ∀ (a' : A') (d : NW) (a : A),
      ((e₁ (a' ⊗ₜ d) : NU) : Derivation ℤ A' A') (algebraMap A A' a) =
        a' * algebraMap A A' ((d : Derivation ℤ A A) a) := by
  let eW : NW ≃ₗ[A] K :=
    (LinearEquiv.ofEq _ _ hNW) ≪≫ₗ (Submodule.equivMapOfInjective _ (toInt_injective R A) _).symm
  let eU : NU ≃ₗ[A'] K' :=
    (LinearEquiv.ofEq _ _ hNU) ≪≫ₗ (Submodule.equivMapOfInjective _ (toInt_injective R A') _).symm
  have hdW : ∀ d : NW, toInt R A (eW d : Derivation R A A) = (d : Derivation ℤ A A) := by
    intro d
    have := (Submodule.equivMapOfInjective _ (toInt_injective R A) K).apply_symm_apply
      (LinearEquiv.ofEq _ _ hNW d)
    exact congrArg Subtype.val this
  have hdU : ∀ y : K', ((eU.symm y : NU) : Derivation ℤ A' A') =
      toInt R A' (y : Derivation R A' A') := fun y => rfl
  refine ⟨(TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl _ _) eW) ≪≫ₗ e ≪≫ₗ
    eU.symm, ?_⟩
  intro a' d a
  simp only [LinearEquiv.trans_apply, TensorProduct.AlgebraTensorModule.congr_tmul,
    LinearEquiv.refl_apply]
  rw [hdU]
  have h1 := he a' (eW d)
  have h3 : ((eW d : Derivation R A A) a) = (d : Derivation ℤ A A) a :=
    congrArg (fun D : Derivation ℤ A A => D a) (hdW d)
  show ((e (a' ⊗ₜ eW d) : Derivation R A' A')) (algebraMap _ _ a) = _
  rw [h1, derEquiv_tmul, h3]

omit [Algebra.Etale A A'] [Module.FinitePresentation A Ω[A⁄R]] [Algebra A A'] [Algebra R A']
  [IsScalarTower R A A'] in
private theorem span_eq_map_toInt_inf (J₁ J₂ : Ideal A) (T : Set (Derivation ℤ A A))
    (hT : T = {d | ((∀ r : R, d (algebraMap R A r) = 0) ∧ ∀ x ∈ J₁, d x ∈ J₁) ∧
      ∀ x ∈ J₂, d x ∈ J₂}) :
    Submodule.span A T = (logSub R A J₁ ⊓ logSub R A J₂).map (toInt R A) := by
  rw [Submodule.map_inf _ (toInt_injective R A)]
  have : T = ↑((logSub R A J₁).map (toInt R A) ⊓ (logSub R A J₂).map (toInt R A)) := by
    rw [hT]; ext d
    simp only [Set.mem_setOf_eq, SetLike.mem_coe, Submodule.mem_inf, mem_map_toInt_iff]
    tauto
  rw [this]
  exact Submodule.span_eq _

end LogInf

/-! ### Induced derivations on a closed subscheme -/

/-- The square of structure maps of a base change of a closed immersion commutes on sections. -/
private theorem appLE_pullback_comm {U W : Scheme.{u}} (φ : U ⟶ W) (H : W.IdealSheafData)
    (A : W.Opens) (A' : U.Opens) (hA' : A' ≤ φ ⁻¹ᵁ A)
    (h : pullback.fst φ H.subschemeι ⁻¹ᵁ A' ≤
      pullback.snd φ H.subschemeι ⁻¹ᵁ (H.subschemeι ⁻¹ᵁ A)) (a : Γ(W, A)) :
    (pullback.snd φ H.subschemeι).appLE (H.subschemeι ⁻¹ᵁ A)
      (pullback.fst φ H.subschemeι ⁻¹ᵁ A') h (H.subschemeι.app A a) =
      (pullback.fst φ H.subschemeι).app A' (φ.appLE A A' hA' a) := by
  have e1 : H.subschemeι.app A ≫ (pullback.snd φ H.subschemeι).appLE (H.subschemeι ⁻¹ᵁ A)
      (pullback.fst φ H.subschemeι ⁻¹ᵁ A') h =
      (pullback.snd φ H.subschemeι ≫ H.subschemeι).appLE A
        (pullback.fst φ H.subschemeι ⁻¹ᵁ A') (fun x hx => h hx) := by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  have e2 : φ.appLE A A' hA' ≫ (pullback.fst φ H.subschemeι).app A' =
      (pullback.fst φ H.subschemeι ≫ φ).appLE A
        (pullback.fst φ H.subschemeι ⁻¹ᵁ A') (fun x hx => hA' hx) := by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  have e3 : ∀ (g₁ g₂ : pullback φ H.subschemeι ⟶ W) (hg : g₁ = g₂) (p₁ p₂),
      g₁.appLE A (pullback.fst φ H.subschemeι ⁻¹ᵁ A') p₁ =
        g₂.appLE A (pullback.fst φ H.subschemeι ⁻¹ᵁ A') p₂ := by
    rintro _ _ rfl _ _; rfl
  have e4 := e3 (pullback.snd φ H.subschemeι ≫ H.subschemeι)
    (pullback.fst φ H.subschemeι ≫ φ) pullback.condition.symm
    (fun x hx => h hx) (fun x hx => hA' hx)
  have := congrArg (fun F : Γ(W, A) ⟶ _ => F.hom a) (e1.trans (e4.trans e2.symm))
  exact this

/-- A derivation of `A` preserving the kernel of a surjection `π : A → B` induces a derivation of
`B`. -/
private theorem exists_derivation_of_surjective {A B : Type*} [CommRing A] [CommRing B]
    (π : A →+* B) (hπ : Function.Surjective π) (d : Derivation ℤ A A)
    (hd : ∀ a, π a = 0 → π (d a) = 0) :
    ∃ e : Derivation ℤ B B, ∀ a, e (π a) = π (d a) := by
  have hwd : ∀ a b, π a = π b → π (d a) = π (d b) := fun a b h => by
    have := hd (a - b) (by rw [map_sub, h, sub_self])
    rwa [map_sub, map_sub, sub_eq_zero] at this
  let s : B → A := Function.surjInv hπ
  have hs : ∀ b, π (s b) = b := Function.surjInv_eq hπ
  let D : B →+ B := AddMonoidHom.mk' (fun b => π (d (s b))) (fun x y => by
    have h1 : π (s (x + y)) = π (s x + s y) := by rw [map_add, hs, hs, hs]
    rw [hwd _ _ h1, map_add, map_add])
  refine ⟨Derivation.mk' D.toIntLinearMap (fun x y => ?_), fun a => ?_⟩
  · have h1 : π (s (x * y)) = π (s x * s y) := by rw [map_mul, hs, hs, hs]
    show π (d (s (x * y))) = x • π (d (s y)) + y • π (d (s x))
    rw [hwd _ _ h1, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, map_mul, map_mul, hs, hs, add_comm]
  · show π (d (s (π a))) = π (d a)
    exact hwd _ _ (hs _)

/-- A `ℚ`-algebra structure on the sections of a scheme over a field of characteristic zero. -/
private theorem nonempty_ratAlgebra {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    (q : X ⟶ Spec (.of k)) (V : X.Opens) : Nonempty (Algebra ℚ Γ(X, V)) :=
  ⟨(((X.presheaf.map (homOfLE le_top).op).hom.comp
    (q.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)).comp (algebraMap ℚ k)).toAlgebra⟩

/-- A derivation of the sections of `W` over an affine open `A` which kills the sections of `B`,
preserves the ideals of `D_W` and of `H` induces a logarithmic derivation of the sections of `H`
over `H ∩ A`. -/
private theorem exists_induced {k : Type u} [Field k] [CharZero k] {B W : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (f : W ⟶ B) (DW H : W.IdealSheafData) (R : B.affineOpens)
    (A : W.affineOpens) (hA : A.1 ≤ f ⁻¹ᵁ R.1)
    (d : Derivation ℤ Γ(W, A.1) Γ(W, A.1))
    (hk : ∀ r : Γ(B, R.1), d (f.appLE R.1 A.1 hA r) = 0)
    (hDW : ∀ x ∈ DW.ideal A, d x ∈ DW.ideal A) (hH : ∀ x ∈ H.ideal A, d x ∈ H.ideal A) :
    ∃ e : Derivation ℤ Γ(H.subscheme, H.subschemeι ⁻¹ᵁ A.1) Γ(H.subscheme, H.subschemeι ⁻¹ᵁ A.1),
      (∀ a, e (H.subschemeι.app A.1 a) = H.subschemeι.app A.1 (d a)) ∧
      (∀ r : Γ(B, R.1),
        e ((H.subschemeι ≫ f).appLE R.1 (H.subschemeι ⁻¹ᵁ A.1) (fun x hx => hA hx) r) = 0) ∧
      (∀ x ∈ (DW.comap H.subschemeι).radical.ideal
          (⟨H.subschemeι ⁻¹ᵁ A.1, A.2.preimage H.subschemeι⟩ : H.subscheme.affineOpens),
        e x ∈ (DW.comap H.subschemeι).radical.ideal
          (⟨H.subschemeι ⁻¹ᵁ A.1, A.2.preimage H.subschemeι⟩ : H.subscheme.affineOpens)) := by
  have hsurj : Function.Surjective (H.subschemeι.app A.1).hom :=
    Scheme.Hom.app_surjective _ _ A.2
  have hker : ∀ a, (H.subschemeι.app A.1).hom a = 0 ↔ a ∈ H.ideal A := fun a => by
    rw [← H.ker_subschemeι_app A, RingHom.mem_ker]
  obtain ⟨e, he⟩ := exists_derivation_of_surjective (H.subschemeι.app A.1).hom hsurj d
    (fun a ha => by rw [hker] at ha ⊢; exact hH a ha)
  refine ⟨e, he, ?_, ?_⟩
  · intro r
    have : (H.subschemeι ≫ f).appLE R.1 (H.subschemeι ⁻¹ᵁ A.1) (fun x hx => hA hx) r =
        (H.subschemeι.app A.1).hom (f.appLE R.1 A.1 hA r) := by
      have := Scheme.Hom.appLE_comp_appLE H.subschemeι f R.1 A.1 (H.subschemeι ⁻¹ᵁ A.1) hA le_rfl
      rw [Scheme.Hom.app_eq_appLE]
      exact (congrArg (fun F => F.hom r) this).symm
    rw [this, he, hk, map_zero]
  · intro x hx
    obtain ⟨_inst⟩ := nonempty_ratAlgebra (H.subschemeι ≫ f ≫ sB) (H.subschemeι ⁻¹ᵁ A.1)
    have hApp : H.subschemeι.appLE A.1 (H.subschemeι ⁻¹ᵁ A.1) le_rfl = H.subschemeι.app A.1 :=
      (Scheme.Hom.app_eq_appLE _).symm
    rw [Scheme.IdealSheafData.radical_ideal,
      Stacks.IdealSheaf.ideal_comap_appLE DW H.subschemeι A
        ⟨H.subschemeι ⁻¹ᵁ A.1, A.2.preimage H.subschemeι⟩ le_rfl, hApp] at hx ⊢
    refine MMP.Derivation.map_mem_radical e _ ?_ hx
    intro y hy
    obtain ⟨z, hz, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp hy
    rw [he]
    exact Ideal.mem_map_of_mem _ (hDW z hz)

end SubBCAux

open SubBCAux

/-- **Derivations preserving a `B`-submanifold along étale maps.** Let `H` be a `B`-submanifold
of a log smooth `B`-scheme `(W, D_W, f)`, `φ : U ⟶ W` étale, `U_H = U ×_W H` with projection
`φ_H : U_H ⟶ H`, and `Spec R ⊆ B`, `Spec A ⊆ f⁻¹(Spec R)`, `Spec A' ⊆ φ⁻¹(Spec A)` affine opens,
with `I = 𝓘_H(Spec A)`, `A_H = A / I` and `A'_H = A' / IA'`. Then
1. `a' ⊗ δ ↦ a' ext(δ)` is an isomorphism `A' ⊗_A N(A) ≅ N(A')`, where `N` denotes the
   logarithmic derivations relative to `B` preserving `I`, resp. `IA'`;
2. `ā' ⊗ δ̄ ↦ ā' ext(δ̄)` is an isomorphism
   `A'_H ⊗_{A_H} 𝒟_{H/B}(Spec A_H) ≅ 𝒟_{U_H/B}(Spec A'_H)`;
3. for `δ' ∈ N(A')` the induced derivation `δ'_H` of `A'_H` lies in `𝒟_{U_H/B}(Spec A'_H)`;
4. under these isomorphisms the base change of `ρ : δ ↦ δ_H` is `ρ' : δ' ↦ δ'_H`;
5. `ā' ⊗ [δ̄] ↦ [ā' ext(δ̄)]` is an isomorphism `A'_H ⊗_{A_H} coker(ρ) ≅ coker(ρ')`. -/
@[mmp "lem_tzn1_submanifold_derivations_lift_base_change"]
public theorem IsSubmanifoldOverBase.exists_linearEquiv_tensorProduct_logDerivations
    {k : Type u} [Field k] [CharZero k] {B W U : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW)
    {H : W.IdealSheafData} {n : ℕ} (hH : IsSubmanifoldOverBase sB DB f DW H n)
    (φ : U ⟶ W) [Etale φ] (R : B.affineOpens) (A : W.affineOpens) (hA : A.1 ≤ f ⁻¹ᵁ R.1)
    (A' : U.affineOpens) (hA' : A'.1 ≤ φ ⁻¹ᵁ A.1) :
    letI : Algebra Γ(W, A.1) Γ(U, A'.1) := (φ.appLE A.1 A'.1 hA').hom.toAlgebra
    let DH : H.subscheme.IdealSheafData := (DW.comap H.subschemeι).radical
    let φH : pullback φ H.subschemeι ⟶ H.subscheme := pullback.snd φ H.subschemeι
    let AH : H.subscheme.Opens := H.subschemeι ⁻¹ᵁ A.1
    let A'H : (pullback φ H.subschemeι).Opens := pullback.fst φ H.subschemeι ⁻¹ᵁ A'.1
    letI : Algebra Γ(H.subscheme, AH) Γ(pullback φ H.subschemeι, A'H) :=
      (φH.appLE AH A'H (fun x hx => by
        change H.subschemeι (φH x) ∈ A.1
        rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply]
        exact hA' hx)).hom.toAlgebra
    let πA : Γ(W, A.1) →+* Γ(H.subscheme, AH) := (H.subschemeι.app A.1).hom
    let πA' : Γ(U, A'.1) →+* Γ(pullback φ H.subschemeι, A'H) :=
      ((pullback.fst φ H.subschemeι).app A'.1).hom
    let I : Ideal Γ(W, A.1) := H.ideal A
    let I' : Ideal Γ(U, A'.1) := I.map (algebraMap Γ(W, A.1) Γ(U, A'.1))
    let NW : Submodule Γ(W, A.1) (Derivation ℤ Γ(W, A.1) Γ(W, A.1)) := Submodule.span _
      {d | (∃ δ : (PresheafOfModulesOfCommRing.unit A.1.toScheme.presheaf).Derivation
          (A.1.ι ≫ f).c, IsLogDerivation (DW.comap A.1.ι) δ ∧
            ∀ a, d a = A.1.topIso.hom (δ.d (X := op ⊤) (A.1.topIso.inv a))) ∧
        ∀ x ∈ I, d x ∈ I}
    let NU : Submodule Γ(U, A'.1) (Derivation ℤ Γ(U, A'.1) Γ(U, A'.1)) := Submodule.span _
      {d | (∃ δ : (PresheafOfModulesOfCommRing.unit A'.1.toScheme.presheaf).Derivation
          (A'.1.ι ≫ φ ≫ f).c, IsLogDerivation ((DW.comap φ).radical.comap A'.1.ι) δ ∧
            ∀ a, d a = A'.1.topIso.hom (δ.d (X := op ⊤) (A'.1.topIso.inv a))) ∧
        ∀ x ∈ I', d x ∈ I'}
    let MH : Submodule Γ(H.subscheme, AH)
        (Derivation ℤ Γ(H.subscheme, AH) Γ(H.subscheme, AH)) :=
      Submodule.span _
        {d | ∃ δ : (PresheafOfModulesOfCommRing.unit AH.toScheme.presheaf).Derivation
            (AH.ι ≫ H.subschemeι ≫ f).c, IsLogDerivation (DH.comap AH.ι) δ ∧
              ∀ a, d a = AH.topIso.hom (δ.d (X := op ⊤) (AH.topIso.inv a))}
    let MUH : Submodule Γ(pullback φ H.subschemeι, A'H)
        (Derivation ℤ Γ(pullback φ H.subschemeι, A'H) Γ(pullback φ H.subschemeι, A'H)) :=
      Submodule.span _
        {d | ∃ δ : (PresheafOfModulesOfCommRing.unit A'H.toScheme.presheaf).Derivation
            (A'H.ι ≫ φH ≫ H.subschemeι ≫ f).c,
            IsLogDerivation ((DH.comap φH).radical.comap A'H.ι) δ ∧
              ∀ a, d a = A'H.topIso.hom (δ.d (X := op ⊤) (A'H.topIso.inv a))}
    let RH : Submodule Γ(H.subscheme, AH) MH := Submodule.span _
      {e | ∃ d ∈ NW, ∀ a, (e : Derivation ℤ Γ(H.subscheme, AH) Γ(H.subscheme, AH)) (πA a) =
        πA (d a)}
    let RUH : Submodule Γ(pullback φ H.subschemeι, A'H) MUH := Submodule.span _
      {e | ∃ d ∈ NU, ∀ a, (e : Derivation ℤ Γ(pullback φ H.subschemeι, A'H)
        Γ(pullback φ H.subschemeι, A'H)) (πA' a) = πA' (d a)}
    ∃ (e₁ : Γ(U, A'.1) ⊗[Γ(W, A.1)] NW ≃ₗ[Γ(U, A'.1)] NU)
      (e₂ : Γ(pullback φ H.subschemeι, A'H) ⊗[Γ(H.subscheme, AH)] MH
        ≃ₗ[Γ(pullback φ H.subschemeι, A'H)] MUH)
      (e₃ : Γ(pullback φ H.subschemeι, A'H) ⊗[Γ(H.subscheme, AH)] (MH ⧸ RH)
        ≃ₗ[Γ(pullback φ H.subschemeι, A'H)] (MUH ⧸ RUH)),
      (∀ (a' : Γ(U, A'.1)) (d : NW) (a : Γ(W, A.1)),
        (e₁ (a' ⊗ₜ d) : Derivation ℤ Γ(U, A'.1) Γ(U, A'.1)) (algebraMap _ _ a) =
          a' * algebraMap _ _ ((d : Derivation ℤ Γ(W, A.1) Γ(W, A.1)) a)) ∧
      (∀ (a' : Γ(pullback φ H.subschemeι, A'H)) (e : MH) (a : Γ(H.subscheme, AH)),
        (e₂ (a' ⊗ₜ e) : Derivation ℤ Γ(pullback φ H.subschemeι, A'H)
          Γ(pullback φ H.subschemeι, A'H)) (algebraMap _ _ a) =
          a' * algebraMap _ _ ((e : Derivation ℤ Γ(H.subscheme, AH) Γ(H.subscheme, AH)) a)) ∧
      (∀ d' ∈ NU, ∃ e ∈ MUH, ∀ a', e (πA' a') = πA' (d' a')) ∧
      (∀ (a' : Γ(U, A'.1)) (d : NW) (e : MH),
        (∀ a, (e : Derivation ℤ Γ(H.subscheme, AH) Γ(H.subscheme, AH)) (πA a) =
          πA ((d : Derivation ℤ Γ(W, A.1) Γ(W, A.1)) a)) →
        ∀ x, (e₂ (πA' a' ⊗ₜ e) : Derivation ℤ Γ(pullback φ H.subschemeι, A'H)
          Γ(pullback φ H.subschemeι, A'H)) (πA' x) =
            πA' ((e₁ (a' ⊗ₜ d) : Derivation ℤ Γ(U, A'.1) Γ(U, A'.1)) x)) ∧
      (∀ (a' : Γ(pullback φ H.subschemeι, A'H)) (e : MH),
        e₃ (a' ⊗ₜ Submodule.Quotient.mk e) = Submodule.Quotient.mk (e₂ (a' ⊗ₜ e))) := by
  intro DH φH AH A'H πA πA' I I' NW NU MH MUH RH RUH
  letI instA : Algebra Γ(W, A.1) Γ(U, A'.1) := (φ.appLE A.1 A'.1 hA').hom.toAlgebra
  letI instR : Algebra Γ(B, R.1) Γ(W, A.1) := (f.appLE R.1 A.1 hA).hom.toAlgebra
  letI instR' : Algebra Γ(B, R.1) Γ(U, A'.1) :=
    ((algebraMap Γ(W, A.1) Γ(U, A'.1)).comp (algebraMap Γ(B, R.1) Γ(W, A.1))).toAlgebra
  haveI : IsScalarTower Γ(B, R.1) Γ(W, A.1) Γ(U, A'.1) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hfin := LogDerEtaleAux.finiteness hW R A hA
  haveI : IsNoetherianRing Γ(W, A.1) := hfin.1
  haveI : Module.Finite Γ(W, A.1) Ω[Γ(W, A.1)⁄Γ(B, R.1)] := hfin.2
  haveI : Module.FinitePresentation Γ(W, A.1) Ω[Γ(W, A.1)⁄Γ(B, R.1)] :=
    Module.finitePresentation_of_finite _ _
  haveI : Algebra.Etale Γ(W, A.1) Γ(U, A'.1) :=
    RingHom.Etale.toAlgebra
      (HasRingHomProperty.appLE @Etale φ inferInstance ⟨A.1, A.2⟩ ⟨A'.1, A'.2⟩ hA')
  have hJrad : (DW.ideal A).IsRadical :=
    LogDerEtaleAux.isRadical_ideal_of_isReduced DW hW.isReduced A
  have hJfg : (DW.ideal A).FG := IsNoetherian.noetherian _
  have hIfg : I.FG := IsNoetherian.noetherian _
  have hRU : A'.1 ≤ (φ ≫ f) ⁻¹ᵁ R.1 := hA'.trans (φ.preimage_mono hA)
  have hideal : ((DW.comap φ).radical).ideal A' =
      (DW.ideal A).map (algebraMap Γ(W, A.1) Γ(U, A'.1)) := by
    rw [Scheme.IdealSheafData.radical_ideal, Stacks.IdealSheaf.ideal_comap_appLE DW φ A A' hA']
    exact Ideal.radical_eq_iff.2 (LogDerEtaleAux.isRadical_map_of_etale _ hJrad)
  have hr : ∀ r : Γ(B, R.1), ((φ ≫ f).appLE R.1 A'.1 hRU) r =
      algebraMap Γ(B, R.1) Γ(U, A'.1) r := fun r => by
    rw [← Scheme.Hom.appLE_comp_appLE φ f R.1 A.1 A'.1 hA hA']
    rfl
  have hNW : NW = (LogDerEtaleAux.logSub Γ(B, R.1) Γ(W, A.1) (DW.ideal A) ⊓
      LogDerEtaleAux.logSub Γ(B, R.1) Γ(W, A.1) I).map
        (LogDerEtaleAux.toInt Γ(B, R.1) Γ(W, A.1)) := by
    refine span_eq_map_toInt_inf Γ(B, R.1) Γ(W, A.1) _ _ _ ?_
    ext d
    have := Set.ext_iff.mp (LogDerEtaleAux.span_set_eq f R A hA DW) d
    simp only [Set.mem_setOf_eq] at this ⊢
    rw [this]
    exact Iff.rfl
  have hNU : NU = (LogDerEtaleAux.logSub Γ(B, R.1) Γ(U, A'.1)
      ((DW.ideal A).map (algebraMap Γ(W, A.1) Γ(U, A'.1))) ⊓
      LogDerEtaleAux.logSub Γ(B, R.1) Γ(U, A'.1) I').map
        (LogDerEtaleAux.toInt Γ(B, R.1) Γ(U, A'.1)) := by
    refine span_eq_map_toInt_inf Γ(B, R.1) Γ(U, A'.1) _ _ _ ?_
    ext d
    have := Set.ext_iff.mp (LogDerEtaleAux.span_set_eq (φ ≫ f) R A' hRU (DW.comap φ).radical) d
    simp only [Set.mem_setOf_eq, hideal, hr] at this ⊢
    rw [this]
    try exact Iff.rfl
  have h0 := exists_logEquiv_inf Γ(B, R.1) Γ(W, A.1) Γ(U, A'.1) (DW.ideal A) I
      hJfg hIfg
  have h1 := exists_equiv_map_toInt Γ(B, R.1) Γ(W, A.1) Γ(U, A'.1)
    (LogDerEtaleAux.logSub Γ(B, R.1) Γ(W, A.1) (DW.ideal A) ⊓
      LogDerEtaleAux.logSub Γ(B, R.1) Γ(W, A.1) I)
    (LogDerEtaleAux.logSub Γ(B, R.1) Γ(U, A'.1)
      ((DW.ideal A).map (algebraMap Γ(W, A.1) Γ(U, A'.1))) ⊓
      LogDerEtaleAux.logSub Γ(B, R.1) Γ(U, A'.1) I') h0.choose h0.choose_spec
  have h4 := h1 NW NU hNW hNU
  let e₁ := h4.choose
  have he₁ := h4.choose_spec
  have hAHaff : IsAffineOpen AH := A.2.preimage H.subschemeι
  have hA'Haff : IsAffineOpen A'H := A'.2.preimage (pullback.fst φ H.subschemeι)
  have hAH : AH ≤ (H.subschemeι ≫ f) ⁻¹ᵁ R.1 := fun x hx => hA hx
  have hAH' : A'H ≤ pullback.snd φ H.subschemeι ⁻¹ᵁ AH := by
    intro x hx
    change H.subschemeι (pullback.snd φ H.subschemeι x) ∈ A.1
    rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply]
    exact hA' hx
  have h5 := IsLogSmoothOver.exists_linearEquiv_tensorProduct_logDerivations
    (IsLogSmoothOver.subscheme_of_isSubmanifoldOverBase hW hH) (pullback.snd φ H.subschemeι) R
    ⟨AH, hAHaff⟩ hAH ⟨A'H, hA'Haff⟩ hAH'
  dsimp only at h5
  let e₂ := h5.choose
  have he₂ := h5.choose_spec
  have hind : ∀ d ∈ NW, ∃ e ∈ MH, ∀ a, e (πA a) = πA (d a) := by
    intro d hd
    rw [hNW] at hd
    have hd' := Submodule.mem_map.mp hd
    have hd₀ := hd'.choose_spec
    have hdd : d = hd'.choose.restrictScalars ℤ := hd₀.2.symm
    have hmeminf := Submodule.mem_inf.mp hd₀.1
    have hI := exists_induced sB f DW H R A hA d
      (fun r => by rw [hdd]; exact hd'.choose.map_algebraMap r)
      (fun x hx => by rw [hdd]; exact hmeminf.1 x hx)
      (fun x hx => by rw [hdd]; exact hmeminf.2 x hx)
    have hI' := hI.choose_spec
    have hmem : hI.choose ∈ {d : Derivation ℤ Γ(H.subscheme, AH) Γ(H.subscheme, AH) |
        ∃ δ : (PresheafOfModulesOfCommRing.unit AH.toScheme.presheaf).Derivation
            (AH.ι ≫ H.subschemeι ≫ f).c, IsLogDerivation (DH.comap AH.ι) δ ∧
              ∀ a, d a = AH.topIso.hom (δ.d (X := op ⊤) (AH.topIso.inv a))} :=
      (Set.ext_iff.mp (LogDerEtaleAux.span_set_eq (H.subschemeι ≫ f) R ⟨AH, hAHaff⟩ hAH DH)
        hI.choose).mpr ⟨hI'.2.1, hI'.2.2⟩
    exact ⟨hI.choose, Submodule.subset_span hmem, hI'.1⟩
  have hπA'surj : Function.Surjective πA' :=
    Scheme.Hom.app_surjective (pullback.fst φ H.subschemeι) A'.1 A'.2
  letI instAH : Algebra Γ(H.subscheme, AH) Γ(pullback φ H.subschemeι, A'H) :=
    ((pullback.snd φ H.subschemeι).appLE AH A'H hAH').hom.toAlgebra
  have hcomm : ∀ a, algebraMap Γ(H.subscheme, AH) Γ(pullback φ H.subschemeι, A'H) (πA a) =
      πA' (algebraMap Γ(W, A.1) Γ(U, A'.1) a) := fun a =>
    appLE_pullback_comm φ H A.1 A'.1 hA' hAH' a
  have hc := core πA πA' hπA'surj hcomm NW NU MH MUH e₁ e₂ he₁ he₂ hind
  dsimp only at hc
  obtain ⟨e₃, hc₁, hc₂, hc₃⟩ := hc
  exact ⟨e₁, e₂, e₃, he₁, he₂, hc₁, hc₂, hc₃⟩

end MMP
