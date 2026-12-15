module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.Eigensheaf.HorizontalEffectivityGenericFibre
public import MMP.AlgebraicGeometry.Divisor.FibreProduct.SectionsProduct
public import MMP.AlgebraicGeometry.Divisor.FibreProduct.FunctionFieldProductInjective
public import MMP.AlgebraicGeometry.Divisor.FibreProduct.SectionsFinrank
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux

/-!
# Sections on a fibre power of a proper scheme over a field

Let `κ` be a field, `Z` a proper integral normal locally noetherian `κ`-scheme, `N` a Cartier
divisor on `Z` and `Z^s = Z ×_κ ⋯ ×_κ Z` (`s` factors), with projections `p_i`, which we assume
integral and normal. Put `H = H⁰(Z, 𝒪_Z(N))` and `H^{(s)} = H⁰(Z^s, 𝒪(∑ᵢ pᵢ^* N))`, both
`κ`-subspaces of the rational functions. Then `u₁ ⊗ ⋯ ⊗ u_s ↦ ∏ᵢ pᵢ^* uᵢ` is a well-defined
isomorphism of `κ`-vector spaces `H^{⊗_κ s} ≅ H^{(s)}`.

## Main results

* `Mori.Divisor.exists_linearEquiv_piTensorProduct_divisorialSubmodule_sum_pullback`: the
  product map `u₁ ⊗ ⋯ ⊗ u_s ↦ ∏ᵢ pᵢ^* uᵢ` is a `κ`-linear isomorphism `H^{⊗_κ s} ≅ H^{(s)}`.

## Implementation notes

* The fibre power `Z^s` is the wide pullback of `s` copies of `g : Z ⟶ Spec κ`, with
  projections `p_i = Limits.WidePullback.π` and structure morphism `Limits.WidePullback.base`.
* `H` and `H^{(s)}` are the global sections `Mori.Divisor.divisorialSubmodule … ⊤` of
  `𝒪(N)` and `𝒪(∑ᵢ pᵢ^* N)`; `κ` acts on them through `Mori.scalarsToGlobalSections`.
  For a Cartier divisor `𝒪(∑ᵢ pᵢ^* N) = ⊗ᵢ pᵢ^* 𝒪(N)`, so
  `H^{(s)} = H⁰(Z^s, p_1^* 𝒪(N) ⊗ ⋯ ⊗ p_s^* 𝒪(N))`, the form in which [Ambro2004] states the
  isomorphism.
* The pull-back `pᵢ^* u` of a rational function is `functionFieldMap (pᵢ)`, read through the
  identification of rational functions with the function field of an integral scheme. The
  product map is recorded as a `κ`-linear equivalence together with its values on pure tensors; it
  is well defined because `∏ᵢ pᵢ^* uᵢ` lies in `H^{(s)}`.
* [Ambro2004] takes `s ≥ 1`; the isomorphism `H^{⊗_κ s} ≅ H^{(s)}` holds for every `s` (for
  `s = 0` both sides are `κ`).
  The dominance of the projections, needed to pull back rational functions, holds since they are
  flat of finite presentation, and for `s ≥ 1` they have a section.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct

namespace MMP.Mori.Divisor

/-- Global sections of the sheaf of rational functions, read in the function field. -/
private noncomputable abbrev ffEquiv (X : Scheme.{u}) [IsIntegral X] :
    (rationalFunctionsPresheaf X).obj (op ⊤) ≃+* X.functionField :=
  (rationalFunctionsPresheafTopEquiv X).trans (rationalFunctionsEquivFunctionField X)

private theorem ffEquiv_algebraMap {X : Scheme.{u}} [IsIntegral X] (s : Γ(X, ⊤)) :
    ffEquiv X (algebraMap Γ(X, ⊤) ((rationalFunctionsPresheaf X).obj (op ⊤)) s) =
      X.germToFunctionField ⊤ s := by
  apply (rationalFunctionsEquivFunctionField X).symm.injective
  rw [show (rationalFunctionsEquivFunctionField X).symm (ffEquiv X _) = _ from
    RingEquiv.symm_apply_apply _ _]
  funext Z
  have := Helpers_lem_voc_sections_non_positive.germ_eq_rationalFunctionsEquivFunctionField_symm
    (X := X) ⊤ s (by simp) Z trivial
  exact this.symm

private theorem ffEquiv_scalar_smul {κ : Type u} [Field κ] {X : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ Spec (.of κ)) (c : κ) (x : (rationalFunctionsPresheaf X).obj (op ⊤)) :
    ffEquiv X (scalarsToGlobalSections κ sX c • x) =
      (letI := MMP.Mori.functionFieldAlgebra sX; algebraMap κ X.functionField c) *
        ffEquiv X x := by
  rw [Algebra.smul_def, map_mul, ffEquiv_algebraMap]
  rfl

/-- An injective linear map between vector spaces induces an injective map of tensor powers. -/
private theorem injective_piTensorProduct_map {κ : Type*} [Field κ] {ι : Type*} [Fintype ι]
    {A B : Type*} [AddCommGroup A] [Module κ A] [AddCommGroup B] [Module κ B]
    (f : A →ₗ[κ] B) (hf : Function.Injective f) :
    Function.Injective (PiTensorProduct.map (fun _ : ι => f)) := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective f (LinearMap.ker_eq_bot.mpr hf)
  have : (PiTensorProduct.map (fun _ : ι => g)) ∘ₗ (PiTensorProduct.map (fun _ : ι => f)) =
      LinearMap.id := by
    rw [← PiTensorProduct.map_comp]
    simp [hg]
  exact Function.LeftInverse.injective (g := PiTensorProduct.map (fun _ : ι => g))
    fun x => by simpa using LinearMap.congr_fun this x

/-- **The product map on sections of a fibre power is an isomorphism.** Let `g : Z ⟶ Spec κ` be
proper, with `Z` integral, normal and locally noetherian, `N` a Cartier divisor on `Z`, and let
the `s`-th fibre power `Z^s` (projections `p_i`) be integral and normal. Then there is a
`κ`-linear isomorphism `H⁰(Z, 𝒪(N))^{⊗_κ s} ≃ H⁰(Z^s, 𝒪(∑ᵢ pᵢ^* N))` sending
`u₁ ⊗ ⋯ ⊗ u_s` to `∏ᵢ pᵢ^* uᵢ`. -/
@[mmp "lem_msp_power_rank_one_product"]
public theorem exists_linearEquiv_piTensorProduct_divisorialSubmodule_sum_pullback
    {κ : Type u} [Field κ] {Z : Scheme.{u}} [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z]
    (g : Z ⟶ Spec (.of κ)) [IsProper g] (N : Divisor Z) (hN : N.IsCartier) (s : ℕ)
    [IsIntegral (widePullback (Spec (.of κ)) (fun _ : Fin s => Z) (fun _ => g))]
    [IsLocallyNoetherian (widePullback (Spec (.of κ)) (fun _ : Fin s => Z) (fun _ => g))]
    [IsNormal (widePullback (Spec (.of κ)) (fun _ : Fin s => Z) (fun _ => g))]
    [CompactSpace (widePullback (Spec (.of κ)) (fun _ : Fin s => Z) (fun _ => g) : Scheme.{u})]
    [∀ i, IsDominant (WidePullback.π (fun _ : Fin s => g) i)] :
    letI : Module κ (N.divisorialSubmodule ⊤) :=
      Module.compHom _ (scalarsToGlobalSections κ g)
    letI : Module κ ((∑ i, N.pullback (f := WidePullback.π (fun _ : Fin s => g) i) hN
        (fun Zc => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant
          (WidePullback.π (fun _ : Fin s => g) i) N Zc)).divisorialSubmodule ⊤) :=
      Module.compHom _ (scalarsToGlobalSections κ (WidePullback.base (fun _ : Fin s => g)))
    ∃ e : (⨂[κ] _ : Fin s, N.divisorialSubmodule ⊤) ≃ₗ[κ]
        (∑ i, N.pullback (f := WidePullback.π (fun _ : Fin s => g) i) hN
          (fun Zc => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant
            (WidePullback.π (fun _ : Fin s => g) i) N Zc)).divisorialSubmodule ⊤,
      ∀ u : Fin s → N.divisorialSubmodule ⊤,
        rationalFunctionsEquivFunctionField _
            (rationalFunctionsPresheafTopEquiv _ (e (⨂ₜ[κ] i, u i) :
              (rationalFunctionsPresheaf
                (widePullback (Spec (.of κ)) (fun _ : Fin s => Z) (fun _ => g))).obj (op ⊤))) =
          ∏ i, functionFieldMap (WidePullback.π (fun _ : Fin s => g) i)
            (rationalFunctionsEquivFunctionField Z
              (rationalFunctionsPresheafTopEquiv Z (u i : (rationalFunctionsPresheaf Z).obj
                (op ⊤)))) := by
  classical
  letI mH : Module κ (N.divisorialSubmodule ⊤) :=
    Module.compHom _ (scalarsToGlobalSections κ g)
  letI mW : Module κ ((∑ i, N.pullback (f := WidePullback.π (fun _ : Fin s => g) i) hN
        (fun Zc => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant
          (WidePullback.π (fun _ : Fin s => g) i) N Zc)).divisorialSubmodule ⊤) :=
    Module.compHom _ (scalarsToGlobalSections κ (WidePullback.base (fun _ : Fin s => g)))
  letI instZ : Algebra κ Z.functionField := MMP.Mori.functionFieldAlgebra g
  letI instW : Algebra κ
      (widePullback (Spec (.of κ)) (fun _ : Fin s => Z) (fun _ => g) : Scheme.{u}).functionField :=
    MMP.Mori.functionFieldAlgebra (WidePullback.base (fun _ : Fin s => g))
  obtain ⟨Φ, hΦ⟩ := exists_multilinearMap_divisorialSubmodule_sum_pullback_prod
    (Y := fun _ : Fin s => Z) (fun _ => g) (fun _ => N) (fun _ => hN)
  obtain ⟨φ, hφ, hφinj⟩ :=
    AlgebraicGeometry.exists_injective_linearMap_piTensorProduct_functionField_widePullback
      (Y := fun _ : Fin s => Z) (fun _ => g)
  obtain ⟨hfdH, -⟩ := pushforward_divisorialSheaf_isLocallyFreeOfRank_finrank g N hN
  obtain ⟨hfdW, hrank⟩ :=
    finiteDimensional_and_finrank_divisorialSubmodule_sum_pullback_eq_pow g N hN s
  let ι : N.divisorialSubmodule ⊤ →ₗ[κ] Z.functionField :=
    { toFun := fun x => ffEquiv Z x.1
      map_add' := fun x y => by simp
      map_smul' := fun c x => by
        change ffEquiv Z (scalarsToGlobalSections κ g c • x.1) = _
        rw [ffEquiv_scalar_smul]
        rfl }
  let ev : (∑ i, N.pullback (f := WidePullback.π (fun _ : Fin s => g) i) hN
        (fun Zc => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant
          (WidePullback.π (fun _ : Fin s => g) i) N Zc)).divisorialSubmodule ⊤ →ₗ[κ]
      (widePullback (Spec (.of κ)) (fun _ : Fin s => Z) (fun _ => g) : Scheme.{u}).functionField :=
    { toFun := fun x => ffEquiv _ x.1
      map_add' := fun x y => by simp
      map_smul' := fun c x => by
        change ffEquiv _ (scalarsToGlobalSections κ (WidePullback.base (fun _ : Fin s => g)) c •
          x.1) = _
        rw [ffEquiv_scalar_smul]
        rfl }
  have hι : Function.Injective ι := fun x y h =>
    Subtype.ext ((ffEquiv Z).injective h)
  have hev : Function.Injective ev := fun x y h =>
    Subtype.ext ((ffEquiv _).injective h)
  let pr := PiTensorProduct.lift Φ
  have hcomm : φ ∘ₗ PiTensorProduct.map (fun _ : Fin s => ι) = ev ∘ₗ pr := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro u
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      PiTensorProduct.map_tprod, PiTensorProduct.lift_tprod, LinearMap.id_apply]
    rw [hφ, PiTensorProduct.lift.tprod]
    exact (hΦ u).symm
  have hinj : Function.Injective pr := by
    have h1 : Function.Injective (φ ∘ₗ PiTensorProduct.map (fun _ : Fin s => ι)) :=
      hφinj.comp (injective_piTensorProduct_map ι hι)
    rw [hcomm] at h1
    exact fun a b h => h1 (by simp only [LinearMap.comp_apply]; rw [h])
  haveI := hfdH
  haveI := hfdW
  let b := Basis.piTensorProduct (fun _ : Fin s => Module.finBasis κ (N.divisorialSubmodule ⊤))
  haveI : Module.Finite κ (⨂[κ] _ : Fin s, N.divisorialSubmodule ⊤) := Module.Finite.of_basis b
  have hfr : Module.finrank κ (⨂[κ] _ : Fin s, N.divisorialSubmodule ⊤) =
      Module.finrank κ (N.divisorialSubmodule ⊤) ^ s := by
    rw [Module.finrank_eq_card_basis b]
    simp
  have hbij : Function.Bijective pr :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hfr.trans hrank.symm)).mp
      hinj⟩
  refine ⟨LinearEquiv.ofBijective pr hbij, fun u => ?_⟩
  have h2 : pr (⨂ₜ[κ] i, u i) = Φ u := PiTensorProduct.lift.tprod u
  rw [show (LinearEquiv.ofBijective pr hbij) (⨂ₜ[κ] i, u i) = Φ u from h2]
  exact hΦ u

end MMP.Mori.Divisor
