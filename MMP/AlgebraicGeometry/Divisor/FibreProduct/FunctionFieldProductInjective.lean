module
public import Mathlib
public import MMP.Attr
public import MMP.Formalized.lem_msp_power_rank_one_product_affine_chart
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.Basic

/-!
# The product map on function fields of a fibre product over a field

Let `κ` be a field and `Y i ⟶ Spec κ` (`i : ι`, `ι` finite) a finite family of integral
`κ`-schemes whose fibre product `W = ∏_κ Y i` is integral, with dominant projections
`p_i : W ⟶ Y i`. Then the `κ`-linear map `κ(Y₁) ⊗_κ ⋯ ⊗_κ κ(Y_s) → κ(W)`,
`u₁ ⊗ ⋯ ⊗ u_s ↦ ∏ᵢ pᵢ^* uᵢ`, is injective.

For non-empty affine opens `U i ⊆ Y i` with rings `C i = Γ(Y i, U i)`, the tensor product
`⨂ᵢ C i` is the ring of sections of the non-empty affine open `⋂ᵢ pᵢ⁻¹(U i)` of the integral `W`,
hence a domain with fraction field `κ(W)`; and `⨂ᵢ κ(Y i)` is its localisation at the pure
tensors of non-zero elements, which embeds in the fraction field.

## Main results

* `AlgebraicGeometry.exists_injective_linearMap_piTensorProduct_functionField_widePullback`:
  the product map `⨂[κ] i, κ(Y i) → κ(W)` is an injective `κ`-linear map.

## Implementation notes

* The fibre product is `Limits.widePullback (Spec κ) Y f`, with projections
  `Limits.WidePullback.π f i` and structure morphism `Limits.WidePullback.base f`; for the
  fibre power of a single `g : Z ⟶ Spec κ` take `Y = fun _ : Fin s => Z` and `f = fun _ => g`.
* The `κ`-algebra structures on the function fields are those induced by the structure
  morphisms to `Spec κ`, and `pᵢ^*` is `AlgebraicGeometry.functionFieldMap`.
* The map is recorded as a `κ`-linear map together with its values on pure tensors, which
  determine it.
* [Ambro2004] states this for the fibre power of a normal integral proper `κ`-scheme; normality and
  properness are not needed, and the factors may differ. For `ι` empty both sides are `κ`.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace AlgebraicGeometry

private theorem exists_algHom_piTensorProduct_prod {κ : Type*} [CommSemiring κ] {ι : Type*}
    [Fintype ι] {A : ι → Type*} [∀ i, CommSemiring (A i)] [∀ i, Algebra κ (A i)]
    {S : Type*} [CommSemiring S] [Algebra κ S] (g : ∀ i, A i →ₐ[κ] S) :
    ∃ φ : (⨂[κ] i, A i) →ₐ[κ] S, ∀ a : ∀ i, A i, φ (⨂ₜ[κ] i, a i) = ∏ i, g i (a i) := by
  classical
  let M : MultilinearMap κ A S :=
    (MultilinearMap.mkPiAlgebra κ ι S).compLinearMap fun i => (g i).toLinearMap
  have hM : ∀ a, M a = ∏ i, g i (a i) := fun a => by simp [M]
  refine ⟨PiTensorProduct.liftAlgHom M ?_ ?_, fun a => ?_⟩
  · simp [hM]
  · intro x y; simp [hM, Finset.prod_mul_distrib]
  · simp [PiTensorProduct.liftAlgHom_apply, hM]

private theorem exists_algHom_piTensorProduct_map {κ : Type*} [CommSemiring κ] {ι : Type*}
    [Fintype ι] {C K : ι → Type*} [∀ i, CommSemiring (C i)] [∀ i, CommSemiring (K i)]
    [∀ i, Algebra κ (C i)] [∀ i, Algebra κ (K i)] [∀ i, Algebra (C i) (K i)]
    [∀ i, IsScalarTower κ (C i) (K i)] :
    ∃ j : (⨂[κ] i, C i) →ₐ[κ] ⨂[κ] i, K i,
      ∀ a : ∀ i, C i, j (⨂ₜ[κ] i, a i) = ⨂ₜ[κ] i, algebraMap (C i) (K i) (a i) := by
  let M : MultilinearMap κ C (⨂[κ] i, K i) :=
    (PiTensorProduct.tprod κ (s := K)).compLinearMap
      fun i => (IsScalarTower.toAlgHom κ (C i) (K i)).toLinearMap
  have hM : ∀ a, M a = ⨂ₜ[κ] i, algebraMap (C i) (K i) (a i) := fun a => rfl
  refine ⟨PiTensorProduct.liftAlgHom M ?_ ?_, fun a => ?_⟩
  · rw [hM]; simp [PiTensorProduct.one_def]; rfl
  · intro x y
    simp only [hM]
    simp
    rfl
  · simp [PiTensorProduct.liftAlgHom_apply, hM]

/-- If each `K i` is the fraction field of `C i` and `ψ` is injective on the image of `⨂ C i`,
then `ψ` is injective on `⨂ K i`: every element becomes a tensor of integral elements after
multiplication by a pure tensor of non-zero integral elements, which is a unit. -/
private theorem injective_of_piTensorProduct_isFractionRing {κ : Type*} [Field κ] {ι : Type*}
    [Fintype ι] {C K : ι → Type*} [∀ i, CommRing (C i)] [∀ i, Field (K i)]
    [∀ i, Algebra κ (C i)] [∀ i, Algebra κ (K i)] [∀ i, Algebra (C i) (K i)]
    [∀ i, IsScalarTower κ (C i) (K i)] [∀ i, IsFractionRing (C i) (K i)] [∀ i, Nontrivial (C i)]
    {T : Type*} [CommRing T] [Algebra κ T] (ψ : (⨂[κ] i, K i) →ₐ[κ] T)
    (j : (⨂[κ] i, C i) →ₐ[κ] ⨂[κ] i, K i)
    (hj : ∀ a : ∀ i, C i, j (⨂ₜ[κ] i, a i) = ⨂ₜ[κ] i, algebraMap (C i) (K i) (a i))
    (hψ : Function.Injective (ψ.comp j)) : Function.Injective ψ := by
  classical
  have key : ∀ x : ⨂[κ] i, K i, ∃ (c : ⨂[κ] i, C i) (δ : ∀ i, nonZeroDivisors (C i)),
      x * (⨂ₜ[κ] i, algebraMap (C i) (K i) (δ i : C i)) = j c := by
    intro x
    induction x using PiTensorProduct.induction_on with
    | smul_tprod r u =>
      choose p hp using fun i => IsLocalization.surj (nonZeroDivisors (C i)) (u i)
      refine ⟨r • ⨂ₜ[κ] i, (p i).1, fun i => (p i).2, ?_⟩
      rw [smul_mul_assoc, PiTensorProduct.tprod_mul_tprod, map_smul, hj]
      congr 2
      funext i
      exact hp i
    | add x y hx hy =>
      obtain ⟨c, δ, hc⟩ := hx
      obtain ⟨c', δ', hc'⟩ := hy
      refine ⟨c * (⨂ₜ[κ] i, (δ' i : C i)) + c' * (⨂ₜ[κ] i, (δ i : C i)),
        fun i => δ i * δ' i, ?_⟩
      have e : (⨂ₜ[κ] i, algebraMap (C i) (K i) ((δ i * δ' i : nonZeroDivisors (C i)) : C i)) =
          (⨂ₜ[κ] i, algebraMap (C i) (K i) (δ i : C i)) *
            (⨂ₜ[κ] i, algebraMap (C i) (K i) (δ' i : C i)) := by
        rw [PiTensorProduct.tprod_mul_tprod]
        congr 1
        funext i
        simp
      rw [e, map_add, map_mul, map_mul, hj, hj, ← hc, ← hc']
      ring
  refine (injective_iff_map_eq_zero ψ).2 fun x hx => ?_
  obtain ⟨c, δ, hc⟩ := key x
  have h0 : ψ (j c) = 0 := by rw [← hc, map_mul, hx, zero_mul]
  have : c = 0 := hψ (by simpa using h0)
  rw [this, map_zero] at hc
  have hU : (⨂ₜ[κ] i, algebraMap (C i) (K i) (δ i : C i)) *
      (⨂ₜ[κ] i, (algebraMap (C i) (K i) (δ i : C i))⁻¹) = 1 := by
    rw [PiTensorProduct.tprod_mul_tprod, PiTensorProduct.one_def]
    congr 1
    funext i
    exact mul_inv_cancel₀ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (δ i).2)
  calc x = x * ((⨂ₜ[κ] i, algebraMap (C i) (K i) (δ i : C i)) *
      (⨂ₜ[κ] i, (algebraMap (C i) (K i) (δ i : C i))⁻¹)) := by rw [hU, mul_one]
    _ = 0 := by rw [← mul_assoc, hc, zero_mul]

/-- The map of function fields of a dominant morphism sends the germ of a section to the germ of
its pull-back. -/
private theorem functionFieldMap_germToFunctionField {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsIntegral X] [IsIntegral Y] [IsDominant f] (V : Y.Opens) [Nonempty V] (W : X.Opens)
    [Nonempty W] (hVW : W ≤ f ⁻¹ᵁ V) (s : Γ(Y, V)) :
    functionFieldMap f (Y.germToFunctionField V s) =
      X.germToFunctionField W (f.appLE V W hVW s) := by
  simp only [functionFieldMap, Scheme.germToFunctionField, TopCat.Presheaf.stalkCongr_hom,
    Scheme.Hom.appLE, ← ConcreteCategory.comp_apply, Category.assoc,
    TopCat.Presheaf.germ_res]
  erw [TopCat.Presheaf.germ_stalkSpecializes_assoc, Scheme.Hom.germ_stalkMap]

/-- The `κ`-linearity of the extension of function fields along a dominant morphism over
`Spec κ`, with the structure morphism of the source given by an equation. -/
private theorem isScalarTower_functionFieldMap_of_comp_eq {κ : Type u} [Field κ]
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (sX : X ⟶ Spec (.of κ))
    (sY : Y ⟶ Spec (.of κ)) (p : Y ⟶ X) [IsDominant p] (h : p ≫ sX = sY) :
    letI := MMP.Mori.functionFieldAlgebra sX
    letI := MMP.Mori.functionFieldAlgebra sY
    letI := MMP.Mori.functionFieldMapAlgebra p
    IsScalarTower κ X.functionField Y.functionField := by
  subst h
  exact MMP.Mori.isScalarTower_functionFieldMap sX p

/-- **The product map on function fields of a fibre product is injective.** Let
`f i : Y i ⟶ Spec κ` be a finite family of integral `κ`-schemes whose fibre product
`W = widePullback (Spec κ) Y f` is integral, with dominant projections `pᵢ`. Then there is an
injective `κ`-linear map `⨂[κ] i, κ(Y i) →ₗ[κ] κ(W)` sending `⨂ₜ i, uᵢ` to `∏ i, pᵢ^* uᵢ`. -/
@[mmp "lem_msp_power_rank_one_product_injective"]
public theorem exists_injective_linearMap_piTensorProduct_functionField_widePullback
    {κ : Type u} [Field κ] {ι : Type} [Fintype ι] {Y : ι → Scheme.{u}}
    (f : ∀ i, Y i ⟶ Spec (.of κ)) [∀ i, IsIntegral (Y i)]
    [IsIntegral (widePullback (Spec (.of κ)) Y f : Scheme.{u})]
    [∀ i, IsDominant (WidePullback.π f i)] :
    letI : ∀ i, Algebra κ (Y i).functionField := fun i => MMP.Mori.functionFieldAlgebra (f i)
    letI : Algebra κ (widePullback (Spec (.of κ)) Y f : Scheme.{u}).functionField :=
      MMP.Mori.functionFieldAlgebra (WidePullback.base f)
    ∃ φ : (⨂[κ] i, (Y i).functionField) →ₗ[κ]
        (widePullback (Spec (.of κ)) Y f : Scheme.{u}).functionField,
      (∀ u : ∀ i, (Y i).functionField,
        φ (⨂ₜ[κ] i, u i) = ∏ i, functionFieldMap (WidePullback.π f i) (u i)) ∧
      Function.Injective φ := by
  classical
  letI instY : ∀ i, Algebra κ (Y i).functionField := fun i => MMP.Mori.functionFieldAlgebra (f i)
  letI instW : Algebra κ (widePullback (Spec (.of κ)) Y f : Scheme.{u}).functionField :=
    MMP.Mori.functionFieldAlgebra (WidePullback.base f)
  have hex : ∀ i, ∃ V : (Y i).Opens, IsAffineOpen V ∧ (V : Set (Y i)).Nonempty := by
    intro i
    obtain ⟨x⟩ := (inferInstance : Nonempty (Y i))
    obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (X := Y i) (x := x)
      (U := ⊤) trivial
    exact ⟨V, hV, x, hxV⟩
  choose U hU hne using hex
  obtain ⟨hWne, hWaff, e, he⟩ :=
    nonempty_isAffineOpen_and_exists_algEquiv_piTensorProduct_iInf_preimage f U hU hne
  haveI : ∀ i, Nonempty (U i) := fun i => (hne i).to_subtype
  haveI hWn : Nonempty (⨅ i, WidePullback.π f i ⁻¹ᵁ U i :
      (widePullback (Spec (.of κ)) Y f : Scheme.{u}).Opens) := hWne.to_subtype
  letI algC : ∀ i, Algebra κ Γ(Y i, U i) := fun i => MMP.Mori.sectionAlgebra (f i) (U i)
  letI algD : Algebra κ Γ(widePullback (Spec (.of κ)) Y f, ⨅ i, WidePullback.π f i ⁻¹ᵁ U i) :=
    MMP.Mori.sectionAlgebra (WidePullback.base f) _
  haveI stC : ∀ i, IsScalarTower κ Γ(Y i, U i) (Y i).functionField := fun i =>
    MMP.Mori.isScalarTower_section_functionField (f i) (U i)
  haveI frC : ∀ i, IsFractionRing Γ(Y i, U i) (Y i).functionField := fun i =>
    functionField_isFractionRing_of_isAffineOpen (Y i) (U i) (hU i)
  haveI stD : IsScalarTower κ
      Γ(widePullback (Spec (.of κ)) Y f, ⨅ i, WidePullback.π f i ⁻¹ᵁ U i)
      (widePullback (Spec (.of κ)) Y f : Scheme.{u}).functionField :=
    MMP.Mori.isScalarTower_section_functionField (WidePullback.base f) _
  have hπ : ∀ i, WidePullback.π f i ≫ f i = WidePullback.base f :=
    fun i => WidePullback.π_arrow f i
  let g : ∀ i, (Y i).functionField →ₐ[κ]
      (widePullback (Spec (.of κ)) Y f : Scheme.{u}).functionField := fun i =>
    letI := MMP.Mori.functionFieldMapAlgebra (WidePullback.π f i)
    haveI := isScalarTower_functionFieldMap_of_comp_eq (f i) (WidePullback.base f)
      (WidePullback.π f i) (hπ i)
    IsScalarTower.toAlgHom κ (Y i).functionField
      (widePullback (Spec (.of κ)) Y f : Scheme.{u}).functionField
  have hg : ∀ i u, g i u = functionFieldMap (WidePullback.π f i) u := fun i u => rfl
  obtain ⟨ψ, hψ⟩ := exists_algHom_piTensorProduct_prod g
  obtain ⟨j, hj⟩ := exists_algHom_piTensorProduct_map (κ := κ) (C := fun i => Γ(Y i, U i))
    (K := fun i => (Y i).functionField)
  have hinj : Function.Injective ψ := by
    refine injective_of_piTensorProduct_isFractionRing (C := fun i => Γ(Y i, U i))
      (K := fun i => (Y i).functionField) ψ j hj ?_
    let germ : Γ(widePullback (Spec (.of κ)) Y f, ⨅ i, WidePullback.π f i ⁻¹ᵁ U i) →ₐ[κ]
        (widePullback (Spec (.of κ)) Y f : Scheme.{u}).functionField :=
      IsScalarTower.toAlgHom κ _ _
    have hgerm : Function.Injective germ :=
      Scheme.germToFunctionField_injective _ (⨅ i, WidePullback.π f i ⁻¹ᵁ U i)
    have hcomp : (ψ.comp j).toLinearMap = (germ.comp e.toAlgHom).toLinearMap := by
      apply PiTensorProduct.ext
      refine MultilinearMap.ext fun a => ?_
      simp only [LinearMap.compMultilinearMap_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply]
      rw [hj, hψ]
      show _ = germ (e (⨂ₜ[κ] i, a i))
      rw [he, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hg]
      exact functionFieldMap_germToFunctionField _ (U i) _ _ (a i)
    have : (ψ.comp j) = germ.comp e.toAlgHom := AlgHom.toLinearMap_injective hcomp
    rw [this]
    exact hgerm.comp e.injective
  exact ⟨ψ.toLinearMap, fun u => hψ u, hinj⟩

end AlgebraicGeometry
