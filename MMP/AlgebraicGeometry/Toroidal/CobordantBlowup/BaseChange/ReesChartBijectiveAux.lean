module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_cb_blowup_base_change_rees_model_chart_iso`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_cb_blowup_base_change_rees_model_chart_iso` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_cb_blowup_base_change_rees_model_chart_iso

universe u

open CategoryTheory AlgebraicGeometry LaurentPolynomial TensorProduct




lemma coeff_C_mul_T_aux {A : Type*} [CommRing A] (a : A) (n m : ℤ) :
    (C a * T n).coeff m = if m = n then a else 0 := by
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
  simp [Finsupp.single_apply, eq_comm]

lemma mapRingHom_C_mul_T_aux {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : R)
    (n : ℤ) : AddMonoidAlgebra.mapRingHom ℤ f (C a * T n : R[T;T⁻¹]) = C (f a) * T n := by
  rw [← single_eq_C_mul_T, ← single_eq_C_mul_T]
  exact AddMonoidAlgebra.mapRingHom_single f n a

lemma eq_sum_aux {R : Type*} [CommRing R] (u : R[T;T⁻¹]) :
    u = ∑ a ∈ u.coeff.support, C (u.coeff a) * T a := by
  apply LaurentPolynomial.ext
  intro b
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply]
  simp only [coeff_C_mul_T_aux]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · simpa using h

lemma coeff_C_mul_aux {R : Type*} [CommRing R] (r : R) (x : R[T;T⁻¹]) (n : ℤ) :
    (C r * x).coeff n = r * x.coeff n := by
  have h : (C r : R[T;T⁻¹]) = AddMonoidAlgebra.single 0 r := rfl
  rw [h]
  exact AddMonoidAlgebra.coeff_single_zero_mul x r n

lemma scalarTensor_aux {R R'' : Type*} [CommRing R] [CommRing R''] [Algebra R R'']
    (r : R'') (ℓ : R[T;T⁻¹]) :
    AddMonoidAlgebra.scalarTensorEquiv R R'' (r ⊗ₜ[R] ℓ) =
      C r * AddMonoidAlgebra.mapRingHom ℤ (algebraMap R R'') ℓ := by
  rw [AddMonoidAlgebra.scalarTensorEquiv_tmul]
  apply LaurentPolynomial.ext
  intro n
  have : (C r * AddMonoidAlgebra.mapRingHom ℤ (algebraMap R R'') ℓ).coeff n =
      r * algebraMap R R'' (ℓ.coeff n) := by
    rw [coeff_C_mul_aux]
    simp
  rw [this]
  simp [AddMonoidAlgebra.mapAlgHom]

/-- A homomorphism `R'' ⊗[R] A → A''` given by `r ⊗ a ↦ r · ψ(a)` is bijective when `R''` is flat
over `R` and every coefficient of an element of `A''` lies in the `R''`-span of the images of the
coefficients of `A` in the same degree. -/
lemma bijective_of_coeff_mem_span {R R'' : Type*} [CommRing R] [CommRing R'']
    [Algebra R R''] [Module.Flat R R'']
    (A : Subalgebra R R[T;T⁻¹]) (A'' : Subalgebra R'' R''[T;T⁻¹])
    (φ : R'' ⊗[R] A →ₐ[R''] A'')
    (hφ : ∀ (r : R'') (a : A), (φ (r ⊗ₜ a) : R''[T;T⁻¹]) =
      C r * AddMonoidAlgebra.mapRingHom ℤ (algebraMap R R'') (a : R[T;T⁻¹]))
    (hsurj : ∀ p ∈ A'', ∀ n : ℤ, p.coeff n ∈
      Submodule.span R'' {x : R'' | ∃ c : R, C c * T n ∈ A ∧ algebraMap R R'' c = x}) :
    Function.Bijective φ := by
  constructor
  · let Θ := AddMonoidAlgebra.scalarTensorEquiv R R'' (M := ℤ)
    have hinj : Function.Injective (LinearMap.lTensor R'' (A.val.toLinearMap)) :=
      Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
    have key : ∀ x, ((φ x : A'') : R''[T;T⁻¹]) =
        Θ (LinearMap.lTensor R'' A.val.toLinearMap x) := by
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul r a =>
        rw [hφ]
        simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, Subalgebra.val_apply, Θ]
        rw [scalarTensor_aux]
      | add x y hx hy => rw [map_add, Subalgebra.coe_add, hx, hy, map_add, map_add]
    intro x y hxy
    apply hinj
    apply Θ.injective
    rw [← key, ← key, hxy]
  · let ρ : R'' ⊗[R] A →ₐ[R''] R''[T;T⁻¹] := A''.val.comp φ
    have hCmem : ∀ r : R'', C r ∈ ρ.range := fun r => ⟨r ⊗ₜ 1, by
      show ((φ (r ⊗ₜ 1) : A'') : R''[T;T⁻¹]) = _
      rw [hφ]
      simp⟩
    have hmono : ∀ n : ℤ, ∀ c ∈ Submodule.span R''
        {x : R'' | ∃ c : R, C c * T n ∈ A ∧ algebraMap R R'' c = x}, C c * T n ∈ ρ.range := by
      intro n c hc
      induction hc using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨c0, hc0, rfl⟩ := hx
        refine ⟨1 ⊗ₜ ⟨_, hc0⟩, ?_⟩
        show ((φ (1 ⊗ₜ ⟨_, hc0⟩) : A'') : R''[T;T⁻¹]) = _
        rw [hφ]
        simp [mapRingHom_C_mul_T_aux]
      | zero => simpa using ρ.range.zero_mem
      | add x y _ _ hx hy => rw [map_add, add_mul]; exact add_mem hx hy
      | smul a x _ hx => rw [smul_eq_mul, map_mul, mul_assoc]; exact mul_mem (hCmem a) hx
    intro p
    have hp : (p : R''[T;T⁻¹]) ∈ ρ.range := by
      rw [eq_sum_aux (p : R''[T;T⁻¹])]
      exact sum_mem fun n _ => hmono n _ (hsurj _ p.2 n)
    obtain ⟨x, hx⟩ := hp
    exact ⟨x, Subtype.ext hx⟩

lemma etale_appLE_of_isOpenImmersion_resLE {W W'' : Scheme.{u}}
    (g : W'' ⟶ W) (U : W.affineOpens)
    (U'' : W''.affineOpens) (hU : U''.1 ≤ g ⁻¹ᵁ U.1)
    [IsOpenImmersion (g.resLE U.1 U''.1 hU)] :
    (g.appLE U.1 U''.1 hU).hom.Etale := by
  haveI : IsAffine (U.1 : Scheme) := U.2
  haveI : IsAffine (U''.1 : Scheme) := U''.2
  have h := (g.resLE U.1 U''.1 hU).etale_appLE (U := ⊤) (isAffineOpen_top _) (V := ⊤)
    (isAffineOpen_top _) (by simp)
  have e := Scheme.Hom.resLE_appLE g hU ⊤ ⊤ (by simp)
  rw [e] at h
  exact (Scheme.Hom.appLE_congr g (U := U.1.ι ''ᵁ ⊤) (U' := U.1) (V := U''.1.ι ''ᵁ ⊤)
    (V' := U''.1) (by simpa using hU) (by simp) (by simp) (fun f => f.hom.Etale)).1 h




end Helpers_lem_tzn1_cb_blowup_base_change_rees_model_chart_iso
