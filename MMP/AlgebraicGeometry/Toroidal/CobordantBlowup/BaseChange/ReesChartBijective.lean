module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.BaseChange.ReesChartVertex
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealBaseChange
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealQuasiCoherent
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.ReesAlgebraIntegralClosure
import all MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealSmoothPullback

/-!
# The chart homomorphism of the Rees model is bijective over an open immersion

Let `g : W'' ⟶ W` be a morphism of schemes, `K` an ideal sheaf on `W`, `d ≥ 1`, and let `U ⊆ W`,
`U'' ⊆ g⁻¹(U)` be affine opens, with `R = Γ(W, U)` and `R'' = Γ(W'', U'')`, and Rees algebras
`A = A(K^{1/d})(U)` and `A'' = A((K 𝒪_{W''})^{1/d})(U'')`. The chart homomorphism
`φ : R'' ⊗_R A → A''`, `r ⊗ g s^{-e} ↦ r (g^* g) s^{-e}`, of
`exists_algHom_tensorProduct_weightedReesAlgebra` is bijective as soon as the restriction `U'' → U`
of `g` is an open immersion. Then `R → R''` is flat, the ideals of sections of weight `e` satisfy
`J_e(K 𝒪_{W''}, d)(U'') = J_e(K, d)(U) R''`, and by flatness
`J_e(K, d)(U) ⊗_R R'' → J_e(K, d)(U) R''` is injective. So `φ` is bijective in each degree.

## Main results

* `bijective_algHom_tensorProduct_weightedReesAlgebra`: if `g.resLE U U'' _` is an open immersion,
  then every `R''`-algebra homomorphism `R'' ⊗_R A → A''` given on pure tensors by
  `r ⊗ a ↦ r · g^*(a)` is bijective.

## Implementation notes

* In the source, `g` is the structure map of the base change `W''` of a log smooth `B`-scheme `W`
  along a base modification `(B'', D'') → (B, D_B)`, and `U''` lies in `f''⁻¹(B'' ∖ D'')`. On that
  open `g` is an isomorphism onto an open subscheme of `W`
  (`IsNormalizedBaseChange.exists_normalization_pullback`), so `g.resLE U U'' _` is an open
  immersion. That is the only property of the setting the argument uses, and it is the hypothesis
  here.
* Since the chart homomorphism is determined by its values on pure tensors, the statement
  quantifies over every `R''`-algebra homomorphism with that formula. It applies to the
  homomorphism obtained from `exists_algHom_tensorProduct_weightedReesAlgebra`. The conventions are
  those of that lemma: the tensor product is `R'' ⊗_R A`, the `R`-algebra structure on `R''` is
  given by `g.appLE U U'' _`, and `K 𝒪_{W''}` is `K.comap g`.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

open CategoryTheory AlgebraicGeometry LaurentPolynomial TensorProduct

universe u

namespace MMP

private lemma coeff_C_mul_T_aux {A : Type*} [CommRing A] (a : A) (n m : ℤ) :
    (C a * T n).coeff m = if m = n then a else 0 := by
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
  simp [Finsupp.single_apply, eq_comm]

private lemma mapRingHom_C_mul_T_aux {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : R)
    (n : ℤ) : AddMonoidAlgebra.mapRingHom ℤ f (C a * T n : R[T;T⁻¹]) = C (f a) * T n := by
  rw [← single_eq_C_mul_T, ← single_eq_C_mul_T]
  exact AddMonoidAlgebra.mapRingHom_single f n a

private lemma eq_sum_aux {R : Type*} [CommRing R] (u : R[T;T⁻¹]) :
    u = ∑ a ∈ u.coeff.support, C (u.coeff a) * T a := by
  apply LaurentPolynomial.ext
  intro b
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply]
  simp only [coeff_C_mul_T_aux]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · simpa using h

private lemma coeff_C_mul_aux {R : Type*} [CommRing R] (r : R) (x : R[T;T⁻¹]) (n : ℤ) :
    (C r * x).coeff n = r * x.coeff n := by
  have h : (C r : R[T;T⁻¹]) = AddMonoidAlgebra.single 0 r := rfl
  rw [h]
  exact AddMonoidAlgebra.coeff_single_zero_mul x r n

private lemma scalarTensor_aux {R R'' : Type*} [CommRing R] [CommRing R''] [Algebra R R'']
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
private lemma bijective_of_coeff_mem_span {R R'' : Type*} [CommRing R] [CommRing R'']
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

private lemma etale_appLE_of_isOpenImmersion_resLE {W W'' : Scheme.{u}}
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

/-- The ideal of sections of weight `e` commutes with an étale restriction of affine opens. -/
private lemma weightedSectionIdeal_ideal_comap_eq_map {W W'' : Scheme.{u}}
    (g : W'' ⟶ W) (K : W.IdealSheafData) {d : ℕ} (hd : 0 < d) (U : W.affineOpens)
    (U'' : W''.affineOpens) (hU : U''.1 ≤ g ⁻¹ᵁ U.1)
    (hE : (g.appLE U.1 U''.1 hU).hom.Etale) (e : ℤ) :
    (weightedSectionIdeal (K.comap g) d e).ideal U'' =
      ((weightedSectionIdeal K d e).ideal U).map (g.appLE U.1 U''.1 hU).hom := by
  letI : Algebra Γ(W, U.1) Γ(W'', U''.1) := (g.appLE U.1 U''.1 hU).hom.toAlgebra
  haveI : Algebra.Etale Γ(W, U.1) Γ(W'', U''.1) := hE
  haveI : Algebra.Smooth Γ(W, U.1) Γ(W'', U''.1) := inferInstance
  apply le_antisymm
  · intro x hx
    have hKW : (K.comap g).ideal U'' = (K.ideal U).map (algebraMap Γ(W, U.1) Γ(W'', U''.1)) :=
      Stacks.IdealSheaf.ideal_comap_appLE K g U U'' hU
    refine mem_map_of_isIntegral (K.ideal U) ((weightedSectionIdeal K d e).ideal U) d e ?_ x ?_
    · intro p hp
      have h5 := (Set.ext_iff.1 (integralClosure_adjoin_eq_weightedReesAlgebra K hd U) p).1 hp
      exact h5 e
    · have hmem : C x * T (-e) ∈ weightedReesAlgebra (K.comap g) d U'' := by
        intro e'
        rw [coeff_C_mul_T_aux]
        split_ifs with h'
        · have : e' = e := by omega
          subst this
          exact hx
        · exact zero_mem _
      have h3 := integralClosure_adjoin_eq_weightedReesAlgebra (K.comap g) hd U''
      rw [hKW] at h3
      exact (Set.ext_iff.1 h3 (C x * T (-e))).2 hmem
  · have h1 := (Scheme.IdealSheafData.le_def.1 (comap_weightedSectionIdeal_le g K hd e)) U''
    rw [Stacks.IdealSheaf.ideal_comap_appLE _ g U U'' hU] at h1
    exact h1

/-- The subalgebra generated by the Rees algebra has the same elements. -/
private lemma mem_adjoin_weightedReesAlgebra_iff_aux {X : Scheme.{u}} (K : X.IdealSheafData)
    {d : ℕ} (hd : 0 < d) (U : X.affineOpens) (x : Γ(X, U)[T;T⁻¹]) :
    x ∈ Algebra.adjoin Γ(X, U) (weightedReesAlgebra K d U : Set Γ(X, U)[T;T⁻¹]) ↔
      x ∈ weightedReesAlgebra K d U := by
  obtain ⟨S, hS⟩ := (coe_weightedSectionIdeal_ideal_and_exists_subalgebra K hd).2 U
  have : (weightedReesAlgebra K d U : Set Γ(X, U)[T;T⁻¹]) = (S : Set Γ(X, U)[T;T⁻¹]) := by
    rw [← hS]; rfl
  rw [this, Algebra.adjoin_eq]
  rw [← hS]; rfl

private lemma monomial_mem_weightedReesAlgebra_aux {X : Scheme.{u}} (K : X.IdealSheafData)
    {d : ℕ} (U : X.affineOpens) (c : Γ(X, U)) (e : ℤ)
    (hc : c ∈ (weightedSectionIdeal K d e).ideal U) :
    (C c * T (-e) : Γ(X, U)[T;T⁻¹]) ∈ weightedReesAlgebra K d U := by
  intro e'
  rw [coeff_C_mul_T_aux]
  split_ifs with h
  · have : e' = e := by omega
    subst this
    exact hc
  · exact zero_mem _

/-- Let `g : W'' ⟶ W`, `K` an ideal sheaf on `W`, `d ≥ 1`, and `U ⊆ W`, `U'' ⊆ g⁻¹(U)` affine
opens such that the restriction `U'' → U` of `g` is an open immersion. Put `R = Γ(W, U)`,
`R'' = Γ(W'', U'')`, `A = A(K^{1/d})(U)` and `A'' = A((K 𝒪_{W''})^{1/d})(U'')`. Then every
homomorphism of `R''`-algebras `φ : R'' ⊗_R A → A''` with `φ(r ⊗ a) = r · g^*(a)` is bijective. -/
@[mmp "lem_tzn1_cb_blowup_base_change_rees_model_chart_iso"]
public theorem bijective_algHom_tensorProduct_weightedReesAlgebra {W W'' : Scheme.{u}}
    (g : W'' ⟶ W) (K : W.IdealSheafData) {d : ℕ} (hd : 0 < d) (U : W.affineOpens)
    (U'' : W''.affineOpens) (hU : U''.1 ≤ g ⁻¹ᵁ U.1)
    [IsOpenImmersion (g.resLE U.1 U''.1 hU)] :
    letI : Algebra Γ(W, U) Γ(W'', U'') := (g.appLE U.1 U''.1 hU).hom.toAlgebra
    ∀ φ : Γ(W'', U'') ⊗[Γ(W, U)]
        Algebra.adjoin Γ(W, U) (weightedReesAlgebra K d U : Set Γ(W, U)[T;T⁻¹]) →ₐ[Γ(W'', U'')]
        Algebra.adjoin Γ(W'', U'')
          (weightedReesAlgebra (K.comap g) d U'' : Set Γ(W'', U'')[T;T⁻¹]),
      (∀ (r : Γ(W'', U'')) (a : Algebra.adjoin Γ(W, U)
          (weightedReesAlgebra K d U : Set Γ(W, U)[T;T⁻¹])),
        (φ (r ⊗ₜ a) : Γ(W'', U'')[T;T⁻¹]) =
          C r * AddMonoidAlgebra.mapRingHom ℤ (g.appLE U.1 U''.1 hU).hom
            (a : Γ(W, U)[T;T⁻¹])) →
      Function.Bijective φ := by
  letI : Algebra Γ(W, U) Γ(W'', U'') := (g.appLE U.1 U''.1 hU).hom.toAlgebra
  intro φ hφ
  have hE := etale_appLE_of_isOpenImmersion_resLE g U U'' hU
  haveI : Algebra.Etale Γ(W, U) Γ(W'', U'') := hE
  haveI : Module.Flat Γ(W, U) Γ(W'', U'') := inferInstance
  refine bijective_of_coeff_mem_span _ _ φ hφ ?_
  intro p hp n
  have hp' : p ∈ weightedReesAlgebra (K.comap g) d U'' :=
    (mem_adjoin_weightedReesAlgebra_iff_aux _ hd U'' p).1 hp
  have h1 := hp' (-n)
  rw [neg_neg, weightedSectionIdeal_ideal_comap_eq_map g K hd U U'' hU hE (-n)] at h1
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨c, hc, rfl⟩
  refine ⟨c, ?_, rfl⟩
  have := monomial_mem_weightedReesAlgebra_aux K U c (-n) hc
  rw [neg_neg] at this
  exact Algebra.subset_adjoin this

end MMP
