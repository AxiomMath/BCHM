module
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Defs
public import MMP.AlgebraicGeometry.Toroidal.Action.TorusAction
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealFiltration
public import MMP.AlgebraicGeometry.Toroidal.Chart.BoundaryIdealAux

/-!
# Torus actions lift to the cobordant blow-up

Let `k` be a field, `B` a `k`-scheme, `(W, D_W, f)` a log `B`-scheme with `f : W → B`, and `T` a
smooth group `k`-scheme acting on `(W, D_W, f)` (`IsLogAction`). Let `K` be an ideal sheaf on `W`,
`d` a natural number and `J = K^{1/d}`, with ideals of sections `J_e` (`weightedSectionIdeal`) and
Rees algebra `A(J) ⊆ 𝒪_W[s, s⁻¹]`. Let `σ : W' → W` be the cobordant blow-up of `W` along `J`
(`IsCobordantBlowup`), with exceptional coordinate `s` and with the action of `𝔾ₘ` on `W'` given by
the grading of `A(J)`, and suppose that all the `J_e` are `T`-stable. Write `act : T × W → W` for
the action map and `λ` for the coordinate of `𝔾ₘ`. Then the lifted action of `T × 𝔾ₘ` on
`Spec_W A(J)` (`liftedCoaction`: `act^*` on `𝒪_W` and `s ↦ λ⁻¹ s`) preserves `W'`. It is an action
on the log `B`-scheme `(W', (σ⁻¹(D_W) ∪ V(s))_red, f ∘ σ)`, for which `σ` is equivariant (`T × 𝔾ₘ`
acting on `W` through `T`), and its restriction to `𝔾ₘ = {1} × 𝔾ₘ` is the action of `𝔾ₘ` on `W'`
given by the grading of `A(J)`.

## Main results

* `IsCobordantBlowup.exists_liftedAction`: the lifted action of `T × 𝔾ₘ` exists on the cobordant
  blow-up `W'`, makes `σ` equivariant, sends `s` to `λ⁻¹ s`, restricts on `𝔾ₘ` to the action of
  `𝔾ₘ` on `W'` given by the grading of `A(J)`, and is an action on the log `B`-scheme
  `(W', (σ⁻¹(D_W) ∪ V(s))_red, f ∘ σ)`.

## Implementation notes

* The lifted action is recorded by the two properties which determine it: `σ` is equivariant for
  the projection `T × 𝔾ₘ → T`, and `a^*(s) = λ⁻¹ · pr^*(s)`, where `a, pr : (T × 𝔾ₘ) × W' → W'` are
  the lifted action map and the projection. Since `A(J) ⊆ 𝒪_W[s, s⁻¹]` and `s` is a
  non-zero-divisor, these force the coaction on `A(J)` to be the restriction of `liftedCoaction`.
  The restriction to `𝔾ₘ` is taken along `λ ↦ (1, λ)`.
* The acting object is a smooth group object `T` of `Over (Spec k)`, of which a split torus is a
  special case. The group structure identifies the action map with the projection by the
  automorphism `(t, x) ↦ (t, t · x)`, and smoothness makes preimages of reduced subschemes reduced,
  which is what makes the boundary `(σ⁻¹(D_W) ∪ V(s))_red` stable.
* The statement assumes neither that `W` is log smooth nor that `J` is a centre: the lifted action
  only uses the `T`-stability of the `J_e`. Log smoothness of `W'` is
  `IsCobordantBlowup.isLogSmoothOver`.
* The construction uses only that `A(J)(U)` is the subalgebra of `𝒪_W(U)[s, s⁻¹]` of the Laurent
  polynomials whose coefficient of `s^{-e}` lies in `J_e(U)`; this holds for every `d`, so `d = 0`
  is allowed. Over an affine open of the product `T × W` lying over affine opens of `W` for both
  the projection and the action, the cobordant blow-up of the projection and the Rees algebra of
  the pulled back ideals give a morphism to the blow-up over the action, and these morphisms glue
  because `s` is a non-zero-divisor.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*,
  arXiv:2007.13846]
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

section Helpers

open CategoryTheory.Limits TensorProduct TopologicalSpace Opposite

private lemma coeff_C_mul_T₀ {A : Type*} [CommRing A] (a : A) (n m : ℤ) :
    (C a * T n).coeff m = if m = n then a else 0 := by
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
  simp [Finsupp.single_apply, eq_comm]

/-- Coefficientwise image of a Laurent polynomial. -/
private noncomputable abbrev lmap {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') :
    R[T;T⁻¹] →+* R'[T;T⁻¹] := AddMonoidAlgebra.mapRingHom ℤ φ

private lemma lmap_coeff {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')
    (p : R[T;T⁻¹]) (n : ℤ) : (lmap φ p).coeff n = φ (p.coeff n) := by
  simp [lmap, AddMonoidAlgebra.mapRingHom]

private lemma lmap_C_mul_T {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')
    (a : R) (n : ℤ) : lmap φ (C a * T n) = C (φ a) * T n := by
  apply LaurentPolynomial.ext
  intro m
  rw [lmap_coeff, coeff_C_mul_T₀, coeff_C_mul_T₀]
  split_ifs <;> simp

private lemma coeff_C_mul₀ {R : Type*} [CommRing R] (r : R) (q : R[T;T⁻¹]) (n : ℤ) :
    (C r * q).coeff n = r * q.coeff n := by
  have : C r * q = r • q := by
    rw [Algebra.smul_def]; rfl
  rw [this]
  simp

private lemma lmap_C {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')
    (a : R) : lmap φ (C a) = C (φ a) := by
  simpa using lmap_C_mul_T φ a 0

/-- A Laurent polynomial is the sum of its monomials. -/
private lemma eq_sum_monomials {A : Type*} [CommRing A] (p : A[T;T⁻¹]) :
    p = p.coeff.support.sum (fun n => C (p.coeff n) * T n) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_single p]
  rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← single_eq_C_mul_T]

private lemma mem_of_monomials_mem {A : Type*} [CommRing A] (S : AddSubgroup A[T;T⁻¹])
    (p : A[T;T⁻¹]) (h : ∀ n, C (p.coeff n) * T n ∈ S) : p ∈ S := by
  rw [eq_sum_monomials p]
  exact S.sum_mem fun n _ => h n

/-- The sections `A(J)(U)` of a Rees-like algebra: the subalgebra of `R[T;T⁻¹]` of the Laurent
polynomials whose coefficient of `T^{-e}` lies in `J e`. -/
private structure IsRees {R : Type*} [CommRing R] (J : ℤ → Ideal R)
    (A : Subalgebra R R[T;T⁻¹]) : Prop where
  mem_iff : ∀ p : R[T;T⁻¹], p ∈ A ↔ ∀ e : ℤ, p.coeff (-e) ∈ J e
  T_mem : (T 1 : R[T;T⁻¹]) ∈ A

section Rees

variable {R : Type*} [CommRing R] {J : ℤ → Ideal R} {A : Subalgebra R R[T;T⁻¹]}

private lemma IsRees.monomial_mem_iff (hA : IsRees J A) (c : R) (e : ℤ) :
    (C c * T (-e) : R[T;T⁻¹]) ∈ A ↔ c ∈ J e := by
  rw [hA.mem_iff]
  constructor
  · intro h
    have := h e
    rwa [coeff_C_mul_T₀, if_pos rfl] at this
  · intro h e'
    rw [coeff_C_mul_T₀]
    split_ifs with h'
    · have : e' = e := by omega
      rwa [this]
    · exact zero_mem _

private lemma IsRees.T_isSMulRegular (hA : IsRees J A) :
    IsSMulRegular A (⟨T 1, hA.T_mem⟩ : A) := by
  intro a b h
  apply Subtype.ext
  have h' : (T 1 : R[T;T⁻¹]) * a.1 = T 1 * b.1 := congrArg Subtype.val h
  have h2 := congrArg (fun z => (T (-1) : R[T;T⁻¹]) * z) h'
  have e : (T (-1) : R[T;T⁻¹]) * T 1 = 1 := by rw [← T_add]; simp
  simp only [← mul_assoc, e, one_mul] at h2
  exact h2

end Rees

section Base

variable {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R']
  {J : ℤ → Ideal R} {A : Subalgebra R R[T;T⁻¹]} {A' : Subalgebra R' R'[T;T⁻¹]}

private lemma IsRees.map_mem (hA : IsRees J A)
    (hA' : IsRees (fun e => (J e).map (algebraMap R R')) A') (p : R[T;T⁻¹]) (hp : p ∈ A) :
    lmap (algebraMap R R') p ∈ A' := by
  rw [hA'.mem_iff]
  intro e
  rw [lmap_coeff]
  exact Ideal.mem_map_of_mem _ ((hA.mem_iff p).1 hp e)

/-- The map `A(J) → A(J R')` induced by `R → R'`. -/
private noncomputable def reesMap (hA : IsRees J A)
    (hA' : IsRees (fun e => (J e).map (algebraMap R R')) A') : A →+* A' where
  toFun p := ⟨lmap (algebraMap R R') p.1, hA.map_mem hA' _ p.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' := fun x y => Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' := fun x y => Subtype.ext (map_add _ _ _)

private lemma reesMap_coe (hA : IsRees J A)
    (hA' : IsRees (fun e => (J e).map (algebraMap R R')) A') (p : A) :
    ((reesMap hA hA' p : A') : R'[T;T⁻¹]) = lmap (algebraMap R R') p := rfl

/-- Every element of `A(J R')` is an `R'`-linear combination of images of elements of `A(J)`. -/
private lemma IsRees.mem_span_image (hA : IsRees J A)
    (hA' : IsRees (fun e => (J e).map (algebraMap R R')) A') (p : R'[T;T⁻¹]) (hp : p ∈ A') :
    p ∈ Submodule.span R' (lmap (algebraMap R R') '' (A : Set R[T;T⁻¹])) := by
  refine mem_of_monomials_mem
    (Submodule.span R' (lmap (algebraMap R R') '' (A : Set R[T;T⁻¹]))).toAddSubgroup p ?_
  intro n
  have hc : p.coeff n ∈ (J (-n)).map (algebraMap R R') := by
    have := (hA'.mem_iff p).1 hp (-n)
    simpa using this
  change C (p.coeff n) * T n ∈ Submodule.span R' (lmap (algebraMap R R') '' (A : Set R[T;T⁻¹]))
  have key : ∀ c ∈ (J (-n)).map (algebraMap R R'),
      C c * T n ∈ Submodule.span R' (lmap (algebraMap R R') '' (A : Set R[T;T⁻¹])) := by
    intro c hc
    induction hc using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      refine Submodule.subset_span ⟨C g * T n, ?_, ?_⟩
      · have := (hA.monomial_mem_iff g (-n)).2 hg
        simpa using this
      · rw [lmap_C_mul_T]
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, add_mul]
      exact add_mem hx hy
    | smul a x _ hx =>
      have : C (a • x) * T n = a • (C x * T n) := by
        rw [smul_eq_mul, map_mul, mul_assoc, Algebra.smul_def]
        rfl
      rw [this]
      exact Submodule.smul_mem _ a hx
  exact key _ hc

/-- The identification `R[s, s⁻¹] ⊗[R] R' ≃ R'[s, s⁻¹]`. -/
private noncomputable def thetaAlg (R R' : Type*) [CommRing R] [CommRing R'] [Algebra R R'] :
    R[T;T⁻¹] ⊗[R] R' ≃ₐ[R] R'[T;T⁻¹] :=
  (Algebra.TensorProduct.comm R R[T;T⁻¹] R').trans
    ((AddMonoidAlgebra.scalarTensorEquiv R R').restrictScalars R)

private lemma thetaAlg_coeff {R R' : Type*} [CommRing R] [CommRing R'] [Algebra R R']
    (ℓ : R[T;T⁻¹]) (r : R') (n : ℤ) :
    (thetaAlg R R' (ℓ ⊗ₜ[R] r)).coeff n = r * algebraMap R R' (ℓ.coeff n) := by
  show ((AddMonoidAlgebra.scalarTensorEquiv R R') (r ⊗ₜ[R] ℓ)).coeff n = _
  rw [AddMonoidAlgebra.scalarTensorEquiv_tmul]
  simp [AddMonoidAlgebra.mapAlgHom]

/-- Flat base change of Rees-like algebras: `A(J R') = A(J) ⊗_R R'`. -/
private theorem IsRees.isPullback_spec [Module.Flat R R'] (hA : IsRees J A)
    (hA' : IsRees (fun e => (J e).map (algebraMap R R')) A') :
    IsPullback (Spec.map (CommRingCat.ofHom (reesMap hA hA')))
      (Spec.map (CommRingCat.ofHom (algebraMap R' A')))
      (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))) := by
  letI : Algebra A A' := (reesMap hA hA').toAlgebra
  haveI : IsScalarTower R A A' := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    refine Subtype.ext ?_
    show ((algebraMap R A' x : A') : R'[T;T⁻¹]) = lmap (algebraMap R R') (algebraMap R R[T;T⁻¹] x)
    have h1 : ((algebraMap R A' x : A') : R'[T;T⁻¹]) = algebraMap R R'[T;T⁻¹] x := rfl
    have h2 : algebraMap R R[T;T⁻¹] x = C x := rfl
    rw [h1, h2, IsScalarTower.algebraMap_apply R R' R'[T;T⁻¹], lmap_C]
    rfl
  haveI : IsScalarTower R R' A' := inferInstance
  let L : A ⊗[R] R' →ₐ[A] A' :=
    Algebra.TensorProduct.lift (Algebra.ofId A A') (IsScalarTower.toAlgHom R R' A')
      (fun _ _ => Commute.all _ _)
  have hL : ∀ x : A ⊗[R] R', ((L x : A') : R'[T;T⁻¹]) =
      thetaAlg R R' (Algebra.TensorProduct.map A.val (AlgHom.id R R') x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      rw [map_add, map_add, map_add, Subalgebra.coe_add, hx, hy]
    | tmul a r =>
      apply LaurentPolynomial.ext
      intro n
      rw [Algebra.TensorProduct.map_tmul, thetaAlg_coeff]
      have e1 : ((L (a ⊗ₜ[R] r) : A') : R'[T;T⁻¹]) = C r * lmap (algebraMap R R') a.1 := by
        simp only [L, Algebra.TensorProduct.lift_tmul]
        show ((reesMap hA hA' a * algebraMap R' A' r : A') : R'[T;T⁻¹]) = _
        rw [Subalgebra.coe_mul, reesMap_coe, mul_comm]
        rfl
      rw [e1, coeff_C_mul₀, lmap_coeff]
      rfl
  have hmap_inj : Function.Injective (Algebra.TensorProduct.map A.val (AlgHom.id R R')) :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := R') A.val.toLinearMap
      Subtype.val_injective
  have hinj : Function.Injective L := by
    intro x y hxy
    have h := congrArg (fun z : A' => (z : R'[T;T⁻¹])) hxy
    simp only [hL] at h
    exact hmap_inj ((thetaAlg R R').injective h)
  have hsurj : Function.Surjective L := by
    intro q
    have key : ∀ z ∈ Submodule.span R' (lmap (algebraMap R R') '' (A : Set R[T;T⁻¹])),
        ∃ x : A ⊗[R] R', ((L x : A') : R'[T;T⁻¹]) = z := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨p, hp, rfl⟩ := hz
        refine ⟨(⟨p, hp⟩ : A) ⊗ₜ[R] 1, ?_⟩
        simp only [L, Algebra.TensorProduct.lift_tmul]
        show ((reesMap hA hA' ⟨p, hp⟩ * algebraMap R' A' 1 : A') : R'[T;T⁻¹]) = _
        rw [Subalgebra.coe_mul, reesMap_coe, map_one, Subalgebra.coe_one, mul_one]
      | zero => exact ⟨0, by simp⟩
      | add y z _ _ hy hz =>
        obtain ⟨x, hx⟩ := hy
        obtain ⟨x', hx'⟩ := hz
        exact ⟨x + x', by rw [map_add, Subalgebra.coe_add, hx, hx']⟩
      | smul r y _ hy =>
        obtain ⟨x, hx⟩ := hy
        refine ⟨x * ((1 : A) ⊗ₜ[R] r), ?_⟩
        rw [map_mul, Subalgebra.coe_mul, hx]
        have : ((L ((1 : A) ⊗ₜ[R] r) : A') : R'[T;T⁻¹]) = C r := by
          simp only [L, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
          rfl
        rw [this, Algebra.smul_def]
        rw [mul_comm]
        rfl
    obtain ⟨x, hx⟩ := key q.1 (hA.mem_span_image hA' q.1 q.2)
    exact ⟨x, Subtype.ext hx⟩
  let e : A ⊗[R] R' ≃ₗ[A] A' := LinearEquiv.ofBijective L.toLinearMap ⟨hinj, hsurj⟩
  haveI : Algebra.IsPushout R A R' A' :=
    ⟨IsBaseChange.of_equiv e (fun x => by
      show L ((1 : A) ⊗ₜ[R] x) = _
      simp only [L, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      rfl)⟩
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isPushout R A R' A')

/-- The ideal of the vertex of a Rees-like algebra: `A_{>0} · A`. -/
private noncomputable def reesVertex {R : Type*} [CommRing R] (A : Subalgebra R R[T;T⁻¹]) :
    Submodule R R[T;T⁻¹] :=
  (Subalgebra.toSubmodule A ⊓ Submodule.span R (T '' Set.Iio 0)) * Subalgebra.toSubmodule A

private lemma C_mul_T_mem_span_Iio {R : Type*} [CommRing R] (c : R) {n : ℤ} (hn : n < 0) :
    (C c * T n : R[T;T⁻¹]) ∈ Submodule.span R (T '' Set.Iio (0 : ℤ)) := by
  have : (C c * T n : R[T;T⁻¹]) = c • T n := by
    rw [Algebra.smul_def]; rfl
  rw [this]
  exact Submodule.smul_mem _ c (Submodule.subset_span ⟨n, hn, rfl⟩)

private lemma coeff_eq_zero_of_mem_span_Iio {R : Type*} [CommRing R] {m : R[T;T⁻¹]}
    (hm : m ∈ Submodule.span R (T '' Set.Iio (0 : ℤ))) {n : ℤ} (hn : 0 ≤ n) :
    m.coeff n = 0 := by
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    have hk' : k < 0 := hk
    have := coeff_C_mul_T₀ (1 : R) k n
    rw [map_one, one_mul] at this
    rw [this, if_neg (by omega)]
  | zero => simp
  | add x y _ _ hx hy => simp [AddMonoidAlgebra.coeff_add, hx, hy]
  | smul a x _ hx =>
    have : a • x = C a * x := by rw [Algebra.smul_def]; rfl
    rw [this, coeff_C_mul₀, hx, mul_zero]

private lemma lmap_mem_span_Iio {R R' : Type*} [CommRing R] [CommRing R'] [Algebra R R']
    {m : R[T;T⁻¹]} (hm : m ∈ Submodule.span R (T '' Set.Iio (0 : ℤ))) :
    lmap (algebraMap R R') m ∈ Submodule.span R' (T '' Set.Iio (0 : ℤ)) := by
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    have : lmap (algebraMap R R') (T k) = T k := by
      simpa using lmap_C_mul_T (algebraMap R R') 1 k
    rw [this]
    exact Submodule.subset_span ⟨k, hk, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    have : a • x = C a * x := by rw [Algebra.smul_def]; rfl
    rw [this, map_mul, lmap_C]
    have h2 : (C (algebraMap R R' a) : R'[T;T⁻¹]) * lmap (algebraMap R R') x =
        (algebraMap R R' a) • lmap (algebraMap R R') x := by
      rw [Algebra.smul_def]; rfl
    rw [h2]
    exact Submodule.smul_mem _ _ hx

/-- The vertex ideal maps into the vertex ideal. -/
private lemma IsRees.lmap_mem_reesVertex (hA : IsRees J A)
    (hA' : IsRees (fun e => (J e).map (algebraMap R R')) A') (p : R[T;T⁻¹])
    (hp : p ∈ reesVertex A) : lmap (algebraMap R R') p ∈ reesVertex A' := by
  unfold reesVertex at hp ⊢
  refine Submodule.mul_induction_on hp (fun m hm n hn => ?_) (fun x y hx hy => ?_)
  · rw [map_mul]
    exact Submodule.mul_mem_mul ⟨hA.map_mem hA' _ hm.1, lmap_mem_span_Iio hm.2⟩
      (hA.map_mem hA' _ hn)
  · rw [map_add]; exact add_mem hx hy

/-- A monomial of negative degree of `A(J R')` lies in the ideal generated by the images of the
vertex ideal of `A(J)`. -/
private lemma IsRees.monomial_mem_span (hA : IsRees J A)
    (hA' : IsRees (fun e => (J e).map (algebraMap R R')) A') {n : ℤ} (hn : n < 0) (c : R')
    (hc : (C c * T n : R'[T;T⁻¹]) ∈ A') :
    ∃ z : A', (z : R'[T;T⁻¹]) = C c * T n ∧
      z ∈ Ideal.span (reesMap hA hA' '' {y : A | (y : R[T;T⁻¹]) ∈ reesVertex A}) := by
  have hc' : c ∈ (J (-n)).map (algebraMap R R') := by
    have := (hA'.monomial_mem_iff c (-n)).1 (by simpa using hc)
    exact this
  induction hc' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    have hmem : (C g * T n : R[T;T⁻¹]) ∈ A := by
      have := (hA.monomial_mem_iff g (-n)).2 hg
      simpa using this
    have hy : (⟨C g * T n, hmem⟩ : A).1 ∈ reesVertex A := by
      have := Submodule.mul_mem_mul (show (C g * T n : R[T;T⁻¹]) ∈
        Subalgebra.toSubmodule A ⊓ Submodule.span R (T '' Set.Iio (0 : ℤ)) from
        ⟨hmem, C_mul_T_mem_span_Iio g hn⟩) (show (1 : R[T;T⁻¹]) ∈ Subalgebra.toSubmodule A from
        A.one_mem)
      simpa [reesVertex] using this
    refine ⟨reesMap hA hA' ⟨C g * T n, hmem⟩, ?_, Ideal.subset_span ⟨_, hy, rfl⟩⟩
    rw [reesMap_coe]
    exact lmap_C_mul_T _ _ _
  | zero => exact ⟨0, by simp, zero_mem _⟩
  | add x y hx' hy' hx hy =>
    obtain ⟨z₁, h₁, i₁⟩ := hx (by simpa using (hA'.monomial_mem_iff x (-n)).2 hx')
    obtain ⟨z₂, h₂, i₂⟩ := hy (by simpa using (hA'.monomial_mem_iff y (-n)).2 hy')
    exact ⟨z₁ + z₂, by rw [Subalgebra.coe_add, h₁, h₂, map_add, add_mul], add_mem i₁ i₂⟩
  | smul a x hx' hx =>
    obtain ⟨z, h, i⟩ := hx (by simpa using (hA'.monomial_mem_iff x (-n)).2 hx')
    refine ⟨algebraMap R' A' a * z, ?_, Ideal.mul_mem_left _ _ i⟩
    rw [Subalgebra.coe_mul, h, smul_eq_mul, map_mul, mul_assoc]
    rfl

/-- The vertex ideal of `A(J R')` is generated by the images of the vertex ideal of `A(J)`. -/
private lemma IsRees.reesVertex_le_span (hA : IsRees J A)
    (hA' : IsRees (fun e => (J e).map (algebraMap R R')) A') (x : A')
    (hx : (x : R'[T;T⁻¹]) ∈ reesVertex A') :
    x ∈ Ideal.span (reesMap hA hA' '' {y : A | (y : R[T;T⁻¹]) ∈ reesVertex A}) := by
  set I := Ideal.span (reesMap hA hA' '' {y : A | (y : R[T;T⁻¹]) ∈ reesVertex A}) with hI
  -- elements of `A'_{>0}` lie in `I`
  have hpos : ∀ m : R'[T;T⁻¹], m ∈ A' → m ∈ Submodule.span R' (T '' Set.Iio (0 : ℤ)) →
      ∃ z : A', (z : R'[T;T⁻¹]) = m ∧ z ∈ I := by
    intro m hm hm2
    have hn : ∀ n : ℤ, ∃ z : A', (z : R'[T;T⁻¹]) = C (m.coeff n) * T n ∧ z ∈ I := by
      intro n
      by_cases hneg : n < 0
      · refine hA.monomial_mem_span hA' hneg _ ?_
        have hc : m.coeff n ∈ (J (-n)).map (algebraMap R R') := by
          have := (hA'.mem_iff m).1 hm (-n)
          simpa using this
        have := (hA'.monomial_mem_iff (m.coeff n) (-n)).2 hc
        simpa using this
      · refine ⟨0, ?_, zero_mem _⟩
        rw [coeff_eq_zero_of_mem_span_Iio hm2 (by omega)]
        simp
    choose z hz1 hz2 using hn
    refine ⟨m.coeff.support.sum z, ?_, Ideal.sum_mem _ fun n _ => hz2 n⟩
    have h := map_sum A'.val z m.coeff.support
    change (m.coeff.support.sum z : A').1 = _
    refine h.trans ?_
    conv_rhs => rw [eq_sum_monomials m]
    exact Finset.sum_congr rfl fun n _ => hz1 n
  have key : ∀ w ∈ reesVertex A', ∃ z : A', (z : R'[T;T⁻¹]) = w ∧ z ∈ I := by
    intro w hw
    refine Submodule.mul_induction_on hw (fun m hm n hn => ?_) (fun x y hx hy => ?_)
    · obtain ⟨z, hz, hzI⟩ := hpos m hm.1 hm.2
      exact ⟨z * ⟨n, hn⟩, by rw [Subalgebra.coe_mul, hz], Ideal.mul_mem_right _ _ hzI⟩
    · obtain ⟨z₁, h₁, i₁⟩ := hx
      obtain ⟨z₂, h₂, i₂⟩ := hy
      exact ⟨z₁ + z₂, by rw [Subalgebra.coe_add, h₁, h₂], add_mem i₁ i₂⟩
  obtain ⟨z, hz, hzI⟩ := key _ hx
  rwa [← Subtype.ext hz]

end Base

section HomExt

variable {R : Type*} [CommRing R] {J : ℤ → Ideal R} {A : Subalgebra R R[T;T⁻¹]}

private lemma IsRees.exists_pow_mul_mem (hA : IsRees J A) (S : Subring A)
    (hR : ∀ r : R, algebraMap R A r ∈ S) (hs : (⟨T 1, hA.T_mem⟩ : A) ∈ S) (p : A) :
    ∃ N : ℕ, (⟨T 1, hA.T_mem⟩ : A) ^ N * p ∈ S := by
  set s : A := ⟨T 1, hA.T_mem⟩ with hs_def
  -- monomials
  have hmono : ∀ (n : ℤ) (c : R) (h : (C c * T n : R[T;T⁻¹]) ∈ A),
      ∃ N : ℕ, s ^ N * (⟨C c * T n, h⟩ : A) ∈ S := by
    intro n c h
    by_cases hn : 0 ≤ n
    · refine ⟨0, ?_⟩
      rw [pow_zero, one_mul]
      have : (⟨C c * T n, h⟩ : A) = algebraMap R A c * s ^ n.toNat := by
        apply Subtype.ext
        simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, hs_def]
        rw [T_pow, mul_one, Int.toNat_of_nonneg hn]
        rfl
      rw [this]
      exact S.mul_mem (hR c) (S.pow_mem hs _)
    · refine ⟨(-n).toNat, ?_⟩
      have : s ^ (-n).toNat * (⟨C c * T n, h⟩ : A) = algebraMap R A c := by
        apply Subtype.ext
        simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, hs_def]
        rw [T_pow, mul_one, Int.toNat_of_nonneg (by omega), ← mul_assoc, mul_comm (T _), mul_assoc,
          ← T_add]
        simp
      rw [this]
      exact hR c
  have hadd : ∀ x y : A, (∃ N : ℕ, s ^ N * x ∈ S) → (∃ N : ℕ, s ^ N * y ∈ S) →
      ∃ N : ℕ, s ^ N * (x + y) ∈ S := by
    rintro x y ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
    refine ⟨N₁ + N₂, ?_⟩
    have e1 : s ^ (N₁ + N₂) * x = s ^ N₂ * (s ^ N₁ * x) := by rw [pow_add]; ring
    have e2 : s ^ (N₁ + N₂) * y = s ^ N₁ * (s ^ N₂ * y) := by rw [pow_add]; ring
    rw [mul_add, e1, e2]
    exact S.add_mem (S.mul_mem (S.pow_mem hs _) h₁) (S.mul_mem (S.pow_mem hs _) h₂)
  obtain ⟨p, hp⟩ := p
  have hm : ∀ n, (C (p.coeff n) * T n : R[T;T⁻¹]) ∈ A := fun n => by
    have := (hA.monomial_mem_iff (p.coeff n) (-n)).2 (by simpa using (hA.mem_iff p).1 hp (-n))
    simpa using this
  let m : ℤ → A := fun n => ⟨C (p.coeff n) * T n, hm n⟩
  have hsum : ∀ t : Finset ℤ, ∃ N : ℕ, s ^ N * (t.sum m) ∈ S := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨0, by simp [S.zero_mem]⟩
    | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact hadd _ _ (hmono _ _ _) ih
  have : (⟨p, hp⟩ : A) = p.coeff.support.sum m := by
    apply Subtype.ext
    have h := map_sum A.val m p.coeff.support
    exact (eq_sum_monomials p).trans h.symm
  rw [this]
  exact hsum _

/-- Two ring homomorphisms out of `A(J)` agreeing on `R` and on `s = T 1`, with `s` a
non-zero-divisor in the target, are equal. -/
private lemma IsRees.hom_ext (hA : IsRees J A) {Γ : Type*} [CommRing Γ] (ψ₁ ψ₂ : A →+* Γ)
    (hR : ∀ r : R, ψ₁ (algebraMap R A r) = ψ₂ (algebraMap R A r))
    (hs : ψ₁ ⟨T 1, hA.T_mem⟩ = ψ₂ ⟨T 1, hA.T_mem⟩)
    (hnzd : ∀ t : Γ, ψ₁ ⟨T 1, hA.T_mem⟩ * t = 0 → t = 0) : ψ₁ = ψ₂ := by
  ext p
  obtain ⟨N, hN⟩ := hA.exists_pow_mul_mem (RingHom.eqLocus ψ₁ ψ₂) hR hs p
  have hN' : ψ₁ (⟨T 1, hA.T_mem⟩ ^ N * p) = ψ₂ (⟨T 1, hA.T_mem⟩ ^ N * p) := hN
  rw [map_mul, map_mul, map_pow, map_pow, ← hs] at hN'
  have h0 : ψ₁ ⟨T 1, hA.T_mem⟩ ^ N * (ψ₁ p - ψ₂ p) = 0 := by
    rw [mul_sub, hN', sub_self]
  have : ∀ k : ℕ, ∀ t : Γ, ψ₁ ⟨T 1, hA.T_mem⟩ ^ k * t = 0 → t = 0 := by
    intro k
    induction k with
    | zero => intro t ht; simpa using ht
    | succ k ih =>
      intro t ht
      apply ih
      apply hnzd
      rw [← ht]; ring
  exact sub_eq_zero.1 (this N _ h0)

end HomExt

/-- A non-zero-divisor of `A` stays a non-zero-divisor on the global sections of a flat scheme
over `Spec A`. -/
private lemma isSMulRegular_appTop_of_flat {A : Type u} [CommRing A] {P : Scheme.{u}}
    (j : P ⟶ Spec (.of A)) [Flat j] {s : A} (hs : IsSMulRegular A s) (t : Γ(P, ⊤))
    (ht : j.appTop ((Scheme.ΓSpecIso (.of A)).inv s) * t = 0) : t = 0 := by
  have key : ∀ W : P.affineOpens, P.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op t = 0 := by
    intro W
    have hfl := HasRingHomProperty.appLE @Flat j inferInstance ⟨⊤, isAffineOpen_top _⟩ W
      (by simp)
    letI : Algebra Γ(Spec (.of A), ⊤) Γ(P, W.1) :=
      (j.appLE ⊤ W.1 (by simp)).hom.toAlgebra
    haveI : Module.Flat Γ(Spec (.of A), ⊤) Γ(P, W.1) := hfl
    have hreg : IsSMulRegular Γ(Spec (.of A), ⊤) ((Scheme.ΓSpecIso (.of A)).inv s) := by
      intro a b hab
      let e := (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv
      have h1 : e ((Scheme.ΓSpecIso (.of A)).inv s) = s :=
        (Scheme.ΓSpecIso (.of A)).inv_hom_id_apply s
      have h2 := congrArg e hab
      simp only [smul_eq_mul, map_mul, h1] at h2
      exact e.injective (hs h2)
    have h3 := hreg.of_flat (S := Γ(P, W.1))
    have h4 : (algebraMap Γ(Spec (.of A), ⊤) Γ(P, W.1))
        ((Scheme.ΓSpecIso (.of A)).inv s) =
        P.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op
          (j.appTop ((Scheme.ΓSpecIso (.of A)).inv s)) := rfl
    rw [h4] at h3
    refine h3 ?_
    simp only [smul_eq_mul, mul_zero]
    rw [← map_mul, ht, map_zero]
  refine TopCat.Presheaf.section_ext P.sheaf ⊤ t 0 fun x hx => ?_
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ := P.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  have h5 := key ⟨W, hW⟩
  have h6 := TopCat.Presheaf.germ_res_apply P.presheaf (homOfLE (le_top : W ≤ ⊤)) x hxW t
  rw [h5, map_zero] at h6
  rw [map_zero]
  exact h6.symm

/-- `j : Y ⟶ Spec A` is a chart of `(Y, q, s)` by the Rees-like algebra `A`: an open immersion
over `Spec R` onto the complement of the zero locus of the vertex, pulling `s = T` back to `s`. -/
private structure IsChart {Y : Scheme.{u}} {R : Type u} [CommRing R]
    (A : Subalgebra R R[T;T⁻¹]) (q : Y ⟶ Spec (.of R)) (s : Γ(Y, ⊤))
    (j : Y ⟶ Spec (.of A)) : Prop where
  isOpenImmersion : IsOpenImmersion j
  range_eq : (j.opensRange : Set (Spec (.of A))) =
    ((Spec (.of A)).zeroLocus (U := ⊤)
      ((Scheme.ΓSpecIso (.of A)).inv '' {x : A | (x : R[T;T⁻¹]) ∈ reesVertex A}))ᶜ
  comp : j ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) = q
  exists_s : ∃ x : A, (x : R[T;T⁻¹]) = T 1 ∧ j.appTop ((Scheme.ΓSpecIso (.of A)).inv x) = s

/-- Transport of an ideal-generation statement along `Γ(Spec A, ⊤) ≅ A`. -/
private lemma zeroLocus_inv_image_eq {A B : Type u} [CommRing A] [CommRing B] (Φ : A →+* B)
    (S : Set A) (S' : Set B) (h1 : Φ '' S ⊆ S') (h2 : S' ⊆ Ideal.span (Φ '' S)) :
    Spec.map (CommRingCat.ofHom Φ) ⁻¹' (Spec (.of A)).zeroLocus (U := ⊤)
        ((Scheme.ΓSpecIso (.of A)).inv '' S) =
      (Spec (.of B)).zeroLocus (U := ⊤) ((Scheme.ΓSpecIso (.of B)).inv '' S') := by
  rw [Spec_zeroLocus_eq_zeroLocus, Spec_zeroLocus_eq_zeroLocus]
  change PrimeSpectrum.comap Φ ⁻¹' PrimeSpectrum.zeroLocus S = PrimeSpectrum.zeroLocus S'
  rw [PrimeSpectrum.preimage_comap_zeroLocus]
  apply le_antisymm
  · intro z hz
    rw [PrimeSpectrum.mem_zeroLocus] at hz ⊢
    exact h2.trans (by
      have : Ideal.span (Φ '' S) ≤ z.asIdeal := (Ideal.span_le).2 hz
      exact this)
  · exact PrimeSpectrum.zeroLocus_anti_mono h1

private lemma appTop_specMap_inv {A B : Type u} [CommRing A] [CommRing B] (Φ : A →+* B) (x : A) :
    (Spec.map (CommRingCat.ofHom Φ)).appTop ((Scheme.ΓSpecIso (.of A)).inv x) =
      (Scheme.ΓSpecIso (.of B)).inv (Φ x) := by
  have h := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom Φ)
  have h2 : (Spec.map (CommRingCat.ofHom Φ)).appTop =
      ((Scheme.ΓSpecIso (.of A)).hom ≫ CommRingCat.ofHom Φ) ≫ (Scheme.ΓSpecIso (.of B)).inv :=
    (Iso.eq_comp_inv _).2 h
  rw [h2]
  simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
  rfl

section BaseChange

variable {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R']
  {J : ℤ → Ideal R} {A : Subalgebra R R[T;T⁻¹]} {A' : Subalgebra R' R'[T;T⁻¹]}

/-- **Charts are stable under flat base change.** -/
private theorem IsChart.base_change [Module.Flat R R'] (hA : IsRees J A)
    (hA' : IsRees (fun e => (J e).map (algebraMap R R')) A')
    {Y Y₁ : Scheme.{u}} {q : Y ⟶ Spec (.of R)} {q₁ : Y₁ ⟶ Spec (.of R')} {g'' : Y₁ ⟶ Y}
    (hpb : IsPullback g'' q₁ q (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
    {s : Γ(Y, ⊤)} {j : Y ⟶ Spec (.of A)} (hj : IsChart A q s j) :
    ∃ j₁ : Y₁ ⟶ Spec (.of A'), IsChart A' q₁ (g''.appTop s) j₁ ∧
      j₁ ≫ Spec.map (CommRingCat.ofHom (reesMap hA hA')) = g'' ≫ j := by
  haveI := hj.isOpenImmersion
  have sq := hA.isPullback_spec hA'
  have w : (g'' ≫ j) ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) =
      q₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')) := by
    rw [Category.assoc, hj.comp]; exact hpb.w
  let j₁ := sq.lift (g'' ≫ j) q₁ w
  have h1 : j₁ ≫ Spec.map (CommRingCat.ofHom (reesMap hA hA')) = g'' ≫ j :=
    sq.lift_fst _ _ _
  have h2 : j₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap R' A')) = q₁ := sq.lift_snd _ _ _
  have hL : IsPullback j₁ g'' (Spec.map (CommRingCat.ofHom (reesMap hA hA'))) j :=
    IsPullback.of_right (by rw [h2, hj.comp]; exact hpb.flip) h1 sq.flip
  haveI : IsOpenImmersion j₁ :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hL.flip hj.isOpenImmersion
  refine ⟨j₁, ⟨inferInstance, ?_, h2, ?_⟩, h1⟩
  · -- the range
    have hr : (j₁.opensRange : Set (Spec (.of A'))) =
        Spec.map (CommRingCat.ofHom (reesMap hA hA')) ⁻¹' (j.opensRange : Set (Spec (.of A))) := by
      ext z
      constructor
      · rintro ⟨y, rfl⟩
        show (Spec.map (CommRingCat.ofHom (reesMap hA hA'))) (j₁ y) ∈ Set.range j
        rw [← Scheme.Hom.comp_apply, h1, Scheme.Hom.comp_apply]
        exact ⟨_, rfl⟩
      · rintro ⟨y, hy⟩
        obtain ⟨p, hp, -⟩ := Scheme.exists_preimage_of_isPullback hL z y hy.symm
        exact ⟨p, hp⟩
    rw [hr, hj.range_eq, Set.preimage_compl]
    congr 1
    exact zeroLocus_inv_image_eq (reesMap hA hA') _ _
      (fun x ⟨y, hy, hxy⟩ => by
        rw [← hxy]
        show ((reesMap hA hA' y : A') : R'[T;T⁻¹]) ∈ reesVertex A'
        rw [reesMap_coe]
        exact hA.lmap_mem_reesVertex hA' _ hy)
      (fun x hx => hA.reesVertex_le_span hA' x hx)
  · obtain ⟨x₀, hx₀, hxs⟩ := hj.exists_s
    refine ⟨reesMap hA hA' x₀, ?_, ?_⟩
    · rw [reesMap_coe, hx₀]
      simpa using lmap_C_mul_T (algebraMap R R') 1 1
    · rw [← appTop_specMap_inv, ← hxs]
      have := congrArg (fun F => F.appTop) h1
      simp only [Scheme.Hom.comp_appTop] at this
      have h3 := congrArg
        (fun F : Γ(Spec (.of A), ⊤) ⟶ Γ(Y₁, ⊤) =>
          (ConcreteCategory.hom F) ((Scheme.ΓSpecIso (.of A)).inv x₀)) this
      simp only [ConcreteCategory.comp_apply] at h3
      exact h3

end BaseChange

section Glue

/-- Two morphisms into `Spec A` agreeing on all `inv a` coincide. -/
private lemma hom_ext_spec_appTop {A : Type u} [CommRing A] {P : Scheme.{u}}
    {f g : P ⟶ Spec (.of A)}
    (h : ∀ a : A, f.appTop ((Scheme.ΓSpecIso (.of A)).inv a) =
      g.appTop ((Scheme.ΓSpecIso (.of A)).inv a)) : f = g := by
  apply ext_to_Spec
  ext a
  exact h a

/-- The ring homomorphism `A → Γ(P, ⊤)` of a morphism `P ⟶ Spec A`. -/
private noncomputable def specHomRing {A : Type u} [CommRing A] {P : Scheme.{u}}
    (f : P ⟶ Spec (.of A)) : A →+* Γ(P, ⊤) :=
  f.appTop.hom.comp (Scheme.ΓSpecIso (.of A)).inv.hom

private lemma specHomRing_apply {A : Type u} [CommRing A] {P : Scheme.{u}}
    (f : P ⟶ Spec (.of A)) (a : A) :
    specHomRing f a = f.appTop ((Scheme.ΓSpecIso (.of A)).inv a) := rfl

/-- Uniqueness of the chart: two morphisms `P ⟶ Spec A(J)` over `Spec R` with the same
pull-back of `s = T`, where `s` is a non-zero-divisor on `Γ(P, ⊤)`, are equal. -/
private lemma IsRees.spec_hom_ext {R : Type u} [CommRing R] {J : ℤ → Ideal R}
    {A : Subalgebra R R[T;T⁻¹]} (hA : IsRees J A) {P : Scheme.{u}} {F₁ F₂ : P ⟶ Spec (.of A)}
    (h1 : F₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) =
      F₂ ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (hs : F₁.appTop ((Scheme.ΓSpecIso (.of A)).inv ⟨T 1, hA.T_mem⟩) =
      F₂.appTop ((Scheme.ΓSpecIso (.of A)).inv ⟨T 1, hA.T_mem⟩))
    (hnzd : ∀ t : Γ(P, ⊤),
      F₁.appTop ((Scheme.ΓSpecIso (.of A)).inv ⟨T 1, hA.T_mem⟩) * t = 0 → t = 0) : F₁ = F₂ := by
  apply hom_ext_spec_appTop
  intro a
  have hR : ∀ F : P ⟶ Spec (.of A), ∀ r : R, specHomRing F (algebraMap R A r) =
      (F ≫ Spec.map (CommRingCat.ofHom (algebraMap R A))).appTop
        ((Scheme.ΓSpecIso (.of R)).inv r) := by
    intro F r
    rw [specHomRing_apply, Scheme.Hom.comp_appTop]
    change _ = (F.appTop) ((Spec.map (CommRingCat.ofHom (algebraMap R A))).appTop _)
    rw [appTop_specMap_inv]
  have := hA.hom_ext (specHomRing F₁) (specHomRing F₂)
    (fun r => by rw [hR, hR, h1]) hs hnzd
  exact RingHom.congr_fun this a

private lemma IsRees.preimage_zeroLocus {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R']
    {J : ℤ → Ideal R} {A : Subalgebra R R[T;T⁻¹]} {A' : Subalgebra R' R'[T;T⁻¹]}
    (hA : IsRees J A) (hA' : IsRees (fun e => (J e).map (algebraMap R R')) A') :
    Spec.map (CommRingCat.ofHom (reesMap hA hA')) ⁻¹' (Spec (.of A)).zeroLocus (U := ⊤)
        ((Scheme.ΓSpecIso (.of A)).inv '' {x : A | (x : R[T;T⁻¹]) ∈ reesVertex A}) =
      (Spec (.of A')).zeroLocus (U := ⊤)
        ((Scheme.ΓSpecIso (.of A')).inv '' {x : A' | (x : R'[T;T⁻¹]) ∈ reesVertex A'}) :=
  zeroLocus_inv_image_eq (reesMap hA hA') _ _
    (fun x ⟨y, hy, hxy⟩ => by
      rw [← hxy]
      show ((reesMap hA hA' y : A') : R'[T;T⁻¹]) ∈ reesVertex A'
      rw [reesMap_coe]
      exact hA.lmap_mem_reesVertex hA' _ hy)
    (fun x hx => hA.reesVertex_le_span hA' x hx)

end Glue

section Geo

/-- The preimage of an affine open, with its projection to `Spec Γ(Y, U)`, is the pullback of
`σ` along `U ↪ Y`. -/
private lemma isPullback_isoSpec {X Y : Scheme.{u}} (σ : X ⟶ Y) {U : Y.Opens}
    (hU : IsAffineOpen U) :
    IsPullback (σ ⁻¹ᵁ U).ι (σ ∣_ U ≫ hU.isoSpec.hom) σ hU.fromSpec := by
  have h := (isPullback_morphismRestrict σ U).flip
  refine h.of_iso (Iso.refl _) (Iso.refl _) hU.isoSpec (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp
  · simp

/-- The base change of the charts over `U₁ ⊆ g⁻¹ U`. -/
private lemma isPullback_baseChange {W W' W₁ W'₁ : Scheme.{u}} {σ : W' ⟶ W} {σ₁ : W'₁ ⟶ W₁}
    {g : W₁ ⟶ W} {g' : W'₁ ⟶ W'} (hpb : IsPullback g' σ₁ σ g) {U : W.Opens} {U₁ : W₁.Opens}
    (hU : IsAffineOpen U) (hU₁ : IsAffineOpen U₁) (h : U₁ ≤ g ⁻¹ᵁ U) :
    ∃ g'' : (σ₁ ⁻¹ᵁ U₁).toScheme ⟶ (σ ⁻¹ᵁ U).toScheme,
      g'' ≫ (σ ⁻¹ᵁ U).ι = (σ₁ ⁻¹ᵁ U₁).ι ≫ g' ∧
      IsPullback g'' (σ₁ ∣_ U₁ ≫ hU₁.isoSpec.hom) (σ ∣_ U ≫ hU.isoSpec.hom)
        (Spec.map (g.appLE U U₁ h)) := by
  have hY := isPullback_isoSpec σ hU
  have hY₁ := isPullback_isoSpec σ₁ hU₁
  have hπ : Spec.map (g.appLE U U₁ h) ≫ hU.fromSpec = hU₁.fromSpec ≫ g :=
    IsAffineOpen.SpecMap_appLE_fromSpec g hU hU₁ h
  have hout : IsPullback ((σ₁ ⁻¹ᵁ U₁).ι ≫ g') (σ₁ ∣_ U₁ ≫ hU₁.isoSpec.hom) σ
      (hU₁.fromSpec ≫ g) := hY₁.paste_horiz hpb
  have w : ((σ₁ ⁻¹ᵁ U₁).ι ≫ g') ≫ σ =
      ((σ₁ ∣_ U₁ ≫ hU₁.isoSpec.hom) ≫ Spec.map (g.appLE U U₁ h)) ≫ hU.fromSpec := by
    rw [Category.assoc, Category.assoc, hπ, hpb.w, ← Category.assoc, ← Category.assoc,
      hY₁.w]
  refine ⟨hY.lift ((σ₁ ⁻¹ᵁ U₁).ι ≫ g') ((σ₁ ∣_ U₁ ≫ hU₁.isoSpec.hom) ≫
    Spec.map (g.appLE U U₁ h)) w, hY.lift_fst _ _ _, ?_⟩
  refine IsPullback.of_right (h₁₂ := (σ ⁻¹ᵁ U).ι) (h₂₂ := hU.fromSpec) ?_ (hY.lift_snd _ _ _) hY
  rw [hY.lift_fst, hπ]
  exact hout

end Geo

section ReesSub

variable {R : Type*} [CommRing R]

private lemma coeff_monomial_mem {J : ℤ → Ideal R} (c : R) (m e : ℤ) (h : c ∈ J (-m)) :
    (C c * T m : R[T;T⁻¹]).coeff (-e) ∈ J e := by
  rw [coeff_C_mul_T₀]
  split_ifs with h'
  · have : -m = e := by omega
    rwa [this] at h
  · exact zero_mem _

/-- The Rees-like subalgebra of `R[T;T⁻¹]` attached to a multiplicative family of ideals. -/
private noncomputable def reesSub (J : ℤ → Ideal R)
    (hmul : ∀ a b, J a * J b ≤ J (a + b)) (h0 : (1 : R) ∈ J 0) : Subalgebra R R[T;T⁻¹] where
  carrier := {p | ∀ e : ℤ, p.coeff (-e) ∈ J e}
  add_mem' {f g} hf hg e := by simpa using add_mem (hf e) (hg e)
  zero_mem' e := by simp
  mul_mem' {p q} hp hq e := by
    have hcoef : ∀ (a b : ℤ), (C (p.coeff a) * T a : R[T;T⁻¹]) *
        (C (q.coeff b) * T b) = C (p.coeff a * q.coeff b) * T (a + b) := by
      intro a b
      rw [map_mul, T_add]; ring
    have hm : ∀ a b : ℤ, (C (p.coeff a * q.coeff b) * T (a + b) : R[T;T⁻¹]).coeff (-e) ∈ J e := by
      intro a b
      refine coeff_monomial_mem _ _ _ ?_
      have h1 := hp (-a)
      have h2 := hq (-b)
      rw [neg_neg] at h1 h2
      have := hmul (-a) (-b) (Ideal.mul_mem_mul h1 h2)
      rwa [show -(a + b) = -a + -b by ring]
    have : (p * q : R[T;T⁻¹]) = p.coeff.support.sum fun a =>
        q.coeff.support.sum fun b => C (p.coeff a * q.coeff b) * T (a + b) := by
      conv_lhs => rw [eq_sum_monomials p, eq_sum_monomials q]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hcoef a b
    show (p * q : R[T;T⁻¹]).coeff (-e) ∈ J e
    rw [this]
    simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply]
    exact Ideal.sum_mem _ fun a _ => Ideal.sum_mem _ fun b _ => hm a b
  algebraMap_mem' r e := by
    show (C r : R[T;T⁻¹]).coeff (-e) ∈ J e
    have : (C r : R[T;T⁻¹]) = C r * T 0 := by simp
    rw [this, coeff_C_mul_T₀]
    split_ifs with h
    · have : e = 0 := by omega
      rw [this]
      have := Ideal.mul_mem_left (J 0) r h0
      simpa using this
    · exact zero_mem _

private lemma mem_reesSub {J : ℤ → Ideal R} {hmul : ∀ a b, J a * J b ≤ J (a + b)}
    {h0 : (1 : R) ∈ J 0} {p : R[T;T⁻¹]} :
    p ∈ reesSub J hmul h0 ↔ ∀ e : ℤ, p.coeff (-e) ∈ J e := Iff.rfl

private lemma IsRees.of_reesSub {J : ℤ → Ideal R} {hmul : ∀ a b, J a * J b ≤ J (a + b)}
    {h0 : (1 : R) ∈ J 0} (h1 : (1 : R) ∈ J (-1)) : IsRees J (reesSub J hmul h0) := by
  refine ⟨fun p => Iff.rfl, ?_⟩
  rw [mem_reesSub]
  intro e
  have : (T 1 : R[T;T⁻¹]) = C 1 * T 1 := by simp
  rw [this]
  exact coeff_monomial_mem 1 1 e (by simpa using h1)

end ReesSub

section ReesMap

variable {R : Type*} [CommRing R] {J : ℤ → Ideal R} {A : Subalgebra R R[T;T⁻¹]}

private lemma IsRees.mul_le (hA : IsRees J A) (a b : ℤ) : J a * J b ≤ J (a + b) := by
  rw [Ideal.mul_le]
  intro x hx y hy
  have h1 := (hA.monomial_mem_iff x a).2 hx
  have h2 := (hA.monomial_mem_iff y b).2 hy
  have := A.mul_mem h1 h2
  rw [show (C x * T (-a) * (C y * T (-b)) : R[T;T⁻¹]) = C (x * y) * T (-(a + b)) by
    rw [map_mul, show -(a + b) = -a + -b by ring, T_add]; ring] at this
  exact (hA.monomial_mem_iff _ _).1 this

private lemma IsRees.one_mem_zero (hA : IsRees J A) : (1 : R) ∈ J 0 := by
  have : (C 1 * T (-0) : R[T;T⁻¹]) ∈ A := by simpa using A.one_mem
  exact (hA.monomial_mem_iff 1 0).1 this

private lemma IsRees.one_mem_neg_one (hA : IsRees J A) : (1 : R) ∈ J (-1) := by
  have : (C 1 * T (-(-1)) : R[T;T⁻¹]) ∈ A := by simpa using hA.T_mem
  exact (hA.monomial_mem_iff 1 (-1)).1 this

private lemma IsRees.exists_map (hA : IsRees J A) (R' : Type*) [CommRing R'] [Algebra R R'] :
    ∃ A' : Subalgebra R' R'[T;T⁻¹],
      IsRees (fun e => (J e).map (algebraMap R R')) A' := by
  have hmul : ∀ a b, (J a).map (algebraMap R R') * (J b).map (algebraMap R R') ≤
      (J (a + b)).map (algebraMap R R') := by
    intro a b
    rw [← Ideal.map_mul]
    exact Ideal.map_mono (hA.mul_le a b)
  have h0 : (1 : R') ∈ (J 0).map (algebraMap R R') := by
    simpa using Ideal.mem_map_of_mem (algebraMap R R') hA.one_mem_zero
  have h1 : (1 : R') ∈ (J (-1)).map (algebraMap R R') := by
    simpa using Ideal.mem_map_of_mem (algebraMap R R') hA.one_mem_neg_one
  exact ⟨reesSub _ hmul h0, IsRees.of_reesSub h1⟩

private lemma IsRees.congr {J J' : ℤ → Ideal R} (h : ∀ e, J e = J' e) (hA : IsRees J A) :
    IsRees J' A := by
  have : J = J' := funext h
  subst this
  exact hA

end ReesMap

section Weighted

private lemma one_le_weightedSectionIdeal_zero {X : Scheme.{u}} (K : X.IdealSheafData) (d : ℕ) :
    1 ≤ weightedSectionIdeal K d 0 := by
  rw [Scheme.IdealSheafData.one_eq_top]
  show _ ≤ Scheme.IdealSheafData.ofIdeals _
  rw [Scheme.IdealSheafData.le_ofIdeals_iff]
  intro U
  rw [Scheme.IdealSheafData.ideal_top]
  intro g _
  refine Ideal.subset_span ⟨Polynomial.X - Polynomial.C (g ^ d), Polynomial.monic_X_sub_C _,
    by simp, fun i => ?_⟩
  have : (K ^ (0 : ℤ).toNat).ideal U = ⊤ := by
    rw [Int.toNat_zero, pow_zero, Scheme.IdealSheafData.one_eq_top,
      Scheme.IdealSheafData.ideal_top]
    rfl
  rw [this, Ideal.top_pow]
  exact Submodule.mem_top

/-- The Rees algebra over an affine open, as an `IsRees` algebra (for every `d`). -/
private theorem isRees_adjoin {X : Scheme.{u}} (K : X.IdealSheafData) (d : ℕ)
    (U : X.affineOpens) :
    IsRees (fun e => (weightedSectionIdeal K d e).ideal U)
      (Algebra.adjoin Γ(X, U) (weightedReesAlgebra K d U : Set Γ(X, U)[T;T⁻¹])) := by
  obtain ⟨hmulS, hanti⟩ := weightedSectionIdeal_mul_le_and_antitone K d
  have hmul : ∀ a b, (weightedSectionIdeal K d a).ideal U * (weightedSectionIdeal K d b).ideal U ≤
      (weightedSectionIdeal K d (a + b)).ideal U := fun a b =>
    Scheme.IdealSheafData.ideal_mono (hmulS a b) U
  have hz : (1 : Γ(X, U)) ∈ (weightedSectionIdeal K d 0).ideal U := by
    have := Scheme.IdealSheafData.ideal_mono (one_le_weightedSectionIdeal_zero K d) U
    rw [Scheme.IdealSheafData.one_eq_top, Scheme.IdealSheafData.ideal_top] at this
    exact this Submodule.mem_top
  have hm1 : (1 : Γ(X, U)) ∈ (weightedSectionIdeal K d (-1)).ideal U :=
    Scheme.IdealSheafData.ideal_mono (hanti (show (-1 : ℤ) ≤ 0 by omega)) U hz
  have heq : Algebra.adjoin Γ(X, U) (weightedReesAlgebra K d U : Set Γ(X, U)[T;T⁻¹]) =
      reesSub (fun e => (weightedSectionIdeal K d e).ideal U) hmul hz :=
    le_antisymm (Algebra.adjoin_le fun p hp => hp) (fun p hp => Algebra.subset_adjoin hp)
  rw [heq]
  exact IsRees.of_reesSub hm1

end Weighted

section Chart

variable {k : Type u} [Field k] {B W W' : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {f : W ⟶ B} {K : W.IdealSheafData} {d : ℕ}
    {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]

/-- The chart of `σ⁻¹(U)` over an affine open `U` of `W`, with its Rees algebra. -/
private theorem IsCobordantBlowup.exists_chart_data (hσ : IsCobordantBlowup (f ≫ sB) K d σ s)
    (U : W.affineOpens) :
    ∃ (A : Subalgebra Γ(W, U) Γ(W, U)[T;T⁻¹])
      (_ : IsRees (fun e => (weightedSectionIdeal K d e).ideal U) A)
      (j : (σ ⁻¹ᵁ U.1).toScheme ⟶ Spec (.of A)),
      IsChart A (σ ∣_ U.1 ≫ U.2.isoSpec.hom) ((σ ⁻¹ᵁ U.1).ι.appTop s) j := by
  obtain ⟨j, hjo, hrange, hcomp, hs, -⟩ := hσ.exists_chart U
  have hA := isRees_adjoin K d U
  have hv : reesVertex (Algebra.adjoin Γ(W, U) (weightedReesAlgebra K d U : Set Γ(W, U)[T;T⁻¹])) =
      weightedReesVertexIdeal K d U := by
    have h : Subalgebra.toSubmodule (Algebra.adjoin Γ(W, U)
        (weightedReesAlgebra K d U : Set Γ(W, U)[T;T⁻¹])) = weightedReesAlgebra K d U :=
      Submodule.ext hA.mem_iff
    unfold reesVertex weightedReesVertexIdeal
    rw [h]
  refine ⟨_, hA, j, ⟨hjo, ?_, hcomp.symm, hs⟩⟩
  rw [hv]
  exact hrange

end Chart

section Lift

/-- **Lifting through charts.** A chart of `Y` by the Rees algebra of the pulled back ideals
gives a morphism `Y ⟶ V` into a chart `V` by the Rees algebra of the original ideals. -/
private theorem exists_lift_of_chart {R₂ R' : Type u} [CommRing R₂] [CommRing R']
    [Algebra R₂ R'] {J₂ : ℤ → Ideal R₂} {A₂ : Subalgebra R₂ R₂[T;T⁻¹]}
    {A' : Subalgebra R' R'[T;T⁻¹]}
    (hA₂ : IsRees J₂ A₂) (hA' : IsRees (fun e => (J₂ e).map (algebraMap R₂ R')) A')
    {V Y : Scheme.{u}} {q₂ : V ⟶ Spec (.of R₂)} {s₂ : Γ(V, ⊤)} {j₂ : V ⟶ Spec (.of A₂)}
    (hj₂ : IsChart A₂ q₂ s₂ j₂) {q' : Y ⟶ Spec (.of R')} {s' : Γ(Y, ⊤)}
    {j' : Y ⟶ Spec (.of A')} (hj' : IsChart A' q' s' j') :
    ∃ h : Y ⟶ V, h ≫ q₂ = q' ≫ Spec.map (CommRingCat.ofHom (algebraMap R₂ R')) ∧
      h.appTop s₂ = s' := by
  haveI := hj₂.isOpenImmersion
  haveI := hj'.isOpenImmersion
  let Φ := reesMap hA₂ hA'
  have hrange : Set.range (j' ≫ Spec.map (CommRingCat.ofHom Φ)) ⊆ Set.range j₂ := by
    rintro _ ⟨y, rfl⟩
    show _ ∈ (j₂.opensRange : Set (Spec (.of A₂)))
    have hy : j' y ∈ (j'.opensRange : Set (Spec (.of A'))) := ⟨y, rfl⟩
    rw [hj'.range_eq, ← hA₂.preimage_zeroLocus hA', Set.mem_compl_iff] at hy
    rw [hj₂.range_eq, Set.mem_compl_iff]
    exact hy
  let h := IsOpenImmersion.lift j₂ (j' ≫ Spec.map (CommRingCat.ofHom Φ)) hrange
  have hh : h ≫ j₂ = j' ≫ Spec.map (CommRingCat.ofHom Φ) := IsOpenImmersion.lift_fac _ _ _
  have hcomm : Φ.comp (algebraMap R₂ A₂) = (algebraMap R' A').comp (algebraMap R₂ R') := by
    refine RingHom.ext fun r => Subtype.ext ?_
    show lmap (algebraMap R₂ R') (algebraMap R₂ R₂[T;T⁻¹] r) =
      algebraMap R' R'[T;T⁻¹] (algebraMap R₂ R' r)
    have h2 : algebraMap R₂ R₂[T;T⁻¹] r = C r := rfl
    rw [h2, lmap_C]
    rfl
  refine ⟨h, ?_, ?_⟩
  · rw [← hj₂.comp, ← Category.assoc, hh, Category.assoc, ← Spec.map_comp, ← hj'.comp,
      Category.assoc, ← Spec.map_comp]
    congr 2
    rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hcomm]
  · obtain ⟨x₂, hx₂, hxs₂⟩ := hj₂.exists_s
    obtain ⟨x', hx', hxs'⟩ := hj'.exists_s
    have hΦx : Φ x₂ = x' := by
      refine Subtype.ext ?_
      rw [reesMap_coe, hx₂, hx']
      simpa using lmap_C_mul_T (algebraMap R₂ R') 1 1
    rw [← hxs₂, ← hxs', ← hΦx, ← appTop_specMap_inv]
    have := congrArg (fun F => F.appTop) hh
    simp only [Scheme.Hom.comp_appTop] at this
    have h3 := congrArg
      (fun F : Γ(Spec (.of A₂), ⊤) ⟶ Γ(Y, ⊤) =>
        (ConcreteCategory.hom F) ((Scheme.ΓSpecIso (.of A₂)).inv x₂)) this
    simp only [ConcreteCategory.comp_apply] at h3
    exact h3

end Lift

section Local

private lemma restrict_ι_comp_eq {X Y : Scheme.{u}} (σ : X ⟶ Y) {U : Y.Opens}
    (hU : IsAffineOpen U) :
    (σ ⁻¹ᵁ U).ι ≫ σ = (σ ∣_ U ≫ hU.isoSpec.hom) ≫ hU.fromSpec := by
  rw [Category.assoc, IsAffineOpen.isoSpec_hom_fromSpec, morphismRestrict_ι]

private lemma chase_loc {W W' P Y : Scheme.{u}} (σ : W' ⟶ W) (σ₁ : Y ⟶ P) (a : P ⟶ W)
    {U₂ : W.Opens} {U' : P.Opens} (hU₂ : IsAffineOpen U₂) (hU' : IsAffineOpen U')
    (h₂ : U' ≤ a ⁻¹ᵁ U₂) (h : (σ₁ ⁻¹ᵁ U').toScheme ⟶ (σ ⁻¹ᵁ U₂).toScheme)
    (hh1 : h ≫ σ ∣_ U₂ ≫ hU₂.isoSpec.hom =
      (σ₁ ∣_ U' ≫ hU'.isoSpec.hom) ≫ Spec.map (a.appLE U₂ U' h₂)) :
    (h ≫ (σ ⁻¹ᵁ U₂).ι) ≫ σ = (σ₁ ⁻¹ᵁ U').ι ≫ σ₁ ≫ a := by
  have e1 := IsAffineOpen.SpecMap_appLE_fromSpec a hU₂ hU' h₂
  rw [Category.assoc, restrict_ι_comp_eq σ hU₂, ← Category.assoc h, hh1, Category.assoc, e1,
    ← Category.assoc, ← restrict_ι_comp_eq σ₁ hU', Category.assoc]

variable {k : Type u} [Field k] {B W W' : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {f : W ⟶ B} {K : W.IdealSheafData} {d : ℕ}
    {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]

/-- **The local lifts.** Let `Y` be the pullback of `σ` along a flat `g : P ⟶ W`, and `a : P ⟶ W`
another morphism with `a* J_e = g* J_e`. Over an affine open `U'` of `P` mapping into affine opens
`U₁` (by `g`) and `U₂` (by `a`) of `W`, the preimage of `U'` in `Y` maps to `W'` over `a`,
carrying `s` to the pullback of `s`. -/
private theorem IsCobordantBlowup.exists_loc_map (hσ : IsCobordantBlowup (f ≫ sB) K d σ s)
    {P Y : Scheme.{u}} (g a : P ⟶ W) [Flat g] {g' : Y ⟶ W'} {σ₁ : Y ⟶ P}
    (hpb : IsPullback g' σ₁ σ g)
    (hJ : ∀ e : ℤ, (weightedSectionIdeal K d e).comap a = (weightedSectionIdeal K d e).comap g)
    (U₁ U₂ : W.affineOpens) (U' : P.affineOpens) (h₁ : U'.1 ≤ g ⁻¹ᵁ U₁.1)
    (h₂ : U'.1 ≤ a ⁻¹ᵁ U₂.1) :
    ∃ h : (σ₁ ⁻¹ᵁ U'.1).toScheme ⟶ W',
      h ≫ σ = (σ₁ ⁻¹ᵁ U'.1).ι ≫ σ₁ ≫ a ∧
        h.appTop s = (σ₁ ⁻¹ᵁ U'.1).ι.appTop (g'.appTop s) := by
  obtain ⟨A₁, hA₁, j₁, hj₁⟩ := hσ.exists_chart_data U₁
  obtain ⟨A₂, hA₂, j₂, hj₂⟩ := hσ.exists_chart_data U₂
  letI : Algebra Γ(W, U₁.1) Γ(P, U'.1) := (g.appLE U₁.1 U'.1 h₁).hom.toAlgebra
  letI : Algebra Γ(W, U₂.1) Γ(P, U'.1) := (a.appLE U₂.1 U'.1 h₂).hom.toAlgebra
  haveI : Module.Flat Γ(W, U₁.1) Γ(P, U'.1) :=
    HasRingHomProperty.appLE @Flat g inferInstance U₁ U' h₁
  obtain ⟨A', hA'⟩ := hA₁.exists_map Γ(P, U'.1)
  obtain ⟨g'', hg''1, hg''2⟩ := isPullback_baseChange hpb U₁.2 U'.2 h₁
  obtain ⟨j', hj', -⟩ := IsChart.base_change hA₁ hA' hg''2 hj₁
  have hs' : g''.appTop ((σ ⁻¹ᵁ U₁.1).ι.appTop s) = (σ₁ ⁻¹ᵁ U'.1).ι.appTop (g'.appTop s) := by
    have := congrArg (fun F : (σ₁ ⁻¹ᵁ U'.1).toScheme ⟶ W' => ConcreteCategory.hom F.appTop s) hg''1
    simpa only [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply] using this
  rw [hs'] at hj'
  have hJeq : ∀ e : ℤ, ((weightedSectionIdeal K d e).ideal U₂).map
      (algebraMap Γ(W, U₂.1) Γ(P, U'.1)) =
      ((weightedSectionIdeal K d e).ideal U₁).map (algebraMap Γ(W, U₁.1) Γ(P, U'.1)) := by
    intro e
    have e2 := Stacks.IdealSheaf.ideal_comap_appLE (weightedSectionIdeal K d e) a U₂ U' h₂
    have e1 := Stacks.IdealSheaf.ideal_comap_appLE (weightedSectionIdeal K d e) g U₁ U' h₁
    rw [hJ e] at e2
    exact e2.symm.trans e1
  have hA'₂ : IsRees (fun e => ((weightedSectionIdeal K d e).ideal U₂).map
      (algebraMap Γ(W, U₂.1) Γ(P, U'.1))) A' := hA'.congr fun e => (hJeq e).symm
  obtain ⟨h, hh1, hh2⟩ := exists_lift_of_chart hA₂ hA'₂ hj₂ hj'
  refine ⟨h ≫ (σ ⁻¹ᵁ U₂.1).ι, ?_, ?_⟩
  · have e1 : Spec.map (CommRingCat.ofHom (algebraMap Γ(W, U₂.1) Γ(P, U'.1))) ≫ U₂.2.fromSpec =
        U'.2.fromSpec ≫ a := IsAffineOpen.SpecMap_appLE_fromSpec a U₂.2 U'.2 h₂
    exact chase_loc σ σ₁ a U₂.2 U'.2 h₂ h hh1
  · rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply]
    exact hh2

end Local

section Regular

private lemma appTop_apply_congr {X Y Z T : Scheme.{u}} {a : X ⟶ Y} {b : Y ⟶ Z}
    {c : X ⟶ T} {d : T ⟶ Z} (h : a ≫ b = c ≫ d) (z : Γ(Z, ⊤)) :
    a.appTop (b.appTop z) = c.appTop (d.appTop z) := by
  simpa only [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply] using
    congrArg (fun F : X ⟶ Z => ConcreteCategory.hom F.appTop z) h

private lemma appLE_top_top {X Y : Scheme.{u}} (f : X ⟶ Y) (e : (⊤ : X.Opens) ≤ f ⁻¹ᵁ ⊤) :
    f.appLE ⊤ ⊤ e = f.appTop := by
  unfold Scheme.Hom.appLE
  have : (homOfLE e).op = 𝟙 (Opposite.op ⊤) := rfl
  rw [this]
  simp
  rfl

private lemma ι_appTop_eq {Z : Scheme.{u}} (O : Z.Opens) (v : Γ(Z, ⊤)) :
    O.ι.appTop v = O.topIso.inv (Z.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op v) := by
  have h1 := Scheme.Hom.map_appLE O.ι (U := O) (U' := ⊤) (V := ⊤) (by simp)
    (homOfLE (le_top : O ≤ ⊤)).op
  have e2 : Scheme.Hom.appLE O.ι O ⊤ (by simp) = O.topIso.inv := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]; rfl
  rw [e2] at h1
  have e4 := appLE_top_top O.ι (by simp)
  erw [e4] at h1
  have h2 := congrArg (fun F : Γ(Z, ⊤) ⟶ Γ(↑O, ⊤) => ConcreteCategory.hom F v) h1
  simp only [ConcreteCategory.comp_apply] at h2
  exact h2.symm

/-- A global section is zero if all its pullbacks to the members of an open cover are. -/
private lemma eq_zero_of_restrict {Q : Scheme.{u}} {ι : Type*} (O : ι → Q.Opens)
    (hO : ∀ x : Q, ∃ i, x ∈ O i) (t : Γ(Q, ⊤)) (ht : ∀ i, (O i).ι.appTop t = 0) : t = 0 := by
  refine TopCat.Sheaf.eq_of_locally_eq' Q.sheaf O ⊤ (fun i => homOfLE le_top) ?_ t 0 ?_
  · intro x _
    obtain ⟨i, hi⟩ := hO x
    rw [TopologicalSpace.Opens.mem_iSup]
    exact ⟨i, hi⟩
  · intro i
    rw [map_zero]
    have h := ht i
    rw [ι_appTop_eq] at h
    have h2 := congrArg (fun w => (O i).topIso.hom w) h
    simp only [Iso.inv_hom_id_apply] at h2
    exact h2.trans (map_zero _)

variable {k : Type u} [Field k] {B W W' : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {f : W ⟶ B} {K : W.IdealSheafData} {d : ℕ}
    {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]

/-- `s` is a non-zero-divisor on the global sections of any scheme flat over `W'`. -/
private theorem IsCobordantBlowup.reg_of_flat (hσ : IsCobordantBlowup (f ≫ sB) K d σ s)
    {Q : Scheme.{u}} (F : Q ⟶ W') [Flat F] (t : Γ(Q, ⊤)) (ht : F.appTop s * t = 0) : t = 0 := by
  refine eq_zero_of_restrict (fun U : W.affineOpens => F ⁻¹ᵁ (σ ⁻¹ᵁ U.1)) (fun x => ?_) t
    (fun U => ?_)
  · obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (σ (F x))) isOpen_univ
    exact ⟨⟨U, hU⟩, hxU⟩
  · obtain ⟨A, hA, j, hj⟩ := hσ.exists_chart_data U
    haveI := hj.isOpenImmersion
    obtain ⟨x₀, hx₀, hxs⟩ := hj.exists_s
    have hx : x₀ = ⟨T 1, hA.T_mem⟩ := Subtype.ext hx₀
    subst hx
    haveI : Flat (F.resLE (σ ⁻¹ᵁ U.1) (F ⁻¹ᵁ (σ ⁻¹ᵁ U.1)) le_rfl ≫ j) := inferInstance
    refine isSMulRegular_appTop_of_flat (F.resLE (σ ⁻¹ᵁ U.1) (F ⁻¹ᵁ (σ ⁻¹ᵁ U.1)) le_rfl ≫ j)
      hA.T_isSMulRegular _ ?_
    rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply, hxs]
    have h1 : (F.resLE (σ ⁻¹ᵁ U.1) (F ⁻¹ᵁ (σ ⁻¹ᵁ U.1)) le_rfl).appTop ((σ ⁻¹ᵁ U.1).ι.appTop s) =
        (F ⁻¹ᵁ (σ ⁻¹ᵁ U.1)).ι.appTop (F.appTop s) :=
      appTop_apply_congr (Scheme.Hom.resLE_comp_ι F (le_refl (F ⁻¹ᵁ (σ ⁻¹ᵁ U.1)))) s
    rw [h1, ← map_mul, ht, map_zero]

set_option maxHeartbeats 800000 in
/-- Morphisms into the blow-up agreeing over `W`, and on `s` up to a non-zero-divisor, are
equal. -/
private theorem IsCobordantBlowup.hom_ext_to_blowup_unit (hσ : IsCobordantBlowup (f ≫ sB) K d σ s)
    {Z : Scheme.{u}} (F₁ F₂ P : Z ⟶ W') [Flat P] (u : Γ(Z, ⊤)) (hu : IsUnit u)
    (hc : F₁ ≫ σ = F₂ ≫ σ)
    (h1 : F₁.appTop s = u * P.appTop s) (h2 : F₂.appTop s = u * P.appTop s) : F₁ = F₂ := by
  let 𝒰 : Z.OpenCover := Scheme.Cover.mkOfCovers W.affineOpens
    (fun U => (F₂ ⁻¹ᵁ (σ ⁻¹ᵁ U.1)).toScheme) (fun U => (F₂ ⁻¹ᵁ (σ ⁻¹ᵁ U.1)).ι)
    (fun x => by
      obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
        (Set.mem_univ (σ (F₂ x))) isOpen_univ
      exact ⟨⟨U, hU⟩, ⟨x, hxU⟩, rfl⟩) (fun U => inferInstance)
  refine 𝒰.hom_ext _ _ fun U => ?_
  show (F₂ ⁻¹ᵁ (σ ⁻¹ᵁ U.1)).ι ≫ F₁ = (F₂ ⁻¹ᵁ (σ ⁻¹ᵁ U.1)).ι ≫ F₂
  have hle₂ : F₂ ⁻¹ᵁ (σ ⁻¹ᵁ U.1) ≤ F₂ ⁻¹ᵁ (σ ⁻¹ᵁ U.1) := le_rfl
  have hle₁ : F₂ ⁻¹ᵁ (σ ⁻¹ᵁ U.1) ≤ F₁ ⁻¹ᵁ (σ ⁻¹ᵁ U.1) := by
    intro x hx
    have : σ (F₁ x) = σ (F₂ x) := congrArg (fun G : Z ⟶ W => G.base x) hc
    exact (show σ (F₁ x) ∈ U.1 by rw [this]; exact hx)
  obtain ⟨A, hA, j, hj⟩ := hσ.exists_chart_data U
  haveI := hj.isOpenImmersion
  obtain ⟨x₀, hx₀, hxs⟩ := hj.exists_s
  have hx : x₀ = ⟨T 1, hA.T_mem⟩ := Subtype.ext hx₀
  subst hx
  set O := F₂ ⁻¹ᵁ (σ ⁻¹ᵁ U.1) with hO
  let G₁ := F₁.resLE (σ ⁻¹ᵁ U.1) O hle₁
  let G₂ := F₂.resLE (σ ⁻¹ᵁ U.1) O hle₂
  have hG₁ : G₁ ≫ (σ ⁻¹ᵁ U.1).ι = O.ι ≫ F₁ := Scheme.Hom.resLE_comp_ι F₁ hle₁
  have hG₂ : G₂ ≫ (σ ⁻¹ᵁ U.1).ι = O.ι ≫ F₂ := Scheme.Hom.resLE_comp_ι F₂ hle₂
  have hGσ : G₁ ≫ σ ∣_ U.1 = G₂ ≫ σ ∣_ U.1 := by
    rw [← cancel_mono U.1.ι, Category.assoc, Category.assoc, morphismRestrict_ι,
      ← Category.assoc, ← Category.assoc, hG₁, hG₂, Category.assoc, Category.assoc, hc]
  have hs₁ : (G₁ ≫ j).appTop ((Scheme.ΓSpecIso (.of A)).inv ⟨T 1, hA.T_mem⟩) =
      O.ι.appTop (F₁.appTop s) := by
    rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply, hxs]
    exact appTop_apply_congr hG₁ s
  have hs₂ : (G₂ ≫ j).appTop ((Scheme.ΓSpecIso (.of A)).inv ⟨T 1, hA.T_mem⟩) =
      O.ι.appTop (F₂.appTop s) := by
    rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply, hxs]
    exact appTop_apply_congr hG₂ s
  haveI : Flat (O.ι ≫ P) := inferInstance
  have hG : G₁ ≫ j = G₂ ≫ j := by
    refine hA.spec_hom_ext ?_ (by rw [hs₁, hs₂, h1, h2]) ?_
    · rw [Category.assoc, Category.assoc, hj.comp, ← Category.assoc, ← Category.assoc, hGσ]
    · intro t ht
      refine hσ.reg_of_flat (O.ι ≫ P) t ?_
      rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply]
      rw [hs₁, h1, map_mul, mul_assoc] at ht
      exact ((hu.map O.ι.appTop.hom).mul_right_eq_zero).1 ht
  have hG' : G₁ = G₂ := (cancel_mono j).1 hG
  rw [← hG₁, ← hG₂, hG']

private theorem IsCobordantBlowup.hom_ext_to_blowup (hσ : IsCobordantBlowup (f ≫ sB) K d σ s)
    {Z : Scheme.{u}} (F₁ F₂ P : Z ⟶ W') [Flat P] (hc : F₁ ≫ σ = F₂ ≫ σ)
    (h1 : F₁.appTop s = P.appTop s) (h2 : F₂.appTop s = P.appTop s) : F₁ = F₂ :=
  hσ.hom_ext_to_blowup_unit F₁ F₂ P 1 isUnit_one hc (by rw [one_mul, h1]) (by rw [one_mul, h2])

/-- **Global lift.** Let `Y` be the pullback of `σ` along a flat `g : P ⟶ W`, and `a : P ⟶ W` a
morphism with `a* J_e = g* J_e` for all `e`. Then there is `Y ⟶ W'` over `a`, carrying `s` to the
pullback of `s`. -/
private theorem IsCobordantBlowup.exists_lift_global (hσ : IsCobordantBlowup (f ≫ sB) K d σ s)
    {P Y : Scheme.{u}} (g a : P ⟶ W) [Flat g] {g' : Y ⟶ W'} {σ₁ : Y ⟶ P}
    (hpb : IsPullback g' σ₁ σ g)
    (hJ : ∀ e : ℤ, (weightedSectionIdeal K d e).comap a = (weightedSectionIdeal K d e).comap g) :
    ∃ h : Y ⟶ W', h ≫ σ = σ₁ ≫ a ∧ h.appTop s = g'.appTop s := by
  haveI : Flat g' := MorphismProperty.of_isPullback (P := @Flat) hpb.flip inferInstance
  let ι : Type u := {U' : P.affineOpens // ∃ U₁ U₂ : W.affineOpens,
    U'.1 ≤ g ⁻¹ᵁ U₁.1 ∧ U'.1 ≤ a ⁻¹ᵁ U₂.1}
  let 𝒰 : Y.OpenCover := Scheme.Cover.mkOfCovers ι (fun i => (σ₁ ⁻¹ᵁ i.1.1).toScheme)
    (fun i => (σ₁ ⁻¹ᵁ i.1.1).ι)
    (fun y => by
      obtain ⟨_, ⟨U₁, hU₁, rfl⟩, hx₁, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
        (Set.mem_univ (g (σ₁ y))) isOpen_univ
      obtain ⟨_, ⟨U₂, hU₂, rfl⟩, hx₂, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
        (Set.mem_univ (a (σ₁ y))) isOpen_univ
      obtain ⟨_, ⟨U', hU', rfl⟩, hx', hle⟩ := P.isBasis_affineOpens.exists_subset_of_mem_open
        (show σ₁ y ∈ ((g ⁻¹ᵁ U₁ ⊓ a ⁻¹ᵁ U₂ : P.Opens) : Set P) from ⟨hx₁, hx₂⟩)
        (g ⁻¹ᵁ U₁ ⊓ a ⁻¹ᵁ U₂).isOpen
      exact ⟨⟨⟨U', hU'⟩, ⟨U₁, hU₁⟩, ⟨U₂, hU₂⟩, fun z hz => (hle hz).1, fun z hz => (hle hz).2⟩,
        ⟨y, hx'⟩, rfl⟩) (fun i => inferInstance)
  have hex : ∀ i : 𝒰.I₀, ∃ h : 𝒰.X i ⟶ W', h ≫ σ = 𝒰.f i ≫ σ₁ ≫ a ∧
      h.appTop s = (𝒰.f i).appTop (g'.appTop s) := by
    intro i
    obtain ⟨U₁, U₂, h₁, h₂⟩ := (show ι from i).2
    exact hσ.exists_loc_map g a hpb hJ U₁ U₂ (show ι from i).1 h₁ h₂
  choose hh hh1 hh2 using hex
  have hagree : ∀ i k : 𝒰.I₀, pullback.fst (𝒰.f i) (𝒰.f k) ≫ hh i =
      pullback.snd (𝒰.f i) (𝒰.f k) ≫ hh k := by
    intro i k
    haveI : Flat ((pullback.fst (𝒰.f i) (𝒰.f k) ≫ 𝒰.f i) ≫ g') := inferInstance
    refine hσ.hom_ext_to_blowup _ _ ((pullback.fst (𝒰.f i) (𝒰.f k) ≫ 𝒰.f i) ≫ g') ?_ ?_ ?_
    · rw [Category.assoc, Category.assoc, hh1, hh1, ← Category.assoc, ← Category.assoc,
        pullback.condition]
      simp only [Category.assoc]
    · rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply, hh2]
      rfl
    · rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply, hh2, pullback.condition]
      rfl
  let h := 𝒰.glueMorphisms hh hagree
  have hfac : ∀ i, 𝒰.f i ≫ h = hh i := fun i => Scheme.Cover.ι_glueMorphisms 𝒰 _ hagree i
  refine ⟨h, 𝒰.hom_ext _ _ fun i => ?_, 𝒰.ext_elem _ _ fun i => ?_⟩
  · rw [← Category.assoc, hfac, hh1]
  · change (𝒰.f i).appTop (h.appTop s) = (𝒰.f i).appTop (g'.appTop s)
    rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, hfac, hh2]

end Regular

section Action

/-- The preimage under `G ◁ σ` of the projection is a pullback square. -/
private lemma isPullback_whiskerLeft {S : Scheme.{u}} (G : Over S) {X Y : Over S} (σ : X ⟶ Y) :
    IsPullback (snd G X).left (G ◁ σ).left σ.left (snd G Y).left := by
  have hY : IsPullback (snd G Y).left (fst G Y).left Y.hom G.hom := by
    rw [Over.snd_left, Over.fst_left]
    exact (IsPullback.of_hasPullback G.hom Y.hom).flip
  have hX : IsPullback (snd G X).left (fst G X).left X.hom G.hom := by
    rw [Over.snd_left, Over.fst_left]
    exact (IsPullback.of_hasPullback G.hom X.hom).flip
  have w : (snd G X).left ≫ σ.left = (G ◁ σ).left ≫ (snd G Y).left := by
    rw [← Over.comp_left, ← Over.comp_left, whiskerLeft_snd]
  have w2 : (G ◁ σ).left ≫ (fst G Y).left = (fst G X).left := by
    rw [← Over.comp_left, whiskerLeft_fst]
  refine IsPullback.of_bot ?_ w hY
  rw [w2, Over.w σ]
  exact hX

private lemma flat_snd_asOver {S : Scheme.{u}} (X : Over S) (G : Over S) [Flat G.hom] :
    Flat (snd G X).left := by
  rw [Over.snd_left]
  infer_instance

private lemma flat_tensor_hom {S : Scheme.{u}} (A B : Over S) [Flat A.hom] [Flat B.hom] :
    Flat (A ⊗ B).hom := by
  have : (A ⊗ B).hom = (fst A B).left ≫ A.hom := (Over.w (fst A B)).symm
  rw [this, Over.fst_left]
  infer_instance

variable {k : Type u} [Field k] {B W W' : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {f : W ⟶ B} {K : W.IdealSheafData} {d : ℕ}
    {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]

private lemma appTop_comp_over {S : Scheme.{u}} {Z A B : Over S} (F : Z ⟶ A) (H : A ⟶ B)
    (x : Γ(B.left, ⊤)) : (F ≫ H).left.appTop x = F.left.appTop (H.left.appTop x) := by
  rw [Over.comp_left, Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply]

private lemma IsCobordantBlowup.hom_ext_over (hσ : IsCobordantBlowup (f ≫ sB) K d σ s)
    {Z : Over (Spec (.of k))} (F F' P : Z ⟶ Over.mk (σ ≫ f ≫ sB)) [Flat P.left]
    (hc : F.left ≫ σ = F'.left ≫ σ) (h1 : F.left.appTop s = P.left.appTop s)
    (h2 : F'.left.appTop s = P.left.appTop s) : F = F' := by
  ext
  exact hσ.hom_ext_to_blowup F.left F'.left P.left hc h1 h2

/-- **The `G`-action lifts to the cobordant blow-up.** -/
private theorem IsCobordantBlowup.exists_modObj_lift (hσ : IsCobordantBlowup (f ≫ sB) K d σ s)
    (G : Over (Spec (.of k))) [MonObj G] [Flat G.hom] [ModObj G (Over.mk (f ≫ sB))]
    (hJ : ∀ e : ℤ, (weightedSectionIdeal K d e).comap
        (ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left =
      (weightedSectionIdeal K d e).comap (snd G (Over.mk (f ≫ sB))).left) :
    ∃ _ : ModObj G (Over.mk (σ ≫ f ≫ sB)),
      ModObj.smul (M := G) (X := Over.mk (σ ≫ f ≫ sB)) ≫
          Over.homMk (V := Over.mk (f ≫ sB)) σ =
        (G ◁ Over.homMk (V := Over.mk (f ≫ sB)) σ) ≫
          ModObj.smul (M := G) (X := Over.mk (f ≫ sB)) ∧
      (ModObj.smul (M := G) (X := Over.mk (σ ≫ f ≫ sB))).left.appTop s =
        (snd G (Over.mk (σ ≫ f ≫ sB))).left.appTop s := by
  let σo : Over.mk (σ ≫ f ≫ sB) ⟶ Over.mk (f ≫ sB) := Over.homMk σ
  have hpb := isPullback_whiskerLeft G σo
  haveI : Flat (snd G (Over.mk (f ≫ sB))).left := flat_snd_asOver _ _
  obtain ⟨h, hh1, hh2⟩ := hσ.exists_lift_global (snd G (Over.mk (f ≫ sB))).left
    (ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left hpb hJ
  have hw : h ≫ (Over.mk (σ ≫ f ≫ sB)).hom = (G ⊗ Over.mk (σ ≫ f ≫ sB)).hom := by
    have := Over.w ((G ◁ σo) ≫ ModObj.smul (M := G) (X := Over.mk (f ≫ sB)))
    rw [Over.comp_left, Category.assoc] at this
    calc h ≫ σ ≫ f ≫ sB = (h ≫ σ) ≫ f ≫ sB := (Category.assoc _ _ _).symm
      _ = (G ⊗ Over.mk (σ ≫ f ≫ sB)).hom := by
        rw [hh1]
        exact (Category.assoc _ _ _).trans this
  let sm : G ⊗ Over.mk (σ ≫ f ≫ sB) ⟶ Over.mk (σ ≫ f ≫ sB) := Over.homMk h hw
  have e1 : sm ≫ σo = (G ◁ σo) ≫ ModObj.smul (M := G) (X := Over.mk (f ≫ sB)) := by
    ext
    exact hh1
  have hext : ∀ {Z : Over (Spec (.of k))} (F F' P : Z ⟶ Over.mk (σ ≫ f ≫ sB)) [Flat P.left],
      F ≫ σo = F' ≫ σo → F.left.appTop s = P.left.appTop s → F'.left.appTop s = P.left.appTop s →
        F = F' := by
    intro Z F F' P _ hc h1 h2
    refine hσ.hom_ext_over F F' P ?_ h1 h2
    have := congrArg Over.Hom.left hc
    simpa [σo] using this
  have hS : ∀ {Z : Over (Spec (.of k))} (F : Z ⟶ G ⊗ Over.mk (σ ≫ f ≫ sB)),
      (F ≫ sm).left.appTop s = (F ≫ snd G (Over.mk (σ ≫ f ≫ sB))).left.appTop s := by
    intro Z F
    rw [appTop_comp_over, appTop_comp_over]
    change F.left.appTop (h.appTop s) = _
    rw [hh2]
  refine ⟨ModObj.mk sm ?_ ?_, e1, hh2⟩
  · change (MonObj.one (X := G) ▷ Over.mk (σ ≫ f ≫ sB)) ≫ sm =
      (λ_ (Over.mk (σ ≫ f ≫ sB))).hom
    haveI : IsIso (λ_ (Over.mk (σ ≫ f ≫ sB))).hom.left := inferInstance
    haveI : Flat (λ_ (Over.mk (σ ≫ f ≫ sB))).hom.left := inferInstance
    refine hext _ _ (λ_ (Over.mk (σ ≫ f ≫ sB))).hom ?_ ?_ rfl
    · have h1 : (MonObj.one (X := G) ▷ Over.mk (f ≫ sB)) ≫
          ModObj.smul (M := G) (X := Over.mk (f ≫ sB)) = (λ_ (Over.mk (f ≫ sB))).hom :=
        ModObj.one_smul (Over.mk (f ≫ sB))
      rw [Category.assoc, e1, ← whisker_exchange_assoc, h1]
      exact leftUnitor_naturality σo
    · rw [hS, whiskerRight_snd, leftUnitor_hom]
  · change (MonObj.mul (X := G) ▷ Over.mk (σ ≫ f ≫ sB)) ≫ sm =
      (α_ G G (Over.mk (σ ≫ f ≫ sB))).hom ≫ (G ◁ sm) ≫ sm
    have h1 : (MonObj.mul (X := G) ▷ Over.mk (f ≫ sB)) ≫
        ModObj.smul (M := G) (X := Over.mk (f ≫ sB)) =
        (α_ G G (Over.mk (f ≫ sB))).hom ≫ (G ◁ ModObj.smul (M := G) (X := Over.mk (f ≫ sB))) ≫
          ModObj.smul (M := G) (X := Over.mk (f ≫ sB)) :=
      ModObj.mul_smul (Over.mk (f ≫ sB))
    haveI : Flat (G ⊗ G).hom := flat_tensor_hom G G
    haveI : Flat (snd (G ⊗ G) (Over.mk (σ ≫ f ≫ sB))).left := flat_snd_asOver _ _
    refine hext _ _ (snd (G ⊗ G) (Over.mk (σ ≫ f ≫ sB))) ?_ ?_ ?_
    · rw [Category.assoc, e1, ← whisker_exchange_assoc, h1]
      simp only [Category.assoc]
      rw [e1, ← Category.assoc (G ◁ sm), ← whiskerLeft_comp, e1, whiskerLeft_comp,
        associator_naturality_right_assoc]
      simp
    · rw [hS, whiskerRight_snd]
    · have a1 := hS ((α_ G G (Over.mk (σ ≫ f ≫ sB))).hom ≫ (G ◁ sm))
      have a2 := hS ((α_ G G (Over.mk (σ ≫ f ≫ sB))).hom ≫
        snd G (G ⊗ Over.mk (σ ≫ f ≫ sB)))
      simp only [Category.assoc, whiskerLeft_snd] at a1 a2 ⊢
      rw [a1, a2]
      simp

end Action

section Equiv

private lemma app_restrict_top {Z X : Scheme.{u}} (a : Z ⟶ X) (V : X.Opens) (s : Γ(X, ⊤)) :
    a.app V (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s) =
      Z.presheaf.map (homOfLE (le_top : a ⁻¹ᵁ V ≤ ⊤)).op (a.appTop s) := by
  have := a.naturality (homOfLE (le_top : V ≤ ⊤)).op
  have h2 := congrArg (fun F : Γ(X, ⊤) ⟶ Γ(Z, a ⁻¹ᵁ V) => ConcreteCategory.hom F s) this
  simp only [ConcreteCategory.comp_apply] at h2
  exact h2

/-- A global identity between `a^* s` and `c · pr^* s`, if it holds over each `O_U`. -/
private lemma equivariant_s_global {Z X W : Scheme.{u}} (a pr : Z ⟶ X) (σ : X ⟶ W)
    (hinv : a ≫ σ = pr ≫ σ) (c : Γ(Z, ⊤)) (s : Γ(X, ⊤))
    (hloc : ∀ U : W.affineOpens,
      Z.presheaf.map (homOfLE (inf_le_left : a ⁻¹ᵁ (σ ⁻¹ᵁ U.1) ⊓ pr ⁻¹ᵁ (σ ⁻¹ᵁ U.1) ≤
          a ⁻¹ᵁ (σ ⁻¹ᵁ U.1))).op
        (a.app (σ ⁻¹ᵁ U.1) (X.presheaf.map (homOfLE (le_top : σ ⁻¹ᵁ U.1 ≤ ⊤)).op s)) =
      Z.presheaf.map (homOfLE (le_top : a ⁻¹ᵁ (σ ⁻¹ᵁ U.1) ⊓ pr ⁻¹ᵁ (σ ⁻¹ᵁ U.1) ≤ ⊤)).op c *
        Z.presheaf.map (homOfLE (inf_le_right : a ⁻¹ᵁ (σ ⁻¹ᵁ U.1) ⊓ pr ⁻¹ᵁ (σ ⁻¹ᵁ U.1) ≤
          pr ⁻¹ᵁ (σ ⁻¹ᵁ U.1))).op
          (pr.app (σ ⁻¹ᵁ U.1) (X.presheaf.map (homOfLE (le_top : σ ⁻¹ᵁ U.1 ≤ ⊤)).op s))) :
    a.appTop s = c * pr.appTop s := by
  refine TopCat.Sheaf.eq_of_locally_eq' Z.sheaf
    (fun U : W.affineOpens => a ⁻¹ᵁ (σ ⁻¹ᵁ U.1) ⊓ pr ⁻¹ᵁ (σ ⁻¹ᵁ U.1)) ⊤
    (fun U => homOfLE le_top) ?_ _ _ ?_
  · intro z _
    have hz : σ (a z) = σ (pr z) := by
      have := congrArg (fun h : Z ⟶ W => h.base z) hinv
      exact this
    obtain ⟨_, ⟨U, hU, rfl⟩, hzU, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (σ (pr z))) isOpen_univ
    rw [TopologicalSpace.Opens.mem_iSup]
    refine ⟨⟨U, hU⟩, ?_, ?_⟩
    · show σ (a z) ∈ U
      rw [hz]; exact hzU
    · exact hzU
  · intro U
    have h := hloc U
    rw [app_restrict_top, app_restrict_top] at h
    have comp : ∀ {A B : Z.Opens} (i : B ≤ A) (j : A ≤ ⊤) (x : Γ(Z, ⊤)),
        Z.presheaf.map (homOfLE i).op (Z.presheaf.map (homOfLE j).op x) =
          Z.presheaf.map (homOfLE (i.trans j)).op x := by
      intro A B i j x
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl
    rw [comp, comp] at h
    show Z.presheaf.map _ (a.appTop s) = Z.presheaf.map _ (c * pr.appTop s)
    rw [map_mul]
    exact h

variable {k : Type u} [Field k] {B W W' : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {f : W ⟶ B} {K : W.IdealSheafData} {d : ℕ}
    {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]

/-- The exceptional coordinate of a cobordant blow-up is equivariant. -/
private theorem IsCobordantBlowup.equivariant_s (hσ : IsCobordantBlowup (f ≫ sB) K d σ s) :
    (ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (X := Over.mk (σ ≫ f ≫ sB))).left.appTop s =
      (fst ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (Over.mk (σ ≫ f ≫ sB))).left.appTop s := by
  refine equivariant_s_global _ _ σ hσ.smul_comp _ s fun U => ?_
  obtain ⟨j, hjo, -, -, ⟨x₀, hx₀, hxs⟩, hP5⟩ := hσ.exists_chart U
  have hT := (isRees_adjoin K d U).T_mem
  have hx : x₀ = ⟨T 1, hT⟩ := Subtype.ext hx₀
  subst hx
  have h := hP5 (-1) 1 ⟨T 1, hT⟩ (by simp)
  have hy : (σ ⁻¹ᵁ U.1).topIso.hom ((σ ⁻¹ᵁ U.1).ι.appTop s) =
      W'.presheaf.map (homOfLE (le_top : σ ⁻¹ᵁ U.1 ≤ ⊤)).op s := by
    rw [ι_appTop_eq, Iso.inv_hom_id_apply]
  simp only [] at h
  rw [hxs, hy] at h
  exact h

end Equiv

section Prod

attribute [local instance] Hom.monoid

variable {S : Scheme.{u}} {G N X : Over S} [MonObj G] [MonObj N] [ModObj G X] [ModObj N X]

private lemma comp_smul_aux {Z Z' : Over S} (e : Z' ⟶ Z) (g : Z ⟶ G) (x : Z ⟶ X) :
    e ≫ (g • x) = (e ≫ g) • (e ≫ x) := by
  rw [Hom.smul_def, Hom.smul_def, ← Category.assoc, comp_lift]

private lemma mul_lift_aux {Z : Over S} (a a' : Z ⟶ G) (b b' : Z ⟶ N) :
    lift a b * lift a' b' = lift (a * a') (b * b') := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [Hom.mul_def]

private lemma mul_comp_fst_aux {Z : Over S} (a b : Z ⟶ G ⊗ N) :
    (a * b) ≫ fst G N = (a ≫ fst G N) * (b ≫ fst G N) := by
  have ha : a = lift (a ≫ fst G N) (a ≫ snd G N) := by simp
  have hb : b = lift (b ≫ fst G N) (b ≫ snd G N) := by simp
  rw [ha, hb, mul_lift_aux]
  simp

private lemma mul_comp_snd_aux {Z : Over S} (a b : Z ⟶ G ⊗ N) :
    (a * b) ≫ snd G N = (a ≫ snd G N) * (b ≫ snd G N) := by
  have ha : a = lift (a ≫ fst G N) (a ≫ snd G N) := by simp
  have hb : b = lift (b ≫ fst G N) (b ≫ snd G N) := by simp
  rw [ha, hb, mul_lift_aux]
  simp

private lemma whiskerRight_eq_lift_aux {A B : Over S} (a : A ⟶ B) (Y : Over S) :
    a ▷ Y = lift (fst A Y ≫ a) (snd A Y) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

private lemma assoc_whiskerLeft_aux' {H Y : Over S} (m : H ⊗ Y ⟶ Y) :
    (α_ H H Y).hom ≫ (H ◁ m) = lift (fst (H ⊗ H) Y ≫ fst H H)
      (lift (fst (H ⊗ H) Y ≫ snd H H) (snd (H ⊗ H) Y) ≫ m) := by
  have key : (α_ H H Y).hom ≫ snd H (H ⊗ Y) =
      lift (fst (H ⊗ H) Y ≫ snd H H) (snd (H ⊗ H) Y) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp
    rw [← Category.assoc, key]

/-- The action of the product `G ⊗ N` of two monoid objects acting on `X` by commuting actions. -/
private theorem exists_modObj_tensor
    (comm : ∀ {Z : Over S} (g : Z ⟶ G) (l : Z ⟶ N) (x : Z ⟶ X), g • (l • x) = l • (g • x)) :
    ∃ _ : ModObj (G ⊗ N) X, ModObj.smul (M := G ⊗ N) (X := X) =
      (fst (G ⊗ N) X ≫ fst G N) • ((fst (G ⊗ N) X ≫ snd G N) • snd (G ⊗ N) X) := by
  let sm : (G ⊗ N) ⊗ X ⟶ X :=
    (fst (G ⊗ N) X ≫ fst G N) • ((fst (G ⊗ N) X ≫ snd G N) • snd (G ⊗ N) X)
  have hsm : ∀ {Z : Over S} (h : Z ⟶ G ⊗ N) (x : Z ⟶ X),
      lift h x ≫ sm = (h ≫ fst G N) • ((h ≫ snd G N) • x) := by
    intro Z h x
    simp only [sm]
    rw [comp_smul_aux, comp_smul_aux]
    simp
  refine ⟨ModObj.mk sm ?_ ?_, rfl⟩
  · change (MonObj.one (X := G ⊗ N) ▷ X) ≫ sm = (λ_ X).hom
    rw [whiskerRight_eq_lift_aux, hsm]
    have hf : fst (𝟙_ (Over S)) X = toUnit _ := toUnit_unique _ _
    have e1 : (fst (𝟙_ (Over S)) X ≫ MonObj.one (X := G ⊗ N)) ≫ fst G N = 1 := by
      simp [Hom.one_def, hf]
    have e2 : (fst (𝟙_ (Over S)) X ≫ MonObj.one (X := G ⊗ N)) ≫ snd G N = 1 := by
      simp [Hom.one_def, hf]
    rw [e1, e2, one_smul, one_smul, leftUnitor_hom]
  · change (MonObj.mul (X := G ⊗ N) ▷ X) ≫ sm = (α_ (G ⊗ N) (G ⊗ N) X).hom ≫ ((G ⊗ N) ◁ sm) ≫ sm
    rw [← Category.assoc, assoc_whiskerLeft_aux', whiskerRight_eq_lift_aux, hsm, hsm, hsm]
    have hμ : ∀ {Z : Over S} (u : Z ⟶ (G ⊗ N) ⊗ (G ⊗ N)),
        u ≫ MonObj.mul = (u ≫ fst _ _) * (u ≫ snd _ _) := by
      intro Z u
      rw [Hom.mul_def]
      simp
    rw [hμ, mul_comp_fst_aux, mul_comp_snd_aux]
    simp only [mul_smul]
    rw [comm]

private lemma smul_comp_hom_aux {W₀ : Over S} [ModObj G W₀] (σo : X ⟶ W₀)
    (hG1 : ModObj.smul (M := G) (X := X) ≫ σo = (G ◁ σo) ≫ ModObj.smul (M := G) (X := W₀))
    {Z : Over S} (g : Z ⟶ G) (y : Z ⟶ X) : (g • y) ≫ σo = g • (y ≫ σo) := by
  rw [Hom.smul_def, Hom.smul_def, Category.assoc, hG1, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;> simp

private lemma smul_comp_inv_aux {W₀ : Over S} (σo : X ⟶ W₀)
    (hN1 : ModObj.smul (M := N) (X := X) ≫ σo = snd N X ≫ σo)
    {Z : Over S} (l : Z ⟶ N) (y : Z ⟶ X) : (l • y) ≫ σo = y ≫ σo := by
  rw [Hom.smul_def, Category.assoc, hN1, ← Category.assoc, lift_snd]

private lemma smul_appTop_G_aux (s : Γ(X.left, ⊤))
    (hG2 : (ModObj.smul (M := G) (X := X)).left.appTop s = (snd G X).left.appTop s)
    {Z : Over S} (g : Z ⟶ G) (y : Z ⟶ X) : (g • y).left.appTop s = y.left.appTop s := by
  rw [Hom.smul_def, appTop_comp_over, hG2, ← appTop_comp_over, lift_snd]

private lemma smul_appTop_N_aux (s : Γ(X.left, ⊤)) (c : Γ(N.left, ⊤))
    (hN2 : (ModObj.smul (M := N) (X := X)).left.appTop s =
      (fst N X).left.appTop c * (snd N X).left.appTop s)
    {Z : Over S} (l : Z ⟶ N) (y : Z ⟶ X) :
    (l • y).left.appTop s = l.left.appTop c * y.left.appTop s := by
  rw [Hom.smul_def, appTop_comp_over, hN2, map_mul, ← appTop_comp_over, ← appTop_comp_over,
    lift_fst, lift_snd]

private lemma lift_comp_tensor_smul_aux (i : ModObj (G ⊗ N) X)
    (hi : i.smul = (fst (G ⊗ N) X ≫ fst G N) • ((fst (G ⊗ N) X ≫ snd G N) • snd (G ⊗ N) X))
    {Z : Over S} (h : Z ⟶ G ⊗ N) (x : Z ⟶ X) :
    lift h x ≫ i.smul = (h ≫ fst G N) • ((h ≫ snd G N) • x) := by
  rw [hi, comp_smul_aux, comp_smul_aux]
  simp

/-- The properties of the product action: restriction to `N`, equivariance of `σo`, and the
value on the coordinate `s`. -/
private theorem tensor_props {W₀ : Over S} [ModObj G W₀] (σo : X ⟶ W₀)
    (s : Γ(X.left, ⊤)) (c : Γ(N.left, ⊤))
    (hG1 : ModObj.smul (M := G) (X := X) ≫ σo = (G ◁ σo) ≫ ModObj.smul (M := G) (X := W₀))
    (hG2 : (ModObj.smul (M := G) (X := X)).left.appTop s = (snd G X).left.appTop s)
    (hN1 : ModObj.smul (M := N) (X := X) ≫ σo = snd N X ≫ σo)
    (hN2 : (ModObj.smul (M := N) (X := X)).left.appTop s =
      (fst N X).left.appTop c * (snd N X).left.appTop s)
    (i : ModObj (G ⊗ N) X)
    (hi : i.smul = (fst (G ⊗ N) X ≫ fst G N) • ((fst (G ⊗ N) X ≫ snd G N) • snd (G ⊗ N) X)) :
    ModObj.smul (M := N) (X := X) =
        (CartesianMonoidalCategory.lift (toUnit N ≫ MonObj.one (X := G)) (𝟙 N) ▷ X) ≫ i.smul ∧
      i.smul ≫ σo = (fst G N ⊗ₘ σo) ≫ ModObj.smul (M := G) (X := W₀) ∧
      i.smul.left.appTop s =
        (fst (G ⊗ N) X ≫ snd G N).left.appTop c * (snd (G ⊗ N) X).left.appTop s := by
  refine ⟨?_, ?_, ?_⟩
  · rw [whiskerRight_eq_lift_aux, lift_comp_tensor_smul_aux i hi]
    have hu : fst N X ≫ toUnit N = toUnit (N ⊗ X) := toUnit_unique _ _
    have h1 : (fst N X ≫ CartesianMonoidalCategory.lift (toUnit N ≫ MonObj.one (X := G))
        (𝟙 N)) ≫ fst G N = 1 := by
      rw [Category.assoc, lift_fst, ← Category.assoc, hu, Hom.one_def]
    have h2 : (fst N X ≫ CartesianMonoidalCategory.lift (toUnit N ≫ MonObj.one (X := G))
        (𝟙 N)) ≫ snd G N = fst N X := by
      rw [Category.assoc, lift_snd, Category.comp_id]
    rw [h1, h2, one_smul, Hom.smul_def, lift_fst_snd, Category.id_comp]
  · rw [hi, smul_comp_hom_aux σo hG1, smul_comp_inv_aux σo hN1]
    have : (fst G N ⊗ₘ σo) = CartesianMonoidalCategory.lift (fst (G ⊗ N) X ≫ fst G N)
        (snd (G ⊗ N) X ≫ σo) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [this, Hom.smul_def]
  · rw [hi, smul_appTop_G_aux s hG2, smul_appTop_N_aux s c hN2]

/-- The two actions on the blow-up commute, by the non-zero-divisor criterion. -/
private theorem smul_comm_of_hext {W₀ : Over S} [ModObj G W₀] (σo : X ⟶ W₀)
    (s : Γ(X.left, ⊤)) (c : Γ(N.left, ⊤)) (hc : IsUnit c)
    (hG1 : ModObj.smul (M := G) (X := X) ≫ σo = (G ◁ σo) ≫ ModObj.smul (M := G) (X := W₀))
    (hG2 : (ModObj.smul (M := G) (X := X)).left.appTop s = (snd G X).left.appTop s)
    (hN1 : ModObj.smul (M := N) (X := X) ≫ σo = snd N X ≫ σo)
    (hN2 : (ModObj.smul (M := N) (X := X)).left.appTop s =
      (fst N X).left.appTop c * (snd N X).left.appTop s)
    (hext : ∀ {Z : Over S} (F F' P : Z ⟶ X) (u : Γ(Z.left, ⊤)), Flat P.left → IsUnit u →
      F ≫ σo = F' ≫ σo → F.left.appTop s = u * P.left.appTop s →
        F'.left.appTop s = u * P.left.appTop s → F = F')
    (hfl : Flat (snd G (N ⊗ X) ≫ snd N X).left)
    {Z : Over S} (g : Z ⟶ G) (l : Z ⟶ N) (x : Z ⟶ X) : g • (l • x) = l • (g • x) := by
  have E1 := fun {Z : Over S} (g : Z ⟶ G) (y : Z ⟶ X) => smul_comp_hom_aux σo hG1 g y
  have E2 := fun {Z : Over S} (l : Z ⟶ N) (y : Z ⟶ X) => smul_comp_inv_aux σo hN1 l y
  have S1 := fun {Z : Over S} (g : Z ⟶ G) (y : Z ⟶ X) => smul_appTop_G_aux s hG2 g y
  have S2 := fun {Z : Over S} (l : Z ⟶ N) (y : Z ⟶ X) => smul_appTop_N_aux s c hN2 l y
  have key : ∀ (g₀ : (G ⊗ (N ⊗ X)) ⟶ G) (l₀ : (G ⊗ (N ⊗ X)) ⟶ N) (x₀ : (G ⊗ (N ⊗ X)) ⟶ X),
      x₀ = snd G (N ⊗ X) ≫ snd N X → l₀ = snd G (N ⊗ X) ≫ fst N X →
        g₀ • (l₀ • x₀) = l₀ • (g₀ • x₀) := by
    intro g₀ l₀ x₀ hx₀ hl₀
    haveI : Flat x₀.left := by rw [hx₀]; exact hfl
    refine hext _ _ x₀ (l₀.left.appTop c) inferInstance (hc.map _) ?_ ?_ ?_
    · rw [E1, E2, E2, E1]
    · rw [S1, S2]
    · rw [S2, S1]
  have h := congrArg (fun F => lift g (lift l x) ≫ F)
    (key (fst G (N ⊗ X)) (snd G (N ⊗ X) ≫ fst N X) (snd G (N ⊗ X) ≫ snd N X) rfl rfl)
  simp only [comp_smul_aux] at h
  simpa using h

end Prod

section Assemble

attribute [local instance] Hom.monoid

private lemma flat_Gm {k : Type u} [Field k] :
    Flat ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom := by
  show Flat (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])))
  rw [HasRingHomProperty.Spec_iff (P := @Flat)]
  exact RingHom.flat_algebraMap_iff.2 inferInstance

variable {k : Type u} [Field k] {B W W' : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {f : W ⟶ B} {K : W.IdealSheafData} {d : ℕ}
    {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]

/-- **The product action.** The lifted actions of `G` and of `𝔾ₘ` commute and form an action of
`G × 𝔾ₘ` on the cobordant blow-up. -/
private theorem IsCobordantBlowup.exists_modObj_prod (hσ : IsCobordantBlowup (f ≫ sB) K d σ s)
    (G : Over (Spec (.of k))) [MonObj G] [Flat G.hom] [ModObj G (Over.mk (f ≫ sB))]
    (hJ : ∀ e : ℤ, (weightedSectionIdeal K d e).comap
        (ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left =
      (weightedSectionIdeal K d e).comap (snd G (Over.mk (f ≫ sB))).left) :
    ∃ act' : ModObj (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Over.mk (σ ≫ f ≫ sB)),
      ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := Over.mk (σ ≫ f ≫ sB)) =
        (CartesianMonoidalCategory.lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ _) ≫ act'.smul ∧
      act'.smul ≫ Over.homMk (V := Over.mk (f ≫ sB)) σ =
        (fst G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ
          Over.homMk (V := Over.mk (f ≫ sB)) σ) ≫ ModObj.smul (M := G) (X := Over.mk (f ≫ sB)) ∧
      act'.smul.left.appTop s =
        (fst _ _ ≫ snd G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
            ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
          (snd _ (Over.mk (σ ≫ f ≫ sB))).left.appTop s := by
  obtain ⟨iG, hG1, hG2⟩ := hσ.exists_modObj_lift G hJ
  letI : ModObj G (Over.mk (σ ≫ f ≫ sB)) := iG
  let σo : Over.mk (σ ≫ f ≫ sB) ⟶ Over.mk (f ≫ sB) := Over.homMk σ
  have hN1 : ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
      (X := Over.mk (σ ≫ f ≫ sB)) ≫ σo =
      snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB)) ≫ σo := by
    ext
    exact hσ.smul_comp
  have hN2 := hσ.equivariant_s
  have hc : IsUnit ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) :=
    (isUnit_T (-1)).map (Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv.hom
  have hext : ∀ {Z : Over (Spec (.of k))} (F F' P : Z ⟶ Over.mk (σ ≫ f ≫ sB))
      (u : Γ(Z.left, ⊤)), Flat P.left → IsUnit u → F ≫ σo = F' ≫ σo →
        F.left.appTop s = u * P.left.appTop s → F'.left.appTop s = u * P.left.appTop s →
          F = F' := by
    intro Z F F' P u hP hu hc h1 h2
    have hc' : F.left ≫ σ = F'.left ≫ σ := by
      have := congrArg Over.Hom.left hc
      simpa [σo] using this
    ext
    exact hσ.hom_ext_to_blowup_unit F.left F'.left P.left u hu hc' h1 h2
  haveI : Flat G.hom := inferInstance
  haveI : Flat ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom := flat_Gm
  haveI : Flat (snd G (((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗
      Over.mk (σ ≫ f ≫ sB)) ≫ snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Over.mk (σ ≫ f ≫ sB))).left := by
    rw [Over.comp_left]
    haveI : Flat (snd G (((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗
      Over.mk (σ ≫ f ≫ sB))).left := flat_snd_asOver _ _
    haveI : Flat (snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Over.mk (σ ≫ f ≫ sB))).left := flat_snd_asOver _ _
    infer_instance
  have comm := fun {Z : Over (Spec (.of k))} (g : Z ⟶ G)
      (l : Z ⟶ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (x : Z ⟶ Over.mk (σ ≫ f ≫ sB)) =>
    smul_comm_of_hext σo s _ hc hG1 hG2 hN1 hN2 hext inferInstance g l x
  obtain ⟨iH, hiH⟩ := exists_modObj_tensor comm
  obtain ⟨h1, h2, h3⟩ := tensor_props σo s _ hG1 hG2 hN1 hN2 iH hiH
  exact ⟨iH, h1, h2, h3⟩

end Assemble

section LogAction

private theorem smooth_laurent (k : Type u) [Field k] : Algebra.Smooth k k[T;T⁻¹] := by
  haveI : Algebra.Smooth k (MvPolynomial PUnit.{u+1} k) := inferInstance
  haveI : Algebra.Smooth k (Polynomial k) :=
    Algebra.Smooth.of_equiv (MvPolynomial.pUnitAlgEquiv k)
  haveI : IsLocalization.Away (Polynomial.X : Polynomial k) k[T;T⁻¹] := inferInstance
  haveI : Algebra.Smooth (Polynomial k) k[T;T⁻¹] :=
    Algebra.Smooth.of_isLocalization_Away (Polynomial.X : Polynomial k)
  haveI : IsScalarTower k (Polynomial k) k[T;T⁻¹] := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    simp
  exact Algebra.Smooth.comp k (Polynomial k) k[T;T⁻¹]

private lemma smooth_Gm {k : Type u} [Field k] :
    Smooth ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom := by
  haveI := smooth_laurent k
  show Smooth (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])))
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact (RingHom.smooth_algebraMap (R := k) (S := k[T;T⁻¹])).2 this

private lemma smooth_tensor_hom {S : Scheme.{u}} (A B : Over S) [Smooth A.hom] [Smooth B.hom] :
    Smooth (A ⊗ B).hom := by
  have : (A ⊗ B).hom = (fst A B).left ≫ A.hom := (Over.w (fst A B)).symm
  rw [this, Over.fst_left]
  infer_instance

private lemma smooth_snd_asOver {S : Scheme.{u}} (X : Over S) (G : Over S) [Smooth G.hom] :
    Smooth (snd G X).left := by
  rw [Over.snd_left]
  infer_instance

section Shear

attribute [local instance] Hom.group

private theorem isIso_lift_fst_smul {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (G X : C) [GrpObj G] [ModObj G X] :
    IsIso (CartesianMonoidalCategory.lift (fst G X) (ModObj.smul (M := G) (X := X))) := by
  have key3 : ∀ {Y Z : C} (f : Z ⟶ Y) (g : Y ⟶ G) (y : Y ⟶ X),
      f ≫ (g • y) = (f ≫ g) • (f ≫ y) := by
    intro Y Z f g y
    rw [Hom.smul_def, Hom.smul_def, ← Category.assoc, comp_lift]
  have hs : ModObj.smul (M := G) (X := X) = fst G X • snd G X := by
    rw [Hom.smul_def, lift_fst_snd, Category.id_comp]
  refine ⟨CartesianMonoidalCategory.lift (fst G X) ((fst G X)⁻¹ • snd G X), ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [Category.assoc, lift_snd, key3, Category.id_comp, GrpObj.comp_inv, lift_fst, lift_snd,
        hs]
      exact inv_smul_smul _ _
  · apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [Category.assoc, lift_snd, Category.id_comp, ← Hom.smul_def]
      exact smul_inv_smul _ _

end Shear

private lemma smooth_smul {S : Scheme.{u}} (H X : Over S) [GrpObj H] [Smooth H.hom]
    [ModObj H X] : Smooth (ModObj.smul (M := H) (X := X)).left := by
  haveI := smooth_snd_asOver X H
  haveI := isIso_lift_fst_smul H X
  have h : (ModObj.smul (M := H) (X := X)) =
      CartesianMonoidalCategory.lift (fst H X) (ModObj.smul (M := H) (X := X)) ≫ snd H X := by
    simp
  rw [h, Over.comp_left]
  haveI : IsIso (CartesianMonoidalCategory.lift (fst H X)
    (ModObj.smul (M := H) (X := X))).left := inferInstance
  infer_instance

private theorem mem_support_inf_iff' {X : Scheme.{u}} (I J : X.IdealSheafData) (x : X) :
    x ∈ (I ⊓ J).support ↔ x ∈ I.support ∨ x ∈ J.support := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  have h1 := fun K : X.IdealSheafData =>
    Scheme.IdealSheafData.mem_support_iff_of_mem (I := K) (U := ⟨U, hU⟩) hxU
  rw [h1, h1, h1, Scheme.IdealSheafData.ideal_inf]
  have := Scheme.zeroLocus_inf X (I.ideal ⟨U, hU⟩) (J.ideal ⟨U, hU⟩)
  rw [← Set.mem_union, ← this]
  rfl

private theorem comap_boundary_eq {Y W' W : Scheme.{u}} (σ : W' ⟶ W) (s : Γ(W', ⊤))
    (DW : W.IdealSheafData) (h₁ h₂ : Y ⟶ W') [Smooth h₁] [Smooth h₂]
    (hD : ∀ x : Y, σ (h₁ x) ∈ DW.support ↔ σ (h₂ x) ∈ DW.support)
    (u : Γ(Y, ⊤)) (hu : IsUnit u) (hs : h₁.appTop s = u * h₂.appTop s) :
    (DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical.comap h₁ =
      (DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical.comap h₂ := by
  set A := DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s}) with hA
  have key : ∀ (h : Y ⟶ W') [Smooth h], A.radical.comap h =
      Scheme.IdealSheafData.vanishingIdeal (⟨h.base ⁻¹' (A.support : Set W'),
        A.support.isClosed.preimage h.continuous⟩ : TopologicalSpace.Closeds Y) := by
    intro h _
    rw [← Scheme.IdealSheafData.vanishingIdeal_support (I := A)]
    exact Helpers_lem_tsr_res2_chart_boundary_ideal.comap_vanishingIdeal_of_smooth h _ _ rfl
  rw [key h₁, key h₂]
  congr 1
  apply TopologicalSpace.Closeds.ext
  ext x
  have mc : ∀ (x : W'), x ∈ (DW.comap σ).support ↔ σ x ∈ DW.support := by
    intro x
    rw [Scheme.IdealSheafData.support_comap]
    rfl
  have zl : ∀ (h : Y ⟶ W') (x : Y), h x ∈ (Scheme.IdealSheafData.ofIdealTop
      (Ideal.span {s})).support ↔ x ∈ Y.zeroLocus (U := ⊤) ({h.appTop s} : Set Γ(Y, ⊤)) := by
    intro h x
    rw [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_ofIdealTop, Scheme.zeroLocus_span,
      ← Set.mem_preimage, Scheme.preimage_zeroLocus, Set.image_singleton]
    exact Iff.rfl
  have hz : Y.zeroLocus (U := ⊤) ({h₁.appTop s} : Set Γ(Y, ⊤)) =
      Y.zeroLocus (U := ⊤) ({h₂.appTop s} : Set Γ(Y, ⊤)) := by
    rw [hs, ← Scheme.zeroLocus_span Y ({u * h₂.appTop s} : Set Γ(Y, ⊤)),
      ← Scheme.zeroLocus_span Y ({h₂.appTop s} : Set Γ(Y, ⊤)),
      Ideal.span_singleton_mul_left_unit hu]
  show h₁ x ∈ (A.support : Set W') ↔ h₂ x ∈ (A.support : Set W')
  rw [SetLike.mem_coe, SetLike.mem_coe, hA, mem_support_inf_iff', mem_support_inf_iff', mc, mc,
    zl, zl, hD x, hz]

/-- The lifted action is an action on the log scheme `(W', (σ⁻¹ D_W ∪ V(s))_red, f ∘ σ)`. -/
private theorem isLogAction_lifted {k : Type u} [Field k] {B W W' : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {f : W ⟶ B} {DW : W.IdealSheafData} {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    (G : Over (Spec (.of k))) [GrpObj G] [Smooth G.hom] [ModObj G (Over.mk (f ≫ sB))]
    (hact : IsLogAction G sB f DW)
    [act' : ModObj (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
      (Over.mk ((σ ≫ f) ≫ sB))]
    (σo : Over.mk ((σ ≫ f) ≫ sB) ⟶ Over.mk (f ≫ sB)) (hσo : σo.left = σ)
    (h2 : act'.smul.left ≫ σ =
      ((fst G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ σo) ≫
          ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left)
    (h3 : act'.smul.left.appTop s =
      (fst _ _ ≫ snd G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd _ (Over.mk ((σ ≫ f) ≫ sB))).left.appTop s) :
    IsLogAction (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) sB (σ ≫ f)
      (DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical := by
  haveI : Smooth ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom := smooth_Gm
  haveI : Smooth (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom :=
    smooth_tensor_hom _ _
  haveI : Smooth (ModObj.smul (M := G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
      (X := Over.mk ((σ ≫ f) ≫ sB))).left := smooth_smul _ _
  haveI : Smooth (snd (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
      (Over.mk ((σ ≫ f) ≫ sB))).left := smooth_snd_asOver _ _
  have hsnd : ((fst G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ σo) ≫
          snd G (Over.mk (f ≫ sB))).left =
      (snd (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk ((σ ≫ f) ≫ sB))).left ≫
        σ := by
    rw [tensorHom_snd, Over.comp_left, hσo]
  refine ⟨?_, ?_⟩
  · show act'.smul.left ≫ σ ≫ f = (snd _ (Over.mk ((σ ≫ f) ≫ sB))).left ≫ σ ≫ f
    have e1 : act'.smul.left ≫ σ ≫ f = (act'.smul.left ≫ σ) ≫ f := (Category.assoc _ _ _).symm
    rw [e1, h2]
    have e2 : ((fst G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ σo) ≫
        ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left ≫ f =
        (fst G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ σo).left ≫
          (ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left ≫ f := Category.assoc _ _ _
    rw [e2, hact.smul_comp]
    calc (fst G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ σo).left ≫
          (snd G (Over.mk (f ≫ sB))).left ≫ f
        = ((fst G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ σo) ≫
          snd G (Over.mk (f ≫ sB))).left ≫ f := (Category.assoc _ _ _).symm
      _ = ((snd (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (Over.mk ((σ ≫ f) ≫ sB))).left ≫ σ) ≫ f := by rw [hsnd]
      _ = _ := Category.assoc _ _ _
  · have mc : ∀ (y : (G ⊗ Over.mk (f ≫ sB)).left), y ∈ (DW.comap
        (ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left).support ↔
        (ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left y ∈ DW.support := by
      intro y
      rw [Scheme.IdealSheafData.support_comap]
      rfl
    have mc' : ∀ (y : (G ⊗ Over.mk (f ≫ sB)).left), y ∈ (DW.comap
        (snd G (Over.mk (f ≫ sB))).left).support ↔
        (snd G (Over.mk (f ≫ sB))).left y ∈ DW.support := by
      intro y
      rw [Scheme.IdealSheafData.support_comap]
      rfl
    have hsupp : ∀ y, (ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left y ∈ DW.support ↔
        (snd G (Over.mk (f ≫ sB))).left y ∈ DW.support := by
      intro y
      rw [← mc, ← mc', hact.comap_eq]
    have hD : ∀ x, σ (act'.smul.left x) ∈ DW.support ↔
        σ ((snd (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (Over.mk ((σ ≫ f) ≫ sB))).left x) ∈ DW.support := by
      intro x
      have hx : σ (act'.smul.left x) = (ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left
          ((fst G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ σo).left x) := by
        rw [← Scheme.Hom.comp_apply, h2]
        rfl
      have hy : (snd G (Over.mk (f ≫ sB))).left
          ((fst G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ σo).left x) =
          σ ((snd (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
            (Over.mk ((σ ≫ f) ≫ sB))).left x) := by
        have := congrArg (fun F => F.base x) hsnd
        exact this
      rw [hx, hsupp, hy]
    have hu : IsUnit ((fst (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Over.mk ((σ ≫ f) ≫ sB)) ≫ snd G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1)))) :=
      ((isUnit_T (-1)).map (Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv.hom).map _
    exact comap_boundary_eq σ s DW _ _ hD _ hu h3

end LogAction

end Helpers

/-- **Torus actions lift to the cobordant blow-up.** Let a smooth group `k`-scheme `G` act on the
log `B`-scheme `(W, D_W, f)`, and let `σ : W' ⟶ W`, with exceptional coordinate `s`, be the
cobordant blow-up of `W` along `K^{1/d}`, all of whose ideals of sections `J_e` are `G`-stable.
Then there is an action of `G × 𝔾ₘ` on `W'` whose restriction to `𝔾ₘ` is the action of the
blow-up, for which `σ` is equivariant (`G × 𝔾ₘ` acting on `W` through `G`), which sends `s` to
`λ⁻¹ s`, and which is an action on the log `B`-scheme `(W', (σ⁻¹(D_W) ∪ V(s))_red, f ∘ σ)`. -/
@[mmp "lem_tzn1_cb_torus_lifts"]
public theorem IsCobordantBlowup.exists_liftedAction {k : Type u} [Field k] {B W W' : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {f : W ⟶ B} {DW K : W.IdealSheafData} {d : ℕ}
    {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    (G : Over (Spec (.of k))) [GrpObj G] [Smooth G.hom] [ModObj G (Over.mk (f ≫ sB))]
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]
    (hσ : IsCobordantBlowup (f ≫ sB) K d σ s) (hact : IsLogAction G sB f DW)
    (hJ : ∀ e : ℤ,
      (weightedSectionIdeal K d e).comap (ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left =
        (weightedSectionIdeal K d e).comap (snd G (Over.mk (f ≫ sB))).left) :
    ∃ act' : ModObj (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Over.mk ((σ ≫ f) ≫ sB)),
      ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := Over.mk (σ ≫ f ≫ sB)) =
        (lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ _) ≫ act'.smul ∧
      act'.smul.left ≫ σ =
        ((fst G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ
          Over.homMk (U := Over.mk ((σ ≫ f) ≫ sB)) (V := Over.mk (f ≫ sB)) σ) ≫
          ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left ∧
      act'.smul.left.appTop s =
        (fst _ _ ≫ snd G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
            ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
          (snd _ (Over.mk ((σ ≫ f) ≫ sB))).left.appTop s ∧
      IsLogAction (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) sB (σ ≫ f)
        (DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical := by
  haveI : Flat G.hom := inferInstance
  obtain ⟨act', h1, h2, h3⟩ := hσ.exists_modObj_prod G hJ
  letI : ModObj (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
    (Over.mk ((σ ≫ f) ≫ sB)) := act'
  let σo : Over.mk ((σ ≫ f) ≫ sB) ⟶ Over.mk (f ≫ sB) := Over.homMk σ rfl
  have h2' : act'.smul.left ≫ σ =
      ((fst G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ σo) ≫
          ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left := congrArg Over.Hom.left h2
  exact ⟨act', h1, h2', h3, isLogAction_lifted G hact σo rfl h2' h3⟩

end MMP

end
