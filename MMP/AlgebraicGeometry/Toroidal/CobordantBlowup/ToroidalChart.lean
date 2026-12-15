module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.ToricBoundary
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.Defs
public import MMP.AlgebraicGeometry.Toric.ModelMonoid
public import MMP.AlgebraicGeometry.Toroidal.ToroidalChart
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.ModelReesAlgebra
public import MMP.AlgebraicGeometry.Toric.ModelMonoidToric
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.SmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealChartModel
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.ReesAlgebraIntegralClosure
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealSmoothPullback
public import MMP.AlgebraicGeometry.Toric.TorusPrincipalOpen
public import MMP.AlgebraicGeometry.Toroidal.Chart.BoundaryIdealAux

/-!
# The toroidal chart of a cobordant blow-up

Let `σ : W' → W` be the cobordant blow-up of `W` along `J = K^{1/d}` (`IsCobordantBlowup`),
with exceptional coordinate `s`, and let `(V, u, Q, θ, m, φ : U → W, ψ : U → M)` be a toroidal
chart (`ToroidalChartOverBase`) adapted to `(K, d)`, with parameters `z_1, …, z_n` and
monomials `χ^{q_1}, …, χ^{q_r}`, where `M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m`. Let
`Γ = Γ(Q; q_1, …, q_r; d)` be the model monoid (`modelMonoid`), `ι₀ : Q → Γ` the homomorphism
`q ↦ (q, 0)`, `θ' = ι₀ ∘ θ`, and `M' = V ×_{𝔸^r} 𝔸_Γ × 𝔸^m` the model formed with `θ'`, with
coordinates `z'_1, …, z'_n, z_{n+1}, …, z_m`. Let `μ : M' → M` be the morphism over `V` with
`χ^q ↦ χ^{(q,0)}`, `z_i ↦ z'_i χ^{(0,-1)}` for `i ≤ n` and `z_i ↦ z_i` for `i > n`.

Then `U' = W' ×_W U`, with projections `φ' : U' → W'` and `σ_U : U' → U`, is an open subscheme
of `U ×_M M'`, and the restriction `ψ' : U' → M'` of the second projection is étale and makes
`(V, u, Γ, θ', m, φ', ψ')` a toroidal chart of `(W', D_{W'}, f ∘ σ)` at every point of
`σ⁻¹(φ(U))`. Moreover `ψ'^* χ^{(q,e)} = σ_U^* χ^q · s^{-e}` and
`ψ'^* z'_i = σ_U^* z_i · s^{-1}` (`i ≤ n`), `ψ'^* z_i = σ_U^* z_i` (`i > n`).

## Main results

* `IsCobordantBlowup.exists_toroidalChart`: the chart `(V, u, Γ, θ', m, φ', ψ')` of the cobordant
  blow-up induced by an adapted chart.

## Implementation notes

* The adapted chart is given by the witnesses of `IsToroidalCentre.exists_adapted`: a chart `c`,
  the number `n` of parameters, the monomials `q : Fin r → Q` and the equality of the ideals
  `J_e(K 𝒪_U, d) = J_e(K_ψ, d)`. The bound `n ≤ m`, the condition that the `q_j` are non-units,
  log smoothness of `W` and the condition that `(K, d)` is a centre at the points outside `φ(U)`
  are not used, and are not assumed; only `d ≥ 1` is.
* The homomorphisms `ι₀ : Q →+ Γ`, `q ↦ (q, 0)`, and `μ` are given by their defining properties.
  A morphism into the relative affine space `M` over the fibre product is determined by its
  projections to `V` and to `𝔸_Q` and by the pullbacks of the coordinates, so these properties
  determine `μ`. The section `χ^{(0,-1)}` of `M'` is written for every `γ₀ ∈ Γ` with underlying
  element `(0, -1)`.
* `U ×_M M'` is the fibre product of `ψ` and `μ`; that `U'` is an open subscheme of it, with
  `σ_U` and `ψ'` the restrictions of the projections, is the existence of an open immersion
  `U' ⟶ U ×_M M'` over `U` and `M'`.
* The section `s` need not be invertible on `U'`, so the formulas involving `s^{-e}` are stated
  after clearing denominators: for `γ = (q, e) ∈ Γ` (with `q ∈ Q`, as `Γ ⊆ Q ⊕ ℤ`),
  `s^{e⁺} · ψ'^* χ^γ = σ_U^* χ^q · s^{e⁻}`, and `s · ψ'^* z'_i = σ_U^* z_i` for `i ≤ n`. For
  `γ = (q, 0)`, `(0, -1)` and `(q_j, d)` these are the formulas `ψ'^* χ^{(q,0)} = σ_U^* χ^q`,
  `ψ'^* χ^{(0,-1)} = s` and `ψ'^* χ^{(q_j,d)} = σ_U^* χ^{q_j} · s^{-d}`.
* The boundary of `W'` is `D_{W'} = (σ⁻¹(D_W) ∪ V(s))_red`, the ideal sheaf
  `(D_W.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical`, as in
  `IsCobordantBlowup`, and the structure morphism is `σ ≫ f`. The cobordant blow-up is formed over
  `Spec k` through `f ≫ sB`.
* The conclusion lists the conditions of `ToroidalChartOverBase` for the data
  `(V, r, u, Γ, θ', m, U', φ', ψ')`; the remaining one, that `Γ` is a toric monoid, is
  `isToricAddMonoid_modelMonoid`. The base field is an arbitrary field `k`, rather than `ℂ`
  as in [ATW_relative].

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW_relative]
* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

namespace BlowupChart

open TopologicalSpace

open TensorProduct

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
  refine ⟨fun h => ?_, fun h e' => ?_⟩
  · have := h e
    rwa [coeff_C_mul_T₀, if_pos rfl] at this
  · rw [coeff_C_mul_T₀]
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
      show L ((1 : A) ⊗ₜ x) = _
      simp only [L, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      rfl)⟩
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isPushout R A R' A')

end Base

/-- Flat base change of a Rees-like algebra along a ring isomorphism `B ≃ A`, as a pullback of
spectra over `Spec B`. -/
private theorem isPullback_spec_of_equiv {R R' B : Type u} [CommRing R] [CommRing R']
    [CommRing B] [Algebra R R'] [Module.Flat R R'] {J : ℤ → Ideal R} {A : Subalgebra R R[T;T⁻¹]}
    {A' : Subalgebra R' R'[T;T⁻¹]} (hA : IsRees J A)
    (hA' : IsRees (fun e => (J e).map (algebraMap R R')) A') (ν : R →+* B) (eA : B ≃+* A)
    (heA : ∀ r, eA (ν r) = algebraMap R A r) :
    IsPullback (Spec.map (CommRingCat.ofHom ((reesMap hA hA').comp eA.toRingHom)))
      (Spec.map (CommRingCat.ofHom (algebraMap R' A')))
      (Spec.map (CommRingCat.ofHom ν)) (Spec.map (CommRingCat.ofHom (algebraMap R R'))) := by
  have sq := hA.isPullback_spec hA'
  have hnu : algebraMap R A = eA.toRingHom.comp ν := RingHom.ext fun r => (heA r).symm
  let e₂ : Spec (.of A) ≅ Spec (.of B) := Scheme.Spec.mapIso eA.toCommRingCatIso.op
  have he₂ : e₂.hom = Spec.map (CommRingCat.ofHom eA.toRingHom) := rfl
  refine sq.of_iso (Iso.refl _) e₂ (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [he₂, Iso.refl_hom, Category.id_comp, ← Spec.map_comp]
    rfl
  · simp
  · rw [he₂, Iso.refl_hom, Category.comp_id, hnu, ← Spec.map_comp]
    rfl
  · simp

private lemma map_homOfLE_refl {X : Scheme.{u}} (V : X.Opens) (y : Γ(X, V)) :
    X.presheaf.map (homOfLE (le_refl V)).op y = y := by
  have hid : (homOfLE (le_refl V)).op = 𝟙 (Opposite.op V) := rfl
  rw [hid]
  simp

private lemma appLE_congr_hom {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) (V : Y.Opens)
    (W : X.Opens) (e : W ≤ f ⁻¹ᵁ V) (e' : W ≤ g ⁻¹ᵁ V) :
    f.appLE V W e = g.appLE V W e' := by
  subst h; rfl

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

/-- Restricting a section of `Y` over `V` along `f` and then to `O`, then viewing it as a global
section of the open subscheme `O`, is pulling back along `f.resLE`. -/
private lemma restrict_app_eq {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens) (O : X.Opens)
    (h : O ≤ f ⁻¹ᵁ V) (y : Γ(Y, V)) :
    O.topIso.inv (X.presheaf.map (homOfLE h).op (f.app V y)) =
      (f.resLE V O h).appTop (V.topIso.inv y) := by
  have hle : (⊤ : (↑O : Scheme).Opens) ≤ (O.ι ≫ f) ⁻¹ᵁ V := fun x _ => h x.2
  have hle1 : (⊤ : (↑O : Scheme).Opens) ≤ (f.resLE V O h ≫ V.ι) ⁻¹ᵁ V := by
    rw [Scheme.Hom.resLE_comp_ι]; exact hle
  have h1 := Scheme.Hom.appLE_comp_appLE (f.resLE V O h) V.ι V ⊤ ⊤ (by simp) (by simp)
  have h2 := Scheme.Hom.appLE_comp_appLE O.ι f V O ⊤ h (by simp)
  have h3 := appLE_congr_hom (Scheme.Hom.resLE_comp_ι f h) V ⊤ hle1 hle
  rw [h3, ← h2] at h1
  have h4 := congrArg (fun F : Γ(Y, V) ⟶ Γ(↑O, ⊤) => ConcreteCategory.hom F y) h1
  simp only [ConcreteCategory.comp_apply] at h4
  have e1 : Scheme.Hom.appLE V.ι V ⊤ (by simp) = V.topIso.inv := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]; rfl
  have e2 : Scheme.Hom.appLE O.ι O ⊤ (by simp) = O.topIso.inv := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]; rfl
  have e3 : Scheme.Hom.appLE f V O h = f.app V ≫ X.presheaf.map (homOfLE h).op := rfl
  have e4 := appLE_top_top (f.resLE V O h) (by simp)
  rw [e1, e2, e3] at h4
  erw [e4] at h4
  exact h4.symm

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

/-- The chart `j` of `σ⁻¹(U₀)` over `Spec A₀`. -/
private structure IsChartAt {X U : Scheme.{u}} (σ : X ⟶ U) (s : Γ(X, ⊤)) (U₀ : U.affineOpens)
    (A₀ : Subalgebra Γ(U, U₀) Γ(U, U₀)[T;T⁻¹])
    (j : (σ ⁻¹ᵁ U₀.1).toScheme ⟶ Spec (.of A₀)) : Prop where
  isOpenImmersion : IsOpenImmersion j
  comp : σ ∣_ U₀.1 ≫ U₀.2.isoSpec.hom =
    j ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(U, U₀) A₀))
  exists_s : ∃ x : A₀, (x : Γ(U, U₀)[T;T⁻¹]) = T 1 ∧
    j.appTop ((Scheme.ΓSpecIso (.of A₀)).inv x) = (σ ⁻¹ᵁ U₀.1).ι.appTop s

/-- The ring homomorphism `A₀ → Γ(X, σ⁻¹ U₀)` of a chart. -/
private noncomputable def chartHom {X U : Scheme.{u}} (σ : X ⟶ U) (U₀ : U.affineOpens)
    (A₀ : Subalgebra Γ(U, U₀) Γ(U, U₀)[T;T⁻¹])
    (j : (σ ⁻¹ᵁ U₀.1).toScheme ⟶ Spec (.of A₀)) : A₀ →+* Γ(X, σ ⁻¹ᵁ U₀.1) :=
  ((σ ⁻¹ᵁ U₀.1).topIso.hom.hom).comp ((j.appTop.hom).comp (Scheme.ΓSpecIso (.of A₀)).inv.hom)

private lemma chartHom_apply {X U : Scheme.{u}} (σ : X ⟶ U) (U₀ : U.affineOpens)
    (A₀ : Subalgebra Γ(U, U₀) Γ(U, U₀)[T;T⁻¹])
    (j : (σ ⁻¹ᵁ U₀.1).toScheme ⟶ Spec (.of A₀)) (a : A₀) :
    chartHom σ U₀ A₀ j a =
      (σ ⁻¹ᵁ U₀.1).topIso.hom (j.appTop ((Scheme.ΓSpecIso (.of A₀)).inv a)) := rfl

/-- On `Γ(U, U₀)`, the chart homomorphism is pullback of sections along `σ`. -/
private lemma chartHom_algebraMap {X U : Scheme.{u}} {σ : X ⟶ U} {s : Γ(X, ⊤)}
    {U₀ : U.affineOpens} {A₀ : Subalgebra Γ(U, U₀) Γ(U, U₀)[T;T⁻¹]}
    {j : (σ ⁻¹ᵁ U₀.1).toScheme ⟶ Spec (.of A₀)} (hj : IsChartAt σ s U₀ A₀ j)
    (g : Γ(U, U₀.1)) :
    chartHom σ U₀ A₀ j (algebraMap Γ(U, U₀.1) A₀ g) = σ.app U₀.1 g := by
  rw [chartHom_apply, ← appTop_specMap_inv (algebraMap Γ(U, U₀.1) A₀) g]
  have h1 : j.appTop ((Spec.map (CommRingCat.ofHom (algebraMap Γ(U, U₀.1) A₀))).appTop
      ((Scheme.ΓSpecIso (.of Γ(U, U₀.1))).inv g)) =
      (σ ∣_ U₀.1 ≫ U₀.2.isoSpec.hom).appTop ((Scheme.ΓSpecIso (.of Γ(U, U₀.1))).inv g) := by
    rw [hj.comp, Scheme.Hom.comp_appTop]
    rfl
  have hiso : Scheme.Hom.appTop U₀.2.isoSpec.hom =
      (Scheme.ΓSpecIso Γ(U, U₀.1)).hom ≫ U₀.1.topIso.inv :=
    IsAffineOpen.isoSpec_hom_appTop U₀.2
  rw [h1, Scheme.Hom.comp_appTop]
  simp only [ConcreteCategory.comp_apply]
  rw [hiso]
  simp only [ConcreteCategory.comp_apply]
  erw [Iso.inv_hom_id_apply]
  have := restrict_app_eq σ U₀.1 (σ ⁻¹ᵁ U₀.1) le_rfl g
  rw [← Scheme.Hom.resLE_eq_morphismRestrict]
  rw [← this]
  rw [Iso.inv_hom_id_apply]
  exact map_homOfLE_refl _ _

/-- Gluing of ring homomorphisms into the sections over the members of an open cover. -/
private theorem exists_ringHom_of_compat {X : Scheme.{u}} {ι : Type*} (P : ι → X.Opens)
    (hP : ⨆ i, P i = ⊤) {A : Type*} [CommRing A] (α : ∀ i, A →+* Γ(X, P i))
    (hα : ∀ i k, ∀ a, X.presheaf.map (homOfLE (inf_le_left : P i ⊓ P k ≤ P i)).op (α i a) =
        X.presheaf.map (homOfLE (inf_le_right : P i ⊓ P k ≤ P k)).op (α k a)) :
    ∃ ρ : A →+* Γ(X, ⊤), ∀ i a,
      X.presheaf.map (homOfLE (le_top : P i ≤ ⊤)).op (ρ a) = α i a := by
  have hcov : (⊤ : X.Opens) ≤ iSup P := hP.symm.le
  have hex : ∀ a : A, ∃! s : Γ(X, ⊤), ∀ i,
      X.presheaf.map (homOfLE (le_top : P i ≤ ⊤)).op s = α i a := by
    intro a
    exact TopCat.Sheaf.existsUnique_gluing' X.sheaf P ⊤ (fun i => homOfLE le_top) hcov
      (fun i => α i a) (fun i k => hα i k a)
  choose ρ hρ using fun a => (hex a).exists
  have huniq : ∀ (a : A) (s : Γ(X, ⊤)),
      (∀ i, X.presheaf.map (homOfLE (le_top : P i ≤ ⊤)).op s = α i a) → s = ρ a :=
    fun a s hs => (hex a).unique hs (hρ a)
  refine ⟨{ toFun := ρ
            map_one' := ?_
            map_mul' := ?_
            map_zero' := ?_
            map_add' := ?_ }, fun i a => hρ a i⟩
  · refine (huniq 1 1 fun i => ?_).symm
    simp
  · intro a b
    refine (huniq (a * b) (ρ a * ρ b) fun i => ?_).symm
    simp [hρ]
  · refine (huniq 0 0 fun i => ?_).symm
    simp
  · intro a b
    refine (huniq (a + b) (ρ a + ρ b) fun i => ?_).symm
    simp [hρ]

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

/-- `s` is a non-zero-divisor on the sections over every open. -/
private def SReg {X : Scheme.{u}} (s : Γ(X, ⊤)) : Prop :=
  ∀ (O : X.Opens) (t : Γ(X, O)),
    X.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op s * t = 0 → t = 0

/-- The exceptional coordinate is a non-zero-divisor, given charts over the members of an open
cover. -/
private lemma sReg_of_charts {X U : Scheme.{u}} (σ : X ⟶ U) (s : Γ(X, ⊤))
    (J₀ : ∀ U₀ : U.affineOpens, ℤ → Ideal Γ(U, U₀))
    (A₀ : ∀ U₀ : U.affineOpens, Subalgebra Γ(U, U₀) Γ(U, U₀)[T;T⁻¹])
    (hA₀ : ∀ U₀, IsRees (J₀ U₀) (A₀ U₀))
    (j₀ : ∀ U₀ : U.affineOpens, (σ ⁻¹ᵁ U₀.1).toScheme ⟶ Spec (.of (A₀ U₀)))
    (hj₀ : ∀ U₀, IsChartAt σ s U₀ (A₀ U₀) (j₀ U₀)) : SReg s := by
  intro O t ht
  have hcov : (O : X.Opens) ≤ iSup (fun U₀ : U.affineOpens => O ⊓ σ ⁻¹ᵁ U₀.1) := by
    intro x hx
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ := U.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (σ x)) isOpen_univ
    rw [TopologicalSpace.Opens.mem_iSup]
    exact ⟨⟨V, hV⟩, hx, hxV⟩
  refine TopCat.Sheaf.eq_of_locally_eq' X.sheaf (fun U₀ : U.affineOpens => O ⊓ σ ⁻¹ᵁ U₀.1) O
    (fun U₀ => homOfLE inf_le_left) hcov t 0 fun U₀ => ?_
  rw [map_zero]
  set O' : X.Opens := O ⊓ σ ⁻¹ᵁ U₀.1 with hO'
  have hle : O' ≤ σ ⁻¹ᵁ U₀.1 := inf_le_right
  haveI := (hj₀ U₀).isOpenImmersion
  let j' : O'.toScheme ⟶ Spec (.of (A₀ U₀)) := X.homOfLE hle ≫ j₀ U₀
  haveI : Flat j' := inferInstance
  obtain ⟨x, hx, hxs⟩ := (hj₀ U₀).exists_s
  have hxT : x = ⟨T 1, (hA₀ U₀).T_mem⟩ := Subtype.ext hx
  subst hxT
  have hreg := (hA₀ U₀).T_isSMulRegular
  set t' : Γ(X, O') := X.presheaf.map (homOfLE (inf_le_left : O ⊓ σ ⁻¹ᵁ U₀.1 ≤ O)).op t with ht'
  have hres : X.presheaf.map (homOfLE (inf_le_left : O ⊓ σ ⁻¹ᵁ U₀.1 ≤ O)).op
      (X.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op s) =
      X.presheaf.map (homOfLE (le_top : O' ≤ ⊤)).op s := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
  have hjs : j'.appTop ((Scheme.ΓSpecIso (.of (A₀ U₀))).inv ⟨T 1, (hA₀ U₀).T_mem⟩) =
      O'.topIso.inv (X.presheaf.map (homOfLE (le_top : O' ≤ ⊤)).op s) := by
    rw [← ι_appTop_eq O' s, ← Scheme.homOfLE_ι X hle]
    simp only [j', Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply]
    rw [hxs]
  have h0 := isSMulRegular_appTop_of_flat j' hreg (O'.topIso.inv t') (by
    rw [hjs, ← map_mul, ← map_zero O'.topIso.inv.hom]
    congr 1
    rw [← hres, ← map_mul, ht, map_zero])
  have h1 : t' = O'.topIso.hom (O'.topIso.inv t') := (Iso.inv_hom_id_apply _ _).symm
  rw [h0, map_zero] at h1
  exact h1

private lemma app_restrict_top {Z X : Scheme.{u}} (a : Z ⟶ X) (V : X.Opens) (s : Γ(X, ⊤)) :
    a.app V (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s) =
      Z.presheaf.map (homOfLE (le_top : a ⁻¹ᵁ V ≤ ⊤)).op (a.appTop s) := by
  have := a.naturality (homOfLE (le_top : V ≤ ⊤)).op
  have h2 := congrArg (fun F : Γ(X, ⊤) ⟶ Γ(Z, a ⁻¹ᵁ V) => ConcreteCategory.hom F s) this
  simp only [ConcreteCategory.comp_apply] at h2
  exact h2

section HomExt

variable {R : Type*} [CommRing R] {J : ℤ → Ideal R} {A : Subalgebra R R[T;T⁻¹]}

private lemma IsRees.exists_pow_mul_mem (hA : IsRees J A) (S : Subring A)
    (hR : ∀ r : R, algebraMap R A r ∈ S) (hs : (⟨T 1, hA.T_mem⟩ : A) ∈ S) (p : A) :
    ∃ N : ℕ, (⟨T 1, hA.T_mem⟩ : A) ^ N * p ∈ S := by
  set s : A := ⟨T 1, hA.T_mem⟩ with hs_def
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

/-- The ring homomorphism `A → A'` induced coefficientwise by `ρ'`. -/
private noncomputable def reesMap' {R R' : Type*} [CommRing R] [CommRing R'] (ρ' : R →+* R')
    (A : Subalgebra R R[T;T⁻¹]) (A' : Subalgebra R' R'[T;T⁻¹])
    (h : ∀ p ∈ A, lmap ρ' p ∈ A') : A →+* A' where
  toFun p := ⟨lmap ρ' p.1, h _ p.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' := fun x y => Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' := fun x y => Subtype.ext (map_add _ _ _)

/-- **Gluing.** The charts over the affine opens of `U` glue to a ring homomorphism from the Rees
algebra into the global sections of the base change. -/
private theorem exists_glue_ringHom {X U : Scheme.{u}} (σ : X ⟶ U) (s : Γ(X, ⊤)) (hs : SReg s)
    {R : Type u} [CommRing R] (ρ : R →+* Γ(U, ⊤)) {J : ℤ → Ideal R}
    {A : Subalgebra R R[T;T⁻¹]} (hA : IsRees J A)
    (A₀ : ∀ U₀ : U.affineOpens, Subalgebra Γ(U, U₀) Γ(U, U₀)[T;T⁻¹])
    (j₀ : ∀ U₀ : U.affineOpens, (σ ⁻¹ᵁ U₀.1).toScheme ⟶ Spec (.of (A₀ U₀)))
    (hj₀ : ∀ U₀, IsChartAt σ s U₀ (A₀ U₀) (j₀ U₀))
    (hmap : ∀ (U₀ : U.affineOpens) (p : R[T;T⁻¹]), p ∈ A →
      lmap ((U.presheaf.map (homOfLE (le_top : U₀.1 ≤ ⊤)).op).hom.comp ρ) p ∈ A₀ U₀) :
    ∃ τ : A →+* Γ(X, ⊤),
      (∀ r, τ (algebraMap R A r) = σ.appTop (ρ r)) ∧ τ ⟨T 1, hA.T_mem⟩ = s ∧
      ∀ (U₀ : U.affineOpens) (a : A),
        X.presheaf.map (homOfLE (le_top : σ ⁻¹ᵁ U₀.1 ≤ ⊤)).op (τ a) =
          chartHom σ U₀ (A₀ U₀) (j₀ U₀)
            (reesMap' ((U.presheaf.map (homOfLE (le_top : U₀.1 ≤ ⊤)).op).hom.comp ρ) A (A₀ U₀)
              (hmap U₀) a) := by
  classical
  let ρ₀ : ∀ U₀ : U.affineOpens, R →+* Γ(U, U₀.1) := fun U₀ =>
    (U.presheaf.map (homOfLE (le_top : U₀.1 ≤ ⊤)).op).hom.comp ρ
  let ν : ∀ U₀ : U.affineOpens, A →+* A₀ U₀ := fun U₀ => reesMap' (ρ₀ U₀) A (A₀ U₀) (hmap U₀)
  let α : ∀ U₀ : U.affineOpens, A →+* Γ(X, σ ⁻¹ᵁ U₀.1) := fun U₀ =>
    (chartHom σ U₀ (A₀ U₀) (j₀ U₀)).comp (ν U₀)
  have hαR : ∀ (U₀ : U.affineOpens) (r : R), α U₀ (algebraMap R A r) =
      X.presheaf.map (homOfLE (le_top : σ ⁻¹ᵁ U₀.1 ≤ ⊤)).op (σ.appTop (ρ r)) := by
    intro U₀ r
    have h1 : ν U₀ (algebraMap R A r) = algebraMap Γ(U, U₀.1) (A₀ U₀) (ρ₀ U₀ r) := by
      refine Subtype.ext ?_
      show lmap (ρ₀ U₀) (algebraMap R R[T;T⁻¹] r) = algebraMap Γ(U, U₀.1) Γ(U, U₀.1)[T;T⁻¹] _
      have e1 : algebraMap R R[T;T⁻¹] r = C r := rfl
      have e2 : algebraMap Γ(U, U₀.1) Γ(U, U₀.1)[T;T⁻¹] (ρ₀ U₀ r) = C (ρ₀ U₀ r) := rfl
      rw [e1, e2, lmap_C]
    show chartHom σ U₀ (A₀ U₀) (j₀ U₀) (ν U₀ (algebraMap R A r)) = _
    rw [h1, chartHom_algebraMap (hj₀ U₀)]
    exact app_restrict_top σ U₀.1 (ρ r)
  have hαT : ∀ U₀ : U.affineOpens, α U₀ ⟨T 1, hA.T_mem⟩ =
      X.presheaf.map (homOfLE (le_top : σ ⁻¹ᵁ U₀.1 ≤ ⊤)).op s := by
    intro U₀
    obtain ⟨x, hx, hxs⟩ := (hj₀ U₀).exists_s
    have hν : ν U₀ ⟨T 1, hA.T_mem⟩ = x := by
      refine Subtype.ext ?_
      rw [hx]
      show lmap (ρ₀ U₀) (T 1) = T 1
      have h := lmap_C_mul_T (ρ₀ U₀) 1 1
      simp only [map_one, one_mul] at h
      exact h
    show chartHom σ U₀ (A₀ U₀) (j₀ U₀) (ν U₀ ⟨T 1, hA.T_mem⟩) = _
    rw [hν]
    show (σ ⁻¹ᵁ U₀.1).topIso.hom (j₀ U₀ |>.appTop ((Scheme.ΓSpecIso (.of (A₀ U₀))).inv x)) = _
    rw [hxs, ι_appTop_eq]
    exact Iso.inv_hom_id_apply _ _
  have hmm : ∀ {a b c : X.Opens} (h₁ : b ≤ a) (h₂ : c ≤ b) (y : Γ(X, a)),
      X.presheaf.map (homOfLE h₂).op (X.presheaf.map (homOfLE h₁).op y) =
        X.presheaf.map (homOfLE (h₂.trans h₁)).op y := by
    intro a b c h₁ h₂ y
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  have hcompat : ∀ i k : U.affineOpens, ∀ a : A,
      X.presheaf.map (homOfLE (inf_le_left : σ ⁻¹ᵁ i.1 ⊓ σ ⁻¹ᵁ k.1 ≤ σ ⁻¹ᵁ i.1)).op (α i a) =
      X.presheaf.map (homOfLE (inf_le_right : σ ⁻¹ᵁ i.1 ⊓ σ ⁻¹ᵁ k.1 ≤ σ ⁻¹ᵁ k.1)).op (α k a) := by
    intro i k a
    have := hA.hom_ext
      ((X.presheaf.map (homOfLE (inf_le_left : σ ⁻¹ᵁ i.1 ⊓ σ ⁻¹ᵁ k.1 ≤ σ ⁻¹ᵁ i.1)).op).hom.comp
        (α i))
      ((X.presheaf.map (homOfLE (inf_le_right : σ ⁻¹ᵁ i.1 ⊓ σ ⁻¹ᵁ k.1 ≤ σ ⁻¹ᵁ k.1)).op).hom.comp
        (α k))
      (fun r => by
        simp only [RingHom.comp_apply]
        erw [hαR, hαR, hmm, hmm])
      (by
        simp only [RingHom.comp_apply]
        erw [hαT, hαT, hmm, hmm])
      (fun t ht => by
        refine hs _ t ?_
        simp only [RingHom.comp_apply] at ht
        erw [hαT, hmm] at ht
        exact ht)
    exact congrArg (fun F => F a) this
  have hcov : ⨆ U₀ : U.affineOpens, σ ⁻¹ᵁ U₀.1 = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ := U.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (σ x)) isOpen_univ
    rw [TopologicalSpace.Opens.mem_iSup]
    exact ⟨⟨V, hV⟩, hxV⟩
  obtain ⟨τ, hτ⟩ := exists_ringHom_of_compat (fun U₀ : U.affineOpens => σ ⁻¹ᵁ U₀.1) hcov α hcompat
  refine ⟨τ, fun r => ?_, ?_, fun U₀ a => hτ U₀ a⟩
  · refine TopCat.Sheaf.eq_of_locally_eq' X.sheaf (fun U₀ : U.affineOpens => σ ⁻¹ᵁ U₀.1) ⊤
      (fun U₀ => homOfLE le_top) hcov.symm.le _ _ fun U₀ => ?_
    erw [hτ, hαR]
    rfl
  · refine TopCat.Sheaf.eq_of_locally_eq' X.sheaf (fun U₀ : U.affineOpens => σ ⁻¹ᵁ U₀.1) ⊤
      (fun U₀ => homOfLE le_top) hcov.symm.le _ _ fun U₀ => ?_
    erw [hτ, hαT]
    rfl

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

/-- **Open immersion from charts.** -/
private theorem isOpenImmersion_of_charts
    {U X Y W S : Scheme.{u}} (σ : X ⟶ U) (j : X ⟶ Y) (π : Y ⟶ U) (q : Y ⟶ W) (κ : W ⟶ S)
    (h : U ⟶ S) (hY : IsPullback q π κ h) (hjπ : j ≫ π = σ)
    (D : U.affineOpens → Scheme.{u}) (c : ∀ U₀ : U.affineOpens, D U₀ ⟶ W)
    (d : ∀ U₀ : U.affineOpens, D U₀ ⟶ Spec Γ(U, U₀.1))
    (hflat : ∀ U₀ : U.affineOpens, IsPullback (c U₀) (d U₀) κ (U₀.2.fromSpec ≫ h))
    (j₀ : ∀ U₀ : U.affineOpens, (σ ⁻¹ᵁ U₀.1).toScheme ⟶ D U₀)
    (hj₀ : ∀ U₀, IsOpenImmersion (j₀ U₀))
    (hd : ∀ U₀ : U.affineOpens, σ ∣_ U₀.1 ≫ U₀.2.isoSpec.hom = j₀ U₀ ≫ d U₀)
    (hq : ∀ U₀ : U.affineOpens, (σ ⁻¹ᵁ U₀.1).ι ≫ j ≫ q = j₀ U₀ ≫ c U₀) :
    IsOpenImmersion j := by
  let f : ∀ U₀ : U.affineOpens, D U₀ ⟶ Y := fun U₀ =>
    hY.lift (c U₀) (d U₀ ≫ U₀.2.fromSpec) (by rw [Category.assoc]; exact (hflat U₀).w)
  have hfq : ∀ U₀, f U₀ ≫ q = c U₀ := fun U₀ => hY.lift_fst _ _ _
  have hfπ : ∀ U₀, f U₀ ≫ π = d U₀ ≫ U₀.2.fromSpec := fun U₀ => hY.lift_snd _ _ _
  have hf : ∀ U₀, IsPullback (f U₀) (d U₀) π U₀.2.fromSpec := fun U₀ =>
    IsPullback.of_right (h₁₂ := q) (h₂₂ := h) (by rw [hfq]; exact hflat U₀) (hfπ U₀) hY
  have hfo : ∀ U₀, IsOpenImmersion (f U₀) := fun U₀ => by
    haveI := U₀.2.isOpenImmersion_fromSpec
    exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) (hf U₀).flip inferInstance
  have hcov : ∀ y : Y, ∃ (U₀ : U.affineOpens) (z : D U₀), f U₀ z = y := by
    intro y
    obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ := U.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (π y)) isOpen_univ
    have hyr : π y ∈ Set.range (⟨V, hV⟩ : U.affineOpens).2.fromSpec := by
      rw [(⟨V, hV⟩ : U.affineOpens).2.range_fromSpec]
      exact hyV
    obtain ⟨e, he⟩ := hyr
    obtain ⟨p, hp, -⟩ := Scheme.exists_preimage_of_isPullback (hf ⟨V, hV⟩) y e he.symm
    exact ⟨⟨V, hV⟩, p, hp⟩
  let 𝒱 : Y.OpenCover := Scheme.Cover.mkOfCovers U.affineOpens D f hcov hfo
  refine IsZariskiLocalAtTarget.of_openCover 𝒱 (fun (U₀ : U.affineOpens) => ?_)
  have hw : (σ ⁻¹ᵁ U₀.1).ι ≫ j = j₀ U₀ ≫ f U₀ := by
    apply hY.hom_ext
    · rw [Category.assoc, hq, Category.assoc, hfq]
    · have hiso : U₀.2.isoSpec.hom ≫ U₀.2.fromSpec = U₀.1.ι :=
        IsAffineOpen.isoSpec_hom_fromSpec U₀.2
      rw [Category.assoc, hjπ, Category.assoc, hfπ, ← Category.assoc, ← hd,
        Category.assoc, hiso, morphismRestrict_ι]
  have hL : IsPullback (σ ⁻¹ᵁ U₀.1).ι (j₀ U₀) j (f U₀) :=
    IsPullback.of_bot (h₁₁ := (σ ⁻¹ᵁ U₀.1).ι) (v₁₁ := j₀ U₀) (v₁₂ := j) (h₂₁ := f U₀)
      (v₂₁ := d U₀) (v₂₂ := π) (h₃₁ := U₀.2.fromSpec)
      (by rw [← hd, hjπ]; exact isPullback_isoSpec σ U₀.2) hw (hf U₀)
  show IsOpenImmersion (pullback.snd j (f U₀))
  have e : pullback.snd j (f U₀) = hL.isoPullback.inv ≫ j₀ U₀ :=
    (Iso.eq_inv_comp _).2 (IsPullback.isoPullback_hom_snd _)
  rw [e]
  haveI := hj₀ U₀
  infer_instance

/-- The ring homomorphism `R → Γ(X, ⊤)` of a morphism `X ⟶ Spec R`. -/
private noncomputable def specRing {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) : R →+* Γ(X, ⊤) :=
  f.appTop.hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom

private lemma specRing_apply {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) (a : R) :
    specRing f a = f.appTop ((Scheme.ΓSpecIso (.of R)).inv a) := rfl

private lemma specRing_comp {R : Type u} [CommRing R] {X Y : Scheme.{u}} (f : X ⟶ Y)
    (g : Y ⟶ Spec (.of R)) : specRing (f ≫ g) = (f.appTop.hom).comp (specRing g) := by
  ext x
  rw [specRing_apply, Scheme.Hom.comp_appTop]
  rfl

private lemma specRing_comp_spec {R R' : Type u} [CommRing R] [CommRing R'] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) (Φ : R' →+* R) :
    specRing (f ≫ Spec.map (CommRingCat.ofHom Φ)) = (specRing f).comp Φ := by
  ext x
  rw [specRing_apply, Scheme.Hom.comp_appTop]
  simp only [ConcreteCategory.comp_apply]
  rw [appTop_specMap_inv]
  rfl

private lemma specRing_toSpecΓ {R : Type u} [CommRing R] {X : Scheme.{u}} (ε : R →+* Γ(X, ⊤)) :
    specRing (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ε)) = ε := by
  rw [specRing_comp_spec]
  refine RingHom.ext fun x => ?_
  show (X.toSpecΓ.appTop ((Scheme.ΓSpecIso (.of Γ(X, ⊤))).inv (ε x))) = ε x
  rw [Scheme.toSpecΓ_appTop]
  exact Iso.inv_hom_id_apply _ _

private lemma hom_ext_specRing {R : Type u} [CommRing R] {X : Scheme.{u}}
    {f g : X ⟶ Spec (.of R)} (h : specRing f = specRing g) : f = g := by
  apply ext_to_Spec
  ext a
  exact RingHom.congr_fun h a

private lemma comp_appTop_apply {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : Γ(Z, ⊤)) :
    (f ≫ g).appTop x = f.appTop (g.appTop x) := by
  rw [Scheme.Hom.comp_appTop]; rfl

section Model

variable {Vs Z₀ : Scheme.{u}} {RQ RΓ : Type u} [CommRing RQ] [CommRing RΓ]
  (u₀ : Vs ⟶ Z₀) (θA : Spec (.of RQ) ⟶ Z₀) (θA' : Spec (.of RΓ) ⟶ Z₀) (ι₀ : RQ →+* RΓ)
  (hθ : Spec.map (CommRingCat.ofHom ι₀) ≫ θA = θA')
  {I : Type u} {σ : Type} (par : σ → I) (g₀ : RΓ)

/-- The morphism `V ×_{𝔸^r} 𝔸_Γ ⟶ V ×_{𝔸^r} 𝔸_Q`. -/
private noncomputable def pHom : pullback u₀ θA' ⟶ pullback u₀ θA :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom ι₀))
    (by rw [pullback.condition, Category.assoc, hθ])

private lemma pHom_fst : pHom u₀ θA θA' ι₀ hθ ≫ pullback.fst u₀ θA = pullback.fst u₀ θA' :=
  pullback.lift_fst _ _ _

private lemma pHom_snd : pHom u₀ θA θA' ι₀ hθ ≫ pullback.snd u₀ θA =
    pullback.snd u₀ θA' ≫ Spec.map (CommRingCat.ofHom ι₀) :=
  pullback.lift_snd _ _ _

/-- The structure morphism `𝔸(I; V ×_{𝔸^r} 𝔸_R) ⟶ V ×_{𝔸^r} 𝔸_R`. -/
private noncomputable abbrev ovr (I : Type u) {R : Type u} [CommRing R]
    (θ : Spec (.of R) ⟶ Z₀) : 𝔸(I; pullback u₀ θ) ⟶ pullback u₀ θ :=
  𝔸(I; pullback u₀ θ) ↘ _

/-- The projection `𝔸(I; V ×_{𝔸^r} 𝔸_R) ⟶ 𝔸_R`. -/
private noncomputable abbrev prA (I : Type u) {R : Type u} [CommRing R]
    (θ : Spec (.of R) ⟶ Z₀) : 𝔸(I; pullback u₀ θ) ⟶ Spec (.of R) :=
  (𝔸(I; pullback u₀ θ) ↘ _) ≫ pullback.snd u₀ θ

open Classical in
/-- The morphism `μ : M' ⟶ M`. -/
private noncomputable def muHom : 𝔸(I; pullback u₀ θA') ⟶ 𝔸(I; pullback u₀ θA) :=
  AffineSpace.homOfVector ((𝔸(I; pullback u₀ θA') ↘ _) ≫ pHom u₀ θA θA' ι₀ hθ)
    (fun i => if i ∈ Set.range par then
        AffineSpace.coord (pullback u₀ θA') i * specRing (prA u₀ I θA') g₀
      else AffineSpace.coord (pullback u₀ θA') i)

private lemma muHom_fst : muHom u₀ θA θA' ι₀ hθ par g₀ ≫ (𝔸(I; pullback u₀ θA) ↘ _) ≫
    pullback.fst u₀ θA = (𝔸(I; pullback u₀ θA') ↘ _) ≫ pullback.fst u₀ θA' := by
  rw [muHom, AffineSpace.homOfVector_over_assoc, Category.assoc, pHom_fst]

private lemma muHom_prA : muHom u₀ θA θA' ι₀ hθ par g₀ ≫ prA u₀ I θA =
    prA u₀ I θA' ≫ Spec.map (CommRingCat.ofHom ι₀) := by
  rw [prA, muHom, AffineSpace.homOfVector_over_assoc, Category.assoc, pHom_snd, prA,
    Category.assoc]

private lemma muHom_coord_par (p : σ) : (muHom u₀ θA θA' ι₀ hθ par g₀).appTop
    (AffineSpace.coord (pullback u₀ θA) (par p)) =
    AffineSpace.coord (pullback u₀ θA') (par p) * specRing (prA u₀ I θA') g₀ := by
  classical
  rw [muHom, AffineSpace.homOfVector_appTop_coord]
  simp

private lemma muHom_coord_not_par (i : I) (hi : i ∉ Set.range par) :
    (muHom u₀ θA θA' ι₀ hθ par g₀).appTop (AffineSpace.coord (pullback u₀ θA) i) =
    AffineSpace.coord (pullback u₀ θA') i := by
  classical
  rw [muHom, AffineSpace.homOfVector_appTop_coord]
  simp [hi]

/-- The ring `k[Q][z]` of the model. -/
private noncomputable abbrev ν₀ : MvPolynomial σ RQ →+* MvPolynomial σ RΓ :=
  MvPolynomial.eval₂Hom ((MvPolynomial.C : RΓ →+* MvPolynomial σ RΓ).comp ι₀)
    (fun p => MvPolynomial.X p * MvPolynomial.C g₀)

private noncomputable abbrev εA {R : Type u} [CommRing R]
    (θ : Spec (.of R) ⟶ Z₀) : MvPolynomial σ R →+* Γ(𝔸(I; pullback u₀ θ), ⊤) :=
  MvPolynomial.eval₂Hom (specRing (prA u₀ I θ)) (fun p => AffineSpace.coord (pullback u₀ θ) (par p))

private noncomputable abbrev gA {R : Type u} [CommRing R]
    (θ : Spec (.of R) ⟶ Z₀) : 𝔸(I; pullback u₀ θ) ⟶ Spec (.of (MvPolynomial σ R)) :=
  (𝔸(I; pullback u₀ θ)).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (εA u₀ par θ))

private lemma specRing_gA {R : Type u} [CommRing R] (θ : Spec (.of R) ⟶ Z₀) :
    specRing (gA u₀ par (I := I) θ) = εA u₀ par θ := specRing_toSpecΓ _

private lemma gA_C {R : Type u} [CommRing R] (θ : Spec (.of R) ⟶ Z₀) :
    gA u₀ par (I := I) θ ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial σ R)) =
      prA u₀ I θ := by
  apply hom_ext_specRing
  rw [specRing_comp_spec, specRing_gA]
  refine RingHom.ext fun x => ?_
  simp

private lemma mu_gA : muHom u₀ θA θA' ι₀ hθ par g₀ ≫ gA u₀ par θA =
    gA u₀ par θA' ≫ Spec.map (CommRingCat.ofHom (ν₀ (σ := σ) ι₀ g₀)) := by
  apply hom_ext_specRing
  rw [specRing_comp, specRing_gA, specRing_comp_spec, specRing_gA]
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun p => ?_)
  · have h1 : specRing (muHom u₀ θA θA' ι₀ hθ par g₀ ≫ prA u₀ I θA) r =
        specRing (prA u₀ I θA' ≫ Spec.map (CommRingCat.ofHom ι₀)) r :=
      congrArg (fun F => specRing F r) (muHom_prA u₀ θA θA' ι₀ hθ par g₀)
    rw [specRing_comp, specRing_comp_spec] at h1
    simp only [RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, ν₀]
    exact h1
  · simp only [RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X,
      ν₀, map_mul, MvPolynomial.eval₂_C]
    rw [muHom_coord_par]

private lemma key_cond {T : Scheme.{u}} (a : T ⟶ 𝔸(I; pullback u₀ θA))
    (b : T ⟶ Spec (.of (MvPolynomial σ RΓ)))
    (h : a ≫ gA u₀ par θA = b ≫ Spec.map (CommRingCat.ofHom (ν₀ (σ := σ) ι₀ g₀))) :
    a ≫ prA u₀ I θA =
      (b ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C : RΓ →+* MvPolynomial σ RΓ))) ≫
        Spec.map (CommRingCat.ofHom ι₀) := by
  rw [← gA_C u₀ par θA, ← Category.assoc, h, Category.assoc, Category.assoc]
  congr 1
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
  simp [ν₀]

/-- The compatibility condition for lifting to `V ×_{𝔸^r} 𝔸_Γ`. -/
private def Cond {T : Scheme.{u}} (a : T ⟶ 𝔸(I; pullback u₀ θA))
    (b : T ⟶ Spec (.of (MvPolynomial σ RΓ))) : Prop :=
  (a ≫ ovr u₀ I θA ≫ pullback.fst u₀ θA) ≫ u₀ =
    (b ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C : RΓ →+* MvPolynomial σ RΓ))) ≫ θA'

/-- The map `T ⟶ V ×_{𝔸^r} 𝔸_Γ`. -/
private noncomputable def liftTP {T : Scheme.{u}} (a : T ⟶ 𝔸(I; pullback u₀ θA))
    (b : T ⟶ Spec (.of (MvPolynomial σ RΓ))) (hc : Cond u₀ θA θA' a b) :
    T ⟶ pullback u₀ θA' :=
  pullback.lift (a ≫ ovr u₀ I θA ≫ pullback.fst u₀ θA)
    (b ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C : RΓ →+* MvPolynomial σ RΓ))) hc

open Classical in
private noncomputable def liftM {T : Scheme.{u}} (a : T ⟶ 𝔸(I; pullback u₀ θA))
    (b : T ⟶ Spec (.of (MvPolynomial σ RΓ))) (hc : Cond u₀ θA θA' a b) :
    T ⟶ 𝔸(I; pullback u₀ θA') :=
  AffineSpace.homOfVector (liftTP u₀ θA θA' a b hc)
    (fun i => if hi : i ∈ Set.range par then specRing b (MvPolynomial.X hi.choose)
      else a.appTop (AffineSpace.coord (pullback u₀ θA) i))

section Lift

variable {T : Scheme.{u}} (a : T ⟶ 𝔸(I; pullback u₀ θA))
    (b : T ⟶ Spec (.of (MvPolynomial σ RΓ)))

private lemma liftM_fst (hc : Cond u₀ θA θA' a b) :
    (liftM u₀ θA θA' par a b hc) ≫ ovr u₀ I θA' ≫ pullback.fst u₀ θA' =
      a ≫ ovr u₀ I θA ≫ pullback.fst u₀ θA := by
  classical
  have := AffineSpace.homOfVector_over_assoc (liftTP u₀ θA θA' a b hc)
    (fun i => if hi : i ∈ Set.range par then specRing b (MvPolynomial.X hi.choose)
      else a.appTop (AffineSpace.coord (pullback u₀ θA) i)) (pullback.fst u₀ θA')
  exact this.trans (pullback.lift_fst _ _ _)

private lemma liftM_snd (hc : Cond u₀ θA θA' a b) :
    (liftM u₀ θA θA' par a b hc) ≫ ovr u₀ I θA' ≫ pullback.snd u₀ θA' =
      b ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C : RΓ →+* MvPolynomial σ RΓ)) := by
  classical
  have := AffineSpace.homOfVector_over_assoc (liftTP u₀ θA θA' a b hc)
    (fun i => if hi : i ∈ Set.range par then specRing b (MvPolynomial.X hi.choose)
      else a.appTop (AffineSpace.coord (pullback u₀ θA) i)) (pullback.snd u₀ θA')
  exact this.trans (pullback.lift_snd _ _ _)

private lemma liftM_prA (hc : Cond u₀ θA θA' a b) : (liftM u₀ θA θA' par a b hc) ≫ prA u₀ I θA' =
    b ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C : RΓ →+* MvPolynomial σ RΓ)) :=
  liftM_snd u₀ θA θA' par a b hc

private lemma liftM_coord_par (hc : Cond u₀ θA θA' a b) (hpar : Function.Injective par) (p : σ) :
    (liftM u₀ θA θA' par a b hc).appTop (AffineSpace.coord (pullback u₀ θA') (par p)) =
      specRing b (MvPolynomial.X p) := by
  classical
  rw [liftM, AffineSpace.homOfVector_appTop_coord, dif_pos ⟨p, rfl⟩]
  have : (⟨p, rfl⟩ : par p ∈ Set.range par).choose = p :=
    hpar (⟨p, rfl⟩ : par p ∈ Set.range par).choose_spec
  rw [this]

private lemma liftM_coord_not_par (hc : Cond u₀ θA θA' a b) (i : I) (hi : i ∉ Set.range par) :
    (liftM u₀ θA θA' par a b hc).appTop (AffineSpace.coord (pullback u₀ θA') i) =
      a.appTop (AffineSpace.coord (pullback u₀ θA) i) := by
  classical
  rw [liftM, AffineSpace.homOfVector_appTop_coord, dif_neg hi]

private lemma liftM_prA_C (hc : Cond u₀ θA θA' a b) (g : RΓ) :
    (liftM u₀ θA θA' par a b hc).appTop (specRing (prA u₀ I θA') g) =
      specRing b (MvPolynomial.C g) := by
  have h1 : specRing ((liftM u₀ θA θA' par a b hc) ≫ prA u₀ I θA') g =
      specRing (b ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C : RΓ →+* MvPolynomial σ RΓ))) g :=
    congrArg (fun F => specRing F g) (liftM_prA u₀ θA θA' par a b hc)
  rw [specRing_comp, specRing_comp_spec] at h1
  exact h1

/-- The coordinates of `a` through `h`. -/
private lemma a_coord_par (ι₀ : RQ →+* RΓ) (g₀ : RΓ)
    (h : a ≫ gA u₀ par θA = b ≫ Spec.map (CommRingCat.ofHom (ν₀ (σ := σ) ι₀ g₀))) (p : σ) :
    a.appTop (AffineSpace.coord (pullback u₀ θA) (par p)) =
      specRing b (MvPolynomial.X p * MvPolynomial.C g₀) := by
  have h1 := congrArg (fun F : T ⟶ Spec (.of (MvPolynomial σ RQ)) =>
    specRing F (MvPolynomial.X p)) h
  rw [specRing_comp, specRing_gA, specRing_comp_spec] at h1
  simp only [RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, ν₀] at h1
  exact h1

include hθ in
private lemma cond_of_h
    (h : a ≫ gA u₀ par θA = b ≫ Spec.map (CommRingCat.ofHom (ν₀ (σ := σ) ι₀ g₀))) :
    Cond u₀ θA θA' a b := by
  show (a ≫ ovr u₀ I θA ≫ pullback.fst u₀ θA) ≫ u₀ = _
  calc (a ≫ ovr u₀ I θA ≫ pullback.fst u₀ θA) ≫ u₀
      = a ≫ prA u₀ I θA ≫ θA := by simp only [prA, Category.assoc, pullback.condition]
    _ = ((b ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C : RΓ →+* MvPolynomial σ RΓ))) ≫
          Spec.map (CommRingCat.ofHom ι₀)) ≫ θA := by
        rw [← Category.assoc, key_cond u₀ θA ι₀ par g₀ a b h]
    _ = _ := by rw [Category.assoc, hθ]

private lemma liftM_fac_left (hc : Cond u₀ θA θA' a b) (hpar : Function.Injective par)
    (h : a ≫ gA u₀ par θA = b ≫ Spec.map (CommRingCat.ofHom (ν₀ (σ := σ) ι₀ g₀))) :
    liftM u₀ θA θA' par a b hc ≫ muHom u₀ θA θA' ι₀ hθ par g₀ = a := by
  apply AffineSpace.hom_ext
  · refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc]
      rw [muHom_fst]
      exact liftM_fst u₀ θA θA' par a b hc
    · simp only [Category.assoc]
      change liftM u₀ θA θA' par a b hc ≫ (muHom u₀ θA θA' ι₀ hθ par g₀ ≫ prA u₀ I θA) =
        a ≫ prA u₀ I θA
      rw [muHom_prA, ← Category.assoc, liftM_prA u₀ θA θA' par a b hc,
        key_cond u₀ θA ι₀ par g₀ a b h]
  · intro i
    by_cases hi : i ∈ Set.range par
    · obtain ⟨p, rfl⟩ := hi
      rw [comp_appTop_apply, muHom_coord_par, map_mul, liftM_coord_par u₀ θA θA' par a b hc hpar p,
        liftM_prA_C u₀ θA θA' par a b hc, a_coord_par u₀ θA par a b ι₀ g₀ h p, map_mul]
    · rw [comp_appTop_apply, muHom_coord_not_par u₀ θA θA' ι₀ hθ par g₀ i hi,
        liftM_coord_not_par u₀ θA θA' par a b hc i hi]

private lemma liftM_fac_right (hc : Cond u₀ θA θA' a b) (hpar : Function.Injective par) :
    liftM u₀ θA θA' par a b hc ≫ gA u₀ par θA' = b := by
  apply hom_ext_specRing
  rw [specRing_comp, specRing_gA]
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun p => ?_)
  · simp only [RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
    exact liftM_prA_C u₀ θA θA' par a b hc r
  · simp only [RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
    exact liftM_coord_par u₀ θA θA' par a b hc hpar p

private lemma liftM_uniq (hc : Cond u₀ θA θA' a b) (hpar : Function.Injective par)
    (m : T ⟶ 𝔸(I; pullback u₀ θA')) (h1 : m ≫ muHom u₀ θA θA' ι₀ hθ par g₀ = a)
    (h2 : m ≫ gA u₀ par θA' = b) : m = liftM u₀ θA θA' par a b hc := by
  apply AffineSpace.hom_ext
  · refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc]
      calc m ≫ ovr u₀ I θA' ≫ pullback.fst u₀ θA'
          = m ≫ muHom u₀ θA θA' ι₀ hθ par g₀ ≫ ovr u₀ I θA ≫ pullback.fst u₀ θA := by
            rw [muHom_fst]
        _ = a ≫ ovr u₀ I θA ≫ pullback.fst u₀ θA := by rw [← Category.assoc, h1]
        _ = _ := (liftM_fst u₀ θA θA' par a b hc).symm
    · simp only [Category.assoc]
      calc m ≫ ovr u₀ I θA' ≫ pullback.snd u₀ θA'
          = m ≫ (gA u₀ par θA' ≫
              Spec.map (CommRingCat.ofHom (MvPolynomial.C : RΓ →+* MvPolynomial σ RΓ))) := by
            rw [gA_C]
        _ = b ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C : RΓ →+* MvPolynomial σ RΓ)) := by
            rw [← Category.assoc, h2]
        _ = _ := (liftM_snd u₀ θA θA' par a b hc).symm
  · intro i
    by_cases hi : i ∈ Set.range par
    · obtain ⟨p, rfl⟩ := hi
      rw [liftM_coord_par u₀ θA θA' par a b hc hpar p]
      have h3 := congrArg (fun F : T ⟶ Spec (.of (MvPolynomial σ RΓ)) =>
        specRing F (MvPolynomial.X p)) h2
      rw [specRing_comp, specRing_gA] at h3
      simp only [RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X] at h3
      exact h3
    · rw [liftM_coord_not_par u₀ θA θA' par a b hc i hi, ← h1,
        comp_appTop_apply, muHom_coord_not_par u₀ θA θA' ι₀ hθ par g₀ i hi]

end Lift

private theorem model_isPullback (hpar : Function.Injective par) :
    IsPullback (muHom u₀ θA θA' ι₀ hθ par g₀) (gA u₀ par θA') (gA u₀ par θA)
      (Spec.map (CommRingCat.ofHom (ν₀ (σ := σ) ι₀ g₀))) := by
  have hw := mu_gA u₀ θA θA' ι₀ hθ par g₀
  refine IsPullback.of_isLimit' ⟨hw⟩ (PullbackCone.IsLimit.mk hw
    (fun s => liftM u₀ θA θA' par s.fst s.snd
      (cond_of_h u₀ θA θA' ι₀ hθ par g₀ s.fst s.snd s.condition))
    ?_ ?_ ?_)
  · intro s
    exact liftM_fac_left u₀ θA θA' ι₀ hθ par g₀ s.fst s.snd _ hpar s.condition
  · intro s
    exact liftM_fac_right u₀ θA θA' par s.fst s.snd _ hpar
  · intro s m h1 h2
    exact liftM_uniq u₀ θA θA' ι₀ hθ par g₀ s.fst s.snd _ hpar m h1 h2

end Model

/-- The ring map `R₁ → Γ(U, U₀)`. -/
private noncomputable def rho0 {Vs Z₀ : Scheme.{u}} {R : Type u} [CommRing R] {I : Type u}
    {σ : Type} (u₀ : Vs ⟶ Z₀) (θ : Spec (.of R) ⟶ Z₀) (par : σ → I) {U : Scheme.{u}}
    (ψ : U ⟶ 𝔸(I; pullback u₀ θ)) (U₀ : U.affineOpens) : MvPolynomial σ R →+* Γ(U, U₀.1) :=
  (U.presheaf.map (homOfLE (le_top : U₀.1 ≤ ⊤)).op).hom.comp (ψ.appTop.hom.comp (εA u₀ par θ))

section Model2

variable {Vs Z₀ : Scheme.{u}} {RQ RΓ : Type u} [CommRing RQ] [CommRing RΓ]
  (u₀ : Vs ⟶ Z₀) (θA : Spec (.of RQ) ⟶ Z₀) (θA' : Spec (.of RΓ) ⟶ Z₀) (ι₀ : RQ →+* RΓ)
  (hθ : Spec.map (CommRingCat.ofHom ι₀) ≫ θA = θA')
  {I : Type u} {σ : Type} (par : σ → I) (g₀ : RΓ)

/-- **Core construction.** Given the charts of the blow-up, the morphism `ψ'` to the model and
the open immersion into the fibre product. -/
private theorem core_construction (hpar : Function.Injective par)
    {U X : Scheme.{u}} (ψ : U ⟶ 𝔸(I; pullback u₀ θA)) (σU : X ⟶ U) (s₁ : Γ(X, ⊤))
    {J : ℤ → Ideal (MvPolynomial σ RQ)}
    {A : Subalgebra (MvPolynomial σ RQ) (MvPolynomial σ RQ)[T;T⁻¹]}
    (hA : IsRees J A) (eA : MvPolynomial σ RΓ ≃+* A)
    (heA : ∀ r, eA (ν₀ (σ := σ) ι₀ g₀ r) = algebraMap _ A r)
    (A₀ : ∀ U₀ : U.affineOpens, Subalgebra Γ(U, U₀) Γ(U, U₀)[T;T⁻¹])
    (j₀ : ∀ U₀ : U.affineOpens, (σU ⁻¹ᵁ U₀.1).toScheme ⟶ Spec (.of (A₀ U₀)))
    (hj₀ : ∀ U₀, IsChartAt σU s₁ U₀ (A₀ U₀) (j₀ U₀))
    (hA₀ : ∀ U₀, IsRees (fun e => (J e).map (rho0 u₀ θA par ψ U₀)) (A₀ U₀))
    (hfl : ∀ U₀, (rho0 u₀ θA par ψ U₀).Flat) :
    ∃ (τ : MvPolynomial σ RΓ →+* Γ(X, ⊤)) (ψ' : X ⟶ 𝔸(I; pullback u₀ θA')),
      ψ' ≫ muHom u₀ θA θA' ι₀ hθ par g₀ = σU ≫ ψ ∧
      ψ' ≫ gA u₀ par θA' = X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom τ) ∧
      (∀ r, τ (ν₀ (σ := σ) ι₀ g₀ r) = σU.appTop (ψ.appTop (εA u₀ par θA r))) ∧
      (∀ (U₀ : U.affineOpens) (a : MvPolynomial σ RΓ) (y : A₀ U₀),
        (y : Γ(U, U₀)[T;T⁻¹]) = lmap (rho0 u₀ θA par ψ U₀) (eA a).1 →
        X.presheaf.map (homOfLE (le_top : σU ⁻¹ᵁ U₀.1 ≤ ⊤)).op (τ a) =
          chartHom σU U₀ (A₀ U₀) (j₀ U₀) y) ∧
      ∃ j : X ⟶ pullback ψ (muHom u₀ θA θA' ι₀ hθ par g₀), IsOpenImmersion j ∧
        j ≫ pullback.fst ψ (muHom u₀ θA θA' ι₀ hθ par g₀) = σU ∧
        j ≫ pullback.snd ψ (muHom u₀ θA θA' ι₀ hθ par g₀) = ψ' := by
  classical
  set ρU : MvPolynomial σ RQ →+* Γ(U, ⊤) := ψ.appTop.hom.comp (εA u₀ par θA) with hρU
  have hs : SReg s₁ := sReg_of_charts σU s₁ (fun U₀ e => (J e).map (rho0 u₀ θA par ψ U₀)) A₀ hA₀
    j₀ hj₀
  have hmap : ∀ (U₀ : U.affineOpens) (p : (MvPolynomial σ RQ)[T;T⁻¹]), p ∈ A →
      lmap ((U.presheaf.map (homOfLE (le_top : U₀.1 ≤ ⊤)).op).hom.comp ρU) p ∈ A₀ U₀ := by
    intro U₀ p hp
    rw [(hA₀ U₀).mem_iff]
    intro e
    rw [lmap_coeff]
    exact Ideal.mem_map_of_mem _ ((hA.mem_iff p).1 hp e)
  obtain ⟨τ0, hτR, hτT, hτloc⟩ := exists_glue_ringHom σU s₁ hs ρU hA A₀ j₀ hj₀ hmap
  let τ : MvPolynomial σ RΓ →+* Γ(X, ⊤) := τ0.comp eA.toRingHom
  have hτν : ∀ r, τ (ν₀ (σ := σ) ι₀ g₀ r) = σU.appTop (ρU r) := fun r => by
    show τ0 (eA (ν₀ (σ := σ) ι₀ g₀ r)) = _
    rw [heA, hτR]
  have hcond : (σU ≫ ψ) ≫ gA u₀ par θA = (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom τ)) ≫
      Spec.map (CommRingCat.ofHom (ν₀ (σ := σ) ι₀ g₀)) := by
    apply hom_ext_specRing
    rw [specRing_comp, specRing_gA, specRing_comp_spec, specRing_toSpecΓ]
    refine RingHom.ext fun r => ?_
    show (σU ≫ ψ).appTop (εA u₀ par θA r) = τ (ν₀ (σ := σ) ι₀ g₀ r)
    rw [hτν, comp_appTop_apply]
    rfl
  have hsq := model_isPullback u₀ θA θA' ι₀ hθ par g₀ hpar
  let ψ' : X ⟶ 𝔸(I; pullback u₀ θA') :=
    hsq.lift (σU ≫ ψ) (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom τ)) hcond
  have hψ1 : ψ' ≫ muHom u₀ θA θA' ι₀ hθ par g₀ = σU ≫ ψ := hsq.lift_fst _ _ _
  have hψ2 : ψ' ≫ gA u₀ par θA' = X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom τ) :=
    hsq.lift_snd _ _ _
  have hloc : ∀ (U₀ : U.affineOpens) (a : MvPolynomial σ RΓ) (y : A₀ U₀),
      (y : Γ(U, U₀)[T;T⁻¹]) = lmap (rho0 u₀ θA par ψ U₀) (eA a).1 →
      X.presheaf.map (homOfLE (le_top : σU ⁻¹ᵁ U₀.1 ≤ ⊤)).op (τ a) =
        chartHom σU U₀ (A₀ U₀) (j₀ U₀) y := by
    intro U₀ a y hy
    have h1 := hτloc U₀ (eA a)
    have h2 : reesMap' ((U.presheaf.map (homOfLE (le_top : U₀.1 ≤ ⊤)).op).hom.comp ρU) A
        (A₀ U₀) (hmap U₀) (eA a) = y := Subtype.ext hy.symm
    rw [h2] at h1
    exact h1
  refine ⟨τ, ψ', hψ1, hψ2, hτν, hloc, ?_⟩
  have hcond2 : σU ≫ ψ = ψ' ≫ muHom u₀ θA θA' ι₀ hθ par g₀ := hψ1.symm
  let j : X ⟶ pullback ψ (muHom u₀ θA θA' ι₀ hθ par g₀) := pullback.lift σU ψ' hcond2
  have hjfst : j ≫ pullback.fst ψ (muHom u₀ θA θA' ι₀ hθ par g₀) = σU := pullback.lift_fst _ _ _
  have hjsnd : j ≫ pullback.snd ψ (muHom u₀ θA θA' ι₀ hθ par g₀) = ψ' := pullback.lift_snd _ _ _
  refine ⟨j, ?_, hjfst, hjsnd⟩
  have hY0 : IsPullback (pullback.snd ψ (muHom u₀ θA θA' ι₀ hθ par g₀))
      (pullback.fst ψ (muHom u₀ θA θA' ι₀ hθ par g₀)) (muHom u₀ θA θA' ι₀ hθ par g₀) ψ :=
    (IsPullback.of_hasPullback ψ (muHom u₀ θA θA' ι₀ hθ par g₀)).flip
  have hY := hY0.paste_horiz hsq.flip
  have hψg : ψ ≫ gA u₀ par θA = U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ρU) := by
    apply hom_ext_specRing
    rw [specRing_comp, specRing_gA, specRing_toSpecΓ]
  have hmap' : ∀ (U₀ : U.affineOpens) (p : (MvPolynomial σ RQ)[T;T⁻¹]), p ∈ A →
      lmap (rho0 u₀ θA par ψ U₀) p ∈ A₀ U₀ := hmap
  refine isOpenImmersion_of_charts σU j (pullback.fst ψ (muHom u₀ θA θA' ι₀ hθ par g₀))
    (pullback.snd ψ (muHom u₀ θA θA' ι₀ hθ par g₀) ≫ gA u₀ par θA') _ _ hY hjfst
    (fun U₀ => Spec (.of (A₀ U₀)))
    (fun U₀ => Spec.map (CommRingCat.ofHom
      ((reesMap' (rho0 u₀ θA par ψ U₀) A (A₀ U₀) (hmap' U₀)).comp eA.toRingHom)))
    (fun U₀ => Spec.map (CommRingCat.ofHom (algebraMap Γ(U, U₀.1) (A₀ U₀)))) ?_ j₀
    (fun U₀ => (hj₀ U₀).isOpenImmersion) (fun U₀ => (hj₀ U₀).comp) ?_
  · intro U₀
    letI : Algebra (MvPolynomial σ RQ) Γ(U, U₀.1) := (rho0 u₀ θA par ψ U₀).toAlgebra
    haveI : Module.Flat (MvPolynomial σ RQ) Γ(U, U₀.1) := RingHom.flat_algebraMap_iff.1 (hfl U₀)
    have hA' : IsRees (fun e => (J e).map (algebraMap (MvPolynomial σ RQ) Γ(U, U₀.1)))
        (A₀ U₀) := hA₀ U₀
    have sq := isPullback_spec_of_equiv hA hA' (ν₀ (σ := σ) ι₀ g₀) eA heA
    have hrm : reesMap hA hA' = reesMap' (rho0 u₀ θA par ψ U₀) A (A₀ U₀) (hmap' U₀) :=
      RingHom.ext fun p => rfl
    rw [hrm] at sq
    have hfsp : U₀.2.fromSpec ≫ U.toSpecΓ =
        Spec.map (U.presheaf.map (homOfLE (le_top : U₀.1 ≤ ⊤)).op) :=
      IsAffineOpen.fromSpec_toSpecΓ U₀.2
    have hfs : U₀.2.fromSpec ≫ ψ ≫ gA u₀ par θA =
        Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial σ RQ) Γ(U, U₀.1))) := by
      rw [hψg, ← Category.assoc, hfsp, ← Spec.map_comp]
      rfl
    rw [hfs]
    exact sq
  · intro U₀
    rw [← Category.assoc j, hjsnd, hψ2]
    apply hom_ext_specRing
    rw [specRing_comp, specRing_toSpecΓ, specRing_comp_spec]
    refine RingHom.ext fun a => ?_
    show (σU ⁻¹ᵁ U₀.1).ι.appTop (τ a) = specRing (j₀ U₀)
      (reesMap' (rho0 u₀ θA par ψ U₀) A (A₀ U₀) (hmap' U₀) (eA a))
    rw [ι_appTop_eq, hloc U₀ a
      (reesMap' (rho0 u₀ θA par ψ U₀) A (A₀ U₀) (hmap' U₀) (eA a)) rfl]
    exact Iso.hom_inv_id_apply _ _

end Model2

section Monoid

variable (Q : Type u) [AddCommMonoid Q] {ι : Type*} (q : ι → Q) (d : ℕ)

/-- The homomorphism `ι₀ : Q → Γ`, `p ↦ (p, 0)`. -/
private noncomputable def iota0 : Q →+ modelMonoid Q q d where
  toFun p := ⟨(Algebra.GrothendieckAddGroup.of p, 0), 1, one_ne_zero, by
    rw [one_nsmul]
    exact _root_.AddSubmonoid.subset_closure (Or.inl (Or.inl ⟨p, rfl⟩))⟩
  map_zero' := by
    refine Subtype.ext ?_
    simp
  map_add' a b := by
    refine Subtype.ext ?_
    simp

private lemma iota0_coe (p : Q) :
    ((iota0 Q q d p : modelMonoid Q q d) : Algebra.GrothendieckAddGroup Q × ℤ) =
      (Algebra.GrothendieckAddGroup.of p, 0) := rfl

/-- The element `(0, -1)` of `Γ`. -/
private noncomputable def gamma0 : modelMonoid Q q d :=
  ⟨(0, -1), 1, one_ne_zero, by
    rw [one_nsmul]
    exact _root_.AddSubmonoid.subset_closure (Or.inl (Or.inr rfl))⟩

private lemma gg_lift_of {M G : Type*} [AddCommMonoid M] [AddCommGroup G] (f : M →+ G) (x : M) :
    Algebra.GrothendieckAddGroup.lift f (Algebra.GrothendieckAddGroup.of x) = f x := by
  have h := Equiv.symm_apply_apply (Algebra.GrothendieckAddGroup.lift (M := M) (G := G)) f
  rw [Algebra.GrothendieckAddGroup.lift_symm_apply] at h
  exact DFunLike.congr_fun h x

private lemma lift_iota0_injective {P : Type*} [AddCommMonoid P] (θ : P →+ Q)
    (hθ : Function.Injective (Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := Q)).comp θ))) :
    Function.Injective (Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := modelMonoid Q q d)).comp
        ((iota0 Q q d).comp θ))) := by
  set Φ := Algebra.GrothendieckAddGroup.lift
    ((Algebra.GrothendieckAddGroup.of (M := modelMonoid Q q d)).comp ((iota0 Q q d).comp θ))
    with hΦ
  set incl := Algebra.GrothendieckAddGroup.lift (modelMonoid Q q d).subtype with hincl
  set Ψ := Algebra.GrothendieckAddGroup.lift
    ((Algebra.GrothendieckAddGroup.of (M := Q)).comp θ) with hΨ
  have key : incl.comp Φ = (AddMonoidHom.inl _ ℤ).comp Ψ := by
    apply Algebra.GrothendieckAddGroup.lift.symm.injective
    rw [Algebra.GrothendieckAddGroup.lift_symm_apply, Algebra.GrothendieckAddGroup.lift_symm_apply]
    refine AddMonoidHom.ext fun x => ?_
    show incl (Φ (Algebra.GrothendieckAddGroup.of x)) =
      AddMonoidHom.inl _ ℤ (Ψ (Algebra.GrothendieckAddGroup.of x))
    rw [hΦ, hΨ, gg_lift_of, gg_lift_of]
    simp only [AddMonoidHom.comp_apply]
    rw [hincl, gg_lift_of]
    rfl
  intro x y hxy
  apply hθ
  have h1 := congrArg (fun z => incl z) hxy
  simp only [← AddMonoidHom.comp_apply, key] at h1
  have h2 := congrArg Prod.fst h1
  exact h2

private lemma not_isAddUnit_iota0 [IsCancelAdd Q] [Finite ι]
    (hfst : ∀ x ∈ modelMonoid Q q d, x.1 ∈ Set.range (Algebra.GrothendieckAddGroup.of (M := Q)))
    (x : Q) (hx : ¬ IsAddUnit x) : ¬ IsAddUnit (iota0 Q q d x) := by
  intro h
  obtain ⟨y, hy1, -⟩ := isAddUnit_iff_exists.1 h
  obtain ⟨p, hp⟩ := hfst y.1 y.2
  apply hx
  have h3 : Algebra.GrothendieckAddGroup.of x + y.1.1 = 0 := by
    have := congrArg Prod.fst (congrArg Subtype.val hy1)
    simpa [iota0_coe] using this
  refine isAddUnit_iff_exists.2 ⟨p, ?_, ?_⟩
  · apply Algebra.GrothendieckAddGroup.of_injective
    rw [map_add, hp, h3, map_zero]
  · apply Algebra.GrothendieckAddGroup.of_injective
    rw [map_add, hp, add_comm, h3, map_zero]

end Monoid

private lemma exists_add_eq_nsmul_sum' {Q ι : Type*} [AddCommMonoid Q] [Fintype ι] (g : ι → Q)
    (hg : AddSubmonoid.closure (Set.range g) = ⊤) (c : Q) :
    ∃ (n : ℕ) (c' : Q), c + c' = n • ∑ i, g i := by
  classical
  have hc : c ∈ AddSubmonoid.closure (Set.range g) := by rw [hg]; trivial
  induction hc using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨1, ∑ j ∈ Finset.univ.erase i, g j, by
      rw [one_nsmul, Finset.add_sum_erase _ _ (Finset.mem_univ i)]⟩
  | zero => exact ⟨0, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, a, ha⟩ := hx
    obtain ⟨m, b, hb⟩ := hy
    exact ⟨n + m, a + b, by rw [add_nsmul, ← ha, ← hb]; abel⟩

/-- A point of `𝔸_Q` lies on the toric boundary iff it contains some monomial. -/
private lemma mem_support_toricBoundary_iff (k Q : Type u) [CommRing k] [AddCommMonoid Q]
    [AddMonoid.FG Q] (a : Spec (.of (AddMonoidAlgebra k Q))) :
    a ∈ (monoidToricBoundary k Q).support ↔
      ∃ p : Q, AddMonoidAlgebra.of' k Q p ∈ a.asIdeal := by
  classical
  obtain ⟨S, hS, hfin⟩ := AddMonoid.fg_iff.1 ‹AddMonoid.FG Q›
  haveI : Fintype S := hfin.fintype
  have hg : AddSubmonoid.closure (Set.range (fun i : S => (i : Q))) = ⊤ := by
    rw [Subtype.range_coe]; exact hS
  obtain ⟨hopen, hrange⟩ := isOpenImmersion_and_range_eq_basicOpen_of_closure_range_eq_top k
    (fun i : S => (i : Q)) hg
  set q₀ : Q := ∑ i : S, (i : Q) with hq₀
  have hmul : ∀ p q : Q, AddMonoidAlgebra.of' k Q (p + q) =
      AddMonoidAlgebra.of' k Q p * AddMonoidAlgebra.of' k Q q := by
    intro p q
    simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single]
  have hzero : AddMonoidAlgebra.of' k Q 0 = 1 := by
    simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.one_def]
  have hsupp : a ∈ (monoidToricBoundary k Q).support ↔
      AddMonoidAlgebra.of' k Q q₀ ∈ a.asIdeal := by
    have h1 : ((monoidToricBoundary k Q).support : Set (Spec (.of (AddMonoidAlgebra k Q)))) =
        closure (Set.range (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
          (Algebra.GrothendieckAddGroup.of (M := Q))))).base)ᶜ := by
      unfold monoidToricBoundary
      rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
      rfl
    haveI := hopen
    have hcl : IsClosed (Set.range (Spec.map (CommRingCat.ofHom
        (AddMonoidAlgebra.mapDomainRingHom k
          (Algebra.GrothendieckAddGroup.of (M := Q))))).base)ᶜ :=
      (Scheme.Hom.isOpenEmbedding _).isOpen_range.isClosed_compl
    rw [← SetLike.mem_coe, h1, hcl.closure_eq, Set.mem_compl_iff]
    have h3 := Set.ext_iff.1 hrange a
    rw [h3]
    exact (not_congr (PrimeSpectrum.mem_basicOpen (AddMonoidAlgebra.of' k Q q₀)
      (a : PrimeSpectrum (AddMonoidAlgebra k Q)))).trans not_not
  rw [hsupp]
  refine ⟨fun h => ⟨q₀, h⟩, ?_⟩
  · rintro ⟨p, hp⟩
    obtain ⟨n, c', hc⟩ := exists_add_eq_nsmul_sum' (fun i : S => (i : Q)) hg p
    have h1 : AddMonoidAlgebra.of' k Q (n • q₀) ∈ a.asIdeal := by
      rw [← hc, hmul]
      exact a.asIdeal.mul_mem_right _ hp
    have h2 : AddMonoidAlgebra.of' k Q (n • q₀) = (AddMonoidAlgebra.of' k Q q₀) ^ n := by
      simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_pow]
    rw [h2] at h1
    have hn : n ≠ 0 := by
      rintro rfl
      rw [pow_zero] at h1
      exact a.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
    exact a.isPrime.mem_of_pow_mem n h1

private lemma lmap_injective {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')
    (hφ : Function.Injective φ) : Function.Injective (lmap φ) := by
  intro a b h
  apply LaurentPolynomial.ext
  intro n
  apply hφ
  rw [← lmap_coeff, ← lmap_coeff, h]

/-- The model Rees algebra data. -/
private theorem exists_model_rees {k Q : Type u} [Field k] [AddCommMonoid Q] [IsToricAddMonoid Q]
    {ι : Type*} (q : ι → Q) {d : ℕ} (hd : 0 < d) (n : ℕ) :
    ∃ (J : ℤ → Ideal (MvPolynomial (Fin n) (AddMonoidAlgebra k Q)))
      (A : Subalgebra (MvPolynomial (Fin n) (AddMonoidAlgebra k Q))
        (MvPolynomial (Fin n) (AddMonoidAlgebra k Q))[T;T⁻¹])
      (hA : IsRees J A)
      (eA : MvPolynomial (Fin n) (AddMonoidAlgebra k (modelMonoid Q q d)) ≃+* A),
      (∀ e, J e = Ideal.comap
        (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) (AddMonoidAlgebra k Q)))).inv.hom
        ((weightedSectionIdeal (Scheme.IdealSheafData.ofIdealTop
          ((Ideal.span (Set.range (fun i : Fin n ↦ MvPolynomial.X i ^ d) ∪
              Set.range (fun j ↦ MvPolynomial.C (AddMonoidAlgebra.of' k Q (q j))))).map
            (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) (AddMonoidAlgebra k Q)))).inv.hom))
          d e).ideal ⟨⊤, isAffineOpen_top _⟩)) ∧
      (∀ r, eA (ν₀ (σ := Fin n) (AddMonoidAlgebra.mapDomainRingHom k (iota0 Q q d))
        (AddMonoidAlgebra.single (gamma0 Q q d) (1 : k)) r) = algebraMap _ A r) ∧
      (∀ γ : modelMonoid Q q d, ∃ p : Q, Algebra.GrothendieckAddGroup.of p = γ.1.1 ∧
        ((eA (MvPolynomial.C (AddMonoidAlgebra.single γ (1 : k)))) :
          (MvPolynomial (Fin n) (AddMonoidAlgebra k Q))[T;T⁻¹]) =
          C (MvPolynomial.C (AddMonoidAlgebra.single p (1 : k))) * T (-γ.1.2)) ∧
      (∀ i, ((eA (MvPolynomial.X i)) : (MvPolynomial (Fin n) (AddMonoidAlgebra k Q))[T;T⁻¹]) =
        C (MvPolynomial.X i) * T (-1)) := by
  classical
  obtain ⟨μm, hμC, hμX, hinj, hrange⟩ :=
    exists_injective_range_eq_weightedReesAlgebra (k := k) q hd n
  set R₁ := MvPolynomial (Fin n) (AddMonoidAlgebra k Q) with hR₁
  set ι₀ : AddMonoidAlgebra k Q →+* AddMonoidAlgebra k (modelMonoid Q q d) :=
    AddMonoidAlgebra.mapDomainRingHom k (iota0 Q q d) with hι₀
  set g₀ : AddMonoidAlgebra k (modelMonoid Q q d) :=
    AddMonoidAlgebra.single (gamma0 Q q d) (1 : k) with hg₀
  have hof0 : ∀ p : Q, Algebra.GrothendieckAddGroup.of p = (0 : Algebra.GrothendieckAddGroup Q) →
      p = 0 := fun p hp => by
    apply Algebra.GrothendieckAddGroup.of_injective
    rw [hp, map_zero]
  have hμg₀ : μm (MvPolynomial.C g₀) = T 1 := by
    obtain ⟨p, hp, hμ⟩ := hμC (gamma0 Q q d)
    have hp0 : p = 0 := hof0 p (by rw [hp]; rfl)
    have : (MvPolynomial.C g₀ : MvPolynomial (Fin n) (AddMonoidAlgebra k (modelMonoid Q q d))) =
        MvPolynomial.C (AddMonoidAlgebra.of' k _ (gamma0 Q q d)) := by
      rw [hg₀, AddMonoidAlgebra.of'_apply]
    rw [this, hμ, hp0]
    have h1 : AddMonoidAlgebra.of' k Q (0 : Q) = 1 := by
      simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.one_def]
    have h2 : -((gamma0 Q q d : modelMonoid Q q d) : Algebra.GrothendieckAddGroup Q × ℤ).2 = 1 :=
      rfl
    rw [h1, h2]
    simp
  have hμν : ∀ r : R₁, μm (ν₀ (σ := Fin n) ι₀ g₀ r) = C r := by
    have key : (μm : MvPolynomial (Fin n) (AddMonoidAlgebra k (modelMonoid Q q d)) →+*
        R₁[T;T⁻¹]).comp (ν₀ (σ := Fin n) ι₀ g₀) = (C : R₁ →+* R₁[T;T⁻¹]) := by
      refine MvPolynomial.ringHom_ext (fun r' => ?_) (fun i => ?_)
      · have hk : ((μm : MvPolynomial (Fin n) (AddMonoidAlgebra k (modelMonoid Q q d)) →+*
            R₁[T;T⁻¹]).comp (MvPolynomial.C.comp ι₀)) =
            ((C : R₁ →+* R₁[T;T⁻¹]).comp MvPolynomial.C) := by
          refine AddMonoidAlgebra.ringHom_ext (fun c => ?_) (fun m => ?_)
          · have e1 : (AddMonoidAlgebra.single (0 : Q) c : AddMonoidAlgebra k Q) =
                algebraMap k (AddMonoidAlgebra k Q) c := rfl
            have e2 : ι₀ (algebraMap k (AddMonoidAlgebra k Q) c) =
                algebraMap k (AddMonoidAlgebra k (modelMonoid Q q d)) c := by
              simp [hι₀, AddMonoidAlgebra.mapDomainRingHom_apply]
            rw [e1]
            simp only [RingHom.comp_apply, e2]
            exact (AlgHom.commutes μm c).trans rfl
          · have h1 : ι₀ (AddMonoidAlgebra.single m (1 : k)) =
                AddMonoidAlgebra.of' k _ (iota0 Q q d m) := by
              simp [hι₀, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.of'_apply,
                AddMonoidAlgebra.mapDomain_single]
            obtain ⟨p, hp, hμ⟩ := hμC (iota0 Q q d m)
            have hpm : p = m := Algebra.GrothendieckAddGroup.of_injective (by rw [hp]; rfl)
            simp only [RingHom.comp_apply, h1]
            show μm (MvPolynomial.C (AddMonoidAlgebra.of' k _ (iota0 Q q d m))) = _
            rw [hμ, hpm]
            have h2 : -(((iota0 Q q d m : modelMonoid Q q d) :
                Algebra.GrothendieckAddGroup Q × ℤ).2) = 0 := rfl
            rw [h2, T_zero, mul_one]
            simp [AddMonoidAlgebra.of'_apply]
        have := DFunLike.congr_fun hk r'
        simpa using this
      · simp only [RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, map_mul,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [hμX, hμg₀, mul_assoc, ← T_add]
        simp
    exact fun r => DFunLike.congr_fun key r
  let A : Subalgebra R₁ R₁[T;T⁻¹] :=
    { μm.range.toSubsemiring with
      algebraMap_mem' := fun r => ⟨ν₀ (σ := Fin n) ι₀ g₀ r, hμν r⟩ }
  have hAmem : ∀ x, x ∈ A ↔ ∃ a, μm a = x := fun x => Iff.rfl
  have hinvbij : Function.Bijective (Scheme.ΓSpecIso (.of R₁)).inv.hom :=
    ConcreteCategory.bijective_of_isIso _
  have hinvinj : Function.Injective (lmap (Scheme.ΓSpecIso (.of R₁)).inv.hom) :=
    lmap_injective _ hinvbij.1
  set K₁ := Scheme.IdealSheafData.ofIdealTop
        ((Ideal.span (Set.range (fun i : Fin n ↦ MvPolynomial.X i ^ d) ∪
            Set.range (fun j ↦ MvPolynomial.C (AddMonoidAlgebra.of' k Q (q j))))).map
          (Scheme.ΓSpecIso (.of R₁)).inv.hom) with hK₁
  have hJ : ∀ p : R₁[T;T⁻¹], p ∈ A ↔ ∀ e : ℤ, p.coeff (-e) ∈ Ideal.comap
      (Scheme.ΓSpecIso (.of R₁)).inv.hom
      ((weightedSectionIdeal K₁ d e).ideal ⟨⊤, isAffineOpen_top _⟩) := by
    intro p
    have hr := Set.ext_iff.1 hrange (lmap (Scheme.ΓSpecIso (.of R₁)).inv.hom p)
    constructor
    · intro hp e
      obtain ⟨a, rfl⟩ := (hAmem p).1 hp
      have := hr.1 ⟨a, rfl⟩
      have h2 := this e
      rw [lmap_coeff] at h2
      exact h2
    · intro h
      have hmem : lmap (Scheme.ΓSpecIso (.of R₁)).inv.hom p ∈
          ((weightedReesAlgebra K₁ d ⟨⊤, isAffineOpen_top _⟩ : Submodule _ _) : Set _) := by
        intro e
        rw [lmap_coeff]
        exact h e
      obtain ⟨a, ha⟩ := hr.2 hmem
      exact (hAmem p).2 ⟨a, hinvinj ha⟩
  have hT : (T 1 : R₁[T;T⁻¹]) ∈ A := (hAmem _).2 ⟨_, hμg₀⟩
  let fA : MvPolynomial (Fin n) (AddMonoidAlgebra k (modelMonoid Q q d)) →+* A :=
    (μm : MvPolynomial (Fin n) (AddMonoidAlgebra k (modelMonoid Q q d)) →+* R₁[T;T⁻¹]).codRestrict
      A (fun a => ⟨a, rfl⟩)
  have hfA : Function.Bijective fA := by
    constructor
    · intro a b h
      exact hinj (congrArg Subtype.val h)
    · rintro ⟨x, a, rfl⟩
      exact ⟨a, rfl⟩
  let eA := RingEquiv.ofBijective fA hfA
  have heAval : ∀ a, ((eA a : A) : R₁[T;T⁻¹]) = μm a := fun a => rfl
  refine ⟨fun e => Ideal.comap (Scheme.ΓSpecIso (.of R₁)).inv.hom
      ((weightedSectionIdeal K₁ d e).ideal ⟨⊤, isAffineOpen_top _⟩), A, ⟨hJ, hT⟩, eA,
    fun e => rfl, fun r => Subtype.ext (by rw [heAval]; exact hμν r), ?_, ?_⟩
  · intro γ
    obtain ⟨p, hp, hμ⟩ := hμC γ
    refine ⟨p, hp, ?_⟩
    rw [heAval]
    simp only [AddMonoidAlgebra.of'_apply] at hμ
    exact hμ
  · intro i
    rw [heAval, hμX]

section Smooth

open MvPolynomial

private theorem smooth_rename_inr (R : Type u) [CommRing R] (T m : Type u) [Finite T] :
    (rename (R := R) (Sum.inr : m → T ⊕ m)).toRingHom.Smooth := by
  let A := MvPolynomial m R
  let e := sumAlgEquiv R T m
  have h : (rename (R := R) (Sum.inr : m → T ⊕ m)).toRingHom =
      e.symm.toRingEquiv.toRingHom.comp (algebraMap A (MvPolynomial T A)) := by
    refine RingHom.ext fun q ↦ ?_
    have h2 := DFunLike.congr_fun
      (congrArg AlgHom.toRingHom (sumAlgEquiv_comp_rename_inr (R := R) (S₁ := T) (S₂ := m))) q
    change e (rename Sum.inr q) = MvPolynomial.C q at h2
    change rename Sum.inr q = e.symm (MvPolynomial.C q)
    rw [← h2, AlgEquiv.symm_apply_apply]
  rw [h]
  have : Algebra.Smooth A (MvPolynomial T A) := ⟨inferInstance, inferInstance⟩
  exact RingHom.Smooth.comp (RingHom.smooth_algebraMap.mpr this)
    (RingHom.Smooth.of_bijective e.symm.bijective)

private theorem smooth_rename {R : Type u} [CommRing R] {m n : Type u} [Finite n] (i : m → n)
    (hi : Function.Injective i) : (rename (R := R) i).toRingHom.Smooth := by
  classical
  let E : n ≃ (↥(Set.range i)ᶜ) ⊕ m :=
    ((Equiv.sumCompl (· ∈ Set.range i)).symm.trans (Equiv.sumComm _ _)).trans
      (Equiv.sumCongr (Equiv.refl _) (Equiv.ofInjective i hi).symm)
  have hE : ∀ j, E.symm (Sum.inr j) = i j := fun j => by simp [E, Equiv.ofInjective]
  have : (rename (R := R) i).toRingHom =
      (renameEquiv R E.symm).toRingEquiv.toRingHom.comp (rename (R := R) Sum.inr).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun q ↦ ?_)
    · change rename i (MvPolynomial.C r) =
        renameEquiv R E.symm (rename Sum.inr (MvPolynomial.C r))
      simp
    · change rename i (X q) = renameEquiv R E.symm (rename Sum.inr (X q))
      simp [hE]
  rw [this]
  exact RingHom.Smooth.comp (smooth_rename_inr R _ m)
    (RingHom.Smooth.of_bijective (renameEquiv R E.symm).bijective)

private theorem bijective_eval₂Hom_coord (n : Type u) (S : Scheme.{u}) [IsAffine S] :
    Function.Bijective
      (eval₂Hom ((𝔸(n; S) ↘ S).appTop).hom (AffineSpace.coord (n := n) S)) := by
  have : IsIso (AffineSpace.isoOfIsAffine n S).hom.appTop :=
    inferInstanceAs (IsIso ((AffineSpace.isoOfIsAffine n S).hom.app ⊤))
  have h1 := ConcreteCategory.bijective_of_isIso (AffineSpace.isoOfIsAffine n S).hom.appTop
  have h2 := ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso
    (CommRingCat.of (MvPolynomial n Γ(S, ⊤)))).inv
  have := h1.comp h2
  rw [AffineSpace.isoOfIsAffine_hom_appTop] at this
  convert this using 1
  ext q
  simp only [Function.comp_apply, CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom]
  rw [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply]

private theorem smooth_reindex {m n : Type u} [Finite n] (i : m → n) (hi : Function.Injective i)
    (S : Scheme.{u}) [IsAffine S] : Smooth (AffineSpace.reindex i S) := by
  suffices H : Smooth (AffineSpace.reindex i S ≫ (AffineSpace.isoOfIsAffine m S).hom) by
    have : Smooth ((AffineSpace.reindex i S ≫ (AffineSpace.isoOfIsAffine m S).hom) ≫
      (AffineSpace.isoOfIsAffine m S).inv) := inferInstance
    simpa using this
  rw [HasRingHomProperty.iff_of_isAffine (P := @Smooth), Scheme.Hom.comp_appTop,
    AffineSpace.isoOfIsAffine_hom_appTop]
  have heq : ((AffineSpace.reindex i S).appTop.hom).comp
      (eval₂Hom ((𝔸(m; S) ↘ S).appTop).hom (AffineSpace.coord S)) =
      (eval₂Hom ((𝔸(n; S) ↘ S).appTop).hom (AffineSpace.coord S)).comp
        (rename (R := Γ(S, ⊤)) i).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun j ↦ ?_)
    · simp only [RingHom.comp_apply, eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        rename_C]
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, AffineSpace.reindex_over]
    · simp
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom]
  rw [← RingHom.comp_assoc, heq]
  exact RingHom.Smooth.comp (RingHom.Smooth.of_bijective (ConcreteCategory.bijective_of_isIso _))
    (RingHom.Smooth.comp (smooth_rename i hi)
      (RingHom.Smooth.of_bijective (bijective_eval₂Hom_coord n S)))

private theorem toSpecΓ_comp_eval₂_comp_specIso_inv {R : CommRingCat.{u}} {X : Scheme.{u}}
    (f : X ⟶ Spec R) {σ : Type u} (v : σ → Γ(X, ⊤)) :
    (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom
      ((Scheme.ΓSpecIso R).inv ≫ f.appTop).hom v))) ≫ (AffineSpace.SpecIso σ R).inv
      = AffineSpace.homOfVector f v := by
  apply AffineSpace.hom_ext
  · rw [AffineSpace.homOfVector_over, Category.assoc, AffineSpace.SpecIso_inv_over,
      Category.assoc, ← Spec.map_comp]
    have : CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial σ R) ≫
        CommRingCat.ofHom (MvPolynomial.eval₂Hom
          ((Scheme.ΓSpecIso R).inv ≫ f.appTop).hom v) =
        (Scheme.ΓSpecIso R).inv ≫ f.appTop := by
      ext a; simp
    rw [this, Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  · intro i
    set φ : CommRingCat.of (MvPolynomial σ R) ⟶ Γ(X, ⊤) := CommRingCat.ofHom
      (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso R).inv ≫ f.appTop).hom v) with hφ
    have h := congrArg (fun g => g.hom (MvPolynomial.X i : MvPolynomial σ R))
      (Scheme.ΓSpecIso_inv_naturality φ)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
    rw [AffineSpace.homOfVector_appTop_coord, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      AffineSpace.SpecIso_inv_appTop_coord, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      Scheme.toSpecΓ_appTop]
    erw [← h]
    simp [hφ]

private theorem smooth_toSpecΓ_comp_eval₂ {R : CommRingCat.{u}} {X : Scheme.{u}}
    (f : X ⟶ Spec R) {σ : Type u} (v : σ → Γ(X, ⊤))
    (h : Smooth (AffineSpace.homOfVector f v)) :
    Smooth (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom
      ((Scheme.ΓSpecIso R).inv ≫ f.appTop).hom v))) := by
  have e := toSpecΓ_comp_eval₂_comp_specIso_inv f v
  have : X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom
      ((Scheme.ΓSpecIso R).inv ≫ f.appTop).hom v)) =
      AffineSpace.homOfVector f v ≫ (AffineSpace.SpecIso σ R).hom := by
    rw [← e]; simp
  rw [this]
  infer_instance

private theorem smooth_toSpecΓ_comp_eval₂_coord {R : CommRingCat.{u}} {P : Scheme.{u}}
    (pP : P ⟶ Spec R) [Smooth pP] {m n : Type u} [Finite m]
    (g : 𝔸(m; P) ⟶ Spec R) (hg : g = (𝔸(m; P) ↘ P) ≫ pP) (ι : n → m)
    (hι : Function.Injective ι) {U : Scheme.{u}} (ψ : U ⟶ 𝔸(m; P)) [Etale ψ] :
    Smooth (U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom
      ((Scheme.ΓSpecIso R).inv ≫ (ψ ≫ g).appTop).hom
      fun i : n ↦ ψ.appTop (AffineSpace.coord P (ι i))))) := by
  subst hg
  apply smooth_toSpecΓ_comp_eval₂
  have : AffineSpace.homOfVector (ψ ≫ (𝔸(m; P) ↘ P) ≫ pP)
      (fun i : n ↦ ψ.appTop (AffineSpace.coord P (ι i))) =
      ψ ≫ (AffineSpace.map m pP ≫ AffineSpace.reindex ι (Spec R)) := by
    apply AffineSpace.hom_ext
    · rw [AffineSpace.homOfVector_over, Category.assoc, Category.assoc, AffineSpace.reindex_over,
        AffineSpace.map_over]
    · intro i
      rw [AffineSpace.homOfVector_appTop_coord, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.reindex_appTop_coord,
        AffineSpace.map_appTop_coord]
  rw [this]
  haveI : Smooth (AffineSpace.map m pP) :=
    MorphismProperty.of_isPullback (AffineSpace.isPullback_map pP).flip inferInstance
  haveI : Smooth (AffineSpace.reindex ι (Spec R)) := smooth_reindex ι hι _
  infer_instance

end Smooth

/-- The Rees algebra over an affine open, as an `IsRees` algebra. -/
private theorem isRees_adjoin {X : Scheme.{u}} (K : X.IdealSheafData) {d : ℕ} (hd : 0 < d)
    (U : X.affineOpens) :
    IsRees (fun e => (weightedSectionIdeal K d e).ideal U)
      (Algebra.adjoin Γ(X, U) (weightedReesAlgebra K d U : Set Γ(X, U)[T;T⁻¹])) := by
  have hclos := integralClosure_adjoin_eq_weightedReesAlgebra K hd U
  set P := Algebra.adjoin Γ(X, U)
      (insert (T 1) ((fun k ↦ C k * T (-(d : ℤ))) '' (K.ideal U : Set Γ(X, U)))) with hP
  have hmem : ∀ p : Γ(X, U)[T;T⁻¹], p ∈ Algebra.adjoin Γ(X, U)
      (weightedReesAlgebra K d U : Set Γ(X, U)[T;T⁻¹]) ↔ p ∈ weightedReesAlgebra K d U := by
    intro p
    constructor
    · intro hp
      have hle : Algebra.adjoin Γ(X, U) (weightedReesAlgebra K d U : Set Γ(X, U)[T;T⁻¹]) ≤
          (integralClosure P Γ(X, U)[T;T⁻¹]).restrictScalars Γ(X, U) := by
        refine Algebra.adjoin_le ?_
        intro q hq
        have : q ∈ ((integralClosure P Γ(X, U)[T;T⁻¹] : Subalgebra _ _) : Set _) := by
          rw [hclos]; exact hq
        exact this
      have := hle hp
      have h2 : p ∈ ((integralClosure P Γ(X, U)[T;T⁻¹] : Subalgebra _ _) : Set _) := this
      rw [hclos] at h2
      exact h2
    · intro hp
      exact Algebra.subset_adjoin hp
  refine ⟨fun p => (hmem p).trans Iff.rfl, ?_⟩
  rw [hmem]
  have hT : (T 1 : Γ(X, U)[T;T⁻¹]) ∈
      ((integralClosure P Γ(X, U)[T;T⁻¹] : Subalgebra _ _) : Set _) := by
    have hTP : (T 1 : Γ(X, U)[T;T⁻¹]) ∈ P := Algebra.subset_adjoin (Set.mem_insert _ _)
    exact isIntegral_algebraMap (x := (⟨T 1, hTP⟩ : P))
  rw [hclos] at hT
  exact hT

section ChartDefs

variable {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
  {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}

/-- The morphism `V → 𝔸^r` of the chart. -/
private noncomputable abbrev uVof (c : ToroidalChartOverBase sB DB f DW w) :
    c.V.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) :=
  c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
    (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
      fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
      CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶ Γ(c.V.toScheme, ⊤))

/-- The morphism `𝔸_Q → 𝔸^r` of the chart. -/
private noncomputable abbrev θAof (c : ToroidalChartOverBase sB DB f DW w) :
    Spec (.of (AddMonoidAlgebra k c.Q)) ⟶
      Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) :=
  Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))

/-- The ideal sheaf `K₁` of the model. -/
private noncomputable abbrev modelK₁ (k : Type u) [Field k] (Q : Type u) [AddCommMonoid Q] {r : ℕ}
    (q : Fin r → Q) (d n : ℕ) :
    (Spec (.of (MvPolynomial (Fin n) (AddMonoidAlgebra k Q)))).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop
    ((Ideal.span (Set.range (fun i : Fin n ↦ MvPolynomial.X i ^ d) ∪
        Set.range fun j ↦ MvPolynomial.C (AddMonoidAlgebra.of' k Q (q j)))).map
      (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) (AddMonoidAlgebra k Q)))).inv.hom)

/-- The identification of the ideals of sections of `K 𝒪_U` over `U₀` with the extensions of the
ideals of sections of `K₁`, and flatness of `R₁ → Γ(U, U₀)`. -/
private theorem chart_data (c : ToroidalChartOverBase sB DB f DW w) (K : W.IdealSheafData)
    {d : ℕ} (hd : 0 < d) {n : ℕ} (hn : n ≤ c.m) {r : ℕ} (q : Fin r → c.Q)
    (hJ : ∀ e : ℤ, weightedSectionIdeal (K.comap c.φ) d e = weightedSectionIdeal
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span
        ((fun i : ULift.{u} (Fin c.m) ↦ c.ψ.appTop (AffineSpace.coord _ i) ^ d) ''
            {i | i.down.val < n} ∪
          Set.range fun j ↦ (c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫
            pullback.snd (uVof c) (θAof c)).appTop
            ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
              (AddMonoidAlgebra.single (q j) 1))))) d e)
    (U₀ : c.U.affineOpens) :
    IsRees (fun e => (Ideal.comap
        (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) (AddMonoidAlgebra k c.Q)))).inv.hom
        ((weightedSectionIdeal (modelK₁ k c.Q q d n) d e).ideal ⟨⊤, isAffineOpen_top _⟩)).map
          (rho0 (uVof c) (θAof c) (fun i : Fin n => (⟨Fin.castLE hn i⟩ : ULift.{u} (Fin c.m)))
            c.ψ U₀))
      (Algebra.adjoin Γ(c.U, U₀) (weightedReesAlgebra (K.comap c.φ) d U₀ : Set _)) ∧
    (rho0 (uVof c) (θAof c) (fun i : Fin n => (⟨Fin.castLE hn i⟩ : ULift.{u} (Fin c.m)))
      c.ψ U₀).Flat := by
  haveI := c.isBaseChart.smooth
  haveI := c.etale_φ
  haveI := c.etale_ψ
  have hmodel := c.comap_weightedSectionIdeal_eq_comap_model K hd hn q hJ
  let φρ : MvPolynomial (Fin n) (AddMonoidAlgebra k c.Q) →+* Γ(c.U, ⊤) :=
    MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv ≫
      (c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd (uVof c) (θAof c)).appTop).hom
      fun i => c.ψ.appTop (AffineSpace.coord _ (⟨Fin.castLE hn i⟩ : ULift.{u} (Fin c.m)))
  set g : c.U ⟶ Spec (.of (MvPolynomial (Fin n) (AddMonoidAlgebra k c.Q))) :=
    c.U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φρ) with hg
  have hmodel' : ∀ e, (weightedSectionIdeal K d e).comap c.φ =
      (weightedSectionIdeal (modelK₁ k c.Q q d n) d e).comap g := hmodel
  clear hmodel hJ
  have hρ : Smooth g := by
    have key := smooth_toSpecΓ_comp_eval₂_coord
      (R := CommRingCat.of (AddMonoidAlgebra k c.Q)) (pP := pullback.snd (uVof c) (θAof c))
      (g := (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd (uVof c) (θAof c)) rfl
      (n := ULift.{u} (Fin n)) (fun i => ⟨Fin.castLE hn i.down⟩)
      (fun i j h => by
        have := congrArg (fun x : ULift.{u} (Fin c.m) => x.down) h
        exact congrArg ULift.up (Fin.castLE_injective hn this)) c.ψ
    let rn : MvPolynomial (Fin n) (AddMonoidAlgebra k c.Q) →+*
        MvPolynomial (ULift.{u} (Fin n)) (AddMonoidAlgebra k c.Q) :=
      (MvPolynomial.renameEquiv (AddMonoidAlgebra k c.Q) Equiv.ulift.symm).toRingEquiv.toRingHom
    have hφ : CommRingCat.ofHom φρ = CommRingCat.ofHom rn ≫ CommRingCat.ofHom
        (MvPolynomial.eval₂Hom
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv ≫
            (c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd (uVof c) (θAof c)).appTop).hom
          fun i : ULift.{u} (Fin n) ↦ c.ψ.appTop
            (AffineSpace.coord _ (⟨Fin.castLE hn i.down⟩ : ULift.{u} (Fin c.m)))) := by
      apply CommRingCat.hom_ext
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom]
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
      · simp [rn, φρ]
      · simp only [rn, φρ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
          AlgEquiv.toRingEquiv_eq_coe, RingHom.coe_coe,
          AlgEquiv.coe_ringEquiv, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
          MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Equiv.ulift_symm_apply]
    have hrn : Smooth (Spec.map (CommRingCat.ofHom rn)) := by
      rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
      exact RingHom.Smooth.of_bijective (MvPolynomial.renameEquiv _ Equiv.ulift.symm).bijective
    rw [hg, hφ, Spec.map_comp, ← Category.assoc]
    infer_instance
  have hkey : ∀ x, g.appTop ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin n)
      (AddMonoidAlgebra k c.Q)))).inv.hom x) = φρ x := by
    intro x
    have h := congrArg (fun g => g.hom x)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φρ))
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h
    rw [hg, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    erw [← h]
    rw [Scheme.toSpecΓ_appTop, ← CommRingCat.comp_apply]
    exact congrArg (fun g => g.hom (φρ x)) (Iso.inv_hom_id (Scheme.ΓSpecIso Γ(c.U, ⊤)))
  have hεφ : (c.ψ.appTop.hom).comp (εA (uVof c) (fun i : Fin n =>
      (⟨Fin.castLE hn i⟩ : ULift.{u} (Fin c.m))) (θAof c)) = φρ := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp only [φρ, RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
      exact (comp_appTop_apply _ _ _).symm
    · simp only [φρ, RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
  let V₀ : (Spec (.of (MvPolynomial (Fin n) (AddMonoidAlgebra k c.Q)))).affineOpens :=
    ⟨⊤, isAffineOpen_top _⟩
  have hle : (U₀.1 : c.U.Opens) ≤ g ⁻¹ᵁ V₀.1 := le_top
  have hinv : Function.Bijective (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n)
      (AddMonoidAlgebra k c.Q)))).inv.hom := ConcreteCategory.bijective_of_isIso _
  have hrho : rho0 (uVof c) (θAof c) (fun i : Fin n => (⟨Fin.castLE hn i⟩ : ULift.{u} (Fin c.m)))
      c.ψ U₀ = (g.appLE V₀.1 U₀ hle).hom.comp
        (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) (AddMonoidAlgebra k c.Q)))).inv.hom := by
    refine RingHom.ext fun x => ?_
    show (c.U.presheaf.map (homOfLE (le_top : U₀.1 ≤ ⊤)).op) (c.ψ.appTop (εA (uVof c)
      (fun i : Fin n => (⟨Fin.castLE hn i⟩ : ULift.{u} (Fin c.m))) (θAof c) x)) =
      (c.U.presheaf.map (homOfLE hle).op) (g.appTop _)
    rw [hkey]
    exact congrArg (c.U.presheaf.map (homOfLE (le_top : U₀.1 ≤ ⊤)).op)
      (DFunLike.congr_fun hεφ x)
  have hideal : ∀ e, (weightedSectionIdeal (K.comap c.φ) d e).ideal U₀ = (Ideal.comap
      (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) (AddMonoidAlgebra k c.Q)))).inv.hom
      ((weightedSectionIdeal (modelK₁ k c.Q q d n) d e).ideal V₀)).map
        (rho0 (uVof c) (θAof c) (fun i : Fin n => (⟨Fin.castLE hn i⟩ : ULift.{u} (Fin c.m)))
          c.ψ U₀) := by
    intro e
    rw [weightedSectionIdeal_comap_of_smooth c.φ K hd e, hmodel' e,
      Stacks.IdealSheaf.ideal_comap_appLE _ g V₀ U₀ hle, hrho,
      ← Ideal.map_map, Ideal.map_comap_of_surjective _ hinv.2]
  refine ⟨?_, ?_⟩
  · have := isRees_adjoin (K.comap c.φ) hd U₀
    exact ⟨fun p => (this.mem_iff p).trans (forall_congr' fun e => by rw [hideal e]), this.T_mem⟩
  · haveI : Flat g := inferInstance
    have hfl := HasRingHomProperty.appLE @Flat g inferInstance V₀ U₀ hle
    rw [hrho]
    exact RingHom.Flat.comp (RingHom.Flat.of_bijective hinv) hfl

end ChartDefs

/-- A prime contains `r` iff the section is not invertible at `y`. -/
private lemma mem_asIdeal_iff_not_mem_basicOpen {X : Scheme.{u}} {R : Type u} [CommRing R]
    (g : X ⟶ Spec (.of R)) (r : R) (y : X) :
    r ∈ (g y).asIdeal ↔ y ∉ X.basicOpen (g.appTop ((Scheme.ΓSpecIso (.of R)).inv r)) := by
  have h1 : y ∈ g ⁻¹ᵁ (Spec (.of R)).basicOpen ((Scheme.ΓSpecIso (.of R)).inv r) ↔
      g y ∈ (Spec (.of R)).basicOpen ((Scheme.ΓSpecIso (.of R)).inv r) := Iff.rfl
  rw [Scheme.preimage_basicOpen] at h1
  have h2 : g y ∈ (Spec (.of R)).basicOpen ((Scheme.ΓSpecIso (.of R)).inv r) ↔
      r ∉ (g y).asIdeal := by
    rw [basicOpen_eq_of_affine]
    exact Iff.rfl
  have h3 := h1.trans h2
  exact not_not.symm.trans (not_congr h3.symm)

private lemma mem_basicOpen_pow {X : Scheme.{u}} (s : Γ(X, ⊤)) (n : ℕ) (y : X)
    (hy : y ∈ X.basicOpen s) : y ∈ X.basicOpen (s ^ n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero, Scheme.basicOpen_one]; trivial
  · rw [Scheme.basicOpen_pow _ _ hn]; exact hy

/-- Pointwise description of the boundary of the model. -/
private theorem boundary_pointwise {k : Type u} [CommRing k] {Qm Γm : Type u}
    [AddCommMonoid Qm] [AddCommMonoid Γm] [AddMonoid.FG Qm] [AddMonoid.FG Γm]
    {X : Scheme.{u}} (gQ : X ⟶ Spec (.of (AddMonoidAlgebra k Qm)))
    (gΓ : X ⟶ Spec (.of (AddMonoidAlgebra k Γm))) (ι₀ : Qm →+ Γm) (γ₀ : Γm) (s₁ : Γ(X, ⊤))
    (hr1 : ∀ p : Qm, gΓ.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Γm))).inv
        (AddMonoidAlgebra.of' k Γm (ι₀ p))) =
      gQ.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Qm))).inv
        (AddMonoidAlgebra.of' k Qm p)))
    (hr2 : gΓ.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Γm))).inv
        (AddMonoidAlgebra.of' k Γm γ₀)) = s₁)
    (hr3 : ∀ γ : Γm, ∃ (p : Qm) (a b : ℕ), s₁ ^ a * gΓ.appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Γm))).inv (AddMonoidAlgebra.of' k Γm γ)) =
      gQ.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Qm))).inv
        (AddMonoidAlgebra.of' k Qm p)) * s₁ ^ b) (y : X) :
    gΓ y ∈ (monoidToricBoundary k Γm).support ↔
      (gQ y ∈ (monoidToricBoundary k Qm).support ∨ y ∉ X.basicOpen s₁) := by
  rw [mem_support_toricBoundary_iff, mem_support_toricBoundary_iff]
  constructor
  · rintro ⟨γ, hγ⟩
    have hγ' := (mem_asIdeal_iff_not_mem_basicOpen gΓ _ y).1 hγ
    obtain ⟨p, a, b, hab⟩ := hr3 γ
    by_contra hcon
    push Not at hcon
    obtain ⟨hQ, hs⟩ := hcon
    apply hγ'
    have h1 : y ∈ X.basicOpen (gQ.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Qm))).inv
        (AddMonoidAlgebra.of' k Qm p)) * s₁ ^ b) := by
      rw [Scheme.basicOpen_mul]
      refine ⟨?_, mem_basicOpen_pow _ _ _ hs⟩
      exact not_not.1 (fun h => hQ p ((mem_asIdeal_iff_not_mem_basicOpen gQ _ y).2 h))
    rw [← hab, Scheme.basicOpen_mul] at h1
    exact h1.2
  · rintro (⟨p, hp⟩ | hs)
    · refine ⟨ι₀ p, (mem_asIdeal_iff_not_mem_basicOpen gΓ _ y).2 ?_⟩
      rw [hr1]
      exact (mem_asIdeal_iff_not_mem_basicOpen gQ _ y).1 hp
    · refine ⟨γ₀, (mem_asIdeal_iff_not_mem_basicOpen gΓ _ y).2 ?_⟩
      rw [hr2]
      exact hs

/-- The support of an intersection of ideal sheaves is the union of the supports. -/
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

/-- The boundary equality from its pointwise form. -/
private theorem boundary_ideal_eq {k : Type u} [CommRing k] {Γm : Type u} [AddCommMonoid Γm]
    {X W' W : Scheme.{u}} (φ' : X ⟶ W') [Smooth φ'] (σ : W' ⟶ W) (DW : W.IdealSheafData)
    (s : Γ(W', ⊤)) (kmap : X ⟶ Spec (.of (AddMonoidAlgebra k Γm))) [Smooth kmap]
    (hpt : ∀ y : X, kmap y ∈ (monoidToricBoundary k Γm).support ↔
      (σ (φ' y) ∈ DW.support ∨ y ∉ X.basicOpen (φ'.appTop s))) :
    (DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical.comap φ' =
      (monoidToricBoundary k Γm).comap kmap := by
  set I := DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s}) with hI
  have h1 : I.radical.comap φ' = Scheme.IdealSheafData.vanishingIdeal
      (⟨φ'.base ⁻¹' (I.support : Set W'), I.support.isClosed.preimage φ'.continuous⟩ :
        TopologicalSpace.Closeds X) := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_support (I := I)]
    exact Helpers_lem_tsr_res2_chart_boundary_ideal.comap_vanishingIdeal_of_smooth φ' _ _ rfl
  have h2 : (monoidToricBoundary k Γm).comap kmap = Scheme.IdealSheafData.vanishingIdeal
      (⟨kmap.base ⁻¹' ((monoidToricBoundary k Γm).support : Set _),
        (monoidToricBoundary k Γm).support.isClosed.preimage kmap.continuous⟩ :
        TopologicalSpace.Closeds X) := by
    unfold monoidToricBoundary
    exact Helpers_lem_tsr_res2_chart_boundary_ideal.comap_vanishingIdeal_of_smooth kmap _ _ rfl
  rw [h1, h2]
  congr 1
  refine TopologicalSpace.Closeds.ext ?_
  ext y
  show φ' y ∈ I.support ↔ kmap y ∈ (monoidToricBoundary k Γm).support
  rw [hpt y, hI, mem_support_inf_iff']
  refine or_congr ?_ ?_
  · rw [← SetLike.mem_coe (x := φ' y) (p := (DW.comap σ).support),
      Scheme.IdealSheafData.support_comap]
    rfl
  · rw [← SetLike.mem_coe (x := φ' y)
      (p := (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).support),
      Scheme.IdealSheafData.coe_support_ofIdealTop, Scheme.zeroLocus_span]
    rw [Scheme.mem_zeroLocus_iff]
    simp only [Set.mem_singleton_iff, forall_eq]
    have e := Scheme.preimage_basicOpen φ' s
    have e2 : y ∈ φ' ⁻¹ᵁ W'.basicOpen s ↔ φ' y ∈ W'.basicOpen s := Iff.rfl
    rw [e] at e2
    exact not_congr e2.symm

/-- Two global sections of `X` agreeing over every `σ⁻¹ U₀` are equal. -/
private lemma eq_of_res_eq {X U : Scheme.{u}} (σU : X ⟶ U) (a b : Γ(X, ⊤))
    (h : ∀ U₀ : U.affineOpens, X.presheaf.map (homOfLE (le_top : σU ⁻¹ᵁ U₀.1 ≤ ⊤)).op a =
      X.presheaf.map (homOfLE (le_top : σU ⁻¹ᵁ U₀.1 ≤ ⊤)).op b) : a = b := by
  have hcov : (⊤ : X.Opens) ≤ iSup (fun U₀ : U.affineOpens => σU ⁻¹ᵁ U₀.1) := by
    intro x _
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ := U.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (σU x)) isOpen_univ
    rw [TopologicalSpace.Opens.mem_iSup]
    exact ⟨⟨V, hV⟩, hxV⟩
  exact TopCat.Sheaf.eq_of_locally_eq' X.sheaf (fun U₀ : U.affineOpens => σU ⁻¹ᵁ U₀.1) ⊤
    (fun U₀ => homOfLE le_top) hcov a b h

private lemma chartHom_s {X U : Scheme.{u}} {σ : X ⟶ U} {s : Γ(X, ⊤)} {U₀ : U.affineOpens}
    {A₀ : Subalgebra Γ(U, U₀) Γ(U, U₀)[T;T⁻¹]} {j : (σ ⁻¹ᵁ U₀.1).toScheme ⟶ Spec (.of A₀)}
    (x : A₀) (hxs : j.appTop ((Scheme.ΓSpecIso (.of A₀)).inv x) = (σ ⁻¹ᵁ U₀.1).ι.appTop s) :
    chartHom σ U₀ A₀ j x = X.presheaf.map (homOfLE (le_top : σ ⁻¹ᵁ U₀.1 ≤ ⊤)).op s := by
  rw [chartHom_apply, hxs, ι_appTop_eq]
  exact Iso.inv_hom_id_apply _ _

/-- The local form of the pullback formula for a monomial `C g · T^{-e}` of the Rees algebra. -/
private lemma res_formula1 {X U : Scheme.{u}} {σU : X ⟶ U} {s₁ : Γ(X, ⊤)} {U₀ : U.affineOpens}
    {A₀ : Subalgebra Γ(U, U₀) Γ(U, U₀)[T;T⁻¹]} {j : (σU ⁻¹ᵁ U₀.1).toScheme ⟶ Spec (.of A₀)}
    (hj : IsChartAt σU s₁ U₀ A₀ j) (τa : Γ(X, ⊤)) (y : A₀) (g : Γ(U, U₀.1)) (e : ℤ)
    (hy : (y : Γ(U, U₀)[T;T⁻¹]) = C g * T (-e))
    (hτ : X.presheaf.map (homOfLE (le_top : σU ⁻¹ᵁ U₀.1 ≤ ⊤)).op τa = chartHom σU U₀ A₀ j y)
    (t : Γ(U, ⊤)) (hg : g = U.presheaf.map (homOfLE (le_top : U₀.1 ≤ ⊤)).op t) :
    X.presheaf.map (homOfLE (le_top : σU ⁻¹ᵁ U₀.1 ≤ ⊤)).op (s₁ ^ e.toNat * τa) =
      X.presheaf.map (homOfLE (le_top : σU ⁻¹ᵁ U₀.1 ≤ ⊤)).op (σU.appTop t * s₁ ^ (-e).toNat) := by
  obtain ⟨x, hx, hxs⟩ := hj.exists_s
  have h1 : y * x ^ e.toNat = algebraMap Γ(U, U₀.1) A₀ g * x ^ (-e).toNat := by
    apply Subtype.ext
    have e1 : ((algebraMap Γ(U, U₀.1) A₀ g : A₀) : Γ(U, U₀)[T;T⁻¹]) = C g := rfl
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, hx, hy, e1]
    rw [T_pow, T_pow, mul_one, mul_one, mul_assoc, ← T_add]
    congr 2
    omega
  have h2 := congrArg (chartHom σU U₀ A₀ j) h1
  rw [map_mul, map_mul, map_pow, map_pow, chartHom_s x hxs, chartHom_algebraMap hj] at h2
  rw [hg, app_restrict_top] at h2
  rw [map_mul, map_mul, map_pow, map_pow, hτ, mul_comm, h2]

private lemma IsRees.lmap_mem {R R' : Type*} [CommRing R] [CommRing R'] {J : ℤ → Ideal R}
    {A : Subalgebra R R[T;T⁻¹]} {A' : Subalgebra R' R'[T;T⁻¹]} (hA : IsRees J A) (ρ : R →+* R')
    (hA' : IsRees (fun e => (J e).map ρ) A') (p : R[T;T⁻¹]) (hp : p ∈ A) : lmap ρ p ∈ A' := by
  rw [hA'.mem_iff]
  intro e
  rw [lmap_coeff]
  exact Ideal.mem_map_of_mem _ ((hA.mem_iff p).1 hp e)

/-- The charts of the cobordant blow-up over the affine opens of a smooth base change, in the
form used for the gluing. -/
private theorem exists_charts {k : Type u} [Field k] {B W W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {f : W ⟶ B} {DW : W.IdealSheafData} {K : W.IdealSheafData} {d : ℕ} (hd : 0 < d)
    {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]
    (hσ : IsCobordantBlowup (f ≫ sB) K d σ s) {U : Scheme.{u}} (φ : U ⟶ W) [Smooth φ] :
    ∃ j₀ : ∀ U₀ : U.affineOpens, (pullback.snd σ φ ⁻¹ᵁ U₀.1).toScheme ⟶
      Spec (.of (Algebra.adjoin Γ(U, U₀) (weightedReesAlgebra (K.comap φ) d U₀ :
        Set Γ(U, U₀)[T;T⁻¹]))),
      ∀ U₀, IsChartAt (pullback.snd σ φ) ((pullback.fst σ φ).appTop s) U₀ _ (j₀ U₀) := by
  obtain ⟨inst₁, -, hσ₁, -⟩ :=
    IsCobordantBlowup.of_isPullback_of_smooth (DW := DW) hd hσ φ (IsPullback.of_hasPullback σ φ)
  have hch : ∀ U₀ : U.affineOpens, ∃ j : (pullback.snd σ φ ⁻¹ᵁ U₀.1).toScheme ⟶
      Spec (.of (Algebra.adjoin Γ(U, U₀) (weightedReesAlgebra (K.comap φ) d U₀ :
        Set Γ(U, U₀)[T;T⁻¹]))),
      IsChartAt (pullback.snd σ φ) ((pullback.fst σ φ).appTop s) U₀ _ j := by
    intro U₀
    obtain ⟨j, hj, -, hcomp, hs, -⟩ := hσ₁.exists_chart U₀
    exact ⟨j, ⟨hj, hcomp, hs⟩⟩
  choose j₀ hj₀ using hch
  exact ⟨j₀, hj₀⟩

section CoreData

variable {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
  {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}

/-- The morphism `𝔸_Γ → 𝔸^r` of the model, `θ' = ι₀ ∘ θ`. -/
private noncomputable abbrev θ'of (c : ToroidalChartOverBase sB DB f DW w) {r : ℕ}
    (q : Fin r → c.Q) (d : ℕ) :
    Spec (.of (AddMonoidAlgebra k (modelMonoid c.Q q d))) ⟶
      Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) :=
  Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k ((iota0 c.Q q d).comp c.θ)))

private theorem hθ_of (c : ToroidalChartOverBase sB DB f DW w) {r : ℕ} (q : Fin r → c.Q) (d : ℕ) :
    Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k (iota0 c.Q q d))) ≫
      θAof c = θ'of c q d := by
  rw [← Spec.map_comp]
  exact congrArg (fun F => Spec.map (CommRingCat.ofHom F))
    (AddMonoidAlgebra.mapDomainRingHom_comp (R := k) (iota0 c.Q q d) c.θ).symm

/-- The parameters `z_1, …, z_n` among the coordinates `z_1, …, z_m`. -/
private abbrev parOf (c : ToroidalChartOverBase sB DB f DW w) {n : ℕ} (hn : n ≤ c.m) :
    Fin n → ULift.{u} (Fin c.m) := fun i => ⟨Fin.castLE hn i⟩

/-- The morphism `μ : M' ⟶ M`. -/
private noncomputable abbrev muOf (c : ToroidalChartOverBase sB DB f DW w) {r : ℕ}
    (q : Fin r → c.Q) (d : ℕ) {n : ℕ} (hn : n ≤ c.m) :
    𝔸(ULift.{u} (Fin c.m); pullback (uVof c) (θ'of c q d)) ⟶
      𝔸(ULift.{u} (Fin c.m); pullback (uVof c) (θAof c)) :=
  muHom (uVof c) (θAof c) (θ'of c q d) (AddMonoidAlgebra.mapDomainRingHom k (iota0 c.Q q d))
    (hθ_of c q d) (parOf c hn) (AddMonoidAlgebra.single (gamma0 c.Q q d) (1 : k))

/-- The monomial `χ^p` of `M`. -/
private noncomputable abbrev χM (c : ToroidalChartOverBase sB DB f DW w) (p : c.Q) :
    Γ(𝔸(ULift.{u} (Fin c.m); pullback (uVof c) (θAof c)), ⊤) :=
  ((𝔸(ULift.{u} (Fin c.m); pullback (uVof c) (θAof c)) ↘ _) ≫
    pullback.snd (uVof c) (θAof c)).appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.single p 1))

/-- The monomial `χ^γ` of `M'`. -/
private noncomputable abbrev χM' (c : ToroidalChartOverBase sB DB f DW w) {r : ℕ}
    (q : Fin r → c.Q) (d : ℕ) (γ : modelMonoid c.Q q d) :
    Γ(𝔸(ULift.{u} (Fin c.m); pullback (uVof c) (θ'of c q d)), ⊤) :=
  ((𝔸(ULift.{u} (Fin c.m); pullback (uVof c) (θ'of c q d)) ↘ _) ≫
    pullback.snd (uVof c) (θ'of c q d)).appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (modelMonoid c.Q q d)))).inv
        (AddMonoidAlgebra.single γ 1))

set_option maxHeartbeats 2000000 in
/-- The construction of `ψ'` and its properties. -/
private theorem core_data (c : ToroidalChartOverBase sB DB f DW w) (K : W.IdealSheafData)
    {d : ℕ} (hd : 0 < d) {n : ℕ} (hn : n ≤ c.m) {r : ℕ} (q : Fin r → c.Q)
    (hJ : ∀ e : ℤ, weightedSectionIdeal (K.comap c.φ) d e = weightedSectionIdeal
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span
        ((fun i : ULift.{u} (Fin c.m) ↦ c.ψ.appTop (AffineSpace.coord _ i) ^ d) ''
            {i | i.down.val < n} ∪
          Set.range fun j ↦ (c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫
            pullback.snd (uVof c) (θAof c)).appTop
            ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
              (AddMonoidAlgebra.single (q j) 1))))) d e)
    {W' : Scheme.{u}} (σ : W' ⟶ W) (s : Γ(W', ⊤))
    (j₀ : ∀ U₀ : c.U.affineOpens, (pullback.snd σ c.φ ⁻¹ᵁ U₀.1).toScheme ⟶
      Spec (.of (Algebra.adjoin Γ(c.U, U₀) (weightedReesAlgebra (K.comap c.φ) d U₀ :
        Set Γ(c.U, U₀)[T;T⁻¹]))))
    (hj₀ : ∀ U₀, IsChartAt (pullback.snd σ c.φ) ((pullback.fst σ c.φ).appTop s) U₀ _ (j₀ U₀)) :
    ∃ ψ' : pullback σ c.φ ⟶ 𝔸(ULift.{u} (Fin c.m); pullback (uVof c) (θ'of c q d)),
      ψ' ≫ muOf c q d hn = pullback.snd σ c.φ ≫ c.ψ ∧
      (∃ j : pullback σ c.φ ⟶ pullback c.ψ (muOf c q d hn), IsOpenImmersion j ∧
        j ≫ pullback.fst c.ψ (muOf c q d hn) = pullback.snd σ c.φ ∧
        j ≫ pullback.snd c.ψ (muOf c q d hn) = ψ') ∧
      (∀ (γ : modelMonoid c.Q q d) (p : c.Q),
        Algebra.GrothendieckAddGroup.of p = (γ : Algebra.GrothendieckAddGroup c.Q × ℤ).1 →
          (pullback.fst σ c.φ).appTop s ^ (γ : Algebra.GrothendieckAddGroup c.Q × ℤ).2.toNat *
              ψ'.appTop (χM' c q d γ) =
            (pullback.snd σ c.φ).appTop (c.ψ.appTop (χM c p)) *
              (pullback.fst σ c.φ).appTop s ^
                (-(γ : Algebra.GrothendieckAddGroup c.Q × ℤ).2).toNat) ∧
      (∀ i : Fin n, (pullback.fst σ c.φ).appTop s *
          ψ'.appTop (AffineSpace.coord (pullback (uVof c) (θ'of c q d)) (parOf c hn i)) =
        (pullback.snd σ c.φ).appTop (c.ψ.appTop
          (AffineSpace.coord (pullback (uVof c) (θAof c)) (parOf c hn i)))) ∧
      ψ'.appTop (χM' c q d (gamma0 c.Q q d)) = (pullback.fst σ c.φ).appTop s := by
  classical
  obtain ⟨J, A, hA, eA, hJe, heA, hcoef, hX⟩ := exists_model_rees (k := k) q hd n
  have hJfun : J = fun e => Ideal.comap
      (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) (AddMonoidAlgebra k c.Q)))).inv.hom
      ((weightedSectionIdeal (modelK₁ k c.Q q d n) d e).ideal
        ⟨⊤, isAffineOpen_top _⟩) := funext hJe
  subst hJfun
  have hchart := fun U₀ => chart_data c K hd hn q hJ U₀
  have hpar : Function.Injective (parOf c hn) := fun i j h =>
    Fin.castLE_injective hn (congrArg ULift.down h)
  obtain ⟨τ, ψ', hψ'μ, hψ'g, hτν, hloc, j, hjo, hjfst, hjsnd⟩ :=
    core_construction (uVof c) (θAof c) (θ'of c q d) _ (hθ_of c q d) (parOf c hn)
      (AddMonoidAlgebra.single (gamma0 c.Q q d) (1 : k)) hpar c.ψ (pullback.snd σ c.φ)
      ((pullback.fst σ c.φ).appTop s) hA eA heA
      (fun U₀ => Algebra.adjoin Γ(c.U, U₀) (weightedReesAlgebra (K.comap c.φ) d U₀ :
        Set Γ(c.U, U₀)[T;T⁻¹])) j₀ hj₀ (fun U₀ => (hchart U₀).1) (fun U₀ => (hchart U₀).2)
  have hψτ : ψ'.appTop.hom.comp (εA (uVof c) (parOf c hn) (θ'of c q d)) = τ := by
    have h : specRing (ψ' ≫ gA (uVof c) (parOf c hn) (θ'of c q d)) =
        specRing (Scheme.toSpecΓ _ ≫ Spec.map (CommRingCat.ofHom τ)) := by rw [hψ'g]
    rw [specRing_comp, specRing_gA, specRing_toSpecΓ] at h
    exact h
  have hτC : ∀ x : AddMonoidAlgebra k (modelMonoid c.Q q d),
      ψ'.appTop (specRing (prA (uVof c) (ULift.{u} (Fin c.m)) (θ'of c q d)) x) =
        τ (MvPolynomial.C x) := by
    intro x
    have h := RingHom.congr_fun hψτ (MvPolynomial.C x)
    simp only [RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C] at h
    exact h
  have hτX : ∀ i : Fin n,
      ψ'.appTop (AffineSpace.coord (pullback (uVof c) (θ'of c q d)) (parOf c hn i)) =
        τ (MvPolynomial.X i) := by
    intro i
    have h := RingHom.congr_fun hψτ (MvPolynomial.X i)
    simp only [RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X] at h
    exact h
  have hform1 : ∀ (γ : modelMonoid c.Q q d) (p : c.Q),
      Algebra.GrothendieckAddGroup.of p = γ.1.1 →
      (pullback.fst σ c.φ).appTop s ^ γ.1.2.toNat *
          τ (MvPolynomial.C (AddMonoidAlgebra.single γ (1 : k))) =
        (pullback.snd σ c.φ).appTop (c.ψ.appTop (εA (uVof c) (parOf c hn) (θAof c)
          (MvPolynomial.C (AddMonoidAlgebra.single p (1 : k))))) *
          (pullback.fst σ c.φ).appTop s ^ (-γ.1.2).toNat := by
    intro γ p hp
    apply eq_of_res_eq (pullback.snd σ c.φ)
    intro U₀
    obtain ⟨p', hp', hmul⟩ := hcoef γ
    have hpp : p' = p := Algebra.GrothendieckAddGroup.of_injective (hp'.trans hp.symm)
    subst hpp
    have hmem : lmap (rho0 (uVof c) (θAof c) (parOf c hn) c.ψ U₀)
        (eA (MvPolynomial.C (AddMonoidAlgebra.single γ (1 : k)))).1 ∈
        Algebra.adjoin Γ(c.U, U₀) (weightedReesAlgebra (K.comap c.φ) d U₀ : Set _) :=
      hA.lmap_mem _ (hchart U₀).1 _ (eA _).2
    refine res_formula1 (hj₀ U₀) _ ⟨_, hmem⟩
      (rho0 (uVof c) (θAof c) (parOf c hn) c.ψ U₀
        (MvPolynomial.C (AddMonoidAlgebra.single p' (1 : k)))) γ.1.2 ?_
      (hloc U₀ _ ⟨_, hmem⟩ rfl)
      (c.ψ.appTop (εA (uVof c) (parOf c hn) (θAof c)
        (MvPolynomial.C (AddMonoidAlgebra.single p' (1 : k))))) rfl
    show lmap _ _ = _
    rw [hmul, lmap_C_mul_T]
  have hτg₀ : τ (MvPolynomial.C (AddMonoidAlgebra.single (gamma0 c.Q q d) (1 : k))) =
      (pullback.fst σ c.φ).appTop s := by
    have h := hform1 (gamma0 c.Q q d) 0 (map_zero _)
    have e4 : ((gamma0 c.Q q d).1.2).toNat = 0 := rfl
    have e5 : (-(gamma0 c.Q q d).1.2).toNat = 1 := rfl
    rw [e4, e5, pow_zero, one_mul, pow_one, ← AddMonoidAlgebra.one_def, map_one, map_one,
      map_one, map_one, one_mul] at h
    exact h
  refine ⟨ψ', hψ'μ, ⟨j, hjo, hjfst, hjsnd⟩, ?_, ?_, ?_⟩
  · intro γ p hp
    have e2 : εA (uVof c) (parOf c hn) (θAof c) (MvPolynomial.C (AddMonoidAlgebra.single p (1 : k)))
        = χM c p := by
      simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
      rfl
    rw [show ψ'.appTop (χM' c q d γ) = τ (MvPolynomial.C (AddMonoidAlgebra.single γ (1 : k)))
      from hτC _, ← e2]
    exact hform1 γ p hp
  · intro i
    have h1 := hτν (MvPolynomial.X i)
    have e1 : ν₀ (σ := Fin n) (AddMonoidAlgebra.mapDomainRingHom k (iota0 c.Q q d))
        (AddMonoidAlgebra.single (gamma0 c.Q q d) (1 : k)) (MvPolynomial.X i) =
        MvPolynomial.X i * MvPolynomial.C (AddMonoidAlgebra.single (gamma0 c.Q q d) (1 : k)) := by
      simp only [ν₀, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
    have e2 : εA (uVof c) (parOf c hn) (θAof c) (MvPolynomial.X i) =
        AffineSpace.coord (pullback (uVof c) (θAof c)) (parOf c hn i) := by
      simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
    rw [e1, map_mul, hτg₀, e2] at h1
    rw [hτX i, ← h1, mul_comm]
  · exact (hτC _).trans hτg₀

end CoreData

end BlowupChart

section

open BlowupChart

set_option maxHeartbeats 2000000 in
/-- **The toroidal chart of the cobordant blow-up.** Let `σ : W' ⟶ W` be the cobordant blow-up of
`W` along `K^{1/d}` with exceptional coordinate `s`, and `c = (V, u, Q, θ, m, φ, ψ)` a toroidal
chart adapted to `(K, d)` with parameters `z_1, …, z_n` and monomials `χ^{q_j}`. Let
`Γ = Γ(Q; q; d)`, `ι₀ : Q →+ Γ` the map `q ↦ (q, 0)`, `M'` the model built with `θ' = ι₀ ∘ θ`
and `μ : M' ⟶ M` the morphism over `V` with `χ^q ↦ χ^{(q,0)}`, `z_i ↦ z'_i χ^{(0,-1)}` (`i < n`)
and `z_i ↦ z_i` (`i ≥ n`). Then there is `ψ' : U' = W' ×_W U ⟶ M'` such that `U'` is an open
subscheme of `U ×_M M'` with `σ_U`, `ψ'` the restrictions of the projections, `ψ'` is étale, the
data `(V, u, Γ, θ', m, φ', ψ')` satisfy the conditions of a toroidal chart of
`(W', (σ⁻¹(D_W) ∪ V(s))_red, f ∘ σ)` at every point of `σ⁻¹(φ(U))`, and
`s^{e⁺} ψ'^* χ^{(q,e)} = σ_U^* χ^q s^{e⁻}`, `s ψ'^* z'_i = σ_U^* z_i` (`i < n`),
`ψ'^* z_i = σ_U^* z_i` (`i ≥ n`). -/
@[mmp "lem_tzn1_cb_blowup_chart"]
public theorem IsCobordantBlowup.exists_toroidalChart {k : Type u} [Field k]
    {B W W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {K : W.IdealSheafData} {d : ℕ} (hd : 0 < d)
    {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]
    (hσ : IsCobordantBlowup (f ≫ sB) K d σ s)
    {w : W} (c : ToroidalChartOverBase sB DB f DW w) (n : ℕ) {r : ℕ} (q : Fin r → c.Q)
    (hJ : ∀ e : ℤ, weightedSectionIdeal (K.comap c.φ) d e =
      weightedSectionIdeal (Scheme.IdealSheafData.ofIdealTop (Ideal.span
        ((fun i : ULift.{u} (Fin c.m) ↦ c.ψ.appTop (AffineSpace.coord _ i) ^ d) ''
            {i | i.down.val < n} ∪
          Set.range fun j ↦ (c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd
            (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
              (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
                fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
                CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
                  Γ(c.V.toScheme, ⊤)))
            (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))).appTop
            ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
              (AddMonoidAlgebra.single (q j) 1))))) d e) :
    ∃ (ι₀ : c.Q →+ modelMonoid c.Q q d)
      (_ : ∀ p : c.Q, (ι₀ p : Algebra.GrothendieckAddGroup c.Q × ℤ) =
        (Algebra.GrothendieckAddGroup.of p, 0)),
      let uV : c.V.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) :=
        c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
            fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)))
      let θA := Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))
      let θA' := Spec.map (CommRingCat.ofHom
        (AddMonoidAlgebra.mapDomainRingHom k (ι₀.comp c.θ)))
      -- the monomial `χ^p` of `M` and the monomial `χ^γ` of `M'`
      let χ := fun p : c.Q ↦ ((𝔸(ULift.{u} (Fin c.m); pullback uV θA) ↘ _) ≫
        pullback.snd uV θA).appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
          (AddMonoidAlgebra.single p 1))
      let χ' := fun γ : modelMonoid c.Q q d ↦ ((𝔸(ULift.{u} (Fin c.m); pullback uV θA') ↘ _) ≫
        pullback.snd uV θA').appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (modelMonoid c.Q q d)))).inv
            (AddMonoidAlgebra.single γ 1))
      ∃ (μ : 𝔸(ULift.{u} (Fin c.m); pullback uV θA') ⟶ 𝔸(ULift.{u} (Fin c.m); pullback uV θA))
        (ψ' : pullback σ c.φ ⟶ 𝔸(ULift.{u} (Fin c.m); pullback uV θA')),
        -- `μ` is the morphism over `V` with `χ^q ↦ χ^{(q,0)}`, `z_i ↦ z'_i χ^{(0,-1)}` (`i < n`)
        -- and `z_i ↦ z_i` (`i ≥ n`)
        (μ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.fst uV θA =
          (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.fst uV θA') ∧
        (μ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd uV θA =
          (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd uV θA' ≫
            Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k ι₀))) ∧
        (∀ γ₀ : modelMonoid c.Q q d,
          (γ₀ : Algebra.GrothendieckAddGroup c.Q × ℤ) = (0, -1) →
          ∀ i : ULift.{u} (Fin c.m), i.down.val < n →
            μ.appTop (AffineSpace.coord (pullback uV θA) i) =
              AffineSpace.coord (pullback uV θA') i * χ' γ₀) ∧
        (∀ i : ULift.{u} (Fin c.m), n ≤ i.down.val →
          μ.appTop (AffineSpace.coord (pullback uV θA) i) =
            AffineSpace.coord (pullback uV θA') i) ∧
        -- `U'` is an open subscheme of `U ×_M M'`, with `σ_U` and `ψ'` the projections
        (∃ j : pullback σ c.φ ⟶ pullback c.ψ μ, IsOpenImmersion j ∧
          j ≫ pullback.fst c.ψ μ = pullback.snd σ c.φ ∧ j ≫ pullback.snd c.ψ μ = ψ') ∧
        -- the conditions of a toroidal chart `(V, u, Γ, θ', m, φ', ψ')`
        (∀ w' ∈ σ.base ⁻¹' Set.range c.φ.base, IsBaseChart sB DB ((σ ≫ f).base w') c.V c.u) ∧
        Function.Injective (Algebra.GrothendieckAddGroup.lift
          ((Algebra.GrothendieckAddGroup.of (M := modelMonoid c.Q q d)).comp
            (ι₀.comp c.θ))) ∧
        (∀ i : ULift.{u} (Fin c.r), ¬ IsAddUnit (ι₀.comp c.θ (Finsupp.single i 1))) ∧
        Etale (pullback.fst σ c.φ) ∧
        σ.base ⁻¹' Set.range c.φ.base ⊆ Set.range (pullback.fst σ c.φ).base ∧
        Set.range (pullback.fst σ c.φ ≫ σ ≫ f).base ⊆ (c.V : Set B) ∧
        Etale ψ' ∧
        ψ' ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.fst uV θA' ≫ c.V.ι =
          pullback.fst σ c.φ ≫ σ ≫ f ∧
        (DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical.comap
            (pullback.fst σ c.φ) =
          ((monoidToricBoundary k (modelMonoid c.Q q d)).comap
            ((𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd uV θA')).comap ψ' ∧
        -- the pullback formulas
        (∀ (γ : modelMonoid c.Q q d) (p : c.Q),
          Algebra.GrothendieckAddGroup.of p = (γ : Algebra.GrothendieckAddGroup c.Q × ℤ).1 →
          (pullback.fst σ c.φ).appTop s ^ (γ : Algebra.GrothendieckAddGroup c.Q × ℤ).2.toNat *
              ψ'.appTop (χ' γ) =
            (pullback.snd σ c.φ).appTop (c.ψ.appTop (χ p)) *
              (pullback.fst σ c.φ).appTop s ^
                (-(γ : Algebra.GrothendieckAddGroup c.Q × ℤ).2).toNat) ∧
        (∀ i : ULift.{u} (Fin c.m), i.down.val < n →
          (pullback.fst σ c.φ).appTop s * ψ'.appTop (AffineSpace.coord (pullback uV θA') i) =
            (pullback.snd σ c.φ).appTop (c.ψ.appTop (AffineSpace.coord (pullback uV θA) i))) ∧
        (∀ i : ULift.{u} (Fin c.m), n ≤ i.down.val →
          ψ'.appTop (AffineSpace.coord (pullback uV θA') i) =
            (pullback.snd σ c.φ).appTop (c.ψ.appTop (AffineSpace.coord (pullback uV θA) i))) := by
  classical
  obtain ⟨hΓtoric, -, hfst⟩ := isToricAddMonoid_modelMonoid c.Q q d
  haveI := hΓtoric
  have hn : min n c.m ≤ c.m := min_le_right _ _
  have hrange : ∀ i : ULift.{u} (Fin c.m), i ∈ Set.range (parOf c hn) ↔ i.down.val < n := by
    intro i
    constructor
    · rintro ⟨a, rfl⟩
      exact lt_of_lt_of_le a.isLt (min_le_left _ _)
    · intro h
      exact ⟨⟨i.down.val, lt_min h i.down.isLt⟩, rfl⟩
  have hset : {i : ULift.{u} (Fin c.m) | i.down.val < n} =
      {i | i.down.val < min n c.m} := by
    ext i
    simp only [Set.mem_setOf_eq, lt_min_iff]
    exact ⟨fun h => ⟨h, i.down.isLt⟩, fun h => h.1⟩
  rw [hset] at hJ
  haveI := c.etale_φ
  have hex := exists_charts (k := k) (B := B) (W := W) (W' := W') (sB := sB) (f := f) (DW := DW)
    (K := K) (d := d) hd (σ := σ) (s := s) hσ c.φ
  obtain ⟨j₀, hj₀⟩ := hex
  obtain ⟨ψ', hψ'μ, ⟨j, hjo, hjfst, hjsnd⟩, hf1, hf2, hγ₀⟩ :=
    core_data c K hd hn q hJ σ s j₀ hj₀
  haveI hfst_et : Etale (pullback.fst σ c.φ) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback σ c.φ).flip c.etale_φ
  haveI hsnd_et : Etale (pullback.snd c.ψ (muOf c q d hn)) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback c.ψ (muOf c q d hn)) c.etale_ψ
  haveI := hjo
  haveI hψ'_et : Etale ψ' := by rw [← hjsnd]; infer_instance
  have hf3 : ∀ i : ULift.{u} (Fin c.m), n ≤ i.down.val →
      ψ'.appTop (AffineSpace.coord (pullback (uVof c) (θ'of c q d)) i) =
        (pullback.snd σ c.φ).appTop (c.ψ.appTop
          (AffineSpace.coord (pullback (uVof c) (θAof c)) i)) := by
    intro i hi
    have hi' : i ∉ Set.range (parOf c hn) := fun h => absurd ((hrange i).1 h) (not_lt.2 hi)
    have h1 := muHom_coord_not_par (uVof c) (θAof c) (θ'of c q d) _ (hθ_of c q d)
      (parOf c hn) (AddMonoidAlgebra.single (gamma0 c.Q q d) (1 : k)) i hi'
    have h2 : (ψ' ≫ muOf c q d hn).appTop
        (AffineSpace.coord (pullback (uVof c) (θAof c)) i) =
        (pullback.snd σ c.φ ≫ c.ψ).appTop
          (AffineSpace.coord (pullback (uVof c) (θAof c)) i) := by rw [hψ'μ]
    rwa [comp_appTop_apply, comp_appTop_apply, h1] at h2
  have hring : ∀ x : AddMonoidAlgebra k c.Q,
      (pullback.snd σ c.φ).appTop (c.ψ.appTop
        (specRing (prA (uVof c) (ULift.{u} (Fin c.m)) (θAof c)) x)) =
      ψ'.appTop (specRing (prA (uVof c) (ULift.{u} (Fin c.m)) (θ'of c q d))
        (AddMonoidAlgebra.mapDomainRingHom k (iota0 c.Q q d) x)) := by
    intro x
    have h : (pullback.snd σ c.φ ≫ c.ψ) ≫ prA (uVof c) (ULift.{u} (Fin c.m)) (θAof c) =
        ψ' ≫ prA (uVof c) (ULift.{u} (Fin c.m)) (θ'of c q d) ≫
          Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k (iota0 c.Q q d))) := by
      rw [← hψ'μ, Category.assoc,
        muHom_prA (uVof c) (θAof c) (θ'of c q d) _ (hθ_of c q d) (parOf c hn)
          (AddMonoidAlgebra.single (gamma0 c.Q q d) (1 : k))]
    have e1 := RingHom.congr_fun (specRing_comp (pullback.snd σ c.φ ≫ c.ψ)
      (prA (uVof c) (ULift.{u} (Fin c.m)) (θAof c))) x
    have e2 := RingHom.congr_fun (specRing_comp ψ' (prA (uVof c) (ULift.{u} (Fin c.m)) (θ'of c q d) ≫
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k (iota0 c.Q q d))))) x
    have e3 := RingHom.congr_fun (specRing_comp_spec
      (prA (uVof c) (ULift.{u} (Fin c.m)) (θ'of c q d))
      (AddMonoidAlgebra.mapDomainRingHom k (iota0 c.Q q d))) x
    calc (pullback.snd σ c.φ).appTop (c.ψ.appTop
          (specRing (prA (uVof c) (ULift.{u} (Fin c.m)) (θAof c)) x))
        = (pullback.snd σ c.φ ≫ c.ψ).appTop
            (specRing (prA (uVof c) (ULift.{u} (Fin c.m)) (θAof c)) x) :=
          (comp_appTop_apply _ _ _).symm
      _ = specRing ((pullback.snd σ c.φ ≫ c.ψ) ≫ prA (uVof c) (ULift.{u} (Fin c.m)) (θAof c)) x :=
          e1.symm
      _ = specRing (ψ' ≫ prA (uVof c) (ULift.{u} (Fin c.m)) (θ'of c q d) ≫
          Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k (iota0 c.Q q d)))) x := by
          rw [h]
      _ = ψ'.appTop (specRing (prA (uVof c) (ULift.{u} (Fin c.m)) (θ'of c q d) ≫
          Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k (iota0 c.Q q d)))) x) :=
          e2
      _ = _ := by rw [e3]; rfl
  have hV : ψ' ≫ (𝔸(ULift.{u} (Fin c.m); pullback (uVof c) (θ'of c q d)) ↘ _) ≫
      pullback.fst (uVof c) (θ'of c q d) ≫ c.V.ι = pullback.fst σ c.φ ≫ σ ≫ f := by
    have hmuf := muHom_fst (uVof c) (θAof c) (θ'of c q d) _ (hθ_of c q d) (parOf c hn)
      (AddMonoidAlgebra.single (gamma0 c.Q q d) (1 : k))
    calc ψ' ≫ (𝔸(ULift.{u} (Fin c.m); pullback (uVof c) (θ'of c q d)) ↘ _) ≫
          pullback.fst (uVof c) (θ'of c q d) ≫ c.V.ι
        = ψ' ≫ ((𝔸(ULift.{u} (Fin c.m); pullback (uVof c) (θ'of c q d)) ↘ _) ≫
            pullback.fst (uVof c) (θ'of c q d)) ≫ c.V.ι := by simp only [Category.assoc]
      _ = ψ' ≫ (muOf c q d hn ≫ (𝔸(ULift.{u} (Fin c.m); pullback (uVof c) (θAof c)) ↘ _) ≫
            pullback.fst (uVof c) (θAof c)) ≫ c.V.ι := by rw [hmuf]
      _ = (ψ' ≫ muOf c q d hn) ≫ (𝔸(ULift.{u} (Fin c.m); pullback (uVof c) (θAof c)) ↘ _) ≫
            pullback.fst (uVof c) (θAof c) ≫ c.V.ι := by simp only [Category.assoc]
      _ = pullback.snd σ c.φ ≫ c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); pullback (uVof c) (θAof c)) ↘ _) ≫
            pullback.fst (uVof c) (θAof c) ≫ c.V.ι := by rw [hψ'μ, Category.assoc]
      _ = pullback.snd σ c.φ ≫ c.φ ≫ f := by rw [c.pr_comp_ψ]
      _ = pullback.fst σ c.φ ≫ σ ≫ f := by
          rw [← Category.assoc, ← pullback.condition, Category.assoc]
  have hbd : (DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical.comap
        (pullback.fst σ c.φ) =
      ((monoidToricBoundary k (modelMonoid c.Q q d)).comap
        ((𝔸(ULift.{u} (Fin c.m); pullback (uVof c) (θ'of c q d)) ↘ _) ≫
          pullback.snd (uVof c) (θ'of c q d))).comap ψ' := by
    haveI hs1 : Smooth (pullback.snd (uVof c) (θ'of c q d)) :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback (uVof c) (θ'of c q d))
        c.isBaseChart.smooth
    haveI : Smooth (ψ' ≫ (𝔸(ULift.{u} (Fin c.m); pullback (uVof c) (θ'of c q d)) ↘ _) ≫
        pullback.snd (uVof c) (θ'of c q d)) := inferInstance
    rw [← Scheme.IdealSheafData.comap_comp]
    refine boundary_ideal_eq (k := k) (pullback.fst σ c.φ) σ DW s _ ?_
    intro y
    have hr1 : ∀ p : c.Q, (ψ' ≫ (𝔸(ULift.{u} (Fin c.m); pullback (uVof c) (θ'of c q d)) ↘ _) ≫
        pullback.snd (uVof c) (θ'of c q d)).appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (modelMonoid c.Q q d)))).inv
            (AddMonoidAlgebra.of' k (modelMonoid c.Q q d) (iota0 c.Q q d p))) =
        (pullback.snd σ c.φ ≫ c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); pullback (uVof c) (θAof c)) ↘ _) ≫
          pullback.snd (uVof c) (θAof c)).appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q p)) := by
      intro p
      have e : AddMonoidAlgebra.mapDomainRingHom k (iota0 c.Q q d)
          (AddMonoidAlgebra.of' k c.Q p) =
          AddMonoidAlgebra.of' k (modelMonoid c.Q q d) (iota0 c.Q q d p) := by
        simp only [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.mapDomainRingHom_apply,
          AddMonoidAlgebra.mapDomain_single]
      have h := hring (AddMonoidAlgebra.of' k c.Q p)
      rw [e] at h
      rw [comp_appTop_apply ψ', comp_appTop_apply (pullback.snd σ c.φ),
        comp_appTop_apply c.ψ]
      exact h.symm
    have hr2 : (ψ' ≫ (𝔸(ULift.{u} (Fin c.m); pullback (uVof c) (θ'of c q d)) ↘ _) ≫
        pullback.snd (uVof c) (θ'of c q d)).appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (modelMonoid c.Q q d)))).inv
            (AddMonoidAlgebra.of' k (modelMonoid c.Q q d) (gamma0 c.Q q d))) =
        (pullback.fst σ c.φ).appTop s := by
      rw [comp_appTop_apply ψ']
      exact hγ₀
    have hr3 : ∀ γ : modelMonoid c.Q q d, ∃ (p : c.Q) (a b : ℕ),
        (pullback.fst σ c.φ).appTop s ^ a *
          (ψ' ≫ (𝔸(ULift.{u} (Fin c.m); pullback (uVof c) (θ'of c q d)) ↘ _) ≫
            pullback.snd (uVof c) (θ'of c q d)).appTop
            ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (modelMonoid c.Q q d)))).inv
              (AddMonoidAlgebra.of' k (modelMonoid c.Q q d) γ)) =
        (pullback.snd σ c.φ ≫ c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); pullback (uVof c) (θAof c)) ↘ _) ≫
          pullback.snd (uVof c) (θAof c)).appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q p)) *
          (pullback.fst σ c.φ).appTop s ^ b := by
      intro γ
      obtain ⟨p, hp⟩ := hfst γ.1 γ.2
      refine ⟨p, γ.1.2.toNat, (-γ.1.2).toNat, ?_⟩
      rw [comp_appTop_apply ψ', comp_appTop_apply (pullback.snd σ c.φ), comp_appTop_apply c.ψ]
      exact hf1 γ p hp
    have hsupp : ∀ y₀ : c.U, c.φ y₀ ∈ DW.support ↔
        (c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); pullback (uVof c) (θAof c)) ↘ _) ≫
          pullback.snd (uVof c) (θAof c)) y₀ ∈ (monoidToricBoundary k c.Q).support := by
      intro y₀
      have h := congrArg (fun I : c.U.IdealSheafData => y₀ ∈ I.support) c.comap_eq
      simp only [Scheme.IdealSheafData.support_comap] at h
      exact Eq.to_iff h
    have hpw := boundary_pointwise (k := k) (Qm := c.Q) (Γm := modelMonoid c.Q q d)
      (pullback.snd σ c.φ ≫ c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); pullback (uVof c) (θAof c)) ↘ _) ≫
        pullback.snd (uVof c) (θAof c))
      (ψ' ≫ (𝔸(ULift.{u} (Fin c.m); pullback (uVof c) (θ'of c q d)) ↘ _) ≫
        pullback.snd (uVof c) (θ'of c q d))
      (iota0 c.Q q d) (gamma0 c.Q q d) ((pullback.fst σ c.φ).appTop s) hr1 hr2 hr3 y
    rw [hpw]
    refine or_congr ?_ Iff.rfl
    have hcond : σ (pullback.fst σ c.φ y) = c.φ (pullback.snd σ c.φ y) := by
      have := congrArg (fun F => F.base y) (pullback.condition (f := σ) (g := c.φ))
      exact this
    rw [hcond]
    exact (hsupp _).symm
  refine ⟨iota0 c.Q q d, fun p => rfl, ?_⟩
  intro uV θA θA' χ χ'
  refine ⟨muOf c q d hn, ψ', ?_, ?_, ?_, ?_, ⟨j, hjo, hjfst, hjsnd⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact muHom_fst (uVof c) (θAof c) (θ'of c q d) _ (hθ_of c q d) (parOf c hn) _
  · simpa only [Category.assoc] using
      muHom_prA (uVof c) (θAof c) (θ'of c q d) _ (hθ_of c q d) (parOf c hn)
        (AddMonoidAlgebra.single (gamma0 c.Q q d) (1 : k))
  · intro γ₀ hγ i hi
    obtain ⟨p, rfl⟩ := (hrange i).2 hi
    have hg : γ₀ = gamma0 c.Q q d := Subtype.ext hγ
    subst hg
    exact muHom_coord_par (uVof c) (θAof c) (θ'of c q d) _ (hθ_of c q d) (parOf c hn) _ p
  · intro i hi
    have hi' : i ∉ Set.range (parOf c hn) := fun h => absurd ((hrange i).1 h) (not_lt.2 hi)
    exact muHom_coord_not_par (uVof c) (θAof c) (θ'of c q d) _ (hθ_of c q d) (parOf c hn) _ i hi'
  · intro w' hw'
    obtain ⟨y, hy⟩ := hw'
    have hmem : (σ ≫ f).base w' ∈ (c.V : Set B) := by
      have : (σ ≫ f).base w' = (c.φ ≫ f).base y := by
        show f.base (σ.base w') = f.base (c.φ.base y)
        rw [← hy]
      rw [this]
      exact c.range_subset ⟨y, rfl⟩
    exact ⟨hmem, c.isBaseChart.smooth, c.isBaseChart.comap_monoidToricBoundary⟩
  · exact lift_iota0_injective c.Q q d c.θ c.injective_gp
  · exact fun i => not_isAddUnit_iota0 c.Q q d hfst _ (c.not_isAddUnit i)
  · exact hfst_et
  · intro w' hw'
    obtain ⟨y, hy⟩ := hw'
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback w' y hy.symm
    exact ⟨z, hz⟩
  · rintro _ ⟨z, rfl⟩
    have : pullback.fst σ c.φ ≫ σ ≫ f = pullback.snd σ c.φ ≫ c.φ ≫ f := by
      rw [← Category.assoc, pullback.condition, Category.assoc]
    rw [this]
    exact c.range_subset ⟨(pullback.snd σ c.φ).base z, rfl⟩
  · exact hψ'_et
  · exact hV
  · exact hbd
  · exact hf1
  · intro i hi
    obtain ⟨p, rfl⟩ := (hrange i).2 hi
    exact hf2 p
  · exact hf3

end

end MMP

end
