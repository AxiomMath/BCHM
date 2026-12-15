module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.Defs
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.RootFunction
public import MMP.AlgebraicGeometry.Singularities.Basic
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.Basic
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.DominatingDivisorCentre
public import MMP.AlgebraicGeometry.DeRham.RationalForms.RegularFormOrder
public import MMP.AlgebraicGeometry.Divisor.PrimeDivisorFiniteImage
public import MMP.AlgebraicGeometry.Normalization.FiniteFieldExtension
public import MMP.AlgebraicGeometry.Geometrically.AlgClosedBaseChange.TopForms
public import MMP.AlgebraicGeometry.Singularities.RelativeCanonical.FormOrders
public import MMP.AlgebraicGeometry.Morphisms.Birational.FunctionFieldBijection
public import MMP.AlgebraicGeometry.MMP.Threefold.DiscrepancyComparison
import all MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.FunctionFieldFinite
import all MMP.AlgebraicGeometry.Divisor.QCartierFiniteDescent
import all MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.Adjunction
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.VerticalMinimumCoeffZero
public import MMP.AlgebraicGeometry.Intersection.ConeOfCurves.SurfaceContractionNullFace
public import MMP.AlgebraicGeometry.Variety.SmoothEmbedding
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibrationDominant
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibrationVariety

/-!
# Orders along divisors dominating the base of a semistable root model

Let `f : (X, B) → Y` be a klt-trivial fibration of normal projective varieties with normalized
data `(b, φ, D)` and form `Ω` (`K_X = div_X(Ω)`), and let `(T, ω_T, α, Σ_T, V, h, ρ, ν)` be a
semistable root model of `f`, with induced fibration `f_T : X_T → T`, `ν_X : X_T → X`, root
cover `π : X̃ → X` and root function `ψ_V = ρ^* ψ`. Let `U_1 ⊆ T` be a non-empty open subset,
`c' ∈ k(X_T)` and `u = (ν^* c') ψ_V`, and assume that the rational top form `u (πρ)^* Ω` is
regular at every point of `V_1 = h⁻¹(U_1)`. For every divisor `(Y_E, g_E, E)` over `X_T` with
`f_T g_E(E)` dense in `T`, put
`a_E = coeff_E div_{Y_E}(g_E^* ν_X^* Ω) + (1/b) ord_E(ν_X^* φ)`. Then `ord_E(c') + ⌈a_E⌉ ≥ 0`.

## Main results

* `Flips.IsSemistableRootModel.valuation_le_exp_ceil`: for a divisor `(Y_E, g_E, E)` over `X_T`
  dominating `T`, `ord_E(c') + ⌈a_E⌉ ≥ 0`.

## Implementation notes

* `V` is regarded as a `k`-scheme through `(ρ ≫ π) ≫ s_X`, the structure morphism over which the
  pull-back `(πρ)^* Ω` (`Mori.pullbackRationalPluriForms`) lives. The form `u (πρ)^* Ω` is given as
  a rational top form `σ ∈ Ω^n_{k(V)/k}` with `σ = u · (πρ)^* Ω` as `1`-canonical forms, and
  *regular at `z`* means that `σ` lies in the image of `Ω^n_{𝒪_{V,z}/k}`, as in
  `Mori.PrimeDivisor.ordForm_topFormsMap_nonneg`; regularity on `V_1` is regularity at every point
  of `V_1`.
* [Ambro2004] asks `U_1 ⊆ T ∖ Supp Σ_T`, so that `V_1` is smooth; regularity is only used at a
  point of `V_1` over the generic point of `T`, through
  `Mori.PrimeDivisor.ordForm_topFormsMap_nonneg`, which does not need smoothness, so this condition
  is not assumed. [Ambro2004] takes `u` and `c'` non-zero; for `c' = 0` the conclusion holds
  trivially, so this is not assumed either.
* A divisor `(Y_E, g_E, E)` over `X_T` is `Flips.ProperDivisorOver` for the structure morphism
  `ν_X ≫ s_X` of `X_T`, and `f_T g_E(E)` is dense in `T` exactly when `f_T g_E` maps the generic
  point of `E` to that of `T`. The coefficient `coeff_E div_{Y_E}(g_E^* ν_X^* Ω)` is
  `Mori.DivisorOver.ordPullback`, and `ord_E` of a rational function is the order of its pull-back
  along `g_E` at the generic point of `E` (`AlgebraicGeometry.Scheme.ord`).
* In Mathlib's multiplicative convention `ord_E(c') + ⌈a_E⌉ ≥ 0` reads `v_E(c') ≤ exp ⌈a_E⌉` for
  the valuation `v_E` of `E` (`Flips.ProperDivisorOver.valuation`), the form in which the module
  `S` of `Flips.IsKltTrivialFibration` is written.
* [Ambro2004] works over `ℂ`; the lemma is stated over an algebraically closed field of
  characteristic zero. The instance arguments are those of `Flips.IsSemistableRootModel` and
  `Flips.rootFunction`, together with the dominance of `ν`, which holds for every semistable root
  model.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2, proof of Lemma ex(4)
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

namespace MMP.Flips

open MMP.Mori

/-- Pulling a form back along `A → K → K'` agrees with pulling it back along `A → B → K'` when
the two composites `A → K'` agree. -/
private theorem topFormsMap_topFormsMap_eq' {k A B K K' : Type*} [CommRing k] [CommRing A]
    [CommRing B] [Field K] [Field K'] [Algebra k A] [Algebra k B] [Algebra k K] [Algebra k K']
    [Algebra A B] [Algebra A K] [Algebra B K'] [Algebra K K'] [IsScalarTower k A B]
    [IsScalarTower k A K] [IsScalarTower k B K'] [IsScalarTower k K K']
    (hφ : ∀ x : A, algebraMap B K' (algebraMap A B x) = algebraMap K K' (algebraMap A K x))
    {n : ℕ} (σ : ⋀[A]^n Ω[A⁄k]) :
    topFormsMap k K K' n (topFormsMap k A K n σ) =
      topFormsMap k B K' n (topFormsMap k A B n σ) := by
  have hΩ : ∀ y : Ω[A⁄k], KaehlerDifferential.map k k K K' (KaehlerDifferential.map k k A K y) =
      KaehlerDifferential.map k k B K' (KaehlerDifferential.map k k A B y) := by
    intro y
    have hy : y ∈ Submodule.span A (Set.range (KaehlerDifferential.D k A)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      simp [hφ]
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
    | smul a x _ hx =>
      have e1 : KaehlerDifferential.map k k A K (a • x) =
          algebraMap A K a • KaehlerDifferential.map k k A K x := by
        rw [map_smul, algebraMap_smul]
      have e2 : KaehlerDifferential.map k k A B (a • x) =
          algebraMap A B a • KaehlerDifferential.map k k A B x := by
        rw [map_smul, algebraMap_smul]
      rw [e1, e2, map_smul, map_smul, hx, ← algebraMap_smul K' (algebraMap A K a),
        ← algebraMap_smul K' (algebraMap A B a), hφ]
  have hs : σ ∈ Submodule.span A (Set.range (exteriorPower.ιMulti A n)) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    simp only [topFormsMap_ιMulti, hΩ]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul a x _ hx =>
    have e1 : topFormsMap k A K n (a • x) = algebraMap A K a • topFormsMap k A K n x := by
      rw [map_smul, algebraMap_smul]
    have e2 : topFormsMap k A B n (a • x) = algebraMap A B a • topFormsMap k A B n x := by
      rw [map_smul, algebraMap_smul]
    rw [e1, e2, map_smul, map_smul, hx, ← algebraMap_smul K' (algebraMap A K a),
      ← algebraMap_smul K' (algebraMap A B a), hφ]

/-- The pull-back of top forms along `K₀ → K₄ → K₃` equals that along `K₀ → K₁ → K₂ → K₃` when the
two composites `K₀ → K₃` agree. -/
private theorem topFormsMap_square {k K₀ K₁ K₂ K₃ K₄ : Type*} [CommRing k] [Field K₀] [Field K₁]
    [Field K₂] [Field K₃] [Field K₄] [Algebra k K₀] [Algebra k K₁] [Algebra k K₂] [Algebra k K₃]
    [Algebra k K₄] [Algebra K₀ K₁] [Algebra K₁ K₂] [Algebra K₂ K₃] [Algebra K₀ K₄]
    [Algebra K₄ K₃] [IsScalarTower k K₀ K₁] [IsScalarTower k K₁ K₂] [IsScalarTower k K₂ K₃]
    [IsScalarTower k K₀ K₄] [IsScalarTower k K₄ K₃]
    (h : ∀ x : K₀, algebraMap K₄ K₃ (algebraMap K₀ K₄ x) =
      algebraMap K₂ K₃ (algebraMap K₁ K₂ (algebraMap K₀ K₁ x))) {n : ℕ} (ω : ⋀[K₀]^n Ω[K₀⁄k]) :
    topFormsMap k K₄ K₃ n (topFormsMap k K₀ K₄ n ω) =
      topFormsMap k K₂ K₃ n (topFormsMap k K₁ K₂ n (topFormsMap k K₀ K₁ n ω)) := by
  letI : Algebra K₀ K₂ := ((algebraMap K₁ K₂).comp (algebraMap K₀ K₁)).toAlgebra
  haveI : IsScalarTower K₀ K₁ K₂ := IsScalarTower.of_algebraMap_eq fun x => rfl
  haveI : IsScalarTower k K₀ K₂ := IsScalarTower.of_algebraMap_eq fun x => by
    change _ = algebraMap K₁ K₂ (algebraMap K₀ K₁ (algebraMap k K₀ x))
    rw [← IsScalarTower.algebraMap_apply k K₀ K₁, ← IsScalarTower.algebraMap_apply k K₁ K₂]
  rw [topFormsMap_topFormsMap_eq' (B := K₂) (fun x => (h x).symm)]
  rw [MMP.Threefold.Mori.Helpers.topFormsMap_comp (A := K₀) (B := K₁) (C := K₂)]

/-- The image of a nonzero top form under a dominant morphism of varieties of the same dimension in
characteristic zero is nonzero. -/
private theorem topFormsMap_ne_zero_of_dim {k : Type u} [Field k] [CharZero k] {X Y : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsIntegral Y] [LocallyOfFiniteType sX] (f : Y ⟶ X)
    [IsDominant f] [LocallyOfFiniteType (f ≫ sX)] {d : ℕ} (hX : topologicalKrullDim X = d)
    (hY : topologicalKrullDim Y = d)
    (ω : letI := functionFieldAlgebra sX; ⋀[X.functionField]^d Ω[X.functionField⁄k])
    (hω : ω ≠ 0) :
    letI := functionFieldAlgebra sX
    letI := functionFieldAlgebra (f ≫ sX)
    letI := functionFieldMapAlgebra f
    haveI := isScalarTower_functionFieldMap sX f
    topFormsMap k X.functionField Y.functionField d ω ≠ 0 := by
  letI := functionFieldAlgebra sX
  letI := functionFieldAlgebra (f ≫ sX)
  letI := functionFieldMapAlgebra f
  haveI := isScalarTower_functionFieldMap sX f
  obtain ⟨g, hg⟩ := exists_isPullbackGenerator_of_topologicalKrullDim_eq sX f hX hY
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hg.1 ▸ Submodule.mem_top (x := ω))
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hω (by rw [← hc, zero_smul])
  rw [← hc, map_smul]
  exact smul_ne_zero hc0 hg.2.2

/-- The pull-back of the `1`-canonical form of a nonzero top form along a dominant morphism of
varieties of the same dimension in characteristic zero. -/
private theorem pullback_toPluriForms_eq {k : Type u} [Field k] [CharZero k] {X Y : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsIntegral Y] [LocallyOfFiniteType sX] (f : Y ⟶ X)
    [IsDominant f] [LocallyOfFiniteType (f ≫ sX)] {d : ℕ} (hX : topologicalKrullDim X = d)
    (hY : topologicalKrullDim Y = d) (ω : RationalTopForms sX d) (hω : ω ≠ 0)
    (σ' : RationalTopForms (f ≫ sX) d)
    (hσ' : letI := functionFieldAlgebra sX
      letI := functionFieldAlgebra (f ≫ sX)
      letI := functionFieldMapAlgebra f
      haveI := isScalarTower_functionFieldMap sX f
      σ' = topFormsMap k X.functionField Y.functionField d ω) :
    pullbackRationalPluriForms sX f (ω.toPluriForms sX) = σ'.toPluriForms (f ≫ sX) :=
  MMP.ProgramBaseChange.pullbackRationalPluriForms_toPluriForms_eq sX f hX hY ω σ' hσ'
    (by rw [hσ']; exact topFormsMap_ne_zero_of_dim f hX hY ω hω)

/-- Every rational `1`-canonical form is the `1`-canonical form of a rational top form. -/
private theorem exists_toPluriForms_eq' {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    {sX : X ⟶ Spec (.of k)} {n : ℕ} (τ : RationalPluriForms sX n 1) :
    ∃ ω : RationalTopForms sX n, ω.toPluriForms sX = τ := by
  letI := functionFieldAlgebra sX
  refine ⟨PiTensorProduct.subsingletonEquiv
      (R := X.functionField) (s := fun _ : Fin 1 => ⋀[X.functionField]^n Ω[X.functionField⁄k])
      0 τ, ?_⟩
  change PiTensorProduct.tprod X.functionField (fun _ : Fin 1 => PiTensorProduct.subsingletonEquiv
      (R := X.functionField) (s := fun _ : Fin 1 => ⋀[X.functionField]^n Ω[X.functionField⁄k])
      0 τ) = τ
  rw [← PiTensorProduct.subsingletonEquiv_symm_apply' (i₀ := (0 : Fin 1))]
  exact LinearEquiv.symm_apply_apply _ _

/-- `toPluriForms` is injective. -/
private theorem toPluriForms_injective' {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ Spec (.of k)) {n : ℕ} {σ σ' : RationalTopForms sX n}
    (h : σ.toPluriForms sX = σ'.toPluriForms sX) : σ = σ' := by
  letI := functionFieldAlgebra sX
  have := congrArg (PiTensorProduct.subsingletonEquiv
      (R := X.functionField) (s := fun _ : Fin 1 => ⋀[X.functionField]^n Ω[X.functionField⁄k])
      0) h
  change PiTensorProduct.subsingletonEquiv (R := X.functionField)
    (s := fun _ : Fin 1 => ⋀[X.functionField]^n Ω[X.functionField⁄k]) 0
      (PiTensorProduct.tprod X.functionField (fun _ : Fin 1 =>
        (σ : ⋀[X.functionField]^n Ω[X.functionField⁄k]))) =
    PiTensorProduct.subsingletonEquiv (R := X.functionField)
    (s := fun _ : Fin 1 => ⋀[X.functionField]^n Ω[X.functionField⁄k]) 0
      (PiTensorProduct.tprod X.functionField (fun _ : Fin 1 =>
        (σ' : ⋀[X.functionField]^n Ω[X.functionField⁄k]))) at this
  exact (PiTensorProduct.subsingletonEquiv_apply_tprod (R := X.functionField)
    (s := fun _ : Fin 1 => ⋀[X.functionField]^n Ω[X.functionField⁄k]) (0 : Fin 1)
    (fun _ => (σ : ⋀[X.functionField]^n Ω[X.functionField⁄k]))).symm.trans
    (this.trans (PiTensorProduct.subsingletonEquiv_apply_tprod (R := X.functionField)
    (s := fun _ : Fin 1 => ⋀[X.functionField]^n Ω[X.functionField⁄k]) (0 : Fin 1)
    (fun _ => (σ' : ⋀[X.functionField]^n Ω[X.functionField⁄k]))))

/-- `toPluriForms` is compatible with scalar multiplication. -/
private theorem toPluriForms_smul' {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ Spec (.of k)) {n : ℕ} (a : X.functionField) (σ : RationalTopForms sX n) :
    (a • σ).toPluriForms sX = a • σ.toPluriForms sX := by
  letI := functionFieldAlgebra sX
  have e := tprod_const_smul (n := 1) a (σ : ⋀[X.functionField]^n Ω[X.functionField⁄k])
  rw [pow_one] at e
  exact e

/-- The `1`-canonical form of a nonzero top form is nonzero. -/
private theorem toPluriForms_ne_zero'' {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ Spec (.of k)) {n : ℕ} {σ : RationalTopForms sX n} (hσ : σ ≠ 0) :
    σ.toPluriForms sX ≠ 0 := by
  intro h
  have h0 : (0 : RationalTopForms sX n).toPluriForms sX = 0 := by
    letI := functionFieldAlgebra sX
    change PiTensorProduct.tprod X.functionField (fun _ : Fin 1 =>
      (0 : ⋀[X.functionField]^n Ω[X.functionField⁄k])) = 0
    exact MultilinearMap.map_coord_zero _ (0 : Fin 1) rfl
  exact hσ (toPluriForms_injective' sX (h.trans h0.symm))

/-- **The image of `u (πρ)^* Ω` on a finite cover.** Let `ν : V ⟶ X_T`, `g : Z ⟶ X_T` and
`q : W ⟶ Z`, with a field map `k(V) → k(W)` compatible with `ν^*` and `q^* g^*`. If
`σ` is a top form with `σ = u · p^* Ω` for `p = ν ν_X`, then the image of `σ` in `Ω^n_{k(W)/k}` is
`u · q^* g^* ν_X^* Ω`, and the latter is nonzero. -/
private theorem form_identity {k : Type u} [Field k] [CharZero k]
    {X XT Z W V : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    [IsIntegral X] [IsIntegral XT] [IsIntegral Z] [IsIntegral W] [IsIntegral V]
    [LocallyOfFiniteType sX]
    (νX : XT ⟶ X) [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)]
    (g : Z ⟶ XT) [IsDominant g] [LocallyOfFiniteType (g ≫ νX ≫ sX)]
    (q : W ⟶ Z) [IsDominant q] [LocallyOfFiniteType (q ≫ g ≫ νX ≫ sX)]
    (ν : V ⟶ XT) [IsDominant ν] (p : V ⟶ X) [IsDominant p] [LocallyOfFiniteType (p ≫ sX)]
    (hp : ν ≫ νX = p) [Algebra V.functionField W.functionField]
    (hq : ∀ c : XT.functionField, functionFieldMap q (functionFieldMap g c) =
      algebraMap V.functionField W.functionField (functionFieldMap ν c))
    (hk : letI := functionFieldAlgebra (p ≫ sX)
      letI := functionFieldAlgebra (q ≫ g ≫ νX ≫ sX)
      IsScalarTower k V.functionField W.functionField)
    {n : ℕ} (hdX : topologicalKrullDim X = n) (hdXT : topologicalKrullDim XT = n)
    (hdZ : topologicalKrullDim Z = n) (hdW : topologicalKrullDim W = n)
    (hdV : topologicalKrullDim V = n)
    (Ω : RationalPluriForms sX n 1) (hΩ : Ω ≠ 0) (σ : RationalTopForms (p ≫ sX) n)
    (u : V.functionField)
    (hσ : σ.toPluriForms _ = u • pullbackRationalPluriForms sX p Ω) :
    (letI := functionFieldAlgebra (p ≫ sX)
     letI := functionFieldAlgebra (q ≫ g ≫ νX ≫ sX)
     haveI := hk
     RationalTopForms.toPluriForms (q ≫ g ≫ νX ≫ sX)
        (topFormsMap k V.functionField W.functionField n σ) =
      algebraMap V.functionField W.functionField u •
        pullbackRationalPluriForms (g ≫ νX ≫ sX) q
          (pullbackRationalPluriForms (νX ≫ sX) g (pullbackRationalPluriForms sX νX Ω))) ∧
    pullbackRationalPluriForms (g ≫ νX ≫ sX) q
          (pullbackRationalPluriForms (νX ≫ sX) g (pullbackRationalPluriForms sX νX Ω)) ≠ 0 ∧
    pullbackRationalPluriForms (νX ≫ sX) g (pullbackRationalPluriForms sX νX Ω) ≠ 0 := by
  classical
  letI := functionFieldAlgebra sX
  letI := functionFieldAlgebra (νX ≫ sX)
  letI := functionFieldAlgebra (g ≫ νX ≫ sX)
  letI := functionFieldAlgebra (q ≫ g ≫ νX ≫ sX)
  letI := functionFieldAlgebra (p ≫ sX)
  letI := functionFieldMapAlgebra νX
  letI := functionFieldMapAlgebra g
  letI := functionFieldMapAlgebra q
  letI := functionFieldMapAlgebra p
  haveI := isScalarTower_functionFieldMap sX νX
  haveI := isScalarTower_functionFieldMap (νX ≫ sX) g
  haveI := isScalarTower_functionFieldMap (g ≫ νX ≫ sX) q
  haveI := isScalarTower_functionFieldMap sX p
  haveI := hk
  obtain ⟨ω₀, hω₀⟩ := exists_toPluriForms_eq' Ω
  have hω₀0 : ω₀ ≠ 0 := by
    intro h
    apply hΩ
    rw [← hω₀, h]
    change PiTensorProduct.tprod X.functionField (fun _ : Fin 1 =>
      (0 : ⋀[X.functionField]^n Ω[X.functionField⁄k])) = 0
    exact MultilinearMap.map_coord_zero _ (0 : Fin 1) rfl
  let θ₁ : RationalTopForms (νX ≫ sX) n := topFormsMap k X.functionField XT.functionField n ω₀
  let θ₂ : RationalTopForms (g ≫ νX ≫ sX) n := topFormsMap k XT.functionField Z.functionField n θ₁
  let θ₃ : RationalTopForms (q ≫ g ≫ νX ≫ sX) n :=
    topFormsMap k Z.functionField W.functionField n θ₂
  let θp : RationalTopForms (p ≫ sX) n := topFormsMap k X.functionField V.functionField n ω₀
  have n1 : θ₁ ≠ 0 := topFormsMap_ne_zero_of_dim νX hdX hdXT ω₀ hω₀0
  have n2 : θ₂ ≠ 0 := topFormsMap_ne_zero_of_dim g hdXT hdZ θ₁ n1
  have n3 : θ₃ ≠ 0 := topFormsMap_ne_zero_of_dim q hdZ hdW θ₂ n2
  have h1 : pullbackRationalPluriForms sX νX Ω = θ₁.toPluriForms (νX ≫ sX) := by
    rw [← hω₀]; exact pullback_toPluriForms_eq νX hdX hdXT ω₀ hω₀0 θ₁ rfl
  have h2 : pullbackRationalPluriForms (νX ≫ sX) g (θ₁.toPluriForms (νX ≫ sX)) =
      θ₂.toPluriForms (g ≫ νX ≫ sX) := pullback_toPluriForms_eq g hdXT hdZ θ₁ n1 θ₂ rfl
  have h3 : pullbackRationalPluriForms (g ≫ νX ≫ sX) q (θ₂.toPluriForms (g ≫ νX ≫ sX)) =
      θ₃.toPluriForms (q ≫ g ≫ νX ≫ sX) := pullback_toPluriForms_eq q hdZ hdW θ₂ n2 θ₃ rfl
  have hτ : pullbackRationalPluriForms (g ≫ νX ≫ sX) q
      (pullbackRationalPluriForms (νX ≫ sX) g (pullbackRationalPluriForms sX νX Ω)) =
      θ₃.toPluriForms (q ≫ g ≫ νX ≫ sX) := by rw [h1, h2, h3]
  have hP : pullbackRationalPluriForms sX p Ω = θp.toPluriForms (p ≫ sX) := by
    rw [← hω₀]; exact pullback_toPluriForms_eq p hdX hdV ω₀ hω₀0 θp rfl
  have hσu : σ = u • θp := by
    apply toPluriForms_injective' (p ≫ sX)
    rw [hσ, hP, toPluriForms_smul']
  have hsq : topFormsMap k V.functionField W.functionField n θp = θ₃ := by
    refine topFormsMap_square (K₁ := XT.functionField) (K₂ := Z.functionField) ?_ ω₀
    intro x
    have e1 : algebraMap X.functionField V.functionField x =
        functionFieldMap ν (functionFieldMap νX x) := by
      change functionFieldMap p x = _
      rw [Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_congr hp.symm,
        Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply]
    rw [e1, ← hq]
    rfl
  refine ⟨?_, by rw [hτ]; exact toPluriForms_ne_zero'' _ n3,
    by rw [h1, h2]; exact toPluriForms_ne_zero'' _ n2⟩
  have hmap : ∀ (a : V.functionField) (x : ⋀[V.functionField]^n Ω[V.functionField⁄k]),
      topFormsMap k V.functionField W.functionField n (a • x) =
        algebraMap V.functionField W.functionField a •
          topFormsMap k V.functionField W.functionField n x := fun a x => by
    rw [map_smul, algebraMap_smul]
  have e := (hmap u θp).trans
    (congrArg (fun y => algebraMap V.functionField W.functionField u • y) hsq)
  rw [hτ, hσu]
  exact (congrArg (RationalTopForms.toPluriForms (q ≫ g ≫ νX ≫ sX)) e).trans
    (toPluriForms_smul' _ _ θ₃)

/-- The image in the function field of a section over an open set containing the generic point is
its germ at the generic point. -/
private theorem germToFunctionField_eq_germ {Z : Scheme.{u}} [IsIntegral Z] {U : Z.Opens}
    [Nonempty U] (hU : genericPoint Z ∈ U) (s : Γ(Z, U)) :
    Z.germToFunctionField U s = Z.presheaf.germ U (genericPoint Z) hU s := by
  rw [← Scheme.algebraMap_germ_eq_germToFunctionField (X := Z) (U := U) (x := genericPoint Z) hU s]

/-- Every element of the function field of an integral scheme is the germ of a section over some
non-empty open set. -/
private theorem exists_germToFunctionField_eq {Z : Scheme.{u}} [IsIntegral Z] (z : Z.functionField) :
    ∃ (U : Z.Opens) (_ : Nonempty U) (hU : genericPoint Z ∈ U) (s : Γ(Z, U)),
      Z.germToFunctionField U s = z := by
  obtain ⟨U, hU, s, hs⟩ := TopCat.Presheaf.germ_exist Z.presheaf z
  haveI : Nonempty U := ⟨⟨genericPoint Z, hU⟩⟩
  refine ⟨U, this, hU, s, ?_⟩
  rw [germToFunctionField_eq_germ hU s]
  exact hs

/-- The normalization of a variety `Z` in a finite extension `L` of its function field is a finite
surjective morphism from a normal variety, with `k(Y') ≅ L` compatible with `k(Z) ⊆ L`. -/
private theorem exists_normalization {k : Type u} [Field k] {Z : Scheme.{u}} [IsIntegral Z]
    (sZ : Z ⟶ Spec (.of k)) [AlgebraicGeometry.IsVariety k sZ] (L : Type u) [Field L]
    [Algebra Z.functionField L] [FiniteDimensional Z.functionField L] :
    ∃ (Y' : Scheme.{u}) (q : Y' ⟶ Z) (hv : AlgebraicGeometry.IsVariety k (q ≫ sZ)),
      IsNormal Y' ∧ IsFinite q ∧ Function.Surjective q ∧
        haveI := hv.toIsIntegral
        ∃ (_ : IsDominant q) (ι : Y'.functionField ≃+* L),
          ∀ z : Z.functionField, ι (functionFieldMap q z) = algebraMap Z.functionField L z := by
  obtain ⟨hfin, hsurj, hnorm, ι, hι⟩ := MMP.Scheme.isFinite_surjective_isNormal_fromNormalizationIn
    sZ L
  have hv := hι.isVariety_source
  haveI := hv.toIsIntegral
  haveI := hι.isDominant
  refine ⟨_, MMP.Scheme.fromNormalizationIn Z L, hι.comp_eq ▸ hv, hnorm, hfin, hsurj, hι.isDominant,
    ι, fun z => ?_⟩
  obtain ⟨U, hne, hU, s, rfl⟩ := exists_germToFunctionField_eq z
  have hη : MMP.Scheme.fromNormalizationIn Z L (genericPoint _) ∈ U := by
    rw [apply_genericPoint_eq_genericPoint]; exact hU
  have hη' : genericPoint _ ∈ (MMP.Scheme.fromNormalizationIn Z L) ⁻¹ᵁ U := hη
  haveI : Nonempty ((MMP.Scheme.fromNormalizationIn Z L) ⁻¹ᵁ U) := ⟨⟨_, hη'⟩⟩
  rw [AlgebraicGeometry.functionFieldMap_germToFunctionField_app,
    germToFunctionField_eq_germ hη', germToFunctionField_eq_germ hU]
  exact hι.map_germ U hU hη' s

/-- The extension of function fields of a dominant morphism `p : V ⟶ X` of `k`-schemes sends
a constant of `k(X)` to the same constant of `k(V)`, for any structure morphism `sV = p ≫ sX`. -/
private theorem algebraMap_eq_functionFieldMap {k : Type u} [Field k] {X V : Scheme.{u}}
    [IsIntegral X] [IsIntegral V] (sX : X ⟶ Spec (.of k)) (p : V ⟶ X) [IsDominant p]
    (sV : V ⟶ Spec (.of k)) (hs : sV = p ≫ sX) (x : k) :
    (letI := functionFieldAlgebra sV; algebraMap k V.functionField x) =
      functionFieldMap p (letI := functionFieldAlgebra sX; algebraMap k X.functionField x) := by
  subst hs
  letI := functionFieldAlgebra sX
  letI := functionFieldAlgebra (p ≫ sX)
  letI := functionFieldMapAlgebra p
  haveI := isScalarTower_functionFieldMap sX p
  exact IsScalarTower.algebraMap_apply k X.functionField V.functionField x

/-- If `q` maps the support of `E'` onto that of `E`, it maps generic point to generic point. -/
private theorem apply_genericPoint_eq_of_image {Y' Z : Scheme.{u}} (q : Y' ⟶ Z)
    (E' : Mori.PrimeDivisor Y') (E : Mori.PrimeDivisor Z) (h : q '' E'.support = E.support) :
    q E'.genericPoint = E.genericPoint := by
  have hs1 : (E'.support : Set Y') = closure {E'.genericPoint} :=
    AlgebraicGeometry.PrimeDivisor.support_eq_closure E'
  have hs2 : (E.support : Set Z) = closure {E.genericPoint} :=
    AlgebraicGeometry.PrimeDivisor.support_eq_closure E
  have h1 : q E'.genericPoint ∈ (E.support : Set Z) := by
    rw [← h]
    exact ⟨_, by rw [hs1]; exact subset_closure rfl, rfl⟩
  have h2 : E.genericPoint ∈ q '' (E'.support : Set Y') := by
    rw [h, hs2]; exact subset_closure rfl
  obtain ⟨y, hy, hy2⟩ := h2
  rw [hs1] at hy
  have h3 : q E'.genericPoint ⤳ q y :=
    (specializes_iff_mem_closure.2 hy).map q.continuous
  rw [hy2] at h3
  rw [hs2] at h1
  exact ((specializes_iff_mem_closure.2 h1).antisymm h3).eq.symm

/-- Along a prime divisor of an integral normal scheme there is a rational function of order
one. -/
private theorem exists_ord_eq_one'' {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNormal Y] (P : Mori.PrimeDivisor Y) :
    ∃ f : Y.functionField, f ≠ 0 ∧ Y.ord f P.genericPoint = 1 := by
  have := P.isDiscreteValuationRing_localRing
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible P.localRing
  have hne : algebraMap P.localRing Y.functionField ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hϖ.ne_zero
  refine ⟨_, hne, ?_⟩
  rw [Scheme.ord_eq_iff P.coheight_genericPoint hne]
  exact Ring.ordFrac_irreducible (R := Y.presheaf.stalk P.genericPoint) hϖ

/-- The order of a power. -/
private theorem ord_pow'' {Z : Scheme.{u}} [IsIntegral Z] [IsLocallyNoetherian Z] (z : Z)
    {f : Z.functionField} (hf : f ≠ 0) (m : ℕ) : Z.ord (f ^ m) z = m * Z.ord f z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Scheme.ord_mul (pow_ne_zero _ hf) hf, ih]
    push_cast
    ring

/-- The final inequality: `e (A + G + B/b) + e - 1 ≥ 0` gives `-A ≤ ⌈G + B/b⌉`. -/
private theorem arith_final {e : ℤ} {b : ℕ} (he : 1 ≤ e) (hb : 0 < b) {A G B Bw : ℤ}
    (hBw : (b : ℤ) * Bw = e * B) (h : 0 ≤ e * A + Bw + (e * G + e - 1)) :
    -A ≤ ⌈(G : ℝ) + (b : ℝ)⁻¹ * (B : ℝ)⌉ := by
  rw [Int.le_ceil_iff]
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have he' : (1 : ℝ) ≤ e := by exact_mod_cast he
  have hBw' : (b : ℝ) * Bw = e * B := by exact_mod_cast hBw
  have h' : (0 : ℝ) ≤ e * A + Bw + (e * G + e - 1) := by exact_mod_cast h
  have key : (e : ℝ) * ((G : ℝ) + (b : ℝ)⁻¹ * (B : ℝ) + A + 1) = e * A + Bw + (e * G + e) := by
    have : (e : ℝ) * ((b : ℝ)⁻¹ * (B : ℝ)) = Bw := by
      field_simp
      linarith
    linear_combination this
  push_cast
  by_contra hcon
  rw [not_lt] at hcon
  have h1 : (G : ℝ) + (b : ℝ)⁻¹ * (B : ℝ) + A + 1 ≤ 0 := by linarith
  have h2 : (e : ℝ) * ((G : ℝ) + (b : ℝ)⁻¹ * (B : ℝ) + A + 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) h1
  linarith

/-- **The order bound, abstractly.** Let `ν : V ⟶ X_T` and `g : Z ⟶ X_T` be dominant, `q : W ⟶ Z`
finite and surjective with `W` and `Z` normal varieties, and `k(V) → k(W)` compatible with `ν^*`
and `q^* g^*`. Let `E' ⊆ W` be a prime divisor over `E ⊆ Z` and `z ∈ V` with `𝒪_{V,z} ⊆ 𝒪_{W,E'}`.
If `σ = u (ν ν_X)^* Ω` is regular at `z`, `u = (ν^* c') ψ` and `ψ^b = (ν ν_X)^* φ`, then
`ord_E(c') + ⌈a_E⌉ ≥ 0`. -/
private theorem order_bound_core {k : Type u} [Field k] [CharZero k]
    {X XT Z W V : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    [IsIntegral X] [IsIntegral XT] [IsIntegral Z] [IsIntegral W] [IsIntegral V]
    [IsLocallyNoetherian Z] [IsNormal Z] [IsLocallyNoetherian W] [IsNormal W]
    [LocallyOfFiniteType sX]
    (νX : XT ⟶ X) [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)]
    (g : Z ⟶ XT) [IsDominant g] [LocallyOfFiniteType (g ≫ νX ≫ sX)]
    (q : W ⟶ Z) [IsDominant q] [IsFinite q] [Surjective q]
    [LocallyOfFiniteType (q ≫ g ≫ νX ≫ sX)]
    (hZ : IsNormalVariety k (g ≫ νX ≫ sX)) (hW : IsNormalVariety k (q ≫ g ≫ νX ≫ sX))
    (ν : V ⟶ XT) [IsDominant ν] (p : V ⟶ X) [IsDominant p] [LocallyOfFiniteType (p ≫ sX)]
    (hp : ν ≫ νX = p) [Algebra V.functionField W.functionField]
    (hq : ∀ c : XT.functionField, functionFieldMap q (functionFieldMap g c) =
      algebraMap V.functionField W.functionField (functionFieldMap ν c))
    {n : ℕ} (hdX : topologicalKrullDim X = n) (hdXT : topologicalKrullDim XT = n)
    (hdZ : topologicalKrullDim Z = n) (hdW : topologicalKrullDim W = n)
    (hdV : topologicalKrullDim V = n)
    (Ω : RationalPluriForms sX n 1) (hΩ : Ω ≠ 0) (σ : RationalTopForms (p ≫ sX) n)
    (u : V.functionField)
    (hσ : σ.toPluriForms _ = u • pullbackRationalPluriForms sX p Ω)
    {z : V} (E : Mori.PrimeDivisor Z) (E' : Mori.PrimeDivisor W) (hE' : q '' E'.support = E.support)
    (hzE : ∀ a : V.presheaf.stalk z, algebraMap V.functionField W.functionField
      (algebraMap (V.presheaf.stalk z) V.functionField a) ∈
        Set.range (algebraMap E'.localRing W.functionField))
    (hα : letI := stalkAlgebra (p ≫ sX) z
      letI := functionFieldAlgebra (p ≫ sX)
      haveI := isScalarTower_stalk_functionField (p ≫ sX) z
      σ ∈ Set.range (topFormsMap k (V.presheaf.stalk z) V.functionField n))
    {c' : XT.functionField} (hc' : c' ≠ 0) {ψ : V.functionField} (hψ0 : ψ ≠ 0)
    (hu : u = functionFieldMap ν c' * ψ) {b : ℕ} (hb : 0 < b) {φ : X.functionField}
    (hψ : ψ ^ b = functionFieldMap p φ) :
    -Z.ord (functionFieldMap g c') E.genericPoint ≤
      ⌈((E.ordForm (pullbackRationalPluriForms (νX ≫ sX) g
          (pullbackRationalPluriForms sX νX Ω)) : ℤ) : ℝ) +
        (b : ℝ)⁻¹ * (Z.ord (functionFieldMap g (functionFieldMap νX φ)) E.genericPoint : ℝ)⌉ := by
  classical
  have hsV : p ≫ sX = ν ≫ νX ≫ sX := by rw [← hp, Category.assoc]
  letI := functionFieldAlgebra (p ≫ sX)
  letI := functionFieldAlgebra (q ≫ g ≫ νX ≫ sX)
  have hk : IsScalarTower k V.functionField W.functionField := by
    refine IsScalarTower.of_algebraMap_eq fun c => ?_
    have e1 := algebraMap_eq_functionFieldMap (νX ≫ sX) ν (p ≫ sX) hsV c
    have e2 := algebraMap_eq_functionFieldMap (g ≫ νX ≫ sX) q (q ≫ g ≫ νX ≫ sX) rfl c
    have e3 := algebraMap_eq_functionFieldMap (νX ≫ sX) g (g ≫ νX ≫ sX) rfl c
    rw [e2, e3, e1]
    exact hq _
  obtain ⟨hid, hτ2, hτ1⟩ := form_identity νX g q ν p hp hq hk hdX hdXT hdZ hdW hdV Ω hΩ σ u hσ
  set τ₁ := pullbackRationalPluriForms (νX ≫ sX) g (pullbackRationalPluriForms sX νX Ω) with hτ₁
  set τ₂ := pullbackRationalPluriForms (g ≫ νX ≫ sX) q τ₁ with hτ₂
  have hid' : RationalTopForms.toPluriForms (q ≫ g ≫ νX ≫ sX)
      (topFormsMap k V.functionField W.functionField n σ) =
        algebraMap V.functionField W.functionField u • τ₂ := hid
  have hnn : 0 ≤ E'.ordForm (RationalTopForms.toPluriForms (q ≫ g ≫ νX ≫ sX)
      (topFormsMap k V.functionField W.functionField n σ)) :=
    PrimeDivisor.ordForm_topFormsMap_nonneg (k := k) (p ≫ sX) (q ≫ g ≫ νX ≫ sX) hk E' hzE σ hα
  rw [hid'] at hnn
  have hd : (Algebra.trdeg k W.functionField).toNat = n :=
    toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := q ≫ g ≫ νX ≫ sX) hdW
  have hu0 : u ≠ 0 := by
    rw [hu]; exact mul_ne_zero ((_root_.map_ne_zero _).mpr hc') hψ0
  have hcu : algebraMap V.functionField W.functionField u ≠ 0 := (_root_.map_ne_zero _).mpr hu0
  rw [PrimeDivisor.ordForm_smul E' hd hcu hτ2] at hnn
  obtain ⟨t, ht0, ht⟩ := exists_ord_eq_one'' E
  have hEE' := apply_genericPoint_eq_of_image q E' E hE'
  have htame := ordForm_pullbackRationalPluriForms_of_finite (g ≫ νX ≫ sX) q hZ hW hdZ hdW E E'
    hEE' ht hτ1
  have he : 1 ≤ W.ord (functionFieldMap q t) E'.genericPoint :=
    one_le_ord_functionFieldMap q E E' hEE' ht
  have hA : W.ord (algebraMap V.functionField W.functionField (functionFieldMap ν c'))
      E'.genericPoint = W.ord (functionFieldMap q t) E'.genericPoint *
        Z.ord (functionFieldMap g c') E.genericPoint := by
    rw [← hq]
    exact ord_functionFieldMap_eq_mul q E E' hEE' ht ((_root_.map_ne_zero _).mpr hc')
  have hφ0 : φ ≠ 0 := by
    intro h0
    apply hψ0
    have : ψ ^ b = 0 := by rw [hψ, h0, map_zero]
    exact (pow_eq_zero_iff hb.ne').mp this
  have hB : (b : ℤ) * W.ord (algebraMap V.functionField W.functionField ψ) E'.genericPoint =
      W.ord (functionFieldMap q t) E'.genericPoint *
        Z.ord (functionFieldMap g (functionFieldMap νX φ)) E.genericPoint := by
    have h1 : algebraMap V.functionField W.functionField (ψ ^ b) =
        functionFieldMap q (functionFieldMap g (functionFieldMap νX φ)) := by
      rw [hψ, Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_congr hp.symm,
        Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply, hq]
    have hψ'0 : algebraMap V.functionField W.functionField ψ ≠ 0 :=
      (_root_.map_ne_zero _).mpr hψ0
    rw [← ord_pow'' _ hψ'0, ← map_pow, h1]
    exact ord_functionFieldMap_eq_mul q E E' hEE' ht
      ((_root_.map_ne_zero _).mpr ((_root_.map_ne_zero _).mpr hφ0))
  have hord : W.ord (algebraMap V.functionField W.functionField u) E'.genericPoint =
      W.ord (functionFieldMap q t) E'.genericPoint * Z.ord (functionFieldMap g c') E.genericPoint +
        W.ord (algebraMap V.functionField W.functionField ψ) E'.genericPoint := by
    rw [hu, map_mul, Scheme.ord_mul ((_root_.map_ne_zero _).mpr ((_root_.map_ne_zero _).mpr hc'))
      ((_root_.map_ne_zero _).mpr hψ0), hA]
  rw [hord, htame] at hnn
  exact arith_final he hb hB (by linarith)

/-- The root function is nonzero and its `b`-th power is the pull-back of `φ`. -/
private theorem rootFunction_facts {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    {sX : X ⟶ Spec (.of k)} [AlgebraicGeometry.IsVariety k sX] {b : ℕ}
    {φ : (RationalFunctions X)ˣ}
    [Fact (Irreducible (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ)))]
    [IsIntegral (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization]
    {V : Scheme.{u}} [IsIntegral V]
    (ρ : V ⟶ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization) [IsDominant ρ]
    [IsDominant (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization)] :
    rationalFunctionsEquivFunctionField V (rootFunction b φ ρ : RationalFunctions V) ≠ 0 ∧
      (rationalFunctionsEquivFunctionField V
        (rootFunction b φ ρ : RationalFunctions V)) ^ b =
      functionFieldMap (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization)
        (rationalFunctionsEquivFunctionField X φ) := by
  haveI hπd : IsDominant (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization := isDominant_of_comp_right ρ _
  refine ⟨((Units.isUnit (rootFunction b φ ρ)).map
    (rationalFunctionsEquivFunctionField V)).ne_zero, ?_⟩
  exact (rootFunction_pow_eq sX b φ ρ).trans
    (Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply ρ _ _).symm

/-- **Orders along divisors dominating the base.** Let `(T, ω_T, α, Σ_T, V, h, ρ, ν)` be a
semistable root model of a klt-trivial fibration `f : (X, B) → Y` with normalized data
`(b, φ, D)`, `U_1 ⊆ T` a non-empty open subset, `c' ∈ k(X_T)` and `u = (ν^* c') ψ_V`, such that
the rational top form `σ = u (πρ)^* Ω` is regular at every point of `h⁻¹(U_1)`. Then for every
divisor `(Y_E, g_E, E)` over `X_T` with `f_T g_E(E)` dense in `T`, with
`a_E = coeff_E div_{Y_E}(g_E^* ν_X^* Ω) + (1/b) ord_E(ν_X^* φ)`, one has
`ord_E(c') + ⌈a_E⌉ ≥ 0`, i.e. `v_E(c') ≤ exp ⌈a_E⌉`. -/
@[mmp "lem_msp_eigen_rank_one_order_bound"]
public theorem IsSemistableRootModel.valuation_le_exp_ceil
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX]
    {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : X ⟶ Y} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : QDivisor X}
    {b : ℕ} {φ : (RationalFunctions X)ˣ} {D : QDivisor Y}
    (hf : IsKltTrivialFibration sX sY f n Ω B b φ D) (hφ : IsNormalizedData f b φ)
    (hX : AlgebraicGeometry.IsProjectiveVariety k sX)
    (hY : AlgebraicGeometry.IsProjectiveVariety k sY)
    [Fact (Irreducible (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ)))]
    [IsIntegral (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization]
    {T : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T]
    {sT : T ⟶ Spec (.of k)} [LocallyOfFiniteType sT] {nT : ℕ} {ωT : RationalPluriForms sT nT 1}
    {α : T ⟶ Y} {SigmaT : Divisor T}
    {V : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    {gV : rootsOfUnity b k → (V ≅ V)} {h : V ⟶ T} [IsDominant h]
    {ρ : V ⟶ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization} [IsDominant ρ]
    [IsDominant (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization)]
    [LocallyOfFiniteType ((ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization) ≫ sX)]
    {XT : Scheme.{u}} [IsIntegral XT] [IsLocallyNoetherian XT] [IsNormal XT] [CompactSpace XT]
    {νX : XT ⟶ X} [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)] {fT : XT ⟶ T}
    {BXT : RDivisor XT} {φT : (RationalFunctions XT)ˣ} {DT : QDivisor T} {ν : V ⟶ XT}
    [IsDominant ν]
    (hM : IsSemistableRootModel sX sY f n Ω (QDivisor.toRDivisor B) b φ D sT nT ωT α SigmaT gV h
      ρ νX fT BXT φT DT ν)
    (U₁ : T.Opens) (hU₁ : (U₁ : Set T).Nonempty) (c' : XT.functionField) (u : V.functionField)
    (hu : u = functionFieldMap ν c' *
      rationalFunctionsEquivFunctionField V (rootFunction b φ ρ : RationalFunctions V))
    (σ : RationalTopForms ((ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization) ≫ sX) n)
    (hσ : σ.toPluriForms _ = u • pullbackRationalPluriForms sX
      (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization) Ω)
    (hreg : ∀ z : V, h z ∈ U₁ →
      letI := stalkAlgebra ((ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
          X.fromSpecStalk (genericPoint X)).fromNormalization) ≫ sX) z
      letI := functionFieldAlgebra ((ρ ≫ (Spec.map (CommRingCat.ofHom
        (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
          X.fromSpecStalk (genericPoint X)).fromNormalization) ≫ sX)
      haveI := isScalarTower_stalk_functionField ((ρ ≫ (Spec.map (CommRingCat.ofHom
        (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
          X.fromSpecStalk (genericPoint X)).fromNormalization) ≫ sX) z
      σ ∈ Set.range (topFormsMap k (V.presheaf.stalk z) V.functionField n))
    (E : ProperDivisorOver k (νX ≫ sX)) (hE : fT (E.f E.E.genericPoint) = genericPoint T) :
    E.valuation c' ≤ WithZero.exp ⌈(E.toDivisorOver.ordPullback
        (pullbackRationalPluriForms sX νX Ω) : ℝ) +
      (b : ℝ)⁻¹ *
        (haveI := E.isIntegral
         haveI := E.isLocallyNoetherian
         haveI := E.isDominant
         E.Y.ord (functionFieldMap E.f
           (functionFieldMap νX (rationalFunctionsEquivFunctionField X φ)))
           E.E.genericPoint : ℝ)⌉ := by
  classical
  haveI := E.isIntegral
  haveI := E.isLocallyNoetherian
  haveI := E.isNormal
  haveI := E.isDominant
  by_cases hc0 : c' = 0
  · subst hc0
    change E.E.divisorialValuation (functionFieldMap E.f 0) ≤ _
    rw [map_zero, map_zero]
    exact zero_le'
  have hΩ0 : Ω ≠ 0 := hf.2.2.2.1
  have hdimX : topologicalKrullDim X = n := hf.2.2.2.2.1.topologicalKrullDim_eq
  have hb0 : 0 < b := hf.2.2.2.2.2.2.1
  have hsplit : (Polynomial.X ^ b - 1 : X.functionField[X]).Splits := by
    letI := functionFieldAlgebra sX
    have := (IsAlgClosed.splits (Polynomial.X ^ b - 1 : k[X])).map (algebraMap k X.functionField)
    simpa using this
  obtain ⟨hfinX, ⟨hdomν, hfinν⟩, hdimV, hdimXT⟩ :=
    IsSemistableRootModel.exists_isDominant_and_finite_functionField hX hY hf.1 hφ hb0 hsplit hM
  haveI hLFTE : LocallyOfFiniteType (E.f ≫ νX ≫ sX) := E.isNormalVariety.1.toLocallyOfFiniteType
  have hdimXT' : topologicalKrullDim XT = n := hdimXT.trans hdimX
  have hdimV' : topologicalKrullDim V = n := hdimV.trans hdimXT'
  have hdimZ : topologicalKrullDim E.Y = n :=
    (MMP.Mori.topologicalKrullDim_eq_of_functionFieldMap_bijective
      (νX ≫ sX) E.f E.isBirationalMorphism.functionFieldMap_bijective).trans hdimXT'
  let eZ : XT.functionField ≃+* E.Y.functionField :=
    RingEquiv.ofBijective (functionFieldMap E.f) E.isBirationalMorphism.functionFieldMap_bijective
  letI instZV : Algebra E.Y.functionField V.functionField :=
    ((functionFieldMap ν).comp eZ.symm.toRingHom).toAlgebra
  have hZV : ∀ x : XT.functionField,
      algebraMap E.Y.functionField V.functionField (functionFieldMap E.f x) =
        functionFieldMap ν x := by
    intro x
    change functionFieldMap ν (eZ.symm (eZ x)) = _
    rw [RingEquiv.symm_apply_apply]
  haveI hfd : FiniteDimensional E.Y.functionField V.functionField := by
    letI := functionFieldMapAlgebra ν
    letI := functionFieldMapAlgebra E.f
    haveI := hfinν
    haveI : IsScalarTower XT.functionField E.Y.functionField V.functionField :=
      IsScalarTower.of_algebraMap_eq fun x => (hZV x).symm
    exact Module.Finite.of_restrictScalars_finite XT.functionField E.Y.functionField
      V.functionField
  haveI hZvar : AlgebraicGeometry.IsVariety k (E.f ≫ νX ≫ sX) := E.isNormalVariety.1
  obtain ⟨Y', q, hv, hnorm, hfinq, hsurjq, hdomq, ι, hι⟩ :=
    exists_normalization (E.f ≫ νX ≫ sX) V.functionField
  haveI := hv.toIsIntegral
  haveI : LocallyOfFiniteType (q ≫ E.f ≫ νX ≫ sX) := hv.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian Y' := LocallyOfFiniteType.isLocallyNoetherian (q ≫ E.f ≫ νX ≫ sX)
  haveI := hnorm
  haveI := hdomq
  haveI := hfinq
  haveI : Surjective q := ⟨hsurjq⟩
  letI : Algebra V.functionField Y'.functionField := ι.symm.toRingHom.toAlgebra
  have hq' : ∀ c : XT.functionField, functionFieldMap q (functionFieldMap E.f c) =
      algebraMap V.functionField Y'.functionField (functionFieldMap ν c) := by
    intro c
    apply ι.injective
    rw [hι, hZV]
    exact (ι.apply_symm_apply _).symm
  obtain ⟨E', hE'⟩ := MMP.Mori.PrimeDivisor.exists_image_support_eq_of_isFinite q E.E
  obtain ⟨z, hz, hz1, hz2⟩ :=
    hM.exists_apply_eq_genericPoint_and_dominated E.toDivisorOver hE q hq' E' hE'
  have hηU₁ : genericPoint T ∈ U₁ :=
    ((genericPoint_spec T).mem_open_set_iff U₁.isOpen).mpr (by simpa using hU₁)
  have hWdim : topologicalKrullDim Y' = n := by
    have hfin := finite_functionField_of_isFinite q
    exact (rcf_topologicalKrullDim_eq_of_finite (E.f ≫ νX ≫ sX) q hfin).trans hdimZ
  haveI : AlgebraicGeometry.IsVariety k sX := hX.toIsVariety
  obtain ⟨hψ0, hψpow⟩ := rootFunction_facts (sX := sX) (b := b) (φ := φ) ρ
  have key := order_bound_core νX E.f q E.isNormalVariety ⟨hv, hnorm⟩ ν _ hM.ν_comp_νX hq'
    hdimX hdimXT' hdimZ hWdim hdimV' Ω hΩ0 σ u hσ E.E E' hE' hz1
    (hreg z (by rw [hz]; exact hηU₁)) hc0 hψ0 hu hb0 hψpow
  have hgne : functionFieldMap E.f c' ≠ 0 := (_root_.map_ne_zero _).mpr hc0
  change E.E.divisorialValuation (functionFieldMap E.f c') ≤ _
  rw [E.E.divisorialValuation_eq_exp_neg_ord hgne, WithZero.exp_le_exp]
  exact key

end MMP.Flips

end
