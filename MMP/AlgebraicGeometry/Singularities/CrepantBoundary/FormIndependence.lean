module
public import MMP.AlgebraicGeometry.Singularities.CrepantBoundary.Defs
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackLinear
public import MMP.AlgebraicGeometry.Divisor.PrincipalDivisorPullbackDominant

/-!
# Independence of the crepant boundary from the choice of a top form

Let $k$ be a perfect field, $f \colon Y \to X$ a birational morphism of normal varieties over $k$,
$\Delta$ an $\mathbb{R}$-divisor on $X$ and $\sigma, \sigma'$ two nonzero rational top forms on
$X$. The crepant boundaries of $\Delta$ along $f$ computed with $\sigma$ and with $\sigma'$
coincide, that is, $f^*(\mathrm{div}_X(\sigma) + \Delta) - \mathrm{div}_Y(f^*\sigma)$ equals
$f^*(\mathrm{div}_X(\sigma') + \Delta) - \mathrm{div}_Y(f^*\sigma')$. Indeed,
$\sigma' = \varphi\sigma$ for a unique nonzero rational function $\varphi$ on $X$, and then
$\mathrm{div}_X(\sigma') = \mathrm{div}_X(\sigma) + \mathrm{div}_X(\varphi)$,
$\mathrm{div}_Y(f^*\sigma') = \mathrm{div}_Y(f^*\sigma) + \mathrm{div}_Y(f^*\varphi)$ and
$f^*\mathrm{div}_X(\varphi) = \mathrm{div}_Y(f^*\varphi)$.

## Main results

* `isCrepantBoundaryWith_iff_of_ne_zero`: an $\mathbb{R}$-divisor $\Delta_Y$ on $Y$ is the crepant
  boundary of $\Delta$ along $f$ computed with $\sigma$ if and only if it is the crepant boundary
  computed with $\sigma'$.

## Implementation notes

The crepant boundary is the predicate `IsCrepantBoundaryWith` on $\Delta_Y$, which includes the
condition that $\mathrm{div}_X(\sigma) + \Delta$ is $\mathbb{R}$-Cartier, so independence of the
choice of form is the equivalence of `IsCrepantBoundaryWith` for $\sigma$ and for $\sigma'$. The
base field is any perfect field rather than $\mathbb{C}$ as in [BCHM]; over a perfect field the
nonzero rational top forms on $X$ form a single orbit under the group $k(X)^\times$ of nonzero
rational functions on $X$. The morphism $f$ is not assumed to be proper.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Flips

open MMP.Mori

section Aux

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

/-- The pull-back of forms along an extension of fields is semilinear. -/
private theorem pullbackForms_smul_aux {K K' : Type*} [Field K] [Field K'] [Algebra k K]
    [Algebra k K'] [Algebra K K'] [IsScalarTower k K K'] {d : ℕ} (m : ℤ) (a : K)
    (τ : PluriForms k K d m) :
    pullbackForms (K' := K') m (a • τ) = algebraMap K K' a • pullbackForms (K' := K') m τ := by
  classical
  by_cases hω : ∃ ω : ⋀[K]^d Ω[K⁄k], IsPullbackGenerator K' ω
  · obtain ⟨ω, hω⟩ := hω
    rw [pullbackForms_eq hω, pullbackForms_eq hω]
    unfold pullbackFormsAlong
    rw [LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, mul_smul]
  · unfold pullbackForms
    rw [dif_neg hω, dif_neg hω, smul_zero]

/-- The pull-back of rational pluriforms along a dominant morphism `f` is semilinear with respect
to `functionFieldMap f`. -/
private theorem pullbackRationalPluriForms_smul_aux {sX : X ⟶ Spec (.of k)} [IsIntegral X]
    [IsIntegral Y] (f : Y ⟶ X) [IsDominant f] {d : ℕ} {m : ℤ} (c : X.functionField)
    (τ : RationalPluriForms sX d m) :
    pullbackRationalPluriForms sX f (c • τ) =
      functionFieldMap f c • pullbackRationalPluriForms sX f τ := by
  letI := functionFieldAlgebra sX
  letI := functionFieldAlgebra (f ≫ sX)
  letI := functionFieldMapAlgebra f
  haveI := isScalarTower_functionFieldMap sX f
  exact pullbackForms_smul_aux (K := X.functionField) (K' := Y.functionField) m c τ

/-- A nonzero rational top form is nonzero as a `1`-canonical form. -/
private theorem toPluriForms_ne_zero_aux [IsIntegral X] {sX : X ⟶ Spec (.of k)} {n : ℕ}
    {ω : RationalTopForms sX n} (hω : ω ≠ 0) : ω.toPluriForms sX ≠ 0 := by
  letI := functionFieldAlgebra sX
  intro h
  apply hω
  have h' : (PiTensorProduct.tprod X.functionField
      fun _ : Fin 1 => (ω : ⋀[X.functionField]^n Ω[X.functionField⁄k])) = 0 := h
  have h'' := congrArg (PiTensorProduct.subsingletonEquiv (0 : Fin 1)) h'
  rwa [PiTensorProduct.subsingletonEquiv_apply_tprod, map_zero] at h''

/-- The pull-back of a nonzero rational form along a morphism inducing an isomorphism of function
fields is nonzero. -/
private theorem pullbackRationalPluriForms_ne_zero_aux [PerfectField k] {sX : X ⟶ Spec (.of k)}
    [IsIntegral X] [IsIntegral Y] [LocallyOfFiniteType sX] (f : Y ⟶ X) [IsDominant f]
    (hf : Function.Bijective (functionFieldMap f)) {d : ℕ}
    (hd : letI := functionFieldAlgebra sX; (Algebra.trdeg k X.functionField).toNat = d) {m : ℤ}
    {τ : RationalPluriForms sX d m} (hτ : τ ≠ 0) : pullbackRationalPluriForms sX f τ ≠ 0 := by
  let := functionFieldAlgebra sX
  obtain ⟨ω, hω⟩ := exists_isPullbackGenerator_of_bijective sX f hf hd
  let := functionFieldAlgebra (f ≫ sX)
  let := functionFieldMapAlgebra f
  have := isScalarTower_functionFieldMap sX f
  have hpull : pullbackRationalPluriForms sX f τ = pullbackFormsAlong hω m τ :=
    pullbackForms_eq hω m τ
  have hrepr := repr_pullbackFormsAlong hω m τ
  intro h0
  have h0' : pullbackFormsAlong hω m τ = 0 := hpull ▸ h0
  have h1 : algebraMap X.functionField Y.functionField
      ((ZTensorPower.basis (basisOfSpanSingleton hω.1 hω.ne_zero) m).repr τ ()) = 0 := by
    rw [← hrepr, h0']
    simp
  exact repr_ne_zero_of_ne_zero _ hτ ((map_eq_zero_iff _ (algebraMap _ _).injective).mp h1)

variable [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [IsIntegral Y]
  [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]

/-- The principal divisor of the pull-back of a rational function `φ` along `π` is an `ℝ`-Cartier
pull-back of the principal divisor of `φ`. -/
private theorem isRCartierPullback_principal_aux (π : Y ⟶ X) [IsDominant π]
    (φ : (RationalFunctions X)ˣ) :
    IsRCartierPullback π (Divisor.toRDivisor (principalDivisor φ))
      (Divisor.toRDivisor (principalDivisor (Units.map
        ((rationalFunctionsEquivFunctionField Y).symm.toRingHom.comp
          ((functionFieldMap π).comp
            (rationalFunctionsEquivFunctionField X).toRingHom)).toMonoidHom φ))) := by
  have hp := Divisor.isPullback_principalDivisor_functionFieldMap π φ
  exact ⟨1, fun _ => 1, fun _ => principalDivisor φ,
    fun _ => principalDivisor (Units.map
        ((rationalFunctionsEquivFunctionField Y).symm.toRingHom.comp
          ((functionFieldMap π).comp
            (rationalFunctionsEquivFunctionField X).toRingHom)).toMonoidHom φ),
    fun _ => Divisor.isCartier_principalDivisor φ, by simp, fun _ => ⟨_, hp⟩, by simp⟩

end Aux

variable {k : Type u} [Field k] [PerfectField k] {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
  [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]

/-- Over a normal variety of dimension `n`, the space of rational `1`-canonical forms has rank
one. -/
theorem finrank_rationalPluriForms_one (hX : IsNormalVariety k sX) {n : ℕ}
    (hn : topologicalKrullDim X = n) :
    Module.finrank X.functionField (RationalPluriForms sX n 1) = 1 := by
  obtain ⟨b₀⟩ := MMP.Positivity.exists_basis_topForms hX hn
  let bb : Module.Basis Unit X.functionField (RationalPluriForms sX n 1) :=
    ZTensorPower.basis b₀ 1
  rw [Module.finrank_eq_card_basis bb, Fintype.card_unit]

/-- Adding a principal divisor to a divisor changes `D + Δ` by the same principal divisor, in the
form used by `IsRCartierPullback.smul_add_smul`. -/
theorem toRDivisor_add_eq_smul_add {D D' P : Divisor X} (h : D' = D + P) (Δ : RDivisor X) :
    Divisor.toRDivisor D' + Δ =
      (1 : ℝ) • (Divisor.toRDivisor D + Δ) + (1 : ℝ) • Divisor.toRDivisor P := by
  rw [h, map_add, one_smul, one_smul]
  abel

/-- Rescaling a top form by `c` changes its divisor by the principal divisor of the corresponding
rational function. -/
theorem formDivisor_eq_add_principalDivisor {n : ℕ} (hn : topologicalKrullDim X = n)
    {σ σ' : RationalTopForms sX n} {c : X.functionField} (hc0 : c ≠ 0)
    (hτ0 : σ.toPluriForms sX ≠ 0) (hc : c • σ.toPluriForms sX = σ'.toPluriForms sX)
    (φ : (RationalFunctions X)ˣ) (hφc : rationalFunctionsEquivFunctionField X φ = c) :
    formDivisor sX σ' = formDivisor sX σ + principalDivisor φ := by
  ext P
  rw [DivisorWithCoeffs.coeff_add, coeff_principalDivisor,
    Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField' P φ,
    hφc]
  change P.ordForm (σ'.toPluriForms sX) = P.ordForm (σ.toPluriForms sX) + _
  rw [← hc, P.ordForm_smul_of_topologicalKrullDim_eq hn hc0 hτ0]
  ring

/-- Rescaling a `1`-canonical form by `c` changes the divisor of its pull-back by the principal
divisor of the corresponding rational function on `Y`. -/
theorem divisorOfForm_pullback_eq_add_principalDivisor {f : Y ⟶ X} [IsDominant f]
    [LocallyOfFiniteType (f ≫ sX)] {n : ℕ}
    (hdY : (letI := functionFieldAlgebra (f ≫ sX);
      (Algebra.trdeg k Y.functionField).toNat) = n)
    {τ τ' : RationalPluriForms sX n 1} {c : X.functionField} (hc0 : c ≠ 0) (hc : c • τ = τ')
    (hτp0 : pullbackRationalPluriForms sX f τ ≠ 0) (ψ : (RationalFunctions Y)ˣ)
    (hψc : rationalFunctionsEquivFunctionField Y ψ = functionFieldMap f c) :
    divisorOfForm (pullbackRationalPluriForms sX f τ') =
      divisorOfForm (pullbackRationalPluriForms sX f τ) + principalDivisor ψ := by
  subst hc
  ext F
  rw [DivisorWithCoeffs.coeff_add, coeff_principalDivisor,
    Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField' F ψ,
    hψc, coeff_divisorOfForm, coeff_divisorOfForm, pullbackRationalPluriForms_smul_aux,
    F.ordForm_smul hdY ((map_ne_zero _).mpr hc0) hτp0]
  ring

/-- If `ΔY` is the crepant boundary of `Δ` along `f` computed with `σ`, then `ΔY` is the crepant
boundary of `Δ` along `f` computed with `σ'`. -/
private theorem isCrepantBoundaryWith_of_ne_zero_aux (hX : IsNormalVariety k sX) {f : Y ⟶ X}
    [IsDominant f] [LocallyOfFiniteType (f ≫ sX)]
    (hf : IsBirationalMorphism f) {n : ℕ} {σ σ' : RationalTopForms sX n} (hσ : σ ≠ 0)
    (hσ' : σ' ≠ 0) {Δ : RDivisor X} {ΔY : RDivisor Y}
    (h : IsCrepantBoundaryWith sX f σ Δ ΔY) : IsCrepantBoundaryWith sX f σ' Δ ΔY := by
  obtain ⟨hn, -, hpb⟩ := h
  refine ⟨hn, hσ', ?_⟩
  have hτ0 : σ.toPluriForms sX ≠ 0 := toPluriForms_ne_zero_aux hσ
  have hτ'0 : σ'.toPluriForms sX ≠ 0 := toPluriForms_ne_zero_aux hσ'
  have hd : (letI := functionFieldAlgebra sX; (Algebra.trdeg k X.functionField).toNat) = n :=
    toNat_trdeg_functionField_of_topologicalKrullDim_eq hn
  have hb := hf.functionFieldMap_bijective
  have hdY : (letI := functionFieldAlgebra (f ≫ sX);
      (Algebra.trdeg k Y.functionField).toNat) = n := by
    rw [← trdeg_functionField_eq_of_bijective sX f hb]
    exact hd
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hτ0).mp
    (finrank_rationalPluriForms_one hX hn) (σ'.toPluriForms sX)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hτ'0 (by rw [← hc, zero_smul])
  let φ : (RationalFunctions X)ˣ :=
    Units.map (rationalFunctionsEquivFunctionField X).symm.toRingHom.toMonoidHom (Units.mk0 c hc0)
  have hφc : rationalFunctionsEquivFunctionField X φ = c :=
    (rationalFunctionsEquivFunctionField X).apply_symm_apply c
  let ψ : (RationalFunctions Y)ˣ := Units.map
    ((rationalFunctionsEquivFunctionField Y).symm.toRingHom.comp
      ((functionFieldMap f).comp
        (rationalFunctionsEquivFunctionField X).toRingHom)).toMonoidHom φ
  have hψc : rationalFunctionsEquivFunctionField Y ψ = functionFieldMap f c := by
    change (rationalFunctionsEquivFunctionField Y)
      ((rationalFunctionsEquivFunctionField Y).symm
        (functionFieldMap f (rationalFunctionsEquivFunctionField X φ))) = _
    rw [(rationalFunctionsEquivFunctionField Y).apply_symm_apply, hφc]
  have hτp0 : pullbackRationalPluriForms sX f (σ.toPluriForms sX) ≠ 0 :=
    pullbackRationalPluriForms_ne_zero_aux f hb hd hτ0
  have hp := IsRCartierPullback.smul_add_smul hpb (isRCartierPullback_principal_aux f φ) 1 1
  rw [toRDivisor_add_eq_smul_add (formDivisor_eq_add_principalDivisor hn hc0 hτ0 hc φ hφc) Δ,
    toRDivisor_add_eq_smul_add
      (divisorOfForm_pullback_eq_add_principalDivisor hdY hc0 hc hτp0 ψ hψc) ΔY]
  exact hp

/-- **Independence of the top form.** Let `f : Y ⟶ X` be a birational morphism of normal
varieties over a perfect field `k`, `Δ` an `ℝ`-divisor on `X` and `σ, σ'` nonzero rational top
forms on `X`. Then an `ℝ`-divisor `ΔY` on `Y` is the crepant boundary of `Δ` along `f` computed
with `σ` if and only if `ΔY` is the crepant boundary of `Δ` along `f` computed with `σ'`. -/
@[mmp "lem_bpr_crepant_boundary_independent"]
public theorem isCrepantBoundaryWith_iff_of_ne_zero (hX : IsNormalVariety k sX) {f : Y ⟶ X}
    [IsDominant f] [LocallyOfFiniteType (f ≫ sX)] (hY : IsNormalVariety k (f ≫ sX))
    (hf : IsBirationalMorphism f) {n : ℕ} {σ σ' : RationalTopForms sX n} (hσ : σ ≠ 0)
    (hσ' : σ' ≠ 0) {Δ : RDivisor X} {ΔY : RDivisor Y} :
    IsCrepantBoundaryWith sX f σ Δ ΔY ↔ IsCrepantBoundaryWith sX f σ' Δ ΔY :=
  ⟨isCrepantBoundaryWith_of_ne_zero_aux hX hf hσ hσ',
    isCrepantBoundaryWith_of_ne_zero_aux hX hf hσ' hσ⟩

end MMP.Flips

end
