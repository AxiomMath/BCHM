module
public import MMP.AlgebraicGeometry.MMP.Contraction.ExtremalRayContraction
public import MMP.AlgebraicGeometry.MMP.ConeTheorem.RealLcRayLength
public import MMP.AlgebraicGeometry.Positivity.Kleiman.RelativeRhoOne

/-!
# The contraction of a negative extremal ray is an extremal contraction

Let `π : X ⟶ U` be a morphism of projective varieties with `X` normal, `(X, Δ)` a log canonical
pair, `(X, Δ₀)` a Kawamata log terminal pair, and `R` a `(K_X + Δ)`-negative extremal ray of
`NE̅(X/U)`. A contraction `f : X ⟶ Z` of `R` is then a `(K_X + Δ)`-negative extremal
contraction: `ρ(X/Z) = 1` and `-(K_X + Δ)` is `f`-ample.

The ray `R` is spanned by the class of a rational curve `Σ` with `(K_X + Δ) · Σ < 0`, and every
curve contracted by `f` has class a non-negative multiple of `[Σ]`. Hence `N¹(X/Z)` is spanned by
the class of `K_X + Δ`, and `-(K_X + Δ)` is positive on the closed cone of curves of `X/Z`, so it
is `f`-ample by Kleiman's criterion.

## Main results

* `BCHM.IsContractionOfExtremalRay.isNegativeExtremalContraction`: a contraction of a
  `(K_X + Δ)`-negative extremal ray is a `(K_X + Δ)`-negative extremal contraction.

## Implementation notes

The negativity of `K_X + Δ` on `R` is asked for one presentation `K_X + Δ = ∑ⱼ rⱼ Lⱼ` by Cartier
divisors `Lⱼ`, as `∑ⱼ rⱼ deg_u 𝒪_X(Lⱼ) < 0` for every `0 ≠ u ∈ R`, as in
`Flips.IsLogCanonical.exists_isRationalCurve_relativeClass_mem_of_isExtremalRay`. A morphism of
projective varieties is `Mori.IsProjectiveSetting`, over an algebraically closed field of
characteristic zero, where [BCHM] works over `ℂ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

section Aux

attribute [-instance] AlgebraicGeometry.IsVariety.toIsIntegral

variable {k : Type} [Field k] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}

/-- Every proper curve has a normalization, of dimension at most one. -/
private theorem exists_curveNormalization (C : ProperCurve sX) :
    ∃ (N : Scheme.{0}) (ν : N ⟶ C.scheme) (_ : IsCurveNormalization ν),
      topologicalKrullDim N ≤ 1 := by
  let p := C.ι ≫ sX
  haveI : AlgebraicGeometry.IsCurve k p := C.isCurve
  have hX := finite_irreducibleComponents_of_locallyOfFiniteType k p
  haveI hvar : AlgebraicGeometry.IsVariety k (normalizationOverField k p ≫ p) :=
    isVariety_normalizationOverField k p
  haveI : IsIntegral (normalizationSchemeOverField k p) := hvar.toIsIntegral
  haveI : IsFinite (normalizationOverField k p) := isFinite_normalizationOverField k p
  have hν : IsCurveNormalization (normalizationOverField k p) :=
    { isIntegral := inferInstance
      isNormal := Scheme.isNormal_normalizationScheme C.scheme hX
      isFinite := inferInstance
      isBirationalMorphism := by
        haveI : Finite (irreducibleComponents (normalizationSchemeOverField k p)) := by
          rw [irreducibleComponents_eq_singleton]; exact Set.finite_singleton _
        haveI : Finite (irreducibleComponents C.scheme) := by
          rw [irreducibleComponents_eq_singleton]; exact Set.finite_singleton _
        obtain ⟨U, V, hUV, hU, hV, hiso⟩ := exists_dense_opens_isIso_resLE_of_isBirational
          (normalizationOverField k p) (Scheme.isBirational_normalization C.scheme hX)
          (Or.inl ⟨inferInstance, inferInstance⟩)
        exact isBirationalMorphism_of_isIso_resLE _ U V hU.nonempty hV.nonempty hUV hiso }
  exact ⟨_, _, hν, (topologicalKrullDim_normalizationSchemeOverField k p).le.trans C.dim_le⟩

/-- A normalization of a proper curve is not constant. -/
private theorem not_const_of_isCurveNormalization (C : ProperCurve sX) {C' : Scheme.{0}}
    {ν : C' ⟶ C.scheme} (hν : IsCurveNormalization ν) :
    ¬ ∃ y : C.scheme, ∀ x : C', ν.base x = y := by
  rintro ⟨y, hy⟩
  have := hν.isFinite
  have : IsDominant ν := hν.isBirationalMorphism.isDominant
  have huniv : Set.range ν = Set.univ := by
    rw [← ν.isClosedMap.isClosed_range.closure_eq, ν.denseRange.closure_range]
  have : Subsingleton C.scheme := ⟨fun a b => by
    obtain ⟨x, rfl⟩ := huniv.ge (Set.mem_univ a)
    obtain ⟨x', rfl⟩ := huniv.ge (Set.mem_univ b)
    exact (hy x).trans (hy x').symm⟩
  have h0 := topologicalKrullDim_zero_of_discreteTopology C.scheme
  rw [C.dim_eq] at h0
  exact absurd h0 (by decide)

/-- An integral scheme proper over `k` is a `k`-variety. -/
private theorem isVariety_of_isProper {Y : Scheme.{0}} [IsIntegral Y] (f : Y ⟶ Spec (.of k))
    [hp : IsProper f] : AlgebraicGeometry.IsVariety k f :=
  { toIsIntegral := ‹_›, toIsSeparated := hp.toIsSeparated,
    toLocallyOfFiniteType := hp.toLocallyOfFiniteType, toQuasiCompact := inferInstance }

/-- A normalization of a proper curve is a curve. -/
private theorem isCurve_of_isCurveNormalization (C : ProperCurve sX) {C' : Scheme.{0}}
    {ν : C' ⟶ C.scheme} (hν : IsCurveNormalization ν) (hdim : topologicalKrullDim C' ≤ 1) :
    AlgebraicGeometry.IsCurve k (ν ≫ C.ι ≫ sX) := by
  have := hν.isFinite
  have := hν.isIntegral
  have := isVariety_of_isProper (k := k) (ν ≫ C.ι ≫ sX)
  refine ⟨le_antisymm hdim ?_⟩
  by_contra! h
  refine not_const_of_isCurveNormalization C hν ⟨ν.base (genericPoint C'), fun x => ?_⟩
  by_cases hx : x = genericPoint C'
  · rw [hx]
  · exact absurd (one_le_topologicalKrullDim_of_specializes_of_ne
      (genericPoint_specializes x) (Ne.symm hx)) (not_le.mpr h)

/-- A birational morphism of integral schemes has degree one. -/
private theorem degreeOver_eq_one_of_isBirationalMorphism {Y Z : Scheme.{0}} [IsIntegral Y]
    [IsIntegral Z] (f : Y ⟶ Z) [IsDominant f] [LocallyOfFiniteType f]
    (hf : IsBirationalMorphism f) : degreeOver f = 1 := by
  letI := (functionFieldMap f).toAlgebra
  have heq : functionFieldMap f = dominantFunctionFieldMap f :=
    (congrArg CommRingCat.Hom.hom
      (stalkMap_cast_target f (genericPoint Y) (map_genericPoint_of_isDominant f))).symm
  rw [degreeOver_eq_finrank f heq]
  let e := AlgEquiv.ofBijective (Algebra.ofId Z.functionField Y.functionField)
    (hf.functionFieldMap_bijective)
  rw [← e.toLinearEquiv.finrank_eq, Module.finrank_self]

/-- The degree of an invertible sheaf along a normalization of a proper curve `C` is its degree
along `C`. -/
private theorem degreeOn_normalization (C : ProperCurve sX) {C' : Scheme.{0}}
    {ν : C' ⟶ C.scheme} (hν : IsCurveNormalization ν) (hdim : topologicalKrullDim C' ≤ 1)
    [IsProper ((ν ≫ C.ι) ≫ sX)] (M : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] :
    MMP.Mori.degreeOn k sX (ν ≫ C.ι) hdim M = MMP.Mori.degreeOn k sX C.ι C.dim_le M := by
  have := hν.isFinite
  have := hν.isIntegral
  haveI : IsProper (ν ≫ C.ι ≫ sX) := by rw [← Category.assoc]; infer_instance
  have hc := isCurve_of_isCurveNormalization C hν hdim
  have hc2 := C.isCurve
  haveI : IsDominant ν := hν.isBirationalMorphism.isDominant
  have key := curveDegree_pullback_eq_degreeOver_mul k (ν ≫ C.ι ≫ sX) (C.ι ≫ sX) ν rfl
    (not_const_of_isCurveNormalization C hν) ((Scheme.Modules.pullback C.ι).obj M) 1
  rw [degreeOver_eq_one_of_isBirationalMorphism ν hν.isBirationalMorphism, Nat.cast_one,
    one_mul] at key
  let e : (Scheme.Modules.pullback (ν ≫ C.ι)).obj M ≅
      (Scheme.Modules.pullback ν).obj ((Scheme.Modules.pullback C.ι).obj M) :=
    ((Scheme.Modules.pullbackComp ν C.ι).app M).symm
  rw [MMP.Mori.degreeOn, MMP.Mori.degreeOn,
    invertibleCurveDegree_congr_structure (Category.assoc ν C.ι sX) hdim,
    invertibleCurveDegree_eq_of_iso k _ hdim e,
    invertibleCurveDegree_eq_curveDegree_one, invertibleCurveDegree_eq_curveDegree_one]
  exact key

variable [QuasiCompact sX] [IsLocallyNoetherian X] [IsNormal X]

/-- For a presentation `D = ∑ⱼ rⱼ Lⱼ`, the number `∑ⱼ rⱼ deg_C 𝒪_X(Lⱼ)` is a value of `D · C`. -/
private theorem isRIntersectionNumber_sum_degreeOn (D : RDivisor X) {m : ℕ} (r : Fin m → ℝ)
    (L : Fin m → Divisor X) (hL : ∀ j, (L j).IsCartier)
    (hD : D = ∑ j, r j • Divisor.toRDivisor (L j)) (C : ProperCurve sX) :
    IsRIntersectionNumber k sX D r L C (∑ j, r j * (L j).degreeOn k sX C.ι C.dim_le (hL j)) := by
  obtain ⟨N, ν, hν, hdim⟩ := exists_curveNormalization C
  refine ⟨hL, fun j => (L j).degreeOn k sX C.ι C.dim_le (hL j), hD, fun j => ?_, rfl⟩
  refine ⟨N, ν, hν, hdim, ?_⟩
  have := hν.isFinite
  haveI : IsProper ((ν ≫ C.ι) ≫ sX) := by rw [Category.assoc]; infer_instance
  have := QuasiCompact.compactSpace_of_compactSpace sX
  have := (hL j).isInvertibleModule_divisorialSheaf
  exact (degreeOn_normalization C hν hdim _).symm

/-- On an integral normal scheme, a Cartier Weil divisor `D` has `𝒪_X(D) ≅ 𝒪_X(E)` for a Cartier
divisor `E`, whose degree on every proper curve is `deg_C 𝒪_X(D)`. -/
private theorem exists_cartierDivisor_iso [CompactSpace X] [IsIntegral X] (D : Divisor X)
    (hD : D.IsCartier) :
    ∃ E : X.CartierDivisor, ∀ C : ProperCurve sX,
      (C.cycle ℝ).intersectionNumber (KCartierDivisor.ofCartier ℝ E) =
        (D.degreeOn k sX C.ι C.dim_le hD : ℝ) := by
  haveI := hD.isInvertibleModule_divisorialSheaf
  obtain ⟨E, ⟨e⟩⟩ := MMP.Fourfold.exists_nonempty_iso_cartierDivisor_sheaf D.divisorialSheaf
  refine ⟨E, fun C => ?_⟩
  rw [OneCycle.intersectionNumber_ofCartier, OneCycle.cartierDegree, OneCycle.degree_cycle]
  exact_mod_cast (degreeOn_eq_of_iso k sX C.ι C.dim_le e).symm

/-- The degree of the divisorial sheaf of a Cartier divisor on a curve. -/
private theorem degreeOn_eq_degree [CompactSpace X] {L : Divisor X} (hL : L.IsCartier)
    (C : ProperCurve sX) :
    haveI := hL.isInvertibleModule_divisorialSheaf
    ((L.degreeOn k sX C.ι C.dim_le hL : ℤ) : ℝ) =
      OneCycle.degree ℝ sX L.divisorialSheaf (C.cycle ℝ) := by
  haveI := hL.isInvertibleModule_divisorialSheaf
  rw [OneCycle.degree_cycle, ProperCurve.degree_divisorialSheaf]

end Aux

section Proportional

variable {k : Type} [Field k] {X U Z : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
  {sU : U ⟶ Spec (.of k)} {sZ : Z ⟶ Spec (.of k)} {π : X ⟶ U}
  {R : Set (RelativeNumericalCurveClasses sX π)} {f : X ⟶ Z} {πZ : Z ⟶ U}

/-- A curve contracted by `f` is contracted by every composite `f ≫ h`. -/
private theorem isContractedBy_comp {C : ProperCurve sX} {f : X ⟶ Z} (h : Z ⟶ U)
    (hC : C.IsContractedBy f) : C.IsContractedBy (f ≫ h) := fun x hx => by
  simp only [Scheme.Hom.comp_base, TopCat.comp_app, hC x hx]

/-- Every curve contracted by `f` has class a nonnegative multiple of the class of a nonzero
curve `S` of `R`, so its degree against every invertible sheaf is that multiple of the degree of
`S`. -/
private theorem exists_degree_eq_mul (hf : IsContractionOfExtremalRay k sX sU sZ π R f πZ)
    {S : ProperCurve sX} (hS : S.IsContractedBy π) (hSR : S.relativeClass π hS ∈ R)
    (hS0 : S.relativeClass π hS ≠ 0) {C : ProperCurve sX} (hC : C.IsContractedBy f) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ (L : X.Modules)
      [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L],
      OneCycle.degree ℝ sX L (C.cycle ℝ) = t * OneCycle.degree ℝ sX L (S.cycle ℝ) := by
  have hCπ : C.IsContractedBy π := hf.comp_eq ▸ isContractedBy_comp πZ hC
  have hCR := (hf.isContractedBy_iff C hCπ).1 hC
  obtain ⟨-, v, -, hRv⟩ := hf.isExtremalRay
  rw [hRv] at hCR hSR
  obtain ⟨c, hc, hcv⟩ := hCR
  obtain ⟨s, hs, hsv⟩ := hSR
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hS0 (by rw [← hsv, zero_smul])
  refine ⟨c / s, div_nonneg hc hs, fun L _ => ?_⟩
  have h : C.relativeClass π hCπ = (c / s) • S.relativeClass π hS := by
    rw [← hcv, ← hsv, smul_smul, div_mul_cancel₀ _ hs0]
  have := congrArg (RelativeNumericalCurveClasses.degree sX π L) h
  simpa [ProperCurve.relativeClass,
    RelativeNumericalCurveClasses.degree_relativeNumericalClass] using this

/-- The intersection number with a real combination of Cartier divisors is a combination of
degrees of invertible sheaves. -/
private theorem intersectionNumber_eq_of_degree {Z₁ Z₂ : OneCycle ℝ sX} {t : ℝ}
    (h : ∀ (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L],
      OneCycle.degree ℝ sX L Z₁ = t * OneCycle.degree ℝ sX L Z₂) (δ : KCartierDivisor ℝ X) :
    Z₁.intersectionNumber δ = t * Z₂.intersectionNumber δ := by
  induction δ using Finsupp.induction_linear with
  | zero => simp [OneCycle.intersectionNumber]
  | add δ₁ δ₂ h₁ h₂ =>
    simp only [OneCycle.intersectionNumber, map_add, LinearMap.add_apply] at h₁ h₂ ⊢
    rw [h₁, h₂]; ring
  | single E c =>
    simp only [OneCycle.intersectionNumber, OneCycle.intersectionPairing,
      Finsupp.linearCombination_single, LinearMap.smul_apply, smul_eq_mul, OneCycle.cartierDegree]
    rw [h]; ring

end Proportional

/-- Let `π : X ⟶ U` be a morphism of projective varieties with `X` normal, `(X, Δ)` log canonical
and `(X, Δ₀)` Kawamata log terminal (with canonical divisor `K` of dimension `n`), and `R` an
extremal ray of `NE̅(X/U)` on which `K + Δ` is negative: for a presentation `K + Δ = ∑ⱼ rⱼ Lⱼ`
by Cartier divisors, `∑ⱼ rⱼ deg_u 𝒪_X(Lⱼ) < 0` for every `0 ≠ u ∈ R`. Then a contraction
`f : X ⟶ Z` of `R` is a `(K + Δ)`-negative extremal contraction. -/
@[mmp "lem_bcv_scaling_ray_contraction_extremal"]
public theorem IsContractionOfExtremalRay.isNegativeExtremalContraction
    {k : Type} [Field k] {X U Z : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)}
    {sZ : Z ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] {π : X ⟶ U} (hπ : IsProjectiveSetting k sX sU π)
    {n : ℕ} {K : Divisor X} {Δ Δ₀ : RDivisor X}
    (hΔ : IsLogCanonical sX n K Δ) (hΔ₀ : IsKawamataLogTerminal sX n K Δ₀)
    {R : Set (RelativeNumericalCurveClasses sX π)}
    (hneg : ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X) (hL : ∀ j, (L j).IsCartier),
      Divisor.toRDivisor K + Δ = ∑ j, r j • Divisor.toRDivisor (L j) ∧
        ∀ u ∈ R, u ≠ 0 →
          ∑ j, r j * (haveI := (hL j).isInvertibleModule_divisorialSheaf
            RelativeNumericalCurveClasses.degree sX π (L j).divisorialSheaf u) < 0)
    {f : X ⟶ Z} {πZ : Z ⟶ U} (hf : IsContractionOfExtremalRay k sX sU sZ π R f πZ) :
    IsNegativeExtremalContraction k sX sZ (Divisor.toRDivisor K + Δ) f := by
  classical
  haveI := hπ.isAlgClosed
  haveI := hπ.charZero
  haveI : QuasiCompact sX := quasiCompact_of_compactSpace sX
  have hX := hf.isNormalVariety_source
  have hZ := hf.isNormalVariety_target
  have hfs : f ≫ sZ = sX := by
    rw [← hf.comp_eq_target, ← Category.assoc, hf.comp_eq, hf.comp_eq_source]
  obtain ⟨S, hS, -, hSR, hS0, -⟩ :=
    IsLogCanonical.exists_isRationalCurve_relativeClass_mem_of_isExtremalRay hπ hΔ hΔ₀
      hf.isExtremalRay hneg
  have hSf : S.IsContractedBy f := (hf.isContractedBy_iff S hS).2 hSR
  obtain ⟨m, r, L, hL, hpres, hnegL⟩ := hneg
  have hSneg : ∑ j, r j * ((L j).degreeOn k sX S.ι S.dim_le (hL j) : ℝ) < 0 := by
    have h := hnegL _ hSR hS0
    refine lt_of_eq_of_lt (Finset.sum_congr rfl fun j _ => ?_) h
    haveI := (hL j).isInvertibleModule_divisorialSheaf
    rw [degreeOn_eq_degree (hL j) S]
    rfl
  have hprop : ∀ C : ProperCurve sX, C.IsContractedBy f → ∃ t : ℝ, 0 ≤ t ∧
      ∀ δ : KCartierDivisor ℝ X, (C.cycle ℝ).intersectionNumber δ =
        t * (S.cycle ℝ).intersectionNumber δ := fun C hC => by
    obtain ⟨t, ht, h⟩ := exists_degree_eq_mul hf hS hSR hS0 hC
    exact ⟨t, ht, intersectionNumber_eq_of_degree h⟩
  have hdeg : ∀ C : ProperCurve sX, C.IsContractedBy f → ∃ t : ℝ, 0 ≤ t ∧
      ∀ (M : Divisor X) (hM : M.IsCartier), (M.degreeOn k sX C.ι C.dim_le hM : ℝ) =
        t * (M.degreeOn k sX S.ι S.dim_le hM : ℝ) := fun C hC => by
    obtain ⟨t, ht, h⟩ := exists_degree_eq_mul hf hS hSR hS0 hC
    refine ⟨t, ht, fun M hM => ?_⟩
    haveI := hM.isInvertibleModule_divisorialSheaf
    rw [degreeOn_eq_degree hM C, degreeOn_eq_degree hM S]
    exact h _
  have hpres' : -(Divisor.toRDivisor K + Δ) = ∑ j, (-r j) • Divisor.toRDivisor (L j) := by
    rw [hpres, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [neg_smul]
  have hcart : IsCartierCombination (Divisor.toRDivisor K + Δ) :=
    ⟨m, r, L, hL, by simp_rw [← toRDivisor_eq_mapCoeffs]; exact hpres⟩
  have hcart' : IsCartierCombination (-(Divisor.toRDivisor K + Δ)) :=
    ⟨m, fun j => -r j, L, hL, by simp_rw [← toRDivisor_eq_mapCoeffs]; exact hpres'⟩
  have hρ : MMP.Flips.relativePicardNumber sX f = 1 := by
    choose E hE using fun j => exists_cartierDivisor_iso (sX := sX) (L j) (hL j)
    set δ₀ : KCartierDivisor ℝ X := ∑ j, r j • KCartierDivisor.ofCartier ℝ (E j) with hδ₀def
    have hδ₀ : ∀ C : ProperCurve sX, (C.cycle ℝ).intersectionNumber δ₀ =
        ∑ j, r j * ((L j).degreeOn k sX C.ι C.dim_le (hL j) : ℝ) := fun C => by
      simp only [hδ₀def, OneCycle.intersectionNumber, map_sum, map_smul, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h := hE j C
      simp only [OneCycle.intersectionNumber] at h
      rw [h]
    have hS₀ : (S.cycle ℝ).intersectionNumber δ₀ ≠ 0 := by
      rw [hδ₀]; exact hSneg.ne
    have hrank : Module.rank ℝ (RelativeNumericalDivisorClasses sX f) = 1 := by
      refine rank_eq_one (Submodule.Quotient.mk δ₀) ?_ fun w => ?_
      · rw [Ne, Submodule.Quotient.mk_eq_zero, mem_relativeNumericallyTrivialDivisors]
        exact fun h => hS₀ (h S hSf)
      · obtain ⟨δ, rfl⟩ := Submodule.Quotient.mk_surjective _ w
        refine ⟨(S.cycle ℝ).intersectionNumber δ / (S.cycle ℝ).intersectionNumber δ₀, ?_⟩
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
          mem_relativeNumericallyTrivialDivisors]
        intro C hC
        obtain ⟨t, -, ht⟩ := hprop C hC
        have hlin : ∀ (Z : OneCycle ℝ sX) (a : ℝ) (δ₁ δ₂ : KCartierDivisor ℝ X),
            Z.intersectionNumber (a • δ₁ - δ₂) =
              a * Z.intersectionNumber δ₁ - Z.intersectionNumber δ₂ := fun Z a δ₁ δ₂ => by
          simp [OneCycle.intersectionNumber]
        rw [ht, hlin, div_mul_cancel₀ _ hS₀]
        ring
    rw [MMP.Flips.relativePicardNumber, hrank]
    simp
  have hnef : IsRelativelyNef k sX f (-(Divisor.toRDivisor K + Δ)) := by
    refine ⟨m, fun j => -r j, L, hL, hpres', fun C hC x hx => ?_⟩
    obtain ⟨t, ht, h⟩ := hdeg C hC
    have hx' := isRIntersectionNumber_sum_degreeOn (k := k) (sX := sX)
      (-(Divisor.toRDivisor K + Δ)) (fun j => -r j) L hL hpres' C
    rw [(IsRIntersectionNumber.eq_and_linear k sX C).1 _ _ _ _ _ _ _ hx hx']
    have : ∑ j, -r j * ((L j).degreeOn k sX C.ι C.dim_le (hL j) : ℝ) =
        -(t * ∑ j, r j * ((L j).degreeOn k sX S.ι S.dim_le (hL j) : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [h]; ring
    rw [this]
    nlinarith
  have hnot : ¬ IsNumericallyTrivialOver k sX f (-(Divisor.toRDivisor K + Δ)) := by
    rintro ⟨-, -, h⟩
    have hxS := isRIntersectionNumber_sum_degreeOn (k := k) (sX := sX)
      (-(Divisor.toRDivisor K + Δ)) (fun j => -r j) L hL hpres' S
    have h0 : IsRIntersectionNumber k sX (0 : RDivisor X) (Fin.elim0 : Fin 0 → ℝ) Fin.elim0
        S 0 := ⟨fun j => j.elim0, Fin.elim0, by simp, fun j => j.elim0, by simp⟩
    have := h S hSf _ _ _ _ _ _ _ _ hxS h0
    have h2 : ∑ j, -r j * ((L j).degreeOn k sX S.ι S.dim_le (hL j) : ℝ) =
        -∑ j, r j * ((L j).degreeOn k sX S.ι S.dim_le (hL j) : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    linarith
  have hample : IsRelativelyAmple f (-(Divisor.toRDivisor K + Δ)) :=
    isRelativelyAmple_of_isRelativelyNef_of_relativePicardNumber_eq_one sX sZ hX hZ f
      hf.isGrothendieckProjective hfs hρ _ hcart' hnef hnot
  exact ⟨hX, hZ, hcart, hf.isContraction, hample, hρ⟩

end MMP.BCHM
