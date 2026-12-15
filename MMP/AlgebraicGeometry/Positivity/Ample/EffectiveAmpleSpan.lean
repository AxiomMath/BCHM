module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Intersection.NumericalEquivalenceOver
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program
public import MMP.AlgebraicGeometry.Intersection.RelativePicardNumberFinite
public import MMP.AlgebraicGeometry.Positivity.EffectiveAmpleAvoidingPoints
public import MMP.AlgebraicGeometry.Positivity.Ample.CartierIntermediateBase
public import MMP.AlgebraicGeometry.Divisor.QFactorialRCartier
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.PushforwardComparison
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleBasics
public import MMP.Analysis.Complex.CauchyTransformRungeMontel
public import MMP.AlgebraicGeometry.Divisor.ExceptionalNullDivisor
public import MMP.AlgebraicGeometry.Resolution.Surface.ExceptionalCurveNegativity
public import MMP.AlgebraicGeometry.Morphisms.HProjective
public import MMP.AlgebraicGeometry.Intersection.RCartierPresentation
public import MMP.AlgebraicGeometry.Intersection.CartierCurveDegree

/-!
# Effective relatively ample divisors span the relative Néron–Severi space

Let `π : X ⟶ U` be a morphism of projective complex varieties with `X` normal and
`ℚ`-factorial. Then there are finitely many effective `π`-ample Cartier divisors `H₁, …, Hₚ` on
`X` such that every `ℝ`-divisor on `X` is numerically equivalent over `U` to a real linear
combination of `H₁, …, Hₚ`. In other words the classes of the `Hᵢ` span `N¹(X/U)`, every
`ℝ`-divisor being `ℝ`-Cartier on a `ℚ`-factorial variety.

## Main results

* `IsQFactorial.exists_isRelativelyAmpleCartier_span`: finitely many effective `π`-ample Cartier
  divisors whose real span meets every class of `ℝ`-divisors modulo `≡_U`.

## Implementation notes

Varieties are over `ℂ`, so the schemes live in `Scheme.{0}`. [BCHM] takes `U` normal and
projective; normality of `U` plays no role and is dropped, while projectivity of `U` is kept.
Normality of `X` is part of `IsQFactorial`. Numerical equivalence over `U` is
`IsWeilNumericallyEquivalentOver`, which asks that the difference be `ℝ`-Cartier and numerically
`π`-trivial.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §7][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Fourfold

open MMP.Mori MMP.Flips

section RIntersection

variable {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)} [QuasiCompact sY]
  [IsLocallyNoetherian Y] [IsNormal Y]

private theorem exists_isRIntersectionNumber_aux (hY : IsQFactorial sY) (G : RDivisor Y)
    (C : ProperCurve sY) : ∃ x : ℝ, ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor Y),
      IsRIntersectionNumber ℂ sY G r L C x := by
  obtain ⟨m, r, L, hL, hG⟩ := hY.isCartierCombination (K := ℝ) G
  choose d hd using fun j => exists_isCartierIntersectionNumber (k := ℂ) (sX := sY) C (L j) (hL j)
  exact ⟨∑ j, r j * d j, m, r, L, hL, d, by simpa only [toRDivisor_eq_mapCoeffs] using hG, hd,
    rfl⟩

/-- The intersection number `G · C` of an `ℝ`-divisor on a `ℚ`-factorial variety with a proper
curve. -/
private noncomputable def rInt (hY : IsQFactorial sY) (C : ProperCurve sY) (G : RDivisor Y) : ℝ :=
  (exists_isRIntersectionNumber_aux hY G C).choose

private theorem rInt_eq (hY : IsQFactorial sY) {C : ProperCurve sY} {G : RDivisor Y}
    {m : ℕ} {r : Fin m → ℝ} {L : Fin m → Divisor Y} {x : ℝ}
    (h : IsRIntersectionNumber ℂ sY G r L C x) : rInt hY C G = x := by
  obtain ⟨m', r', L', h'⟩ := (exists_isRIntersectionNumber_aux hY G C).choose_spec
  exact (IsRIntersectionNumber.eq_and_linear ℂ sY C).1 G r' L' r L _ _ h' h

/-- The intersection number with a proper curve, as a linear form. -/
private noncomputable def rIntₗ (hY : IsQFactorial sY) (C : ProperCurve sY) :
    RDivisor Y →ₗ[ℝ] ℝ where
  toFun := rInt hY C
  map_add' G₁ G₂ := by
    obtain ⟨m₁, r₁, L₁, h₁⟩ := (exists_isRIntersectionNumber_aux hY G₁ C).choose_spec
    obtain ⟨m₂, r₂, L₂, h₂⟩ := (exists_isRIntersectionNumber_aux hY G₂ C).choose_spec
    have h := (IsRIntersectionNumber.eq_and_linear ℂ sY C).2 G₁ G₂ r₁ L₁ r₂ L₂ _ _ 1 1 h₁ h₂
    simp only [one_smul, one_mul] at h
    exact rInt_eq hY h
  map_smul' c G := by
    obtain ⟨m₁, r₁, L₁, h₁⟩ := (exists_isRIntersectionNumber_aux hY G C).choose_spec
    have h := (IsRIntersectionNumber.eq_and_linear ℂ sY C).2 G 0 r₁ L₁ _ _ _ _ c 0 h₁
      (isRIntersectionNumber_zero C)
    simp only [smul_zero, add_zero, mul_zero] at h
    rw [RingHom.id_apply, smul_eq_mul]
    exact rInt_eq hY h

private theorem rIntₗ_apply (hY : IsQFactorial sY) (C : ProperCurve sY) (G : RDivisor Y) :
    rIntₗ hY C G = rInt hY C G :=
  rfl

/-- The intersection number of a Cartier divisor with a proper curve is its degree. -/
private theorem rInt_toRDivisor (hY : IsQFactorial sY) (C : ProperCurve sY)
    {w : Divisor Y} (hw : w.IsCartier) :
    rInt hY C (Divisor.toRDivisor w) = (w.degreeOn ℂ sY C.ι C.dim_le hw : ℝ) := by
  obtain ⟨d, hd⟩ := exists_isCartierIntersectionNumber (k := ℂ) (sX := sY) C w hw
  rw [rInt_eq hY (m := 1) (r := fun _ => 1) (L := fun _ => w)
    ⟨fun _ => hw, fun _ => d, by simp, fun _ => hd, rfl⟩, hd.eq_degreeOn]
  simp

/-- A divisor linearly equivalent to zero has intersection number zero with every proper
curve. -/
private theorem rInt_toRDivisor_of_linearlyEquivalent [CompactSpace Y]
    (hY : IsQFactorial sY) (C : ProperCurve sY) {E : Divisor Y} (hE : E.LinearlyEquivalent 0) :
    rInt hY C (Divisor.toRDivisor E) = 0 := by
  have hEc : E.IsCartier := Divisor.IsCartier.of_linearlyEquivalent hE Divisor.isCartier_zero
  rw [rInt_toRDivisor hY C hEc,
    Divisor.degreeOn_eq_zero_of_linearlyEquivalent sY C.ι C.dim_le hEc hE, Int.cast_zero]

end RIntersection

section Degree

variable {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [QuasiCompact sX] [IsIntegral X]
  [IsLocallyNoetherian X] [IsNormal X]

/-- The intersection numbers with the proper curves contracted by `π`, as a linear map on
`ℝ`-divisors. -/
private noncomputable def degreeMap (hX : IsQFactorial sX) (π : X ⟶ U) :
    RDivisor X →ₗ[ℝ] ({C : ProperCurve sX // C.IsContractedBy π} → ℝ) :=
  LinearMap.pi fun C => rIntₗ hX C.1

private theorem degreeMap_apply (hX : IsQFactorial sX) (π : X ⟶ U) (D : RDivisor X)
    (C : {C : ProperCurve sX // C.IsContractedBy π}) :
    degreeMap hX π D C = rInt hX C.1 D :=
  rfl

private theorem degreeMap_toRDivisor_eq_of_linearlyEquivalent [CompactSpace X]
    (hX : IsQFactorial sX) (π : X ⟶ U) {D₁ D₂ : Divisor X} (h : D₁.LinearlyEquivalent D₂) :
    degreeMap hX π (Divisor.toRDivisor D₁) = degreeMap hX π (Divisor.toRDivisor D₂) := by
  obtain ⟨φ, hφ⟩ := h
  have h0 : (D₁ - D₂).LinearlyEquivalent 0 := ⟨φ, by simpa using hφ⟩
  funext C
  have := rInt_toRDivisor_of_linearlyEquivalent hX C.1 h0
  rw [map_sub, ← rIntₗ_apply] at this
  rw [degreeMap_apply, degreeMap_apply, ← rIntₗ_apply, ← rIntₗ_apply]
  have h2 := map_sub (rIntₗ hX C.1) (Divisor.toRDivisor D₁) (Divisor.toRDivisor D₂)
  linarith [h2]

private theorem degreeMap_toRDivisor_mem_range [CompactSpace X] (hX : IsQFactorial sX)
    (π : X ⟶ U) {L : Divisor X} (hL : L.IsCartier) :
    degreeMap hX π (Divisor.toRDivisor L) ∈
      LinearMap.range (MMP.Fourfold.relativeDegreeMap sX π) := by
  obtain ⟨E, hE⟩ : ∃ E : X.CartierDivisor, MMP.Intersection.IsWeilDivisorOfCartier E L :=
    MMP.Mori.Divisor.IsCartier.exists_isWeilDivisorOfCartier hL
  refine ⟨KCartierDivisor.ofCartier ℝ E, ?_⟩
  funext C
  rw [MMP.Fourfold.relativeDegreeMap_apply, degreeMap_apply, rInt_toRDivisor hX C.1 hL]
  have := C.1.intersectionNumber_ofCartier_eq_degreeOn E hL
    hE.nonempty_sheaf_iso_divisorialSheaf.some
  simpa [OneCycle.intersectionNumber] using this

private theorem degreeMap_mem_of_forall_isCartier (hX : IsQFactorial sX) (π : X ⟶ U)
    (S : Submodule ℝ ({C : ProperCurve sX // C.IsContractedBy π} → ℝ))
    (h : ∀ {L : Divisor X}, L.IsCartier → degreeMap hX π (Divisor.toRDivisor L) ∈ S)
    (D : RDivisor X) : degreeMap hX π D ∈ S := by
  obtain ⟨m, r, L, hL, hD⟩ := hX.isCartierCombination (K := ℝ) D
  have hD' : D = ∑ j, r j • Divisor.toRDivisor (L j) := by
    simpa only [toRDivisor_eq_mapCoeffs] using hD
  rw [hD', map_sum]
  exact Submodule.sum_mem _ fun j _ => by rw [map_smul]; exact S.smul_mem _ (h (hL j))

private theorem degreeMap_mem_range [CompactSpace X] (hX : IsQFactorial sX) (π : X ⟶ U)
    (D : RDivisor X) :
    degreeMap hX π D ∈ LinearMap.range (MMP.Fourfold.relativeDegreeMap sX π) :=
  degreeMap_mem_of_forall_isCartier hX π _ (fun hL => degreeMap_toRDivisor_mem_range hX π hL) D

private theorem isWeilNumericallyEquivalentOver_of_degreeMap_eq_zero (hX : IsQFactorial sX)
    (π : X ⟶ U) {D₁ D₂ : RDivisor X} (h : degreeMap hX π (D₁ - D₂) = 0) :
    IsWeilNumericallyEquivalentOver ℂ sX π D₁ D₂ := by
  unfold IsWeilNumericallyEquivalentOver IsNumericallyTrivialOver IsNumericallyEquivalentOver
  refine ⟨hX.isCartierCombination _, hX.isCartierCombination _,
    fun C hC m₁ r₁ L₁ x₁ m₂ r₂ L₂ x₂ h₁ h₂ => ?_⟩
  rw [← rInt_eq hX h₁, ← rInt_eq hX h₂]
  have h0 : rInt hX C (D₁ - D₂) = 0 := congrFun h ⟨C, hC⟩
  rw [h0, ← rIntₗ_apply, map_zero]

private theorem degreeMap_toRDivisor_mem_span [CompactSpace X] [IsProper sX]
    (hX : IsQFactorial sX) (π : X ⟶ U) {A₀ : Divisor X} (hA₀ : IsRelativelyAmpleCartier sX A₀)
    (hπamp : ∀ {M : Divisor X}, IsRelativelyAmpleCartier sX M → IsRelativelyAmpleCartier π M)
    {L : Divisor X} (hL : L.IsCartier) :
    degreeMap hX π (Divisor.toRDivisor L) ∈ Submodule.span ℝ
      {g : {C : ProperCurve sX // C.IsContractedBy π} → ℝ | ∃ H : Divisor X, H.IsEffective ∧
        IsRelativelyAmpleCartier π H ∧ degreeMap hX π (Divisor.toRDivisor H) = g} := by
  obtain ⟨m, hm⟩ :=
    (MMP.Flips.Internal.RelativeRealAmplePerturbation.eventually_isRelativelyAmpleCartier_nsmul_add
      sX hA₀ hL).exists
  obtain ⟨n₁, hn₁, M₁, hM₁a, hM₁e, hM₁l, -⟩ :=
    IsRelativelyAmpleCartier.exists_isEffective_linearlyEquivalent_nsmul_disjoint_supp hm
      (T := ∅) Set.finite_empty
  obtain ⟨n₂, hn₂, M₂, hM₂a, hM₂e, hM₂l, -⟩ :=
    IsRelativelyAmpleCartier.exists_isEffective_linearlyEquivalent_nsmul_disjoint_supp hA₀
      (T := ∅) Set.finite_empty
  have e1 : degreeMap hX π (Divisor.toRDivisor M₁) =
      n₁ • (m • degreeMap hX π (Divisor.toRDivisor A₀) +
        degreeMap hX π (Divisor.toRDivisor L)) := by
    rw [degreeMap_toRDivisor_eq_of_linearlyEquivalent hX π hM₁l]
    simp only [map_nsmul, map_add]
  have e2 : degreeMap hX π (Divisor.toRDivisor M₂) =
      n₂ • degreeMap hX π (Divisor.toRDivisor A₀) := by
    rw [degreeMap_toRDivisor_eq_of_linearlyEquivalent hX π hM₂l]
    simp only [map_nsmul]
  have h1 : (n₁ : ℝ) ≠ 0 := by exact_mod_cast hn₁.ne'
  have h2 : (n₂ : ℝ) ≠ 0 := by exact_mod_cast hn₂.ne'
  have key : degreeMap hX π (Divisor.toRDivisor L) =
      (n₁ : ℝ)⁻¹ • degreeMap hX π (Divisor.toRDivisor M₁) -
      ((m : ℝ) * (n₂ : ℝ)⁻¹) • degreeMap hX π (Divisor.toRDivisor M₂) := by
    rw [e1, e2]
    simp only [← Nat.cast_smul_eq_nsmul ℝ]
    match_scalars <;> field_simp <;> ring
  rw [key]
  exact Submodule.sub_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨M₁, hM₁e, hπamp hM₁a, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨M₂, hM₂e, hπamp hM₂a, rfl⟩))

private theorem exists_fin_family_span_eq {V : Type*} [AddCommGroup V] [Module ℝ V] (G : Set V)
    (hFG : (Submodule.span ℝ G).FG) :
    ∃ (p : ℕ) (g : Fin p → V), (∀ i, g i ∈ G) ∧
      Submodule.span ℝ G = Submodule.span ℝ (Set.range g) := by
  obtain ⟨t, htG, hSt⟩ := (Submodule.fg_span_iff_fg_span_finset_subset G).1 hFG
  let e := t.equivFin
  refine ⟨t.card, fun i => ((e.symm i : t) : V), fun i => htG (e.symm i).2, ?_⟩
  have : Set.range (fun i : Fin t.card => ((e.symm i : t) : V)) = (t : Set V) := by
    ext x
    exact ⟨by rintro ⟨i, rfl⟩; exact (e.symm i).2, fun hx => ⟨e ⟨x, hx⟩, by simp⟩⟩
  rw [this, hSt]

end Degree

/-- **Effective relatively ample divisors span `N¹(X/U)`.** Let `π : X ⟶ U` be a morphism over
`ℂ` of projective varieties with `X` normal and `ℚ`-factorial. There are finitely many effective
`π`-ample Cartier divisors `H₁, …, Hₚ` on `X` such that every `ℝ`-divisor on `X` is numerically
equivalent over `U` to a real linear combination of them. -/
@[mmp "lem_bfm_ample_span"]
public theorem IsQFactorial.exists_isRelativelyAmpleCartier_span {X U : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)} [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] (hX : IsQFactorial sX) (hXp : Mori.IsProjectiveVariety ℂ sX)
    (hU : Mori.IsProjectiveVariety ℂ sU) {π : X ⟶ U} (hπ : π ≫ sU = sX) :
    ∃ (p : ℕ) (H : Fin p → Divisor X), (∀ i, (H i).IsEffective) ∧
      (∀ i, IsRelativelyAmpleCartier π (H i)) ∧
      ∀ D : RDivisor X, ∃ c : Fin p → ℝ,
        IsWeilNumericallyEquivalentOver ℂ sX π D (∑ i, c i • Divisor.toRDivisor (H i)) := by
  classical
  have hv := (MMP.Mori.isProjectiveVariety_iff ℂ sX).1 hXp
  have hvU := (MMP.Mori.isProjectiveVariety_iff ℂ sU).1 hU
  haveI : IsIntegral X := hv.1.toIsIntegral
  haveI : QuasiCompact sX := inferInstance
  haveI : AlgebraicGeometry.IsVariety ℂ sU := hvU.1
  haveI : AlgebraicGeometry.IsProjectiveVariety ℂ sX := hXp
  have hπp : IsProjective π := hXp.isProjective_of_comp_eq hπ
  haveI : FiniteDimensional ℝ (RelativeNumericalDivisorClasses sX π) :=
    RelativeNumericalDivisorClasses.finiteDimensional_of_isProjectiveVariety sX sU π hπp hπ
  haveI : IsNormal (Spec (.of ℂ)) := AlgebraicGeometry.isNormal_spec_of_isIntegrallyClosed ℂ
  have hpt : MMP.Mori.IsNormalVariety ℂ (𝟙 (Spec (.of ℂ))) :=
    ⟨{ toIsIntegral := inferInstance, toIsSeparated := inferInstance,
       toLocallyOfFiniteType := inferInstance, toQuasiCompact := inferInstance }, inferInstance⟩
  have hXn : MMP.Mori.IsNormalVariety ℂ sX := ⟨hv.1, inferInstance⟩
  haveI : IsProper sX := isProper_of_isProjectiveMorphism _ hv.2
  obtain ⟨A₀, hA₀⟩ : ∃ L : Divisor X, IsRelativelyAmpleCartier sX L :=
    ((MMP.Flips.relativelyAmple_basics sX (𝟙 _) hXn hpt sX (Category.comp_id _)).1
      hv.2.isProjective)
  have hπamp : ∀ {M : Divisor X}, IsRelativelyAmpleCartier sX M → IsRelativelyAmpleCartier π M :=
    fun {M} hM => isRelativelyAmpleCartier_of_isRelativelyAmpleCartier_comp π sU
      (by rwa [hπ])
  let Φ := degreeMap hX π
  let G : Set ({C : ProperCurve sX // C.IsContractedBy π} → ℝ) :=
    {g | ∃ H : Divisor X, H.IsEffective ∧ IsRelativelyAmpleCartier π H ∧
      Φ (Divisor.toRDivisor H) = g}
  let S := Submodule.span ℝ G
  have hmemS : ∀ {L : Divisor X}, L.IsCartier → Φ (Divisor.toRDivisor L) ∈ S :=
    fun hL => degreeMap_toRDivisor_mem_span hX π hA₀ hπamp hL
  have hDS : ∀ D : RDivisor X, Φ D ∈ S := degreeMap_mem_of_forall_isCartier hX π S hmemS
  have hSle : S ≤ LinearMap.range Φ :=
    Submodule.span_le.2 (by rintro _ ⟨H, -, -, rfl⟩; exact ⟨_, rfl⟩)
  haveI : FiniteDimensional ℝ (LinearMap.range (MMP.Fourfold.relativeDegreeMap sX π)) :=
    LinearEquiv.finiteDimensional (LinearMap.quotKerEquivRange _)
  have hrange : LinearMap.range Φ ≤ LinearMap.range (MMP.Fourfold.relativeDegreeMap sX π) := by
    rintro _ ⟨D, rfl⟩
    exact degreeMap_mem_range hX π D
  haveI : FiniteDimensional ℝ S := Submodule.finiteDimensional_of_le (hSle.trans hrange)
  have hFG : S.FG := (Submodule.fg_iff_finiteDimensional S).2 inferInstance
  obtain ⟨p, g, hgG, hSg⟩ := exists_fin_family_span_eq G hFG
  choose H hHe hHa hHv using hgG
  refine ⟨p, H, hHe, hHa, fun D => ?_⟩
  have hDt : Φ D ∈ Submodule.span ℝ (Set.range g) := by
    rw [← hSg]
    exact hDS D
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hDt
  refine ⟨c, ?_⟩
  have hzero : Φ (D - ∑ i, c i • Divisor.toRDivisor (H i)) = 0 := by
    rw [map_sub, map_sum]
    simp only [map_smul, hHv]
    rw [hc, sub_self]
  exact isWeilNumericallyEquivalentOver_of_degreeMap_eq_zero hX π hzero

end MMP.Fourfold
