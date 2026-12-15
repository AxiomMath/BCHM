module
public import MMP.AlgebraicGeometry.Singularities.Pair.PurelyLogTerminal
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakLcModel
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.CentreExistsProper
public import MMP.AlgebraicGeometry.Divisor.QFactorialRCartier
public import MMP.AlgebraicGeometry.MMP.MinimalModel.NonPositiveContractionDiscrepancy
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardCoefficient
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardValuation
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakLcModelComparison
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyExistence
public import MMP.AlgebraicGeometry.Singularities.DivisorOfFunctionFieldTransport
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.ProperModel
public import MMP.AlgebraicGeometry.Singularities.PltTerminalRestriction
public import MMP.AlgebraicGeometry.Singularities.RealPltAdjunction
public import MMP.AlgebraicGeometry.Morphisms.Birational.CompHomIso

/-!
# A weak log canonical model of a plt pair is plt

Let `U` be a projective variety, `π : X ⟶ U` and `π_Y : Y ⟶ U` projective morphisms of normal
varieties with `Y` `ℚ`-factorial, `(X, Δ)` a purely log terminal log pair with `⌊Δ⌋ = S` a prime
divisor, and `φ : X ⤏ Y` a weak log canonical model of `K_X + Δ` over `U` such that `T = φ_* S`
is a prime divisor of `Y`. Then `(Y, φ_* Δ)` is a purely log terminal log pair with
`⌊φ_* Δ⌋ = T`, and `T` is normal.

The coefficients of `Γ = φ_* Δ` are those of `Δ` at the prime divisors not contracted by `φ`, so
`Γ` is a boundary with `⌊Γ⌋ = T`, and `K_Y + Γ` is `ℝ`-Cartier since `Y` is `ℚ`-factorial. An
exceptional divisor `F` over `Y` has a centre on the projective varieties `X` and `Y`; since `φ`
is `(K_X + Δ)`-non-positive, `a_ℓ(F, Y, Γ) ≥ a_ℓ(F, X, Δ)`, and `a_ℓ(F, X, Δ)` is positive:
either `F` is exceptional over `X` and `(X, Δ)` is plt, or `F = ord_P` for a prime divisor
`P ≠ S` of `X` contracted by `φ`, and `a_ℓ(ord_P, X, Δ) = 1 - coeff_P Δ > 0`. Hence `(Y, Γ)` is
plt, and adjunction to the reduced component `T` of the plt pair `(Y, T + (Γ - T))` shows that
`T` is normal.

## Main results

* `BCHM.RationalMap.IsWeakLogCanonicalModel.isPurelyLogTerminal_transformDivisor`: if `φ : X ⤏ Y`
  is a weak log canonical model of a plt pair `(X, Δ)` with `⌊Δ⌋ = S` and `φ_* S = T` a prime
  divisor, then `(Y, φ_* Δ)` is plt, `⌊φ_* Δ⌋ = T` and `T` is normal.

## Implementation notes

The varieties are schemes over `ℂ` with structure morphisms `sX`, `sY`, `sU`, and `π`, `π_Y` are
morphisms over `ℂ`. The round down `⌊Δ⌋ = S` is the equality
`Mori.DivisorWithCoeffs.roundDown Δ = Finsupp.single S 1` of Weil divisors. That `φ_* S` is the
prime divisor `T` is the equality `Mori.RationalMap.transformPrimeDivisor φ S = some T`; then
`φ_* S = T` as divisors. The normality of `T` is the normality of its reduced closed subscheme
`T.idealSheaf.subscheme`.

The canonical divisor `K` of the `n`-dimensional variety `X` is part of the data of the weak log
canonical model `BCHM.RationalMap.IsWeakLogCanonicalModel`, which also contains the projectivity of
`π` and `π_Y` and the quasi-projectivity of `Y`. The base `U` is only assumed projective, not
normal; its projectivity makes `X` and `Y` projective.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips
open scoped WithZero

/-- The floor of a coefficient of `Δ` is the coefficient of `⌊Δ⌋`. -/
theorem floor_coeff_eq_of_roundDown_eq_single {X : Scheme.{0}} {Δ : RDivisor X}
    {S : Mori.PrimeDivisor X} (hS : DivisorWithCoeffs.roundDown Δ = Finsupp.single S 1)
    (P : Mori.PrimeDivisor X) : ⌊Δ.coeff P⌋ = (Finsupp.single S (1 : ℤ) : Divisor X) P := by
  have h := congrArg (fun D : Divisor X => D.coeff P) hS
  simp only [DivisorWithCoeffs.coeff_roundDown] at h
  rw [h, DivisorWithCoeffs.coeff_apply]

/-- If `⌊Δ⌋ = S` and `Δ` has coefficients at most `1`, then `S` has coefficient `1`. -/
theorem coeff_eq_one_of_roundDown_eq_single {X : Scheme.{0}} {Δ : RDivisor X}
    {S : Mori.PrimeDivisor X} (hS : DivisorWithCoeffs.roundDown Δ = Finsupp.single S 1)
    (hΔ : ∀ P, Δ.coeff P ≤ 1) : Δ.coeff S = 1 := by
  have h1 := floor_coeff_eq_of_roundDown_eq_single hS S
  rw [Finsupp.single_eq_same] at h1
  have h2 := Int.floor_eq_iff.mp h1
  have := hΔ S
  push_cast at h2
  linarith [h2.1]

/-- If `⌊Δ⌋ = S`, then every prime divisor other than `S` has coefficient less than `1`. -/
theorem coeff_lt_one_of_roundDown_eq_single {X : Scheme.{0}} {Δ : RDivisor X}
    {S : Mori.PrimeDivisor X} (hS : DivisorWithCoeffs.roundDown Δ = Finsupp.single S 1)
    {P : Mori.PrimeDivisor X} (hP : P ≠ S) : Δ.coeff P < 1 := by
  classical
  have h1 := floor_coeff_eq_of_roundDown_eq_single hS P
  rw [Finsupp.single_apply, if_neg (Ne.symm hP)] at h1
  have h2 := Int.floor_eq_iff.mp h1
  push_cast at h2
  linarith [h2.2]

/-- A boundary with coefficient `1` at `T` and coefficients less than `1` elsewhere has round
down `T`. -/
theorem roundDown_eq_single_of_coeff {Y : Scheme.{0}} {Γ : RDivisor Y} {T : Mori.PrimeDivisor Y}
    (h0 : ∀ Q, 0 ≤ Γ.coeff Q) (hT : Γ.coeff T = 1) (hlt : ∀ Q, Q ≠ T → Γ.coeff Q < 1) :
    DivisorWithCoeffs.roundDown Γ = Finsupp.single T 1 := by
  classical
  refine DivisorWithCoeffs.ext' fun Q => ?_
  rw [DivisorWithCoeffs.coeff_roundDown]
  change ⌊Γ.coeff Q⌋ = (Finsupp.single T (1 : ℤ) : Divisor Y) Q
  by_cases hQ : Q = T
  · subst hQ
    rw [hT, Finsupp.single_eq_same]
    simp
  · rw [Finsupp.single_apply, if_neg (Ne.symm hQ)]
    exact Int.floor_eq_zero_iff.mpr ⟨h0 Q, hlt Q hQ⟩

/-- If `φ` sends the prime divisor `S` to `T`, every prime divisor of the target is the image of
one of the source, and `Γ` has the coefficient of `Δ` at the image of each prime divisor, then
`Γ` is a boundary with `⌊Γ⌋ = T` whenever `Δ` is a boundary with `⌊Δ⌋ = S`. -/
theorem boundary_roundDown_eq_single_of_transform {X Y : Scheme.{0}} {φ : X.RationalMap Y}
    {Δ : RDivisor X} {Γ : RDivisor Y} {S : Mori.PrimeDivisor X} {T : Mori.PrimeDivisor Y}
    (hS : DivisorWithCoeffs.roundDown Δ = Finsupp.single S 1)
    (hΔb : ∀ P, 0 ≤ Δ.coeff P ∧ Δ.coeff P ≤ 1)
    (hcoeff : ∀ (P : Mori.PrimeDivisor X) (Q : Mori.PrimeDivisor Y),
      Mori.RationalMap.transformPrimeDivisor φ P = some Q → Γ.coeff Q = Δ.coeff P)
    (hex : ∀ Q : Mori.PrimeDivisor Y, ∃ P : Mori.PrimeDivisor X,
      Mori.RationalMap.transformPrimeDivisor φ P = some Q)
    (hT : Mori.RationalMap.transformPrimeDivisor φ S = some T) :
    (∀ Q, 0 ≤ Γ.coeff Q ∧ Γ.coeff Q ≤ 1) ∧ Γ.coeff T = 1 ∧
      DivisorWithCoeffs.roundDown Γ = Finsupp.single T 1 := by
  have h0 : ∀ Q, 0 ≤ Γ.coeff Q ∧ Γ.coeff Q ≤ 1 := fun Q => by
    obtain ⟨P, hP⟩ := hex Q
    rw [hcoeff P Q hP]
    exact hΔb P
  have hT1 : Γ.coeff T = 1 := by
    rw [hcoeff S T hT, coeff_eq_one_of_roundDown_eq_single hS fun P => (hΔb P).2]
  refine ⟨h0, hT1, roundDown_eq_single_of_coeff (fun Q => (h0 Q).1) hT1 fun Q hQ => ?_⟩
  obtain ⟨P, hP⟩ := hex Q
  rw [hcoeff P Q hP]
  refine coeff_lt_one_of_roundDown_eq_single hS fun h => hQ ?_
  rw [h, hT] at hP
  exact (Option.some.inj hP).symm

/-- A scheme with a prime divisor has topological Krull dimension at least one. -/
theorem one_le_of_topologicalKrullDim_eq {Y : Scheme.{0}} (T : Mori.PrimeDivisor Y) {n : ℕ}
    (hnY : topologicalKrullDim Y = n) : 1 ≤ n := by
  by_contra h0
  obtain rfl : n = 0 := by omega
  have h1 := Order.coheight_le_krullDim
    (TopologicalSpace.IrreducibleCloseds.closureSingleton T.genericPoint)
  have h2' : Order.coheight
      (TopologicalSpace.IrreducibleCloseds.closureSingleton T.genericPoint) = 1 :=
    T.codimension_one
  rw [h2'] at h1
  have h2 : topologicalKrullDim Y = ((0 : ℕ) : WithBot ℕ∞) := hnY
  change ((1 : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim Y at h1
  rw [h2] at h1
  exact absurd h1 (by decide)

section Aux

variable {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X]
  [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- The valuation of a prime divisor `P`, viewed as a divisor over `X`, is `ord_P`. -/
private theorem valuation_ofPrimeDivisor' (hX : IsNormalVariety ℂ sX) (P : Mori.PrimeDivisor X) :
    (DivisorOver.ofPrimeDivisor ℂ hX P).valuation = P.divisorialValuation :=
  Valuation.ext fun φ => by
    change P.divisorialValuation (functionFieldMap (𝟙 X) φ) = _
    rw [functionFieldMap_id_apply]

/-- The valuation of a divisor over `X` which is exceptional is not that of a prime divisor. -/
private theorem valuation_ne_of_isExceptional (hX : IsNormalVariety ℂ sX)
    {D : DivisorOver ℂ sX} (hD : D.IsExceptional) (P : Mori.PrimeDivisor X) :
    D.valuation ≠ P.divisorialValuation := by
  have h2 : 2 ≤ codimension D.center :=
    (show D.IsExceptional ↔ 2 ≤ codimension D.center by
      rw [DivisorOver.isExceptional_iff_two_le_coheight hX,
        MMP.Positivity.DivisorOver.codimension_center]).mp hD
  intro h
  exact (MMP.Positivity.DivisorOver.two_le_codimension_center_iff hX D).mp h2 P
    (h.trans (valuation_ofPrimeDivisor' hX P).symm)

/-- On a normal variety, the log discrepancy of `ord_P` for a prime divisor `P` is
`1 - coeff_P(Δ)`. -/
private theorem eq_one_sub_coeff_of_isLogDiscrepancy (hX : IsNormalVariety ℂ sX) {n : ℕ}
    {K : Divisor X} {Δ : RDivisor X} (hK : K.IsCanonicalDivisor sX n)
    (hKΔ : IsCartierCombination (Divisor.toRDivisor K + Δ)) (P : Mori.PrimeDivisor X) (b : ℝ)
    (hb : IsLogDiscrepancy sX n K Δ P.divisorialValuation b) : b = 1 - Δ.coeff P := by
  obtain ⟨ω, hω, hωK⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hX hK
  have hKω : divisorOfForm ω = K := by
    ext Γ
    exact (hωK Γ).symm ▸ rfl
  subst hKω
  obtain ⟨a, ha, rfl⟩ := hb
  rw [ha.eq_neg_coeff]
  ring

/-- A combination of Cartier divisors with real coefficients is `ℝ`-Cartier. -/
private theorem isRCartier_of_isCartierCombination {D : RDivisor X}
    (h : IsCartierCombination D) : Fourfold.RDivisor.IsRCartier D := by
  obtain ⟨m, r, L, hL, hD⟩ := h
  refine ⟨m, r, L, hL, fun Γ => ?_⟩
  rw [hD]
  simpa [toRDivisor_eq_mapCoeffs] using coeff_sum_smul_toRDivisor r L Γ

/-- A scheme separated over `Spec ℂ` is separated. -/
private theorem isSeparated_of_isSeparated_structure {Y : Scheme.{0}} (sY : Y ⟶ Spec (.of ℂ))
    [IsSeparated sY] : Y.IsSeparated := by
  refine ⟨?_⟩
  have h : Limits.terminal.from Y = sY ≫ Limits.terminal.from (Spec (.of ℂ)) :=
    Limits.terminal.hom_ext _ _
  rw [h]
  infer_instance

end Aux

section Model

variable {X Y U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
  [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]

/-- A weak log canonical model of an `n`-dimensional normal variety is `n`-dimensional. -/
public theorem IsWeakLogCanonicalModel.topologicalKrullDim_target_eq {π : X ⟶ U} {πY : Y ⟶ U}
    {n : ℕ} {K : Divisor X} {Δ : RDivisor X} {φ : X.RationalMap Y}
    (hφ : IsWeakLogCanonicalModel sX sY π πY n K Δ φ) (hXn : IsNormalVariety ℂ sX)
    (hYn : IsNormalVariety ℂ sY) : topologicalKrullDim Y = n := by
  obtain ⟨-, hK, -, -⟩ := id hφ.isLogCanonical
  have hnX : topologicalKrullDim X = n := hK.topologicalKrullDim_eq
  obtain ⟨W, p, q, hpq, hWl, hWnor, -⟩ := hφ.isNonPositive.exists_commonResolution
  haveI := hWl
  haveI := hWnor
  have hWv : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  have hqs : q ≫ sY = p ≫ sX := hpq.comp_eq_comp
  have hWq : IsNormalVariety ℂ (q ≫ sY) := by rwa [hqs]
  haveI := hXn.1
  haveI := hYn.1
  haveI := hWv.1
  haveI := hWq.1
  have hdW : topologicalKrullDim W = n :=
    (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX (p ≫ sX)
      hpq.isBirationalMorphism_fst).symm.trans hnX
  exact (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sY (q ≫ sY)
    hpq.isBirationalMorphism_snd).trans hdW

/-- A prime divisor of `X` whose valuation corresponds under `θ` to that of an exceptional divisor
over `Y` is contracted by the birational map `φ`. -/
theorem transformPrimeDivisor_eq_none_of_valuation_eq {φ : X.RationalMap Y}
    (hφ : Mori.RationalMap.IsBirational φ) (hYn : IsNormalVariety ℂ sY) {n : ℕ}
    (hnY : topologicalKrullDim Y = n) (θ : Y.functionField →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      φ.fromFunctionField)
    {E : ProperDivisorOver ℂ sY} (hE : E.IsExceptional) {P : Mori.PrimeDivisor X}
    (hEP : E.valuation = P.divisorialValuation.comap θ) :
    Mori.RationalMap.transformPrimeDivisor φ P = none := by
  by_contra hne
  obtain ⟨Q, hQ⟩ := Option.ne_none_iff_exists'.mp hne
  haveI := hYn.1
  haveI := isSeparated_of_isSeparated_structure sY
  exact valuation_ne_of_isExceptional hYn
    ((E.isExceptional_iff_isExceptional_toDivisorOver hYn hnY).mp hE) Q
    (hEP.trans (RationalMap.IsBirational.divisorialValuation_comap_eq hφ θ hθ hQ))

/-- For a weak log canonical model `φ` of a plt pair `(X, Δ)` with `⌊Δ⌋ = S` and `φ_* S = T` a
prime divisor, every exceptional divisor over `Y` has positive log discrepancy with respect to
`φ_* Δ`. -/
public theorem IsWeakLogCanonicalModel.pos_of_isLogDiscrepancy_transformDivisor
    {π : X ⟶ U} {πY : Y ⟶ U} {n : ℕ} {K : Divisor X} {Δ : RDivisor X} {φ : X.RationalMap Y}
    (hφ : IsWeakLogCanonicalModel sX sY π πY n K Δ φ) (hΔ : IsPurelyLogTerminal sX Δ)
    (hXproj : Mori.IsProjectiveVariety ℂ sX) (hYn : IsNormalVariety ℂ sY)
    (hnY : topologicalKrullDim Y = n) {S : Mori.PrimeDivisor X}
    (hS : DivisorWithCoeffs.roundDown Δ = Finsupp.single S 1) {T : Mori.PrimeDivisor Y}
    (hT : Mori.RationalMap.transformPrimeDivisor φ S = some T)
    (θ : Y.functionField →+* X.functionField) (hθb : Function.Bijective θ)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      φ.fromFunctionField)
    (hover : φ.compHom sY = sX.toRationalMap) :
    ∀ (m : ℕ) (K' : Divisor Y) (E : ProperDivisorOver ℂ sY), E.IsExceptional →
      ∀ b : ℝ, IsLogDiscrepancy sY m K' (Mori.RationalMap.transformDivisor φ Δ) E.valuation b →
        0 < b := by
  classical
  intro m K' E hE b hb
  have hbc := hφ.isNonPositive.isBirationalContractionOver
  obtain ⟨-, hK, hKΔ, -⟩ := id hφ.isLogCanonical
  have hXn : IsNormalVariety ℂ sX := hΔ.isNormalVariety
  have hnX : topologicalKrullDim X = n := hK.topologicalKrullDim_eq
  let e : Y.functionField ≃+* X.functionField := RingEquiv.ofBijective θ hθb
  have he : letI := functionFieldAlgebra sX
      letI := functionFieldAlgebra sY
      ∀ c : ℂ, e (algebraMap ℂ Y.functionField c) = algebraMap ℂ X.functionField c :=
    MMP.Flips.RationalMap.map_algebraMap_of_compHom_eq hover θ hθ
  let ν' : Valuation X.functionField ℤᵐ⁰ :=
    E.valuation.comap (e.symm : X.functionField →+* Y.functionField)
  have hνν : ν'.comap θ = E.valuation := by
    refine Valuation.ext fun x => ?_
    simp only [ν', Valuation.comap_apply]
    exact congrArg E.valuation (e.symm_apply_apply x)
  have hdiv : IsDivisorOfFunctionField ℂ sX ν' :=
    E.isDivisorOfFunctionField.comap_ringEquiv e he
  have hcen : HasNonemptyCenter ℂ sX ν' :=
    IsDivisorOfFunctionField.hasNonemptyCenter (haveI := hXproj; inferInstance) hdiv
  obtain ⟨-, D, hD⟩ := hcen
  obtain ⟨a, ha⟩ :=
    Helpers_lem_bcv_lc_combination_non_klt_centres.exists_isLogDiscrepancy_of_canonical hXn hK
      hKΔ D
  have ha' : IsLogDiscrepancy sX n K Δ ν' a := hD ▸ ha
  have hb' : IsLogDiscrepancy sY m K' (Mori.RationalMap.transformDivisor φ Δ) (ν'.comap θ) b := by
    rwa [hνν]
  refine lt_of_lt_of_le ?_ (hφ.isNonPositive.le_of_isLogDiscrepancy θ hθ ha' hb')
  by_cases hDe : D.toDivisorOver.IsExceptional
  · exact hΔ.logDiscrepancy_pos n K D
      (ProperDivisorOver.isExceptional_of_valuation_eq hXn hnX hDe rfl) a ha
  · obtain ⟨P, hPv⟩ :=
      MMP.Threefold.Mori.exists_primeDivisor_valuation_eq_of_not_isExceptional hXn
        D.toDivisorOver hDe
    have hvP : D.valuation = P.divisorialValuation :=
      hPv.trans (valuation_ofPrimeDivisor' hXn P)
    have hPnone : Mori.RationalMap.transformPrimeDivisor φ P = none :=
      transformPrimeDivisor_eq_none_of_valuation_eq hbc.isBirational hYn hnY θ hθ hE
        (by rw [← hνν, ← hD, hvP])
    have hPS : P ≠ S := fun h => by
      rw [h, hT] at hPnone
      exact Option.some_ne_none _ hPnone
    linarith [coeff_lt_one_of_roundDown_eq_single hS hPS,
      eq_one_sub_coeff_of_isLogDiscrepancy hXn hK hKΔ P a (hvP ▸ (hD ▸ ha))]

/-- **Adjunction for the reduced component of a plt boundary.** If `(Y, Γ)` is a plt pair with
`Γ` a boundary having coefficient `1` along the prime divisor `T`, and `K_Y + Γ` is `ℝ`-Cartier on
the `ℚ`-factorial variety `Y` of dimension `n' + 1`, then `T` is normal. -/
public theorem isNormal_subscheme_of_isLogDiscrepancy_pos (hYQ : Fourfold.IsQFactorial sY)
    (hYn : IsNormalVariety ℂ sY) {n' : ℕ}
    (hnY : topologicalKrullDim Y = ((n' + 1 : ℕ) : WithBot ℕ∞))
    {KY : Divisor Y} (hKY : KY.IsCanonicalDivisor sY (n' + 1)) {Γ : RDivisor Y}
    (hKYΓ : IsCartierCombination (Divisor.toRDivisor KY + Γ)) {T : Mori.PrimeDivisor Y}
    (hΓ0 : ∀ Q, 0 ≤ Γ.coeff Q ∧ Γ.coeff Q ≤ 1) (hΓT : Γ.coeff T = 1)
    (hpos : ∀ E : ProperDivisorOver ℂ sY, E.IsExceptional →
      ∀ b : ℝ, IsLogDiscrepancy sY (n' + 1) KY Γ E.valuation b → 0 < b) :
    IsNormal T.idealSheaf.subscheme := by
  classical
  have hdim : topologicalKrullDim Y = n' + 1 := by rw [hnY]; norm_cast
  have hΔ'T : (Γ - (Finsupp.single T (1 : ℝ) : RDivisor Y)).coeff T = 0 := by
    rw [DivisorWithCoeffs.coeff_sub, hΓT]
    change (1 : ℝ) - (Finsupp.single T (1 : ℝ) : RDivisor Y) T = 0
    simp
  have hΔ'Q : ∀ Q, Q ≠ T →
      (Γ - (Finsupp.single T (1 : ℝ) : RDivisor Y)).coeff Q = Γ.coeff Q := by
    intro Q hQ
    rw [DivisorWithCoeffs.coeff_sub]
    change Γ.coeff Q - (Finsupp.single T (1 : ℝ) : RDivisor Y) Q = _
    rw [Finsupp.single_apply, if_neg (Ne.symm hQ), sub_zero]
  have hbd' : ∀ Q, 0 ≤ (Γ - (Finsupp.single T (1 : ℝ) : RDivisor Y)).coeff Q ∧
      (Γ - (Finsupp.single T (1 : ℝ) : RDivisor Y)).coeff Q ≤ 1 := by
    intro Q
    by_cases hQ : Q = T
    · subst hQ
      rw [hΔ'T]
      exact ⟨le_rfl, zero_le_one⟩
    · rw [hΔ'Q Q hQ]
      exact hΓ0 Q
  have hcartY : ∃ (m : ℕ) (K' : Divisor Y), K'.IsCanonicalDivisor sY m ∧
      Fourfold.RDivisor.IsRCartier (Divisor.toRDivisor K' + Finsupp.single T 1 +
        (Γ - (Finsupp.single T (1 : ℝ) : RDivisor Y))) := by
    refine ⟨n' + 1, KY, hKY, ?_⟩
    rw [show Divisor.toRDivisor KY + Finsupp.single T 1 +
        (Γ - (Finsupp.single T (1 : ℝ) : RDivisor Y)) = Divisor.toRDivisor KY + Γ by abel]
    exact isRCartier_of_isCartierCombination hKYΓ
  have hpltAdj : ∀ (m : ℕ) (E : DivisorOver ℂ sY) (a : ℝ), E.IsExceptional →
      MMP.Intersection.IsLogDiscrepancy sY m
        (Finsupp.single T 1 + (Γ - (Finsupp.single T (1 : ℝ) : RDivisor Y))) E a → 0 < a := by
    intro m E a hE hIL
    rw [add_sub_cancel] at hIL
    let Ep : ProperDivisorOver ℂ sY := ⟨E, hIL.2.1⟩
    have hd := MMP.Fourfold.isDiscrepancy_of_isLogDiscrepancy hYn hKY hKYΓ (E := Ep) hIL
    refine hpos Ep ?_ a ⟨a - 1, hd, by ring⟩
    exact ProperDivisorOver.isExceptional_of_valuation_eq hYn hnY hE (E := Ep) rfl
  haveI : IsIntegral T.idealSheaf.subscheme := T.integral
  haveI : IsLocallyNoetherian T.idealSheaf.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (T.idealSheaf.subschemeι ≫ sY)
  haveI : CompactSpace T.idealSheaf.subscheme :=
    T.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
  have hj : Set.range T.idealSheaf.subschemeι.base = (T.support : Set Y) := by
    rw [Scheme.IdealSheafData.range_subschemeι]
  obtain ⟨-, hTn, -⟩ := MMP.Fourfold.exists_isNormal_isRCartierPullback_isPoincareResidue sY hYQ
    hdim T _ hbd' hΔ'T hcartY hpltAdj T.idealSheaf.subschemeι hj
  exact hTn

end Model

/-- **A weak log canonical model of a plt pair is plt.** Let `U` be a projective complex variety,
`π : X ⟶ U` and `π_Y : Y ⟶ U` morphisms over `ℂ` of normal varieties with `Y` `ℚ`-factorial,
`(X, Δ)` a plt log pair with `⌊Δ⌋ = S` a prime divisor, and `φ : X ⤏ Y` a weak log canonical model
of `K + Δ` over `U` such that the transform `φ_* S` is the prime divisor `T` of `Y`. Then
`(Y, φ_* Δ)` is plt, `⌊φ_* Δ⌋ = T`, and `T` is normal. -/
@[mmp "lem_bsl_plt_model"]
public theorem IsWeakLogCanonicalModel.isPurelyLogTerminal_transformDivisor
    {X Y U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    (hU : Mori.IsProjectiveVariety ℂ sU) {π : X ⟶ U} {πY : Y ⟶ U} (hπ : π ≫ sU = sX)
    (hπY : πY ≫ sU = sY) (hYQ : Fourfold.IsQFactorial sY) {n : ℕ} {K : Divisor X}
    {Δ : RDivisor X} (hΔ : IsPurelyLogTerminal sX Δ) {S : Mori.PrimeDivisor X}
    (hS : DivisorWithCoeffs.roundDown Δ = Finsupp.single S 1) {φ : X.RationalMap Y}
    (hφ : IsWeakLogCanonicalModel sX sY π πY n K Δ φ) {T : Mori.PrimeDivisor Y}
    (hT : Mori.RationalMap.transformPrimeDivisor φ S = some T) :
    IsPurelyLogTerminal sY (Mori.RationalMap.transformDivisor φ Δ) ∧
      DivisorWithCoeffs.roundDown (Mori.RationalMap.transformDivisor φ Δ) =
        Finsupp.single T 1 ∧
      IsNormal T.idealSheaf.subscheme := by
  have hbc := hφ.isNonPositive.isBirationalContractionOver
  have hXproj : Mori.IsProjectiveVariety ℂ sX :=
    Mori.IsProjectiveVariety.of_isProjective hU hbc.isGrothendieckProjective hπ
  have hYproj : Mori.IsProjectiveVariety ℂ sY :=
    Mori.IsProjectiveVariety.of_isProjective hU hbc.isGrothendieckProjective_target hπY
  have hXn : IsNormalVariety ℂ sX := hΔ.isNormalVariety
  have hYn : IsNormalVariety ℂ sY := ⟨hYproj.toIsVariety, inferInstance⟩
  have hUv : Mori.IsVariety ℂ sU := hU.toIsVariety
  haveI : IsProper π := hbc.isGrothendieckProjective.isProper
  haveI : IsProper πY := hbc.isGrothendieckProjective_target.isProper
  have hmod : IsModificationOf π πY φ := ⟨hbc.isBirational, hbc.isOver⟩
  obtain ⟨θ, hθb, hθ, hmatch, -⟩ :=
    IsModificationOf.exists_ringHom_functionField hXn hYn hUv hπ hπY hmod
  have hover : φ.compHom sY = sX.toRationalMap := by
    rw [← hπY, ← Scheme.RationalMap.compHom_compHom, hbc.isOver,
      ← Scheme.Hom.toRationalMap_comp, hπ]
  have hnY := hφ.topologicalKrullDim_target_eq hXn hYn
  set Γ := Mori.RationalMap.transformDivisor φ Δ
  obtain ⟨hΓ0, hΓT, hfloor⟩ := boundary_roundDown_eq_single_of_transform (Γ := Γ) hS hΔ.isBoundary
    (fun P Q h => IsBirationalContractionOver.coeff_transformDivisor hXn.1 hYn hbc h Δ)
    (fun Q => by
      obtain ⟨P, hP, -⟩ := hmatch Q (hbc.not_isInverseExceptional Q)
      exact ⟨P, hP⟩)
    hT
  obtain ⟨KY, hKY⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isNormalVariety sY hYn hnY
  have hKYΓ : IsCartierCombination (Divisor.toRDivisor KY + Γ) := hYQ.isCartierCombination _
  have hpos := hφ.pos_of_isLogDiscrepancy_transformDivisor hΔ hXproj hYn hnY hS hT θ hθb hθ hover
  refine ⟨⟨⟨hYn, fun Q => (hΓ0 Q).1, n, KY, hKY, hKYΓ⟩, hΓ0, hpos⟩, hfloor, ?_⟩
  have hn1 := one_le_of_topologicalKrullDim_eq T hnY
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  exact isNormal_subscheme_of_isLogDiscrepancy_pos hYQ hYn hnY hKY hKYΓ hΓ0 hΓT
    fun E hE b hb => hpos _ KY E hE b hb

end MMP.BCHM.RationalMap
