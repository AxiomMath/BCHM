module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.FujinoMoriModel
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.VerticalMinimum
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.VerticalMinimumEffective
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.FujinoMoriSections
public import MMP.AlgebraicGeometry.Divisor.EffectiveRCartierPositivity
import all MMP.AlgebraicGeometry.Curves.PluricanonicalSectionsSeparatePoints
import all MMP.AlgebraicGeometry.MMP.Flip.FlipPreservesCanonical
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.Uniqueness
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforward
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackValuation
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyExistence
public import MMP.AlgebraicGeometry.MMP.Fourfold.GoodModelFixedParts
public import MMP.AlgebraicGeometry.Intersection.QCartierCurveProjection

/-!
# Positivity of log discrepancies on a Fujino–Mori model

Let `f : X ⟶ Y` be a contraction of normal projective varieties over a field `k`, `Ω` a nonzero
rational top form on `X` with `K_X = div_X(Ω)`, `Δ` a `ℚ`-divisor on `X` with `(X, Δ)` klt,
`b ≥ 1` an integer and `φ` a nonzero rational function on `X`. Let `(C', σ, X', ν, f')` be a
Fujino–Mori model of `(f, Ω, Δ, b, φ)`, with derived data `Θ' = ν^*(K_X + Δ) - K_{X'}`,
`φ' = ν^*φ` and `G' = div_{X'}(φ') + b(K_{X'} + Θ')` (`Flips.IsFujinoMoriModel`), where
`f' : X' ⟶ C'`, `σ : C' ⟶ Y` and `ν : X' ⟶ X`. Let `D'' = D_{G'}` be the vertical minimum of
`G'` along `f'`, let `f'^*D''` be its pull-back to `X'` and `B' = Θ' - (1/b)(G' - f'^*D'')`. With
`K_{X'} = div(ν^*Ω)`, every divisor `F` of `k(X')` with non-empty centre on `X'` has log
discrepancy `a_ℓ(F, X', B') > 0`.

Since `G' - f'^*D'' ≥ 0`, one has `B' ≤ Θ'` and `a(F, X', B') ≥ a(F, X', Θ')`; since
`K_{X'} + Θ' = ν^*(K_X + Δ)`, `a(F, X', Θ') = a(F, X, Δ) > -1`.

## Main results

* `Flips.IsFujinoMoriModel.pos_of_isLogDiscrepancy`: `a_ℓ(F, X', B') > 0` for every divisor
  `F` of `k(X')` with non-empty centre on `X'`.

## Implementation notes

* The pull-back `f'^*D''` is a hypothesis: a `ℚ`-divisor `D₀` on `X'` with
  `D''.IsPullback f' hD D₀`, where `hD` says that no generic point of `X'` maps into `Supp D''`.
  On the smooth `C'` every `ℚ`-divisor is `ℚ`-Cartier, so such a `D₀` exists.
* The conclusion is stated as: for every `a` with `IsLogDiscrepancy … B' F a`, `0 < a`.

## References

* [O. Fujino, S. Mori, *A canonical bundle formula*][FujinoMori2000], Theorem 4.5
-/

public section

universe u

open CategoryTheory AlgebraicGeometry
open scoped WithZero

namespace MMP.Flips

open MMP.Mori

/-- On the base of a Fujino–Mori model, `G' - f'^*D''` is effective. -/
private theorem coeff_sub_pullback_nonneg {k : Type u} [Field k] {V T : Scheme.{u}}
    [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [IsIntegral T] [IsLocallyNoetherian T]
    [IsNormal T] {sT : T ⟶ Spec (.of k)} (hsm : IsSmoothScheme sT)
    (h : V ⟶ T) [IsDominant h] (G : QDivisor V)
    (hG : ∀ Q : Mori.PrimeDivisor V, h Q.genericPoint = _root_.genericPoint T → 0 ≤ G.coeff Q)
    (hQ : ∀ Q : Mori.PrimeDivisor V, h Q.genericPoint = _root_.genericPoint T ∨
      ∃ P : Mori.PrimeDivisor T, h Q.genericPoint = P.genericPoint)
    {hD : ∀ Z : irreducibleComponents V, h (componentGenericPoint V Z) ∉ (verticalMinimum h G).supp}
    {D₀ : QDivisor V} (hD₀ : (verticalMinimum h G).IsPullback h hD D₀)
    (Q : Mori.PrimeDivisor V) : 0 ≤ (G - D₀).coeff Q := by
  rw [DivisorWithCoeffs.coeff_sub, coeff_pullback_eq h (MMP.Fourfold.isQCartier_of_isSmoothScheme hsm _)
    hD hD₀ Q (hQ Q)]
  exact coeff_sub_formalSumPullback_verticalMinimum_nonneg h G hG Q (hQ Q)

/-- A `ℚ`-Cartier `ℚ`-divisor with a pull-back is `m⁻¹` times a Cartier divisor with a
pull-back. -/
private theorem exists_cartier_presentation_of_isPullback {V T : Scheme.{u}}
    [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [IsLocallyNoetherian T] [IsNormal T]
    (h : V ⟶ T) {B : QDivisor T} (hBq : B.IsQCartier)
    {hB : ∀ Z : irreducibleComponents V, h (componentGenericPoint V Z) ∉ B.supp}
    {B' : QDivisor V} (hp : B.IsPullback h hB B') :
    ∃ (m : ℕ) (C : Divisor T) (C' : Divisor V), 0 < m ∧ C.IsCartier ∧ C'.IsCartier ∧
      (∀ P, (C.coeff P : ℚ) = m * B.coeff P) ∧ (∀ Q, (C'.coeff Q : ℚ) = m * B'.coeff Q) ∧
      ∃ hB'' : ∀ Z : irreducibleComponents V, h (componentGenericPoint V Z) ∉ C.supp,
        C.IsPullback h hB'' C' := by
  obtain ⟨m, hm, C, hCq, hCc⟩ := hBq.exists_pos
  obtain ⟨C', hC'q, hCp⟩ := hp m hm C hCq hCc
  refine ⟨m, C, C', hm, hCc, Divisor.IsPullback.isCartier hCp hCc, fun P => ?_, fun Q => ?_, _, hCp⟩
  · have := congrArg (fun G : QDivisor T => G.coeff P) hCq
    simpa [DivisorWithCoeffs.coeff_smul] using this
  · have := congrArg (fun G : QDivisor V => G.coeff Q) hC'q
    simpa [DivisorWithCoeffs.coeff_smul] using this

/-- **The order of a form along a divisor with the same valuation.** For a morphism `ν : X' ⟶ X`
inducing an isomorphism of function fields and prime divisors `P`, `P'` of `X`, `X'` with the same
valuation of `k(X)`, `ord_P(τ) = ord_{P'}(ν^*τ)`, over any field. -/
private theorem ordForm_eq_ordForm_pullback {k : Type u} [Field k] {X X' : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] (ν : X' ⟶ X) [IsDominant ν]
    (hν : Function.Bijective (functionFieldMap ν)) (P : Mori.PrimeDivisor X)
    (P' : Mori.PrimeDivisor X')
    (hv : P'.divisorialValuation.comap (functionFieldMap ν) = P.divisorialValuation)
    {d : ℕ} {m : ℤ} (τ : RationalPluriForms sX d m) :
    P.ordForm τ = P'.ordForm (pullbackRationalPluriForms sX ν τ) := by
  by_cases hl : letI := functionFieldAlgebra sX
    ∃ ω : ⋀[X.functionField]^d Ω[X.functionField⁄k], Submodule.span X.functionField {ω} = ⊤ ∧
      ω ≠ 0
  · have hid : Function.Bijective (functionFieldMap (𝟙 X)) := by
      rw [show ⇑(functionFieldMap (𝟙 X)) = id from funext functionFieldMap_id_apply]
      exact Function.bijective_id
    have hv' : P.divisorialValuation.comap (functionFieldMap (𝟙 X)) =
        P'.divisorialValuation.comap (functionFieldMap ν) := by
      rw [hv]
      ext y
      rw [Valuation.comap_apply, functionFieldMap_id_apply]
    have h : P.ordForm (sX := sX)
        (pullbackRationalPluriForms sX (𝟙 X) τ : RationalPluriForms sX d m) =
        P'.ordForm (pullbackRationalPluriForms sX ν τ) :=
      ordForm_pullback_eq_of_valuation_eq (sZ := sX) (𝟙 X) ν hid hν P P' hv' τ
    have hid' : (pullbackRationalPluriForms sX (𝟙 X) τ : RationalPluriForms sX d m) = τ := by
      let := functionFieldAlgebra sX
      obtain ⟨ω, hω, h0⟩ := hl
      exact pullbackForms_eq_self (k := k) (functionFieldMap (𝟙 X)) functionFieldMap_id_apply hω
        h0 m τ
    rwa [hid'] at h
  · rw [ordForm_eq_zero_of_not (sX := sX) hl P τ,
      ordForm_eq_zero_of_not (sX := ν ≫ sX)
        (fun h => hl ((exists_span_eq_top_iff_of_bijective sX ν hν d).2 h)) P' _]

/-- **Transport of a top form along a birational morphism, over any field.** Let `ν : X' ⟶ X`
induce an isomorphism of function fields, `e` send a prime divisor `P` of `X` to a prime divisor
of `X'` with the same valuation, and `ω'` be a nonzero form on `X'` with `div ω' = div ν^*Ω`. Then
there is a nonzero form `ω` on `X` with `div ω = div Ω` whose pull-back to any `f : Y ⟶ X'`
inducing an isomorphism of function fields has the same order along a prime divisor `E` of `Y`
as the pull-back of `ω'`. -/
private theorem exists_form_eq_pullback {k : Type u} [Field k] {X X' : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X']
    [CompactSpace X'] (ν : X' ⟶ X) [IsDominant ν] [LocallyOfFiniteType (ν ≫ sX)]
    (hν : Function.Bijective (functionFieldMap ν)) (e : Mori.PrimeDivisor X → Mori.PrimeDivisor X')
    (hev : ∀ P, (e P).divisorialValuation.comap (functionFieldMap ν) = P.divisorialValuation)
    {n : ℕ} {Ω : RationalPluriForms sX n 1} {ω' : RationalPluriForms (ν ≫ sX) n 1}
    (hω'0 : ω' ≠ 0) (hω' : divisorOfForm ω' = divisorOfForm (pullbackRationalPluriForms sX ν Ω))
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] (f : Y ⟶ X')
    [IsDominant f] (hf : Function.Bijective (functionFieldMap f)) (E : Mori.PrimeDivisor Y) :
    ∃ ω : RationalPluriForms sX n 1, ω ≠ 0 ∧ divisorOfForm ω = divisorOfForm Ω ∧
      E.ordForm (pullbackRationalPluriForms sX (f ≫ ν) ω) =
        E.ordForm (pullbackRationalPluriForms (ν ≫ sX) f ω') := by
  have hfν : Function.Bijective (functionFieldMap (f ≫ ν)) := by
    have h := hf.comp hν
    convert h using 1
    ext z
    exact (MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply f ν z).symm
  by_cases hl : letI := functionFieldAlgebra sX
    ∃ ω : ⋀[X.functionField]^n Ω[X.functionField⁄k], Submodule.span X.functionField {ω} = ⊤ ∧
      ω ≠ 0
  · obtain ⟨ωZ, hωZ⟩ : ∃ ωZ : RationalPluriForms sX n 1,
        pullbackRationalPluriForms sX ν ωZ = ω' := by
      let := functionFieldAlgebra sX
      let := functionFieldAlgebra (ν ≫ sX)
      let := functionFieldMapAlgebra ν
      have := isScalarTower_functionFieldMap sX ν
      exact exists_pullbackForms_eq_of_bijective (m := 1) hν hl
        (show PluriForms k X'.functionField n 1 from ω')
    have hωZ0 : ωZ ≠ 0 := by
      rintro rfl
      apply hω'0
      rw [← hωZ]
      let := functionFieldAlgebra sX
      let := functionFieldAlgebra (ν ≫ sX)
      let := functionFieldMapAlgebra ν
      have := isScalarTower_functionFieldMap sX ν
      exact pullbackForms_zero
    refine ⟨ωZ, hωZ0, ?_, ?_⟩
    · ext P
      change (divisorOfForm _).coeff P = (divisorOfForm Ω).coeff P
      have h1 := congrArg (fun D => D.coeff (e P)) hω'
      simp only [coeff_divisorOfForm] at h1 ⊢
      rw [ordForm_eq_ordForm_pullback ν hν P (e P) (hev P) ωZ, hωZ, h1,
        ← ordForm_eq_ordForm_pullback ν hν P (e P) (hev P) Ω]
    · rw [← pullbackRationalPluriForms_comp_of_bijective ν f hν hf ωZ, hωZ]
      rfl
  · have hid : Function.Bijective (functionFieldMap (𝟙 X)) := by
      rw [show ⇑(functionFieldMap (𝟙 X)) = id from funext functionFieldMap_id_apply]
      exact Function.bijective_id
    have hlY := fun h => hl ((exists_span_eq_top_iff_of_bijective sX (f ≫ ν) hfν n).2 h)
    obtain ⟨ω, hω⟩ := exists_ne_zero_of_bijective (sZ := sX) (𝟙 X) ν hid hν hω'0
    refine ⟨(show RationalPluriForms sX n 1 from ω), hω, ?_, ?_⟩
    · ext P
      change (divisorOfForm (show RationalPluriForms sX n 1 from ω)).coeff P =
        (divisorOfForm Ω).coeff P
      rw [coeff_divisorOfForm, coeff_divisorOfForm, ordForm_eq_zero_of_not (sX := sX) hl P,
        ordForm_eq_zero_of_not (sX := sX) hl P]
    · rw [ordForm_eq_zero_of_not (sX := (f ≫ ν) ≫ sX) hlY,
        ordForm_eq_zero_of_not (sX := f ≫ ν ≫ sX) hlY]

/-- `a_ℓ(F, X', B') > 0` for every divisor `F` of `k(X')` with non-empty centre on `X'`. -/
private theorem pos_of_isLogDiscrepancy_aux
    {k : Type u} [Field k] {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    {sY : Y ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : X ⟶ Y} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} {Δ : QDivisor X}
    {b : ℕ} {φ : (RationalFunctions X)ˣ}
    {C' : Scheme.{u}} {sC : C' ⟶ Spec (.of k)} [IsIntegral C'] [IsLocallyNoetherian C']
    [IsNormal C'] {σ : C' ⟶ Y}
    {X' : Scheme.{u}} [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X']
    {ν : X' ⟶ X} [IsDominant ν] [LocallyOfFiniteType (ν ≫ sX)] {f' : X' ⟶ C'} [IsDominant f']
    {Θ' : QDivisor X'} {φ' : (RationalFunctions X')ˣ} {G' : QDivisor X'}
    (hM : IsFujinoMoriModel sX sY f n Ω Δ b φ sC σ ν f' Θ' φ' G')
    (hklt : IsKawamataLogTerminal sX n (divisorOfForm Ω) (QDivisor.toRDivisor Δ))
    {hD : ∀ Z : irreducibleComponents X',
      f' (componentGenericPoint X' Z) ∉ (verticalMinimum f' G').supp}
    {D₀ : QDivisor X'} (hD₀ : (verticalMinimum f' G').IsPullback f' hD D₀)
    (F : Valuation X'.functionField ℤᵐ⁰) (a : ℝ)
    (ha : IsLogDiscrepancy (ν ≫ sX) n (divisorOfForm (pullbackRationalPluriForms sX ν Ω))
      (QDivisor.toRDivisor (Θ' - (b : ℚ)⁻¹ • (G' - D₀))) F a) :
    0 < a := by
  classical
  obtain ⟨-, -, -, hΩ, -, hQC, hb1, -, hsm, -, -, -, -, hνpr, hνbir, -, -, ⟨hDν, hpbν⟩, -, -,
    hA, hB, -, -⟩ := hM
  haveI : IsProper ν := hνpr
  have hX : IsNormalVariety k sX := hklt.1.isNormalVariety
  -- `B' ≤ Θ'`
  have hle : QDivisor.toRDivisor (Θ' - (b : ℚ)⁻¹ • (G' - D₀)) ≤ QDivisor.toRDivisor Θ' := by
    intro Q
    have h1 := coeff_sub_pullback_nonneg hsm f' G' (fun Q hQ => (hB Q hQ).1) hA hD₀ Q
    have hb0 : (0 : ℚ) ≤ (b : ℚ)⁻¹ := by positivity
    have h2 : (Θ' - (b : ℚ)⁻¹ • (G' - D₀)).coeff Q ≤ Θ'.coeff Q := by
      simp only [DivisorWithCoeffs.coeff_sub, DivisorWithCoeffs.coeff_smul, smul_eq_mul] at h1 ⊢
      nlinarith [mul_nonneg hb0 h1]
    rw [← DivisorWithCoeffs.coeff_apply, ← DivisorWithCoeffs.coeff_apply,
      QDivisor.coeff_toRDivisor, QDivisor.coeff_toRDivisor]
    exact_mod_cast h2
  obtain ⟨a₁, ha₁, rfl⟩ := ha
  obtain ⟨hK', -, hFc, E, ω', m₁, r₁, L₁, hE, hω', hw⟩ := id ha₁
  subst hE
  obtain ⟨hX', hn, hω0, hL₁c, hsum₁, L₁', hpb₁, ha₁eq⟩ := id hw
  -- the Cartier presentation of `K_X + Δ` and its pull-back
  obtain ⟨m, C, C₁, hm, hCc, hC₁c, hCco, hC₁co, hB'', hCp⟩ :=
    exists_cartier_presentation_of_isPullback ν hQC hpbν
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hDR : Divisor.toRDivisor (divisorOfForm Ω) + QDivisor.toRDivisor Δ =
      ∑ j : Fin 1, (fun _ => (m : ℝ)⁻¹) j • Divisor.toRDivisor ((fun _ => C) j) := by
    ext P
    have h1 := hCco P
    simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toQDivisor] at h1
    have h2 : (C.coeff P : ℝ) = m * ((divisorOfForm Ω).coeff P + (Δ.coeff P : ℝ)) := by
      exact_mod_cast h1
    simp only [Fin.sum_univ_one, DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul,
      Divisor.coeff_toRDivisor, QDivisor.coeff_toRDivisor, smul_eq_mul, h2]
    field_simp
  have hDR' : Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX ν Ω)) +
      QDivisor.toRDivisor Θ' =
      ∑ j : Fin 1, (fun _ => (m : ℝ)⁻¹) j • Divisor.toRDivisor ((fun _ => C₁) j) := by
    ext P
    have h1 := hC₁co P
    simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toQDivisor] at h1
    have h2 : (C₁.coeff P : ℝ) = m *
        ((divisorOfForm (pullbackRationalPluriForms sX ν Ω)).coeff P + (Θ'.coeff P : ℝ)) := by
      exact_mod_cast h1
    simp only [Fin.sum_univ_one, DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul,
      Divisor.coeff_toRDivisor, QDivisor.coeff_toRDivisor, smul_eq_mul, h2]
    field_simp
  have hDY : IsRCartierPullback ν
      (Divisor.toRDivisor (divisorOfForm Ω) + QDivisor.toRDivisor Δ)
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX ν Ω)) +
        QDivisor.toRDivisor Θ') :=
    ⟨1, fun _ => (m : ℝ)⁻¹, fun _ => C, fun _ => C₁, fun _ => hCc, hDR,
      fun _ => ⟨hB'', hCp⟩, hDR'⟩
  -- a discrepancy of `Θ'` along `E`
  have hsum' : Divisor.toRDivisor (divisorOfForm ω') + QDivisor.toRDivisor Θ' =
      ∑ j : Fin 1, (fun _ => (m : ℝ)⁻¹) j • Divisor.toRDivisor ((fun _ => C₁) j) := by
    rw [hω']; exact hDR'
  haveI := E.isIntegral
  haveI := E.isNormal
  haveI := E.isLocallyNoetherian
  haveI := E.isDominant
  haveI : CompactSpace E.Y := (E.isNormalVariety.1.toQuasiCompact).compactSpace_of_compactSpace
  have hνbij := hνbir.functionFieldMap_bijective
  -- strict transforms of the prime divisors of `X`
  choose e he1 he2 _ using fun P : Mori.PrimeDivisor X =>
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{u, 0} hX hX' hνbir P
  have hev : ∀ P, (e P).divisorialValuation.comap (functionFieldMap ν) = P.divisorialValuation :=
    fun P => by
      haveI := he2 P
      exact (e P).divisorialValuation_comap_functionFieldMap_of_isIso ν P (he1 P)
  -- a form on `X` computing the same order along `E`
  obtain ⟨ωX, hωX0, hωXK, hωXord⟩ := exists_form_eq_pullback ν hνbij e hev hω0 hω' E.f
    E.isBirationalMorphism.functionFieldMap_bijective E.E
  obtain ⟨C₂, hC₂⟩ := MMP.Threefold.Bridges.exists_isPullback_of_isDominant E.f hC₁c
  -- the discrepancy of `E` over `(X, Δ)`
  set b₀ : ℝ := (E.toDivisorOver.ordPullback ω' : ℝ) - (m : ℝ)⁻¹ * (C₂.coeff E.E : ℝ) with hb₀
  have hdiscX : IsDiscrepancyWith sX n (QDivisor.toRDivisor Δ) ωX (fun _ : Fin 1 => (m : ℝ)⁻¹)
      (fun _ => C) (compDivisorOver ν hνbir E) b₀ := by
    refine ⟨hX, hklt.2.1.topologicalKrullDim_eq, hωX0, fun _ => hCc, ?_, fun _ => C₂,
      fun _ => ⟨_, isPullback_comp hCp hC₂
        (map_componentGenericPoint_notMem_supp_of_isDominant (E.f ≫ ν) C)⟩, ?_⟩
    · rw [hωXK]
      exact hDR
    · change b₀ = ((E.E.ordForm (pullbackRationalPluriForms sX (E.f ≫ ν) ωX) : ℤ) : ℝ) - _
      rw [hωXord, hb₀]
      simp
      rfl
  have hval := compDivisorOver_valuation ν hνbir E
  have hdisc : IsDiscrepancy sX n (divisorOfForm Ω) (QDivisor.toRDivisor Δ)
      (E.valuation.comap (functionFieldMap ν)) b₀ := by
    rw [← hval]
    exact ⟨hklt.2.1, hklt.2.2.1, HasNonemptyCenter.of_properDivisorOver _,
      compDivisorOver ν hνbir E, ωX, 1, _, _, rfl, hωXK, hdiscX⟩
  have hpos := hklt.2.2.2 _
    (hval ▸ HasNonemptyCenter.of_properDivisorOver (compDivisorOver ν hνbir E)) (1 + b₀)
    ⟨b₀, hdisc, rfl⟩
  -- `b₀ ≤ a₁`: the multiplicity of `Θ' - B' ≥ 0` along `E`
  have hsumΘB : QDivisor.toRDivisor Θ' - QDivisor.toRDivisor (Θ' - (b : ℚ)⁻¹ • (G' - D₀)) =
      ∑ j, (Fin.append (fun _ : Fin 1 => (m : ℝ)⁻¹) (-r₁)) j •
        Divisor.toRDivisor ((Fin.append (fun _ : Fin 1 => C₁) L₁) j) := by
    have h' := hsum'
    simp only [Fin.sum_univ_one] at h'
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.neg_apply, neg_smul,
      Finset.sum_neg_distrib, Fin.sum_univ_one]
    rw [← hsum₁, ← h']
    abel
  have hμ : IsMultiplicityAlong (ν ≫ sX)
      (QDivisor.toRDivisor Θ' - QDivisor.toRDivisor (Θ' - (b : ℚ)⁻¹ • (G' - D₀)))
      (Fin.append (fun _ : Fin 1 => (m : ℝ)⁻¹) (-r₁)) (Fin.append (fun _ : Fin 1 => C₁) L₁)
      E.valuation E
      (∑ j, (Fin.append (fun _ : Fin 1 => (m : ℝ)⁻¹) (-r₁)) j *
        ((Fin.append (fun _ : Fin 1 => C₂) L₁' j).coeff E.E : ℝ)) := by
    refine ⟨hX', hFc, rfl, ?_, hsumΘB, Fin.append (fun _ : Fin 1 => C₂) L₁', ?_, rfl⟩
    · refine Fin.addCases (fun j => ?_) (fun j => ?_)
      · simpa using hC₁c
      · simpa using hL₁c j
    · refine Fin.addCases (fun j => ?_) (fun j => ?_)
      · simp only [Fin.append_left]
        exact ⟨map_componentGenericPoint_notMem_supp_of_isDominant E.f C₁, hC₂⟩
      · simp only [Fin.append_right]
        exact hpb₁ j
  have hμ0 := hμ.nonneg (sub_nonneg.mpr hle)
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.neg_apply, neg_mul,
    Finset.sum_neg_distrib, Fin.sum_univ_one] at hμ0
  rw [ha₁eq]
  linarith

/-- **The boundary of a Fujino–Mori model is globally sub-klt.** Let `(C', σ, X', ν, f')` be a
Fujino–Mori model of `(f, Ω, Δ, b, φ)` with `(X, Δ)` klt, with derived data `Θ'`, `φ'` and `G'`.
Let `D₀ = f'^*D''` be the pull-back of the vertical minimum `D'' = D_{G'}` of `G'` along `f'`,
and `B' = Θ' - (1/b)(G' - D₀)`. Then, with `K_{X'} = div(ν^*Ω)`, `a_ℓ(F, X', B') > 0` for every
divisor `F` of `k(X')` with non-empty centre on `X'`. -/
@[mmp "thm_cbf_canonical_bundle_formula_discrepancy"]
public theorem IsFujinoMoriModel.pos_of_isLogDiscrepancy
    {k : Type u} [Field k] {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : X ⟶ Y} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} {Δ : QDivisor X}
    {b : ℕ} {φ : (RationalFunctions X)ˣ}
    {C' : Scheme.{u}} {sC : C' ⟶ Spec (.of k)} [IsIntegral C'] [IsLocallyNoetherian C']
    [IsNormal C'] {σ : C' ⟶ Y}
    {X' : Scheme.{u}} [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X']
    {ν : X' ⟶ X} [IsDominant ν] [LocallyOfFiniteType (ν ≫ sX)] {f' : X' ⟶ C'} [IsDominant f']
    {Θ' : QDivisor X'} {φ' : (RationalFunctions X')ˣ} {G' : QDivisor X'}
    (hM : IsFujinoMoriModel sX sY f n Ω Δ b φ sC σ ν f' Θ' φ' G')
    (hklt : IsKawamataLogTerminal sX n (divisorOfForm Ω) (QDivisor.toRDivisor Δ))
    {hD : ∀ Z : irreducibleComponents X',
      f' (componentGenericPoint X' Z) ∉ (verticalMinimum f' G').supp}
    {D₀ : QDivisor X'} (hD₀ : (verticalMinimum f' G').IsPullback f' hD D₀)
    (F : Valuation X'.functionField ℤᵐ⁰) (hF : HasNonemptyCenter k (ν ≫ sX) F) (a : ℝ)
    (ha : IsLogDiscrepancy (ν ≫ sX) n (divisorOfForm (pullbackRationalPluriForms sX ν Ω))
      (QDivisor.toRDivisor (Θ' - (b : ℚ)⁻¹ • (G' - D₀))) F a) :
    0 < a := by
  exact pos_of_isLogDiscrepancy_aux hM hklt hD₀ F a ha

end MMP.Flips
