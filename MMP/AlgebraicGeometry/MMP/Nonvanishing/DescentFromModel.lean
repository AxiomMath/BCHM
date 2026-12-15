module
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalence
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackPushforward
public import MMP.AlgebraicGeometry.Divisor.PrincipalDivisorPullbackDominant

/-!
# Non-vanishing descends from a birational model

Let `f : Y ⟶ X` be a proper birational morphism of normal varieties, `K_X + Δ` an `ℝ`-Cartier
divisor on `X` with pull-back `f^*(K_X + Δ)`, and `Θ`, `G`, `D_Y` `ℝ`-divisors on `Y` with
`f_* G = 0`, `D_Y ≥ 0`, `K_Y + Θ ∼_ℝ f^*(K_X + Δ) + G` and `K_Y + Θ ∼_ℝ D_Y`. Then
`K_X + Δ ∼_ℝ f_* D_Y` and `f_* D_Y ≥ 0`.

Subtracting the two relations gives `f^*(K_X + Δ) + G - D_Y = ∑ rᵢ div_Y(φᵢ)`; pushing forward,
`f_* f^*(K_X + Δ) = K_X + Δ`, `f_* G = 0` and `f_* div_Y(φ) = div_X(φ)`.

## Main results

* `BCHM.rLinearlyEquivalent_transformDivisor_and_nonneg`: `K_X + Δ ∼_ℝ f_* D_Y` and `f_* D_Y ≥ 0`.

## Implementation notes

The pull-back `f^*(K_X + Δ)` is a divisor `P` with `Flips.IsRCartierPullback f (K_X + Δ) P`; this
hypothesis also records that `K_X + Δ` is `ℝ`-Cartier. The push-forward `f_*` is the birational
transform `Mori.RationalMap.transformDivisor` along `f`.

In [BCHM] the pair `(X, Δ)` is a log pair (`BCHM.IsLogPair`), `K_X`, `K_Y` are canonical divisors
and `G ≥ 0`. The argument uses none of these: `K_Y + Θ` cancels when the two relations are
subtracted, and `f_* D_Y ≥ 0` only needs `D_Y ≥ 0`. So `K_X`, `K_Y` are arbitrary divisors, `Δ`,
`Θ`, `G` arbitrary `ℝ`-divisors, and the varieties are over an arbitrary field `k` rather than `ℂ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori

section Aux

variable {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
  [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]

private noncomputable def pullbackRingHom (π : Y ⟶ X) [IsDominant π] :
    RationalFunctions X →+* RationalFunctions Y :=
  (rationalFunctionsEquivFunctionField Y).symm.toRingHom.comp
    ((functionFieldMap π).comp (rationalFunctionsEquivFunctionField X).toRingHom)

private noncomputable def pullbackUnit (π : Y ⟶ X) [IsDominant π] (φ : (RationalFunctions X)ˣ) :
    (RationalFunctions Y)ˣ :=
  Units.map (pullbackRingHom π).toMonoidHom φ

private theorem pullbackUnit_surjective (π : Y ⟶ X) [IsDominant π] (hπ : IsBirationalMorphism π) :
    Function.Surjective (pullbackUnit π) := by
  have hb := hπ.functionFieldMap_bijective
  have hg : Function.Bijective (pullbackRingHom π) :=
    (rationalFunctionsEquivFunctionField Y).symm.bijective.comp
      (hb.comp (rationalFunctionsEquivFunctionField X).bijective)
  let e := RingEquiv.ofBijective _ hg
  intro χ
  exact ⟨(Units.mapEquiv e.toMulEquiv).symm χ, (Units.mapEquiv e.toMulEquiv).apply_symm_apply χ⟩

end Aux

private theorem transformDivisor_mapCoeffsAddMonoidHom_aux {X' Y' : Scheme.{u}} {R S : Type*}
    [AddCommGroup R] [AddCommGroup S] (f : R →+ S) (φ : X'.RationalMap Y')
    (D : DivisorWithCoeffs R X') :
    RationalMap.transformDivisor φ (DivisorWithCoeffs.mapCoeffsAddMonoidHom f D) =
      DivisorWithCoeffs.mapCoeffsAddMonoidHom f (RationalMap.transformDivisor φ D) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D D' h h' => simp only [map_add, h, h']
  | single P r =>
    have h1 : ∀ (Z : Scheme.{u}) (Q : Mori.PrimeDivisor Z),
        DivisorWithCoeffs.mapCoeffsAddMonoidHom f (Finsupp.single Q r) =
          Finsupp.single Q (f r) := fun Z Q => by
      rw [DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
      exact Finsupp.mapRange_single
    rw [h1, RationalMap.transformDivisor_single, RationalMap.transformDivisor_single]
    rcases RationalMap.transformPrimeDivisor φ P with _ | Q
    · exact (map_zero (DivisorWithCoeffs.mapCoeffsAddMonoidHom f)).symm
    · exact (h1 Y' Q).symm

private theorem transformDivisor_toRDivisor_aux {X' Y' : Scheme.{u}} (φ : X'.RationalMap Y')
    (D : Divisor X') :
    RationalMap.transformDivisor φ (Divisor.toRDivisor D) =
      Divisor.toRDivisor (RationalMap.transformDivisor φ D) :=
  transformDivisor_mapCoeffsAddMonoidHom_aux _ φ D

section Push

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
  [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y]

private theorem transformDivisor_nonneg (hX : IsNormalVariety k sX) {π : Y ⟶ X}
    (hY : IsNormalVariety k (π ≫ sX)) [IsProper π] (hπ : IsBirationalMorphism π)
    {E : RDivisor Y} (hE : 0 ≤ E) :
    0 ≤ RationalMap.transformDivisor (X := Y) π.toRationalMap E := by
  rw [Finsupp.le_def]
  intro P
  obtain ⟨E', -, -, htr⟩ := MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply
    hX hY hπ P
  rw [htr]
  exact (Finsupp.le_def.1 hE) E'

private theorem exists_transformDivisor_sum_principal (hX : IsNormalVariety k sX) {π : Y ⟶ X}
    (hY : IsNormalVariety k (π ≫ sX)) [IsProper π] (hπ : IsBirationalMorphism π)
    [IsIntegral X] [IsIntegral Y] [IsDominant π] {n : ℕ} (r : Fin n → ℝ)
    (χ : Fin n → (RationalFunctions Y)ˣ) :
    ∃ φ : Fin n → (RationalFunctions X)ˣ,
      RationalMap.transformDivisor (X := Y) π.toRationalMap
        (∑ i, r i • Divisor.toRDivisor (principalDivisor (χ i))) =
      ∑ i, r i • Divisor.toRDivisor (principalDivisor (φ i)) := by
  choose φ hφ using fun i => pullbackUnit_surjective π hπ (χ i)
  refine ⟨φ, ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : ∀ (c : ℝ) (D : RDivisor Y), RationalMap.transformDivisor π.toRationalMap (c • D) =
      c • RationalMap.transformDivisor π.toRationalMap D := fun c D =>
    (RationalMap.transformDivisorₗ ℝ π.toRationalMap).map_smul c D
  have h : RationalMap.transformDivisor (X := Y) π.toRationalMap
      (principalDivisor (pullbackUnit π (φ i))) = principalDivisor (φ i) :=
    MMP.Positivity.transformDivisor_of_isPullback_divisor hX hY hπ
      (Divisor.isCartier_principalDivisor _)
      (Divisor.isPullback_principalDivisor_functionFieldMap π (φ i))
  rw [hs, transformDivisor_toRDivisor_aux, ← hφ i, h]

end Push

/-- **Non-vanishing descends from a model.** Let `f : Y ⟶ X` be a proper birational morphism of
normal varieties over `k`, `K_X + Δ` an `ℝ`-divisor on `X` with pull-back `P = f^*(K_X + Δ)`, and
`Θ`, `G`, `D_Y` `ℝ`-divisors on `Y` with `f_* G = 0`, `D_Y ≥ 0`, `K_Y + Θ ∼_ℝ P + G` and
`K_Y + Θ ∼_ℝ D_Y`. Then `K_X + Δ ∼_ℝ f_* D_Y` and `f_* D_Y ≥ 0`. -/
@[mmp "lem_bnv_nonvanishing_pushforward"]
public theorem rLinearlyEquivalent_transformDivisor_and_nonneg {k : Type u} [Field k]
    {X Y : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y] {sX : X ⟶ Spec (.of k)}
    (hX : IsNormalVariety k sX) {f : Y ⟶ X} (hY : IsNormalVariety k (f ≫ sX)) [IsProper f]
    (hf : IsBirationalMorphism f) {K_X : Divisor X} {Δ : RDivisor X} {P : RDivisor Y}
    (hP : MMP.Flips.IsRCartierPullback f (Divisor.toRDivisor K_X + Δ) P)
    {K_Y : Divisor Y} {Θ G D_Y : RDivisor Y}
    (hfG : RationalMap.transformDivisor (X := Y) f.toRationalMap G = 0) (hD : 0 ≤ D_Y)
    (h₁ : (Divisor.toRDivisor K_Y + Θ).RLinearlyEquivalent (P + G))
    (h₂ : (Divisor.toRDivisor K_Y + Θ).RLinearlyEquivalent D_Y) :
    (Divisor.toRDivisor K_X + Δ).RLinearlyEquivalent
        (RationalMap.transformDivisor (X := Y) f.toRationalMap D_Y) ∧
      0 ≤ RationalMap.transformDivisor (X := Y) f.toRationalMap D_Y := by
  classical
  haveI := hX.1
  haveI := hY.1
  haveI : IsDominant f := hf.isDominant
  refine ⟨?_, transformDivisor_nonneg hX hY hf hD⟩
  obtain ⟨n₁, r₁, χ₁, e₁⟩ := h₁
  obtain ⟨n₂, r₂, χ₂, e₂⟩ := h₂
  obtain ⟨ψ₁, p₁⟩ := exists_transformDivisor_sum_principal hX hY hf r₁ χ₁
  obtain ⟨ψ₂, p₂⟩ := exists_transformDivisor_sum_principal hX hY hf r₂ χ₂
  have hDeq : D_Y = P + G + ∑ i, r₁ i • Divisor.toRDivisor (principalDivisor (χ₁ i)) -
      ∑ i, r₂ i • Divisor.toRDivisor (principalDivisor (χ₂ i)) := by
    rw [← e₁, ← e₂]; abel
  have key : RationalMap.transformDivisor (X := Y) f.toRationalMap D_Y =
      Divisor.toRDivisor K_X + Δ +
        ∑ i, r₁ i • Divisor.toRDivisor (principalDivisor (ψ₁ i)) -
      ∑ i, r₂ i • Divisor.toRDivisor (principalDivisor (ψ₂ i)) := by
    rw [hDeq, map_sub, map_add, map_add, MMP.Flips.transformDivisor_of_isRCartierPullback hX hY hf hP,
      hfG, p₁, p₂, add_zero]
  refine ⟨n₂ + n₁, Fin.append r₂ (fun i => - r₁ i), Fin.append ψ₂ ψ₁, ?_⟩
  rw [key, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, neg_smul, Finset.sum_neg_distrib]
  abel

end MMP.BCHM
