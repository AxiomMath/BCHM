module
public import MMP.AlgebraicGeometry.Divisor.LinearEquivalence.RationalLinearSystem
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackPushforward
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackLinear
public import MMP.AlgebraicGeometry.Divisor.PrincipalDivisorPullbackDominant
public import MMP.AlgebraicGeometry.MMP.Fourfold.FixedParts

/-!
# Effective `ℚ`-representatives under a birational pull-back

Let `π : Y ⟶ X` be a proper birational morphism of normal varieties, `D` an `ℝ`-Cartier divisor
on `X` with pull-back `π^*D`, and `G ≥ 0` an `ℝ`-divisor on `Y` with `π_* G = 0`. Then the
`ℚ`-linear system of `π^*D + G` consists exactly of the divisors `π^*D' + G` with
`D' ∈ |D|_ℚ`:
`|π^*D + G|_ℚ = {π^*D' + G | D' ∈ |D|_ℚ}`.

The inclusion `⊇` pulls back a relation `D' - D = ∑ qᵢ div_X(φᵢ)`; the inclusion `⊆` pushes
forward a relation `D'' - π^*D - G = ∑ qᵢ div_Y(φᵢ)`, using `π_* π^*D = D`, `π_* G = 0` and
`π_* div_Y(φ) = div_X(φ)`.

## Main results

* `Mori.RDivisor.rationalLinearSystem_add_eq_of_isRCartierPullback`:
  `|π^*D + G|_ℚ = {π^*D' + G | D' ∈ |D|_ℚ}`.

## Implementation notes

[Nakayama2004] proves `|π^*D + G|_ℚ = {π^*D' + G | D' ∈ |D|_ℚ}` for smooth projective complex
varieties. Nakayama's proof only uses that `X` and `Y` are normal varieties over a field `k`, that
`π` is proper and birational, and that `D` is `ℝ`-Cartier, and the theorem is stated here in that
generality; for smooth projective varieties every `ℝ`-divisor is `ℝ`-Cartier and `π` is proper
because `Y` is proper and `X` separated.

The pull-back of an `ℝ`-Cartier divisor is the relation `Flips.IsRCartierPullback π D P` ("`P`
is a pull-back of `D` along `π`"), unique by `Flips.IsRCartierPullback.eq`. In the statement,
`π^*D` is a divisor `P` with `IsRCartierPullback π D P`, and `π^*D' + G` is a divisor `P' + G` with
`IsRCartierPullback π D' P'`. The push-forward `π_*` is the birational transform
`Mori.RationalMap.transformDivisor` along `π`.

## References

* [N. Nakayama, *Zariski-decomposition and abundance*][Nakayama2004]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RDivisor

section Aux

variable {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
  [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]

/-- The ring homomorphism `K(X) →+* K(Y)` of rational functions induced by `π`. -/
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
  exact fun χ => ⟨(Units.mapEquiv e.toMulEquiv).symm χ,
    (Units.mapEquiv e.toMulEquiv).apply_symm_apply χ⟩

private theorem isRCartierPullback_principal (π : Y ⟶ X) [IsDominant π]
    (φ : (RationalFunctions X)ˣ) :
    MMP.Flips.IsRCartierPullback π (Divisor.toRDivisor (principalDivisor φ))
      (Divisor.toRDivisor (principalDivisor (pullbackUnit π φ))) := by
  have hp : (principalDivisor φ).IsPullback π
      (MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant π _)
      (principalDivisor (pullbackUnit π φ)) :=
    Divisor.isPullback_principalDivisor_functionFieldMap π φ
  exact ⟨1, fun _ => 1, fun _ => principalDivisor φ,
    fun _ => principalDivisor (pullbackUnit π φ), fun _ => Divisor.isCartier_principalDivisor φ,
    by simp, fun _ => ⟨_, hp⟩, by simp⟩

private theorem isRCartierPullback_add_sum_principal (π : Y ⟶ X) [IsDominant π] {D : RDivisor X}
    {P : RDivisor Y} (hP : MMP.Flips.IsRCartierPullback π D P) {n : ℕ} (q : Fin n → ℚ)
    (φ : Fin n → (RationalFunctions X)ˣ) (s : Finset (Fin n)) :
    MMP.Flips.IsRCartierPullback π
      (D + ∑ i ∈ s, (q i : ℝ) • Divisor.toRDivisor (principalDivisor (φ i)))
      (P + ∑ i ∈ s, (q i : ℝ) • Divisor.toRDivisor (principalDivisor (pullbackUnit π (φ i)))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hP
  | insert j s hj ih =>
    have := MMP.Flips.IsRCartierPullback.smul_add_smul ih
      (isRCartierPullback_principal π (φ j)) 1 (q j : ℝ)
    simpa only [Finset.sum_insert hj, one_smul, add_assoc, add_comm, add_left_comm] using this

private theorem isRCartier_of_isRCartierPullback {π : Y ⟶ X} {D : RDivisor X} {P : RDivisor Y}
    (h : MMP.Flips.IsRCartierPullback π D P) : MMP.Fourfold.RDivisor.IsRCartier D := by
  obtain ⟨m, r, L, L', hL, hD, -, -⟩ := h
  exact ⟨m, r, L, hL, fun Γ => by rw [hD, MMP.Fourfold.coeff_sum_smul_toRDivisor]⟩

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

private theorem transformDivisor_sum_principal (hX : IsNormalVariety k sX) {π : Y ⟶ X}
    (hY : IsNormalVariety k (π ≫ sX)) [IsProper π] (hπ : IsBirationalMorphism π)
    [IsIntegral X] [IsIntegral Y] [IsDominant π] {n : ℕ} (q : Fin n → ℚ)
    (φ : Fin n → (RationalFunctions X)ˣ) :
    RationalMap.transformDivisor (X := Y) π.toRationalMap
      (∑ i, (q i : ℝ) • Divisor.toRDivisor (principalDivisor (pullbackUnit π (φ i)))) =
      ∑ i, (q i : ℝ) • Divisor.toRDivisor (principalDivisor (φ i)) := by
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
  rw [hs, transformDivisor_toRDivisor_aux, h]

end Push

/-- **Effective `ℚ`-representatives under a birational pull-back.** Let `π : Y ⟶ X` be a proper
birational morphism of normal varieties over `k`, `D` an `ℝ`-divisor on `X` with pull-back
`P = π^*D`, and `G ≥ 0` an `ℝ`-divisor on `Y` with `π_* G = 0`. Then
`|P + G|_ℚ = {P' + G | P' = π^*D', D' ∈ |D|_ℚ}`. -/
@[mmp "lem_nak_representatives_pullback"]
public theorem rationalLinearSystem_add_eq_of_isRCartierPullback {k : Type u} [Field k]
    {X Y : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y] {sX : X ⟶ Spec (.of k)}
    (hX : IsNormalVariety k sX) {π : Y ⟶ X} (hY : IsNormalVariety k (π ≫ sX)) [IsProper π]
    (hπ : IsBirationalMorphism π) {D : RDivisor X} {P : RDivisor Y}
    (hP : MMP.Flips.IsRCartierPullback π D P) {G : RDivisor Y} (hG : 0 ≤ G)
    (hπG : RationalMap.transformDivisor (X := Y) π.toRationalMap G = 0) :
    rationalLinearSystem (P + G) =
      {E | ∃ D' ∈ rationalLinearSystem D, ∃ P', MMP.Flips.IsRCartierPullback π D' P' ∧
        E = P' + G} := by
  classical
  haveI := hX.1
  haveI := hY.1
  haveI : IsDominant π := hπ.isDominant
  ext E
  constructor
  · rintro ⟨hE0, n, q, χ, hE⟩
    choose φ hφ using fun i => pullbackUnit_surjective π hπ (χ i)
    have hE2 : E - (P + G) =
        ∑ i, (q i : ℝ) • Divisor.toRDivisor (principalDivisor (pullbackUnit π (φ i))) := by
      simpa only [hφ] using hE
    have hE' := sub_eq_iff_eq_add'.1 hE2
    have hpush : RationalMap.transformDivisor (X := Y) π.toRationalMap E =
        D + ∑ i, (q i : ℝ) • Divisor.toRDivisor (principalDivisor (φ i)) := by
      rw [hE', map_add, map_add, MMP.Flips.transformDivisor_of_isRCartierPullback hX hY hπ hP, hπG,
        transformDivisor_sum_principal hX hY hπ q φ, add_zero]
    refine ⟨RationalMap.transformDivisor (X := Y) π.toRationalMap E,
      ⟨transformDivisor_nonneg hX hY hπ hE0, n, q, φ, ?_⟩,
      P + ∑ i, (q i : ℝ) • Divisor.toRDivisor (principalDivisor (pullbackUnit π (φ i))), ?_, ?_⟩
    · rw [hpush]
      abel
    · rw [hpush]
      exact isRCartierPullback_add_sum_principal π hP q φ Finset.univ
    · rw [hE']
      abel
  · rintro ⟨D', ⟨hD0, n, q, φ, hD'⟩, P', hP', rfl⟩
    have hD'eq := sub_eq_iff_eq_add'.1 hD'
    have hP'eq : P' = P + ∑ i, (q i : ℝ) •
        Divisor.toRDivisor (principalDivisor (pullbackUnit π (φ i))) := by
      have := isRCartierPullback_add_sum_principal π hP q φ Finset.univ
      rw [← hD'eq] at this
      exact MMP.Flips.IsRCartierPullback.eq π hP' this
    have heff : 0 ≤ P' :=
      (MMP.Fourfold.isEffective_of_isRCartierPullback π (isRCartier_of_isRCartierPullback hP')
        hD0).2 P' hP'
    refine ⟨add_nonneg heff hG, n, q, fun i => pullbackUnit π (φ i), ?_⟩
    rw [hP'eq]
    abel

end MMP.Mori.RDivisor
