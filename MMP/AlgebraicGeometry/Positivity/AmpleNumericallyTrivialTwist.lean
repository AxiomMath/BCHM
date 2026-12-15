module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Intersection.NumericalEquivalenceOver
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleBasics

/-!
# Numerically trivial twists of ample divisors are ample

Let `X` be a normal projective variety over an algebraically closed field `k` of characteristic
zero, `A` an ample `ℝ`-divisor and `P` an `ℝ`-divisor on `X` with `P ≡ 0`. Then `A + P` is
ample. By Kleiman's criterion ampleness of an `ℝ`-Cartier divisor depends only on its
intersection numbers with curves, and `P` meets every curve with degree zero.

## Main results

* `Flips.IsRelativelyAmple.add_of_isWeilNumericallyEquivalentOver_zero`: if `A` is ample and
  `P ≡ 0`, then `A + P` is ample.

## Implementation notes

[BCHM] states this for a smooth projective variety over `ℂ`. Only normality of `X` is used, and the
argument (Kleiman's criterion for real Cartier divisors) works over any algebraically closed field
of characteristic zero, so the statement is made for an integral, locally Noetherian, quasi-compact
normal scheme `X` with a projective structure morphism `sX : X ⟶ Spec k`. Ampleness is
`Flips.IsRelativelyAmple` for `sX` (a positive real combination of ample Cartier divisors), and
`P ≡ 0` is numerical equivalence of `P` and `0` over `Spec k` along `sX`,
`Flips.IsWeilNumericallyEquivalentOver k sX sX P 0`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §3.1][BCHM]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

section Aux

attribute [-instance] AlgebraicGeometry.IsVariety.toIsIntegral

variable {k : Type} [Field k] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}

/-- Every proper curve has a normalization, of dimension at most one. -/
private theorem exists_curveNormalization' (C : ProperCurve sX) :
    ∃ (N : Scheme.{0}) (ν : N ⟶ C.scheme) (_ : IsCurveNormalization ν),
      topologicalKrullDim N ≤ 1 := by
  let p := C.ι ≫ sX
  have : AlgebraicGeometry.IsCurve k p := C.isCurve
  have hX := finite_irreducibleComponents_of_locallyOfFiniteType k p
  have hvar : AlgebraicGeometry.IsVariety k (normalizationOverField k p ≫ p) :=
    isVariety_normalizationOverField k p
  have : IsIntegral (normalizationSchemeOverField k p) := hvar.toIsIntegral
  have : IsFinite (normalizationOverField k p) := isFinite_normalizationOverField k p
  have hν : IsCurveNormalization (normalizationOverField k p) :=
    { isIntegral := inferInstance
      isNormal := Scheme.isNormal_normalizationScheme C.scheme hX
      isFinite := inferInstance
      isBirationalMorphism := by
        have : Finite (irreducibleComponents (normalizationSchemeOverField k p)) := by
          rw [irreducibleComponents_eq_singleton]; exact Set.finite_singleton _
        have : Finite (irreducibleComponents C.scheme) := by
          rw [irreducibleComponents_eq_singleton]; exact Set.finite_singleton _
        obtain ⟨U, V, hUV, hU, hV, hiso⟩ := exists_dense_opens_isIso_resLE_of_isBirational
          (normalizationOverField k p) (Scheme.isBirational_normalization C.scheme hX)
          (Or.inl ⟨inferInstance, inferInstance⟩)
        exact isBirationalMorphism_of_isIso_resLE _ U V hU.nonempty hV.nonempty hUV hiso }
  exact ⟨_, _, hν, (topologicalKrullDim_normalizationSchemeOverField k p).le.trans C.dim_le⟩

variable [QuasiCompact sX] [IsLocallyNoetherian X] [IsNormal X]

/-- Every presentation of an `ℝ`-divisor by Cartier divisors has an intersection number with a
proper curve. -/
private theorem exists_isRIntersectionNumber' (D : RDivisor X) {m : ℕ} (r : Fin m → ℝ)
    (L : Fin m → Divisor X) (hL : ∀ j, (L j).IsCartier)
    (hD : D = ∑ j, r j • Divisor.toRDivisor (L j)) (C : ProperCurve sX) :
    ∃ x : ℝ, IsRIntersectionNumber k sX D r L C x := by
  obtain ⟨N, ν, hν, hdim⟩ := exists_curveNormalization' C
  have := hν.isFinite
  haveI : IsProper ((ν ≫ C.ι) ≫ sX) := by rw [Category.assoc]; infer_instance
  exact ⟨∑ j, r j * ((L j).degreeOn k sX (ν ≫ C.ι) hdim (hL j) : ℝ), hL,
    fun j => (L j).degreeOn k sX (ν ≫ C.ι) hdim (hL j), hD,
    fun j => ⟨N, ν, hν, hdim, rfl⟩, rfl⟩

/-- A presentation of an `ℝ`-Cartier divisor by `Divisor.toRDivisor`. -/
private theorem exists_presentation' {D : RDivisor X} (hD : IsCartierCombination D) :
    ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X), (∀ j, (L j).IsCartier) ∧
      D = ∑ j, r j • Divisor.toRDivisor (L j) := by
  obtain ⟨m, r, L, hL, hD⟩ := hD
  exact ⟨m, r, L, hL, by simpa [MMP.Flips.toRDivisor_eq_mapCoeffs] using hD⟩

private theorem isCartierCombination_of_presentation' {D : RDivisor X} {m : ℕ}
    {r : Fin m → ℝ} {L : Fin m → Divisor X} (hL : ∀ j, (L j).IsCartier)
    (hD : D = ∑ j, r j • Divisor.toRDivisor (L j)) : IsCartierCombination D :=
  ⟨m, r, L, hL, by simpa [MMP.Flips.toRDivisor_eq_mapCoeffs] using hD⟩

private theorem isRIntersectionNumber_zero' (C : ProperCurve sX) :
    IsRIntersectionNumber k sX (0 : RDivisor X) (Fin.elim0 : Fin 0 → ℝ)
      (Fin.elim0 : Fin 0 → Divisor X) C 0 :=
  ⟨fun j => j.elim0, Fin.elim0, by simp, fun j => j.elim0, by simp⟩

/-- Adding a numerically trivial `ℝ`-divisor does not change numerical equivalence class. -/
private theorem isNumericallyEquivalentOver_add_of_isNumericallyTrivialOver {Y : Scheme.{0}}
    {f : X ⟶ Y} {A P : RDivisor X} (hA : IsCartierCombination A)
    (hP : IsNumericallyTrivialOver k sX f P) : IsNumericallyEquivalentOver k sX f (A + P) A := by
  obtain ⟨hPc, -, hPn⟩ := hP
  obtain ⟨mA, rA, LA, hLA, hAeq⟩ := exists_presentation' hA
  obtain ⟨mP, rP, LP, hLP, hPeq⟩ := exists_presentation' hPc
  refine ⟨?_, hA, fun C hC m₁ r₁ L₁ x₁ m₂ r₂ L₂ x₂ h₁ h₂ => ?_⟩
  · refine isCartierCombination_of_presentation' (r := Fin.append rA rP) (L := Fin.append LA LP)
      (fun j => ?_) ?_
    · refine Fin.addCases (motive := fun j => (Fin.append LA LP j).IsCartier)
        (fun i => by simpa using hLA i) (fun i => by simpa using hLP i) j
    · simp [Fin.sum_univ_add, hAeq, hPeq]
  · obtain ⟨y, hy⟩ := exists_isRIntersectionNumber' P rP LP hLP hPeq C
    have hy0 : y = 0 := hPn C hC mP rP LP y 0 Fin.elim0 Fin.elim0 0 hy
      (isRIntersectionNumber_zero' C)
    obtain ⟨x₂', hx₂'⟩ := exists_isRIntersectionNumber' A rA LA hLA hAeq C
    have hx : x₂ = x₂' := (IsRIntersectionNumber.eq_and_linear k sX C).1 A r₂ L₂ rA LA x₂ x₂' h₂
      hx₂'
    have hlin := (IsRIntersectionNumber.eq_and_linear k sX C).2 A P rA LA rP LP x₂' y 1 1 hx₂' hy
    rw [one_smul, one_smul] at hlin
    have := (IsRIntersectionNumber.eq_and_linear k sX C).1 (A + P) r₁ L₁ _ _ x₁ _ h₁ hlin
    rw [this, hy0, hx]
    ring

end Aux

/-- **Numerically trivial twists of ample divisors are ample.** Let `X` be a normal projective
variety over an algebraically closed field `k` of characteristic zero with structure morphism
`sX`, `A` an ample `ℝ`-divisor and `P` an `ℝ`-divisor on `X` with `P ≡ 0`. Then `A + P` is
ample. -/
@[mmp "lem_nak_ample_numerically_trivial_twist"]
public theorem IsRelativelyAmple.add_of_isWeilNumericallyEquivalentOver_zero
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    {sX : X ⟶ Spec (.of k)} (hX : IsGrothendieckProjective sX) {A P : RDivisor X}
    (hA : IsRelativelyAmple sX A) (hP : IsWeilNumericallyEquivalentOver k sX sX P 0) :
    IsRelativelyAmple sX (A + P) := by
  haveI : IsProper sX := hX.isProper
  haveI hXv : AlgebraicGeometry.IsVariety k sX :=
    { toIsIntegral := ‹_›, toIsSeparated := inferInstance,
      toLocallyOfFiniteType := inferInstance, toQuasiCompact := inferInstance }
  haveI hBv : AlgebraicGeometry.IsVariety k (𝟙 (Spec (.of k))) :=
    { toIsIntegral := inferInstance, toIsSeparated := inferInstance,
      toLocallyOfFiniteType := inferInstance, toQuasiCompact := inferInstance }
  haveI : IsNormal (Spec (.of k)) := isNormal_spec_of_isIntegrallyClosed _
  have hfs : sX ≫ 𝟙 (Spec (.of k)) = sX := Category.comp_id _
  have key := (relativelyAmple_basics (k := k) (X := Spec (.of k)) (Y := X) sX (𝟙 _)
    ⟨hXv, inferInstance⟩ ⟨hBv, inferInstance⟩ sX hfs).2.2.2.2.2
  have hAc : IsCartierCombination A := by
    obtain ⟨m, r, L, -, -, hL, hAeq⟩ := hA
    exact isCartierCombination_of_presentation' (fun j => (hL j).1) hAeq
  have hP' : IsNumericallyTrivialOver k sX sX P := by
    have : P - 0 = P := sub_zero P
    rw [IsWeilNumericallyEquivalentOver, this] at hP
    exact hP
  exact key hX (A + P) A (isNumericallyEquivalentOver_add_of_isNumericallyTrivialOver hAc hP') hA

end MMP.Flips

end
