module
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.NonIsoNearPersists
public import MMP.AlgebraicGeometry.Morphisms.Birational.NearDivisor.IsIsoNearComp

/-!
# A composite which is an isomorphism near a divisor has isomorphic steps near it

Let `X₀ = X ⤏ X₁ ⤏ ⋯ ⤏ X_N` be a finite sequence of steps `φᵢ : Xᵢ ⤏ Xᵢ₊₁` of the minimal
model program for `K_X + Δ` over `U`, let `a ≤ b ≤ N`, and let `Tₐ, …, T_b` be prime divisors
with `Tᵢ ⊆ Xᵢ` and `Tᵢ₊₁ = φᵢ_* Tᵢ` for `a ≤ i < b`. If the composite
`ψₐ_b = φ_{b-1} ∘ ⋯ ∘ φₐ` is an isomorphism near `Tₐ`, then every step `φᵢ`, `a ≤ i < b`, is an
isomorphism near `Tᵢ`.

The proof is by induction on `b - a`. If `φₐ` were not an isomorphism near `Tₐ`, neither would
be `ψₐ_b` (`MMPSequence.not_isIsoNear_composite`). So `φₐ` restricts to an isomorphism of opens
`Oₐ ≅ Oₐ'` with `Tₐ ⊆ Oₐ`; as `Tₐ` is proper, its image is closed in `Xₐ₊₁` and is the
transform `Tₐ₊₁`, and `ψₐ₊₁,_b = ψₐ_b ∘ φₐ⁻¹` is an isomorphism near `Tₐ₊₁`.

## Main results

* `MMPSequence.isIsoNear_of_isIsoNear_composite`: if `ψₐ_b` is an isomorphism near `Tₐ`, then
  `φₘ` is an isomorphism near `Tₘ` for `a ≤ m < b`.

## Implementation notes

* The models are indexed from `0`, as in `MMPSequence`: the indices `1 ≤ i ≤ N + 1` of [BCHM]
  become `0 ≤ i ≤ N`, the step `φᵢ` is `S.φ i` and the composite `ψᵢⱼ` is `S.composite i j`.
* [BCHM] treats the whole sequence, starting from a prime divisor `T₀` of `X` whose transforms
  `T₁, …, T_N` (`MMPSequence.transform`) are prime divisors. Here the sequence is cut to the
  steps `a ≤ i < b`, and the transforms are given as a family `T` with
  `(S.φ i).transformPrimeDivisor (T i) = some (T (i + 1))` for `a ≤ i < b`; for `a = 0`,
  `b = N` this is the statement that `S.transform (Finsupp.single (T 0) 1) i` is the prime
  divisor `T i` for every `i ≤ N`. The cut form is the one [BCHM] applies, to the steps
  `φᵢ₊₁, …, φᵢ'` of a longer sequence.
* A prime divisor `Tᵢ` is identified with its support `(T i).support` as a subset of `Xᵢ`.
* The base field is `ℂ`, as in [BCHM], and as in `MMPSequence.not_isIsoNear_composite`, on
  which the argument rests.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.10
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Fourfold

section Aux

variable {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
  {π : X ⟶ U} {d : ℕ} {K : Divisor X} {Δ : RDivisor X}

/-- Each step of a sequence is a dominant rational map. -/
private theorem phi_isDominant_aux (S : MMPSequence sX sU π d K Δ) {m : ℕ} (hm : m < S.N) :
    (S.φ m).IsDominant := by
  have hb : Mori.RationalMap.IsBirational (S.φ m) := by
    rcases (S.isMMPStep m hm).divisorial_or_flip with ⟨-, -, h⟩ | h
    · exact h.1
    · exact h.isFlip.isModificationOf.1
  obtain ⟨e, he⟩ := hb
  rw [← he]
  haveI : IsDominant e.toPartialMap.hom := by
    change IsDominant (e.iso.hom ≫ e.target.ι)
    haveI : IsDominant e.target.ι := Opens.isDominant_ι e.dense_target
    infer_instance
  exact inferInstanceAs (e.toPartialMap.toRationalMap.IsDominant)

/-- The composite of a sequence of steps starts with the first step. -/
private theorem composite_succ_aux (S : MMPSequence sX sU π d K Δ) {i j : ℕ} (hij : i < j)
    (hj : j ≤ S.N) :
    haveI := phi_isDominant_aux S (lt_of_lt_of_le hij hj)
    S.composite i j hij.le hj = (S.φ i).comp (S.composite (i+1) j hij hj) := by
  unfold MMPSequence.composite
  rw [Nat.decreasingInduction_succ_left]

/-- The identity of a model of a sequence transforms a prime divisor to itself. -/
private theorem transformPrimeDivisor_id_aux (S : MMPSequence sX sU π d K Δ) {a : ℕ}
    (ha : a ≤ S.N) (P : Mori.PrimeDivisor (modelSeq X S.Y a)) :
    RationalMap.transformPrimeDivisor (Scheme.RationalMap.id (modelSeq X S.Y a)) P = some P := by
  have hX := S.isNormalVariety a ha
  haveI : IsIntegral (modelSeq X S.Y a) := hX.1.toIsIntegral
  haveI : IsSeparated (modelStr sX S.sY a) := hX.1.toIsSeparated
  haveI : IsSeparated (modelSeq X S.Y a ↘ ⊤_ Scheme) := by
    rw [show (modelSeq X S.Y a ↘ ⊤_ Scheme) =
      modelStr sX S.sY a ≫ (Spec (.of ℂ) ↘ ⊤_ Scheme) from Limits.terminal.hom_ext _ _]
    infer_instance
  exact (Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff (𝟙 _) P P).mpr rfl

/-- The identity of a model of a sequence is a birational contraction over `U`. -/
private theorem isBirationalContractionOver_id_aux (S : MMPSequence sX sU π d K Δ) {a : ℕ}
    (ha : a < S.N) :
    BCHM.RationalMap.IsBirationalContractionOver (modelMap π S.πY a) (modelMap π S.πY a)
      (Scheme.RationalMap.id (modelSeq X S.Y a)) := by
  have hbc := (S.isMMPStep a ha).isBirationalContractionOver
  have hπ : IsGrothendieckProjective (modelMap π S.πY a) := hbc.isGrothendieckProjective
  haveI : IsProper (modelMap π S.πY a) := IsProjective.isProper hπ
  have hX := S.isNormalVariety a ha.le
  haveI : IsIntegral (modelSeq X S.Y a) := hX.1.toIsIntegral
  haveI : IsSeparated (modelStr sX S.sY a) := hX.1.toIsSeparated
  haveI : IsSeparated (modelSeq X S.Y a ↘ ⊤_ Scheme) := by
    rw [show (modelSeq X S.Y a ↘ ⊤_ Scheme) =
      modelStr sX S.sY a ≫ (Spec (.of ℂ) ↘ ⊤_ Scheme) from Limits.terminal.hom_ext _ _]
    infer_instance
  have hover : Flips.RationalMap.IsOver (modelMap π S.πY a) (modelMap π S.πY a)
      (Scheme.RationalMap.id (modelSeq X S.Y a)) := by
    unfold Flips.RationalMap.IsOver
    rw [Scheme.RationalMap.id, ← Scheme.RationalMap.compHom_toRationalMap,
      Scheme.PartialMap.id_compHom]
  refine ⟨hπ, hπ, Mori.RationalMap.isBirational_id, hover,
    Flips.RationalMap.isMorphismInCodimOne_of_isOver hX _ _ _ hover, ?_⟩
  intro F hF
  exact hF F ((Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff (𝟙 _) F F).mpr rfl)

end Aux

/-- **A composite which is an isomorphism near a divisor has isomorphic steps near it.** Let `S`
be a finite sequence of steps `φᵢ : Xᵢ ⤏ Xᵢ₊₁` of the minimal model program for `K + Δ` over
`U`, over `ℂ`, let `a ≤ b ≤ N`, and let `T i` be prime divisors of `Xᵢ` with
`T (i + 1) = φᵢ_* (T i)` for `a ≤ i < b`. If the composite `ψₐ_b : Xₐ ⤏ X_b` is an isomorphism
near `T a`, then `φₘ` is an isomorphism near `T m` for every `a ≤ m < b`. -/
@[mmp "lem_bsl_iso_near_intermediate"]
public theorem MMPSequence.isIsoNear_of_isIsoNear_composite
    {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {π : X ⟶ U} {d : ℕ} {K : Divisor X} {Δ : RDivisor X}
    (S : MMPSequence sX sU π d K Δ) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ S.N)
    (T : ∀ i, Mori.PrimeDivisor (modelSeq X S.Y i))
    (hT : ∀ i, a ≤ i → i < b →
      RationalMap.transformPrimeDivisor (S.φ i) (T i) = some (T (i + 1)))
    (hψ : RationalMap.IsIsoNear (S.composite a b hab hb) (T a).support)
    {m : ℕ} (ham : a ≤ m) (hmb : m < b) :
    RationalMap.IsIsoNear (S.φ m) (T m).support := by
  obtain ⟨n, hn⟩ : ∃ n, a + n = m := ⟨m - a, by omega⟩
  induction n generalizing a with
  | zero =>
    have hm : a = m := by omega
    subst hm
    by_contra hφ
    exact S.not_isIsoNear_composite hmb hb hφ hψ
  | succ n ih =>
    have haN : a < S.N := lt_of_lt_of_le (by omega : a < b) hb
    have hab' : a < b := by omega
    have hφ : RationalMap.IsIsoNear (S.φ a) (T a).support := by
      by_contra hφ
      exact S.not_isIsoNear_composite hab' hb hφ hψ
    haveI : Scheme.RationalMap.IsDominant (X := modelSeq X S.Y a) (Y := modelSeq X S.Y (a + 1))
        (S.φ a) := phi_isDominant_aux S haN
    haveI := S.isProjectiveVariety_base
    haveI : IsSeparated sU := inferInstance
    haveI : U.IsSeparated := ⟨by rw [← Limits.terminal.comp_from sU]; infer_instance⟩
    have hbc := (S.isMMPStep a haN).isBirationalContractionOver
    rw [S.fY_comp_eq a haN] at hbc
    have hnext : RationalMap.IsIsoNear (S.composite (a + 1) b hab' hb) (T (a + 1)).support := by
      refine RationalMap.isIsoNear_support_of_comp_eq
        (π := modelMap π S.πY a) (π₀ := modelMap π S.πY a) (π₁ := modelMap π S.πY (a + 1))
        (φ₀ := Scheme.RationalMap.id (modelSeq X S.Y a)) (φ₁ := S.φ a)
        (φ₂ := S.composite a b hab hb)
        (isBirationalContractionOver_id_aux S haN) hbc ?_ (hT a le_rfl hab')
        (χ₁ := S.φ a) (χ₂ := S.composite a b hab hb) (χ := S.composite (a + 1) b hab' hb)
        (Scheme.RationalMap.id_comp _) (Scheme.RationalMap.id_comp _)
        (composite_succ_aux S hab' hb).symm hφ hψ
      exact transformPrimeDivisor_id_aux S haN.le (T a)
    exact ih (a := a + 1) hab' (fun i h1 h2 => hT i (by omega) h2) hnext (by omega) (by omega)

end MMP.BCHM
