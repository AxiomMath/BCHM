module
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepSequenceTransform
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepPrimeDivisors

/-!
# The reduced boundary along a sequence of steps of the minimal model program

Let `X₀ = X ⤏ X₁ ⤏ ⋯ ⤏ X_N` be a finite sequence of steps `φᵢ : Xᵢ ⤏ Xᵢ₊₁` of the
`(K_X + Δ)`-minimal model program over `U`, with boundaries `Δ₀ = Δ` and `Δᵢ₊₁ = φᵢ_* Δᵢ`, and
let `S = ⌊Δ⌋`. Then the transform `Sᵢ` of `S` on `Xᵢ` is the round-down `⌊Δᵢ⌋`, for every
`i ≤ N`.

For a step `φ : Xᵢ ⤏ Xᵢ₊₁`, every prime divisor of `Xᵢ₊₁` is the push-forward of exactly one
prime divisor of `Xᵢ`, so `⌊φ_* D⌋ = φ_* ⌊D⌋` for every `ℝ`-divisor `D` on `Xᵢ`.

## Main results

* `MMPSequence.transform_roundDown`: `Sᵢ = ⌊Δᵢ⌋` for `i ≤ N`.

## Implementation notes

The models of `MMPSequence` are indexed from `0`, so the last model `X_{N+1}` of [BCHM, §3.10]
has index `N`. `MMPSequence.transform_roundDown` holds for every index `i ≤ N`, and
[BCHM, §3.10] states the case `i = N`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.10
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Fourfold

variable {k : Type u} [Field k] {X U : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  {sU : U ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
  [LocallyOfFiniteType sX] {π : X ⟶ U} {d : ℕ} {K : Divisor X} {Δ : RDivisor X}

open Classical in
/-- The coefficients of a push-forward: the coefficient at `E` collects the coefficients of the
prime divisors whose transform is `E`. -/
private theorem coeff_transformDivisor_aux {X' Y' : Scheme.{u}} {R : Type*} [AddCommMonoid R]
    (φ : X'.RationalMap Y') (D : DivisorWithCoeffs R X') (E : Mori.PrimeDivisor Y') :
    RationalMap.transformDivisor φ D E =
      D.sum fun P r => if RationalMap.transformPrimeDivisor φ P = some E then r else 0 := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D D' h h' =>
    rw [map_add, Finsupp.add_apply, h, h', Finsupp.sum_add_index'] <;> intros <;> split_ifs <;>
      simp
  | single P r =>
    rw [Finsupp.sum_single_index (by split_ifs <;> rfl), RationalMap.transformDivisor_single]
    rcases hP : RationalMap.transformPrimeDivisor φ P with _ | E'
    · simp
    · by_cases hE : E' = E
      · subst hE; simp
      · simp [Finsupp.single_apply, hE]

/-- If `P` is the only prime divisor transformed to `Q`, the coefficient of `φ_* D` at `Q` is the
coefficient of `D` at `P`. -/
private theorem transformDivisor_apply_of_existsUnique {X' Y' : Scheme.{u}} {R : Type*}
    [AddCommMonoid R] (φ : X'.RationalMap Y') (D : DivisorWithCoeffs R X')
    {Q : Mori.PrimeDivisor Y'} {P : Mori.PrimeDivisor X'}
    (hP : RationalMap.transformPrimeDivisor φ P = some Q)
    (hu : ∀ P', RationalMap.transformPrimeDivisor φ P' = some Q → P' = P) :
    RationalMap.transformDivisor φ D Q = D P := by
  classical
  rw [coeff_transformDivisor_aux]
  rw [Finsupp.sum, Finset.sum_eq_single P]
  · simp [hP]
  · intro P' _ hne
    have : ¬ RationalMap.transformPrimeDivisor φ P' = some Q := fun h => hne (hu P' h)
    simp [this]
  · intro hP0
    simp only [Finsupp.mem_support_iff, not_not] at hP0
    simp [hP0]

/-- Push-forward along a map for which every prime divisor of the target has exactly one
preimage commutes with round-down. -/
private theorem transformDivisor_roundDown_aux {X' Y' : Scheme.{u}} {R : Type*}
    [Ring R] [LinearOrder R] [IsOrderedRing R] [FloorRing R] (φ : X'.RationalMap Y')
    (h : ∀ Q : Mori.PrimeDivisor Y',
      ∃! P : Mori.PrimeDivisor X', RationalMap.transformPrimeDivisor φ P = some Q)
    (D : DivisorWithCoeffs R X') :
    RationalMap.transformDivisor φ (DivisorWithCoeffs.roundDown D) =
      DivisorWithCoeffs.roundDown (RationalMap.transformDivisor φ D) := by
  ext Q
  obtain ⟨P, hP, hu⟩ := h Q
  rw [DivisorWithCoeffs.coeff_roundDown, DivisorWithCoeffs.coeff_apply,
    DivisorWithCoeffs.coeff_apply, transformDivisor_apply_of_existsUnique φ _ hP hu,
    transformDivisor_apply_of_existsUnique φ _ hP hu, ← DivisorWithCoeffs.coeff_apply,
    ← DivisorWithCoeffs.coeff_apply, DivisorWithCoeffs.coeff_roundDown]

/-- For a finite sequence `S` of steps of the `(K + Δ)`-minimal model program over `U` and an
index `i ≤ S.N`, the transform of `⌊Δ⌋` on the `i`-th model of `S` is the round-down of the
boundary `divisorSeq Δ S.ΔY i` on the `i`-th model. -/
@[mmp "lem_bcv_centre_ii_a"]
public theorem MMPSequence.transform_roundDown (S : MMPSequence sX sU π d K Δ) {i : ℕ}
    (hi : i ≤ S.N) :
    S.transform (DivisorWithCoeffs.roundDown Δ) i =
      DivisorWithCoeffs.roundDown (divisorSeq Δ S.ΔY i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hi' : i < S.N := hi
    have h1 : S.transform (DivisorWithCoeffs.roundDown Δ) (i + 1) =
        RationalMap.transformDivisor (S.φ i) (S.transform (DivisorWithCoeffs.roundDown Δ) i) :=
      rfl
    rw [h1, ih hi'.le]
    have h2 : divisorSeq Δ S.ΔY (i + 1) = S.ΔY i := rfl
    rw [h2, S.ΔY_eq i hi']
    exact transformDivisor_roundDown_aux (S.φ i)
      (IsMMPStep.existsUnique_transformPrimeDivisor_eq_some (S.isMMPStep i hi')) _

end MMP.BCHM
