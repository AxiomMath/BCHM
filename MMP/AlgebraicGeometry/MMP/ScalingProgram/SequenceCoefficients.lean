module
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepSequenceTransform
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardValuation
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepBirationalContraction
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepPrimeDivisors

/-!
# Coefficients of transforms along a sequence of steps of the minimal model program

Let `X₀ = X ⤏ X₁ ⤏ ⋯ ⤏ X_N` be a finite sequence of steps `φₖ : Xₖ ⤏ Xₖ₊₁` of the
`(K_X + Δ)`-minimal model program over `U`, let `i ≤ j ≤ N` and let `Q` be a prime divisor of
`Xⱼ`. Then there is a prime divisor `P` of `Xᵢ` with `ord_P = ord_Q` such that, for every divisor
`D` on `X`, the coefficient of the transform `Dⱼ` at `Q` is the coefficient of `Dᵢ` at `P`.

## Main results

* `BCHM.MMPSequence.exists_primeDivisor_transform_apply_eq`: the prime divisor `P` of `Xᵢ`
  corresponding to a prime divisor `Q` of `Xⱼ`.

## Implementation notes

The models are indexed from `0`, as in `BCHM.MMPSequence`, so `0 ≤ i ≤ j ≤ N` here is
`1 ≤ i ≤ j ≤ N + 1` in [BCHM].

The function fields of `Xᵢ` and `Xⱼ` are identified through the steps between them: for each
step, `θₖ : k(Xₖ₊₁) → k(Xₖ)` is the field homomorphism induced by `φₖ`, that is,
`Spec θₖ` followed by the generic point of `Xₖ₊₁` is the generic point of `φₖ`
(`AlgebraicGeometry.Scheme.RationalMap.fromFunctionField`). A valuation `v` of `k(Xₖ)`
corresponds to the valuation `v ∘ θₖ` of `k(Xₖ₊₁)`, and `ord_P = ord_Q` says that transporting
`ord_P` along `θᵢ, …, θⱼ₋₁` gives `ord_Q`: every family `(vₖ)` of valuations with `vᵢ = ord_P`
and `vₖ₊₁ = vₖ ∘ θₖ` for `i ≤ k < j` has `vⱼ = ord_Q`.

The coefficients lie in an arbitrary additive commutative monoid `R`; [BCHM] takes `R = ℝ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.10
-/

open CategoryTheory AlgebraicGeometry
open scoped WithZero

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

private lemma isSeparated_of_isVariety' {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} (hX : AlgebraicGeometry.IsVariety k sX) : X.IsSeparated := by
  haveI : IsSeparated sX := hX.toIsSeparated
  have : IsSeparated (X ↘ ⊤_ Scheme) := by
    rw [show (X ↘ ⊤_ Scheme) = sX ≫ (Spec (.of k) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  exact ⟨this⟩

/-- Let `S` be a finite sequence of steps `φₖ : Xₖ ⤏ Xₖ₊₁` of the `(K + Δ)`-minimal model program
over `U`, with models `Xₖ = modelSeq X S.Y k`, let `i ≤ j ≤ S.N` and let `Q` be a prime divisor of
`Xⱼ`. Then there is a prime divisor `P` of `Xᵢ` such that

* `ord_P = ord_Q`: for any field homomorphisms `θₖ : k(Xₖ₊₁) → k(Xₖ)` induced by the steps `φₖ`,
  `i ≤ k < j`, every family of valuations `vₖ` of `k(Xₖ)` with `vᵢ = ord_P` and
  `vₖ₊₁ = vₖ ∘ θₖ` has `vⱼ = ord_Q`;
* for every divisor `D` on `X`, the coefficient of its transform `Dⱼ` at `Q` is the coefficient
  of `Dᵢ` at `P`. -/
@[mmp "lem_bcv_scaling_sequence_coefficients"]
public theorem MMPSequence.exists_primeDivisor_transform_apply_eq
    (S : MMPSequence sX sU π d K Δ) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ S.N)
    (Q : Mori.PrimeDivisor (modelSeq X S.Y j)) :
    ∃ P : Mori.PrimeDivisor (modelSeq X S.Y i),
      (∀ θ : ∀ n, (S.Y n).functionField →+* (modelSeq X S.Y n).functionField,
        (∀ n, i ≤ n → n < j →
          Spec.map (CommRingCat.ofHom (θ n)) ≫ (S.Y n).fromSpecStalk (genericPoint (S.Y n)) =
            (S.φ n).fromFunctionField) →
        ∀ v : ∀ n, Valuation (modelSeq X S.Y n).functionField ℤᵐ⁰,
          v i = P.divisorialValuation →
          (∀ n, i ≤ n → n < j → v (n + 1) = (v n).comap (θ n)) →
          v j = Q.divisorialValuation) ∧
      ∀ {R : Type*} [AddCommMonoid R] (D : DivisorWithCoeffs R X),
        S.transform D j Q = S.transform D i P := by
  revert hj Q
  induction j, hij using Nat.le_induction with
  | base => exact fun _ Q => ⟨Q, fun _ _ v hv _ => hv, fun D => rfl⟩
  | succ j hij ih =>
    intro hj Q
    have hj' : j < S.N := hj
    have hstep := S.isMMPStep j hj'
    obtain ⟨P', hP', hu⟩ := IsMMPStep.existsUnique_transformPrimeDivisor_eq_some hstep Q
    obtain ⟨P, hord, hcoef⟩ := ih hj'.le P'
    haveI : (S.Y j).IsSeparated := isSeparated_of_isVariety' hstep.isNormalVariety.1
    refine ⟨P, ?_, ?_⟩
    · intro θ hθ v hv hvs
      have h1 := hord θ (fun n h1 h2 => hθ n h1 (by omega)) v hv
        (fun n h1 h2 => hvs n h1 (by omega))
      have h2 := hvs j hij (Nat.lt_succ_self j)
      rw [h2, h1]
      exact RationalMap.IsBirational.divisorialValuation_comap_eq
        hstep.isBirationalContractionOver.isBirational (θ j)
        (hθ j hij (Nat.lt_succ_self j)) hP'
    · intro R _ D
      have h1 : S.transform D (j + 1) = RationalMap.transformDivisor (S.φ j) (S.transform D j) :=
        rfl
      rw [h1]
      exact (transformDivisor_apply_of_existsUnique (S.φ j) (S.transform D j) hP' hu).trans
        (hcoef D)

end MMP.BCHM
