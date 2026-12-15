module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrder
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Positivity.Ample.EffectiveAmpleSpan
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrderComponentsIndependent
public import MMP.AlgebraicGeometry.MMP.ExceptionalCodimensionCartier
public import MMP.AlgebraicGeometry.Divisor.SmoothWeilCartier
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree

/-!
# A pseudo-effective divisor has finitely many prime divisors of positive numerical order

Let `X` be a smooth projective variety over `ℂ`, with structure morphism `sX : X ⟶ Spec ℂ`, and
let `D` be a pseudo-effective `ℝ`-divisor on `X`. Only finitely many prime divisors `Γ` of `X` have
positive numerical order `σ_Γ(D) > 0`: the classes of these prime divisors are linearly independent
in the real vector space of `ℝ`-divisors on `X` modulo numerical equivalence, which is
finite-dimensional, so their number is at most its dimension.

## Main results

* `Mori.RDivisor.IsPseudoEffectiveOver.finite_setOf_sigma_pos`: for a pseudo-effective `D`, the set
  of prime divisors `Γ` with `σ_Γ(D) > 0` is finite.

## Implementation notes

The numerical order `σ_Γ(D)` is `Mori.DivisorOver.sigma` along the divisor `(X, 𝟙_X, Γ)` over `X`,
`Mori.DivisorOver.ofPrimeDivisor`, which needs `X` to be a normal variety; a smooth variety is one,
as `IsSmoothVariety` contains `IsVariety` and `IsNormal X` is assumed. The value `σ_Γ(D)` lies in
`[0, +∞]`, and positivity is the inequality `0 < σ_Γ(D)`. Pseudo-effectivity is
`Mori.RDivisor.IsPseudoEffectiveOver` along `sX`, which contains the projectivity of `sX`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §3.3][BCHM]
* [N. Nakayama, *Zariski-decomposition and abundance*][Nakayama2004], III.1
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RDivisor

/-- Every intersection number of the zero divisor vanishes. -/
private theorem eq_zero_of_isRIntersectionNumber_zero_aux {k : Type} [Field k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} [QuasiCompact sX] [IsLocallyNoetherian X] [IsNormal X]
    (C : ProperCurve sX) {m : ℕ} {r : Fin m → ℝ} {L : Fin m → Divisor X} {x : ℝ}
    (hx : Flips.IsRIntersectionNumber k sX 0 r L C x) : x = 0 := by
  have h0 := MMP.Flips.isRIntersectionNumber_sum_degreeOn k sX C (fun _ : Fin 0 => (0 : ℝ))
    (fun _ => 0) (fun i => i.elim0)
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at h0
  exact (Flips.IsRIntersectionNumber.eq_and_linear k sX C).1 _ _ _ _ _ _ _ hx h0

/-- The zero divisor is numerically trivial. -/
private theorem isNumericallyTrivialOver_zero_aux {k : Type} [Field k] {X W : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} [QuasiCompact sX] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] {f : X ⟶ W} (hCC : ∀ G : RDivisor X, Flips.IsCartierCombination G) :
    Flips.IsNumericallyTrivialOver k sX f 0 :=
  ⟨hCC 0, hCC 0, fun C _ _ _ _ x₁ _ _ _ x₂ hx₁ hx₂ => by
    rw [eq_zero_of_isRIntersectionNumber_zero_aux C hx₁,
      eq_zero_of_isRIntersectionNumber_zero_aux C hx₂]⟩

/-- Numerically trivial divisors are closed under real linear combinations. -/
private theorem isNumericallyTrivialOver_smul_add_smul_aux {k : Type} [Field k] {X W : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} [QuasiCompact sX] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] {f : X ⟶ W} (hCC : ∀ G : RDivisor X, Flips.IsCartierCombination G)
    {N₁ N₂ : RDivisor X} (h₁ : Flips.IsNumericallyTrivialOver k sX f N₁)
    (h₂ : Flips.IsNumericallyTrivialOver k sX f N₂) (a b : ℝ) :
    Flips.IsNumericallyTrivialOver k sX f (a • N₁ + b • N₂) := by
  refine ⟨hCC _, hCC 0, fun C hC _ _ _ _ _ _ _ x₂ hx₁ hx₂ => ?_⟩
  obtain ⟨_, _, _, y₁, hy₁⟩ := MMP.Flips.exists_isRIntersectionNumber (k := k) h₁.1 C
  obtain ⟨_, _, _, y₂, hy₂⟩ := MMP.Flips.exists_isRIntersectionNumber (k := k) h₂.1 C
  obtain ⟨_, _, _, z, hz⟩ := MMP.Flips.exists_isRIntersectionNumber (k := k) (hCC 0) C
  have e₁ : y₁ = z := h₁.2.2 C hC _ _ _ _ _ _ _ _ hy₁ hz
  have e₂ : y₂ = z := h₂.2.2 C hC _ _ _ _ _ _ _ _ hy₂ hz
  have hz0 := eq_zero_of_isRIntersectionNumber_zero_aux C hz
  have hsm := (Flips.IsRIntersectionNumber.eq_and_linear k sX C).2 _ _ _ _ _ _ _ _ a b hy₁ hy₂
  rw [(Flips.IsRIntersectionNumber.eq_and_linear k sX C).1 _ _ _ _ _ _ _ hx₁ hsm,
    eq_zero_of_isRIntersectionNumber_zero_aux C hx₂, e₁, e₂, hz0]
  ring

/-- **Finitely many prime divisors of positive numerical order.** Let `X` be a smooth projective
variety over `ℂ` with structure morphism `sX` and `D` a pseudo-effective `ℝ`-divisor on `X`. Then
the set of prime divisors `Γ` of `X` with `σ_Γ(D) > 0` is finite. -/
@[mmp "lem_nak_sigma_finitely_many"]
public theorem IsPseudoEffectiveOver.finite_setOf_sigma_pos {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {D : RDivisor X} (hD : D.IsPseudoEffectiveOver sX) :
    {Γ : PrimeDivisor X | 0 < (DivisorOver.ofPrimeDivisor ℂ
      (⟨inferInstance, inferInstance⟩ : IsNormalVariety ℂ sX) Γ).sigma D}.Finite := by
  classical
  haveI : IsIntegral X := inferInstance
  have hXn : IsNormalVariety ℂ sX := ⟨inferInstance, inferInstance⟩
  have hproj : MMP.Mori.IsProjectiveVariety ℂ sX :=
    (AlgebraicGeometry.isProjectiveVariety_iff ℂ _).2
      ⟨inferInstance, (isProjective_iff_isProjectiveMorphism_of_isAffine sX).1 hD.1⟩
  have hcart : ∀ G : Divisor X, G.IsCartier :=
    (Divisor.cartier_weil_dictionary_of_isSmoothVariety ℂ sX).1
  have hCC : ∀ G : RDivisor X, Flips.IsCartierCombination G := fun G =>
    Helpers_lem_bsl_snc_terminal.isCartierCombination_of_forall_isCartier hcart G
  have hQ : Fourfold.IsQFactorial sX := ⟨hXn, fun D => ⟨1, one_pos, by simpa using hcart D⟩⟩
  have hU : MMP.Mori.IsProjectiveVariety ℂ (𝟙 (Spec (CommRingCat.of ℂ))) := by
    have hv : AlgebraicGeometry.IsVariety ℂ (𝟙 (Spec (CommRingCat.of ℂ))) :=
      { toIsIntegral := inferInstance, toIsSeparated := inferInstance,
        toLocallyOfFiniteType := inferInstance, toQuasiCompact := inferInstance }
    exact (AlgebraicGeometry.isProjectiveVariety_iff ℂ _).2
      ⟨hv, MMP.isProjectiveMorphism_of_isClosedImmersion _⟩
  obtain ⟨p, H, -, -, hspan⟩ := Fourfold.IsQFactorial.exists_isRelativelyAmpleCartier_span hQ
    hproj hU (π := sX) (Category.comp_id sX)
  let T : Submodule ℝ (RDivisor X) :=
    { carrier := {N | Flips.IsNumericallyTrivialOver ℂ sX sX N}
      add_mem' := fun {N₁ N₂} h₁ h₂ => by
        have := isNumericallyTrivialOver_smul_add_smul_aux hCC h₁ h₂ 1 1
        simpa using this
      zero_mem' := isNumericallyTrivialOver_zero_aux hCC
      smul_mem' := fun c N h => by
        have := isNumericallyTrivialOver_smul_add_smul_aux hCC h h c 0
        simpa using this }
  have hmem : ∀ N, N ∈ T ↔ Flips.IsNumericallyTrivialOver ℂ sX sX N := fun N => Iff.rfl
  let v : PrimeDivisor X → RDivisor X ⧸ T := fun Γ => Submodule.Quotient.mk (Finsupp.single Γ 1)
  haveI : Module.Finite ℝ (RDivisor X ⧸ T) := by
    refine Module.Finite.of_surjective
      (Fintype.linearCombination ℝ (fun k : Fin p =>
        (Submodule.Quotient.mk (Divisor.toRDivisor (H k)) : RDivisor X ⧸ T))) ?_
    intro q
    obtain ⟨D', rfl⟩ := Submodule.Quotient.mk_surjective T q
    obtain ⟨c, hc⟩ := hspan D'
    refine ⟨c, ?_⟩
    rw [Fintype.linearCombination_apply]
    have h1 : ∑ i, c i • (Submodule.Quotient.mk (Divisor.toRDivisor (H i)) : RDivisor X ⧸ T) =
        Submodule.Quotient.mk (∑ i, c i • Divisor.toRDivisor (H i)) := by
      rw [← Submodule.mkQ_apply, map_sum]
      simp [Submodule.mkQ_apply]
    rw [h1]
    exact ((Submodule.Quotient.eq T).2 hc).symm
  set S : Set (PrimeDivisor X) := {Γ : PrimeDivisor X | 0 < (DivisorOver.ofPrimeDivisor ℂ
      (⟨inferInstance, inferInstance⟩ : IsNormalVariety ℂ sX) Γ).sigma D} with hS
  have hli : LinearIndependent ℝ (fun Γ : S => v Γ) := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have hsum : ∑ j ∈ s, g j • v j =
        Submodule.Quotient.mk (∑ j ∈ s, g j • Finsupp.single (j : PrimeDivisor X) (1 : ℝ)) := by
      rw [← Submodule.mkQ_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul]
      rfl
    rw [hsum, Submodule.Quotient.mk_eq_zero] at hg
    have hc : Flips.IsWeilNumericallyEquivalentOver ℂ sX sX
        (∑ j : s, Finsupp.single ((j : S) : PrimeDivisor X) (g j) : RDivisor X) 0 := by
      show Flips.IsNumericallyTrivialOver ℂ sX sX (_ - 0)
      rw [sub_zero]
      have e : (∑ j : s, Finsupp.single ((j : S) : PrimeDivisor X) (g j) : RDivisor X) =
          ∑ j ∈ s, g j • Finsupp.single (j : PrimeDivisor X) (1 : ℝ) := by
        rw [← Finset.sum_coe_sort s]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [e]
      exact hg
    have := IsPseudoEffectiveOver.eq_zero_of_sum_single_numericallyTrivial hD
      (ι := s) (Γ := fun j : s => ((j : S) : PrimeDivisor X))
      (fun j₁ j₂ h => Subtype.ext (Subtype.ext h))
      (fun j => (j : S).2) (c := fun j => g j) hc
    exact congrFun this ⟨i, hi⟩
  haveI := hli.finite
  exact Set.toFinite S

end MMP.Mori.RDivisor

end
