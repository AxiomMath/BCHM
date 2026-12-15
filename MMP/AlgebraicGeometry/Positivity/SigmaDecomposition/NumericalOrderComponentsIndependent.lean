module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrder
public import MMP.AlgebraicGeometry.Intersection.NumericalEquivalenceOver
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Positivity.PseudoEffective.EffectivePseudoEffective
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.OrderPrimeDivisor
public import MMP.AlgebraicGeometry.Positivity.PseudoEffective.Add
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrderEffectiveBound
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrderFinite
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrderNumerical
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrderSubadditive
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrderSub
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrderSubPseudoEffective
public import MMP.AlgebraicGeometry.MMP.ExceptionalCodimensionCartier
public import MMP.AlgebraicGeometry.Divisor.SmoothWeilCartier
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree

/-!
# Prime divisors of positive numerical order are numerically independent

Let `X` be a smooth projective variety over `ℂ`, `D` a pseudo-effective `ℝ`-divisor on `X` and
`Γ₁, …, Γₖ` distinct prime divisors of `X` such that the numerical order `σ_{Γᵢ}(D)` of `D` along
`Γᵢ` is positive for every `i`. If real numbers `c₁, …, cₖ` are such that the `ℝ`-divisor `∑ cᵢ Γᵢ`
is numerically equivalent to zero, written `∑ cᵢ Γᵢ ≡ 0`, then `c₁ = ⋯ = cₖ = 0`: the prime
divisors along which `D` has positive numerical order are numerically independent.

## Main results

* `Mori.RDivisor.IsPseudoEffectiveOver.eq_zero_of_sum_single_numericallyTrivial`: if every `Γᵢ`
  has positive numerical order along `D` and `∑ cᵢ Γᵢ ≡ 0`, then all `cᵢ` vanish.

## Implementation notes

The prime divisors are a family `Γ : ι → PrimeDivisor X` over a finite type, distinctness being
injectivity of `Γ`, and the divisor `∑ cᵢ Γᵢ` is `∑ i, Finsupp.single (Γ i) (c i)`. Numerical
equivalence `≡` is `Flips.IsWeilNumericallyEquivalentOver` along the structure morphism
`sX : X ⟶ Spec ℂ`; pseudo-effectivity is `Mori.RDivisor.IsPseudoEffectiveOver`, which contains the
projectivity of `sX`. The numerical order `σ_Γ(D)` is `Mori.DivisorOver.sigma` along the divisor
`(X, 𝟙_X, Γ)` over `X`, `Mori.DivisorOver.ofPrimeDivisor`, which requires `Mori.IsNormalVariety`:
`AlgebraicGeometry.IsSmoothVariety` provides `Mori.IsVariety`, and normality of `X` is a hypothesis
of `Mori.RDivisor.IsPseudoEffectiveOver.eq_zero_of_sum_single_numericallyTrivial`.

## References

* [N. Nakayama, *Zariski-decomposition and abundance*][Nakayama2004], Lemma III.1.10
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RDivisor

/-- A real multiple of an `ℝ`-Cartier divisor is `ℝ`-Cartier. -/
private theorem isCartierCombination_smul_aux {X : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] {D : RDivisor X} (hD : Flips.IsCartierCombination D) (c : ℝ) :
    Flips.IsCartierCombination (c • D) := by
  obtain ⟨m, r, L, hL, rfl⟩ := hD
  refine ⟨m, c • r, L, hL, ?_⟩
  rw [Finset.smul_sum]
  simp only [Pi.smul_apply, smul_smul, smul_eq_mul]

/-- Every intersection number of the zero divisor vanishes. -/
private theorem eq_zero_of_isRIntersectionNumber_zero_aux {k : Type} [Field k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} [QuasiCompact sX] [IsLocallyNoetherian X] [IsNormal X]
    (C : ProperCurve sX) {m : ℕ} {r : Fin m → ℝ} {L : Fin m → Divisor X} {x : ℝ}
    (hx : Flips.IsRIntersectionNumber k sX 0 r L C x) : x = 0 := by
  have h0 := MMP.Flips.isRIntersectionNumber_sum_degreeOn k sX C (fun _ : Fin 0 => (0 : ℝ))
    (fun _ => 0) (fun i => i.elim0)
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at h0
  exact (Flips.IsRIntersectionNumber.eq_and_linear k sX C).1 _ _ _ _ _ _ _ hx h0

/-- A real multiple of a numerically trivial divisor is numerically trivial. -/
private theorem isNumericallyTrivialOver_smul_aux {k : Type} [Field k] {X W : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} [QuasiCompact sX] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] {f : X ⟶ W} {N : RDivisor X}
    (hN : MMP.Flips.IsNumericallyTrivialOver k sX f N) (t : ℝ) :
    MMP.Flips.IsNumericallyTrivialOver k sX f (t • N) := by
  refine ⟨isCartierCombination_smul_aux hN.1 t, hN.2.1,
    fun Γ hΓ _ _ _ x₁ _ _ _ x₂ hx₁ hx₂ => ?_⟩
  obtain ⟨_, _, _, y, hy⟩ := MMP.Flips.exists_isRIntersectionNumber (k := k) hN.1 Γ
  obtain ⟨_, _, _, z, hz⟩ := MMP.Flips.exists_isRIntersectionNumber (k := k) hN.2.1 Γ
  have hy0 : y = z := hN.2.2 Γ hΓ _ _ _ _ _ _ _ _ hy hz
  have hz0 := eq_zero_of_isRIntersectionNumber_zero_aux Γ hz
  have hsm := (Flips.IsRIntersectionNumber.eq_and_linear k sX Γ).2 _ _ _ _ _ _ _ _ t 0 hy hz
  simp only [zero_smul, add_zero] at hsm
  rw [(Flips.IsRIntersectionNumber.eq_and_linear k sX Γ).1 _ _ _ _ _ _ _ hx₁ hsm,
    eq_zero_of_isRIntersectionNumber_zero_aux Γ hx₂, hy0, hz0]
  ring

/-- The sum `∑ cᵢ Γᵢ` evaluated at a point of the family is the corresponding coefficient. -/
private theorem sum_single_apply_aux {X : Scheme.{0}} {ι : Type*} [Fintype ι]
    {Γ : ι → PrimeDivisor X} (hΓ : Function.Injective Γ) (a : ι → ℝ) (j : ι) :
    (∑ i, Finsupp.single (Γ i) (a i) : RDivisor X) (Γ j) = a j := by
  classical
  simp [Finsupp.finset_sum_apply, Finsupp.single_apply, hΓ.eq_iff]

/-- The sum `∑ cᵢ Γᵢ` vanishes off the family. -/
private theorem sum_single_apply_of_forall_ne_aux {X : Scheme.{0}} {ι : Type*} [Fintype ι]
    {Γ : ι → PrimeDivisor X} (a : ι → ℝ) {Q : PrimeDivisor X} (hQ : ∀ i, Γ i ≠ Q) :
    (∑ i, Finsupp.single (Γ i) (a i) : RDivisor X) Q = 0 := by
  classical
  simp [Finsupp.finset_sum_apply, Finsupp.single_apply, hQ]

/-- If `∑ cᵢ Γᵢ ≡ 0` and some `cᵢ` is positive, a contradiction with `σ_{Γᵢ}(D) > 0`. -/
private theorem false_of_pos_aux {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {D : RDivisor X} (hD : D.IsPseudoEffectiveOver sX) {ι : Type*} [Fintype ι]
    {Γ : ι → PrimeDivisor X} (hΓ : Function.Injective Γ)
    (hσ : ∀ i, 0 < (DivisorOver.ofPrimeDivisor ℂ
      (⟨inferInstance, inferInstance⟩ : IsNormalVariety ℂ sX) (Γ i)).sigma D)
    {c : ι → ℝ}
    (hc : Flips.IsWeilNumericallyEquivalentOver ℂ sX sX
      (∑ i, Finsupp.single (Γ i) (c i) : RDivisor X) 0) (i₁ : ι) (hi₁ : 0 < c i₁) : False := by
  classical
  have hX : IsNormalVariety ℂ sX := ⟨inferInstance, inferInstance⟩
  haveI : IsIntegral X := inferInstance
  have hP : IsGrothendieckProjective sX := hD.1
  have hcart : ∀ G : Divisor X, G.IsCartier :=
    (Divisor.cartier_weil_dictionary_of_isSmoothVariety ℂ sX).1
  have hCC : ∀ G : RDivisor X, Flips.IsCartierCombination G := fun G =>
    Helpers_lem_bsl_snc_terminal.isCartierCombination_of_forall_isCartier hcart G
  have hfin : ∀ i, (DivisorOver.ofPrimeDivisor ℂ hX (Γ i)).sigma D < ⊤ := fun i =>
    DivisorOver.sigma_ofPrimeDivisor_lt_top hX hD (Γ i)
  set s : ι → ℝ := fun i => ((DivisorOver.ofPrimeDivisor ℂ hX (Γ i)).sigma D).toReal with hs
  have hspos : ∀ i, 0 < s i := fun i =>
    ENNReal.toReal_pos (hσ i).ne' (hfin i).ne
  have hofs : ∀ i, ENNReal.ofReal (s i) = (DivisorOver.ofPrimeDivisor ℂ hX (Γ i)).sigma D :=
    fun i => ENNReal.ofReal_toReal (hfin i).ne
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun i => 0 < c i)
    (fun i => s i / c i) ⟨i₁, by simp [hi₁]⟩
  have hci₀ : 0 < c i₀ := by simpa using hi₀
  set t : ℝ := s i₀ / c i₀ with ht
  have htpos : 0 < t := div_pos (hspos i₀) hci₀
  have hti : ∀ i, 0 < c i → t * c i ≤ s i := fun i hi => by
    have := hmin i (by simp [hi])
    rw [le_div_iff₀ hi] at this
    exact this
  have hti₀ : t * c i₀ = s i₀ := by rw [ht]; field_simp
  set F : RDivisor X := ∑ i, Finsupp.single (Γ i) (t * max (c i) 0) with hF
  set G : RDivisor X := ∑ i, Finsupp.single (Γ i) (t * max (-c i) 0) with hG
  have hF0 : 0 ≤ F := Finset.sum_nonneg fun i _ =>
    Finsupp.single_nonneg.2 (mul_nonneg htpos.le (le_max_right _ _))
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun i _ =>
    Finsupp.single_nonneg.2 (mul_nonneg htpos.le (le_max_right _ _))
  have hFG : F - G = t • (∑ i, Finsupp.single (Γ i) (c i) : RDivisor X) := by
    rw [hF, hG, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finsupp.single_sub, Finsupp.smul_single, smul_eq_mul]
    congr 1
    rcases le_total (c i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring
  have hFcoef : ∀ Q : PrimeDivisor X, ENNReal.ofReal (F.coeff Q) ≤
      (DivisorOver.ofPrimeDivisor ℂ hX Q).sigma D := by
    intro Q
    by_cases hQ : ∃ j, Γ j = Q
    · obtain ⟨j, rfl⟩ := hQ
      have : F.coeff (Γ j) = t * max (c j) 0 :=
        sum_single_apply_aux hΓ (fun i => t * max (c i) 0) j
      rw [this, ← hofs j]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases le_or_gt (c j) 0 with h | h
      · rw [max_eq_right h, mul_zero]; exact (hspos j).le
      · rw [max_eq_left h.le]; exact hti j h
    · have hQ' : ∀ i, Γ i ≠ Q := fun i h => hQ ⟨i, h⟩
      have : F.coeff Q = 0 :=
        sum_single_apply_of_forall_ne_aux (Γ := Γ) (fun i => t * max (c i) 0) hQ'
      rw [this]; simp
  have hDF := IsPseudoEffectiveOver.sub_of_coeff_le_sigma hD hF0 hFcoef
  have hGp : G.IsPseudoEffectiveOver sX := isPseudoEffectiveOver_of_nonneg sX hP hG0
  have hsumP : ((D - F) + G).IsPseudoEffectiveOver sX := hDF.add hGp
  have hnum : Flips.IsWeilNumericallyEquivalentOver ℂ sX sX D ((D - F) + G) := by
    have h1 := isNumericallyTrivialOver_smul_aux hc t
    have e : D - ((D - F) + G) = t • ((∑ i, Finsupp.single (Γ i) (c i) : RDivisor X) - 0) := by
      rw [sub_zero, ← hFG]; abel
    show Flips.IsNumericallyTrivialOver ℂ sX sX (D - ((D - F) + G))
    rw [e]; exact h1
  set E := DivisorOver.ofPrimeDivisor ℂ hX (Γ i₀) with hE
  have h1 : E.sigma D = E.sigma ((D - F) + G) :=
    DivisorOver.sigma_eq_of_isWeilNumericallyEquivalentOver E hsumP hnum
  have hordF : E.ord F = s i₀ := by
    rw [hE, DivisorOver.ord_ofPrimeDivisor hX (Γ i₀) (hCC F)]
    have : F.coeff (Γ i₀) = t * max (c i₀) 0 :=
      sum_single_apply_aux hΓ (fun i => t * max (c i) 0) i₀
    rw [this, max_eq_left hci₀.le, hti₀]
  have hordG : E.ord G = 0 := by
    rw [hE, DivisorOver.ord_ofPrimeDivisor hX (Γ i₀) (hCC G)]
    have : G.coeff (Γ i₀) = t * max (-c i₀) 0 :=
      sum_single_apply_aux hΓ (fun i => t * max (-c i) 0) i₀
    rw [this, max_eq_right (neg_nonpos.2 hci₀.le), mul_zero]
  have h2 := DivisorOver.sigma_sub_add_ord hX E hD hF0 hFcoef
  rw [hordF] at h2
  have h3 : E.sigma (D - F) = 0 := by
    have : E.sigma (D - F) + ENNReal.ofReal (s i₀) ≤ 0 + ENNReal.ofReal (s i₀) := by
      rw [zero_add]
      exact h2.le.trans (hofs i₀).symm.le
    exact le_antisymm ((ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 this) bot_le
  have h4 : E.sigma G = 0 := by
    have := DivisorOver.sigma_le_ofReal_ord hP E hG0
    rw [hordG, ENNReal.ofReal_zero] at this
    exact le_antisymm this bot_le
  have h5 := DivisorOver.sigma_add_le E (D - F) G
  rw [h3, h4, add_zero] at h5
  have h6 : E.sigma D = 0 := le_antisymm (h1 ▸ h5) bot_le
  exact (hσ i₀).ne' h6

/-- Let `X` be a smooth projective variety over `ℂ` with structure morphism `sX`, `D` a
pseudo-effective `ℝ`-divisor and `Γ₁, …, Γₖ` distinct prime divisors with `σ_{Γᵢ}(D) > 0` for all
`i`. If `∑ cᵢ Γᵢ ≡ 0`, then `c = 0`. -/
@[mmp "lem_nak_sigma_components_independent"]
public theorem IsPseudoEffectiveOver.eq_zero_of_sum_single_numericallyTrivial {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {D : RDivisor X} (hD : D.IsPseudoEffectiveOver sX) {ι : Type*} [Fintype ι]
    {Γ : ι → PrimeDivisor X} (hΓ : Function.Injective Γ)
    (hσ : ∀ i, 0 < (DivisorOver.ofPrimeDivisor ℂ
      (⟨inferInstance, inferInstance⟩ : IsNormalVariety ℂ sX) (Γ i)).sigma D)
    {c : ι → ℝ}
    (hc : Flips.IsWeilNumericallyEquivalentOver ℂ sX sX
      (∑ i, Finsupp.single (Γ i) (c i) : RDivisor X) 0) :
    c = 0 := by
  classical
  refine funext fun i => le_antisymm ?_ ?_
  · by_contra h
    exact false_of_pos_aux hD hΓ hσ hc i (not_le.1 h)
  · by_contra h
    have hc' : Flips.IsWeilNumericallyEquivalentOver ℂ sX sX
        (∑ i, Finsupp.single (Γ i) ((-c) i) : RDivisor X) 0 := by
      have h1 := isNumericallyTrivialOver_smul_aux hc (-1)
      have e : (∑ i, Finsupp.single (Γ i) ((-c) i) : RDivisor X) - 0 =
          (-1 : ℝ) • ((∑ i, Finsupp.single (Γ i) (c i) : RDivisor X) - 0) := by
        simp [Finsupp.single_neg, Finset.sum_neg_distrib]
      show Flips.IsNumericallyTrivialOver ℂ sX sX _
      rw [e]; exact h1
    exact false_of_pos_aux hD hΓ (c := -c) hσ hc' i (by simpa using not_le.1 h)

end MMP.Mori.RDivisor
