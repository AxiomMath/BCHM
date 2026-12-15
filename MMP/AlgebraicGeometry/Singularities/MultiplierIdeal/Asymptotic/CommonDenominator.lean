module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.RationalLinearSystemOver
public import MMP.AlgebraicGeometry.Divisor.LinearEquivalence.QLinearEquivalenceOverPoint
public import MMP.AlgebraicGeometry.Divisor.Principal
public import MMP.AlgebraicGeometry.Divisor.Cycles

/-!
# A common denominator for finitely many members of `|L|_ℚ`

Let `X` be an integral normal scheme over a field `k`, `L` an `ℝ`-divisor on `X` and
`D₁, …, D_r ∈ 𝔈(L) = |L|_ℚ` finitely many effective `ℝ`-divisors `ℚ`-linearly equivalent to `L`.
Clearing the denominators of the rational coefficients in `Dᵢ - L = ∑ q_{ik} div φ_{ik}` gives an
integer `p ≥ 2` and rational functions `ψᵢ`, `ψ₁ = 1`, with `p (Dᵢ - D₁) = div ψᵢ`; since
`div ψᵢ` is integral, also `⌊p Dᵢ⌋ = ⌊p D₁⌋ + div ψᵢ`.

## Main results

* `Mori.RDivisor.exists_smul_sub_eq_principalDivisor_of_mem_rationalLinearSystemOver`: the
  common denominator `p` and the rational functions `ψᵢ`.

## Implementation notes

* `𝔈(L)` is `Mori.RDivisor.rationalLinearSystemOver sX L` for a morphism `sX : X ⟶ Spec k`.
  Lazarsfeld works on a smooth complex variety with its structure morphism; the statement here
  only needs `X` integral, Noetherian and normal, over any field.
* The finitely many `Dᵢ` are a family indexed by a finite type `ι`, and `D₁` is `D i₀` for a
  chosen index `i₀`.
* The round-down is `Intersection.WeilRDivisor.roundDown`, and `div ψ` is
  `Mori.principalDivisor ψ`, an integral divisor, regarded as an `ℝ`-divisor through
  `Mori.Divisor.toRDivisor` in the first identity.

## References

* [R. Lazarsfeld, *Positivity in algebraic geometry II*, §11.1][lazarsfeld2004]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

namespace RDivisor

open MMP.Intersection.WeilRDivisor (roundDown)

section Aux

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

private theorem principalDivisor_prod {ι : Type*} (s : Finset ι)
    (f : ι → (RationalFunctions X)ˣ) :
    principalDivisor (∏ i ∈ s, f i) = ∑ i ∈ s, principalDivisor (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, principalDivisor_mul, ih]

private theorem principalDivisor_zpow (φ : (RationalFunctions X)ˣ) (z : ℤ) :
    principalDivisor (φ ^ z) = z • principalDivisor φ := by
  have := map_zsmul (principalDivisorHom (X := X)) z (Additive.ofMul φ)
  simpa [ofMul_zpow] using this

private theorem toRDivisor_apply' (D : Divisor X) (P : PrimeDivisor X) :
    (Divisor.toRDivisor D) P = (D P : ℝ) := rfl

/-- Clearing denominators in a `ℚ`-linear equivalence. -/
private theorem exists_denominator {D L : RDivisor X} (h : QLinearlyEquivalent D L) :
    ∃ N : ℕ, 0 < N ∧ ∀ c : ℕ, ∃ ψ : (RationalFunctions X)ˣ,
      ((N * c : ℕ) : ℝ) • (D - L) = Divisor.toRDivisor (principalDivisor ψ) := by
  obtain ⟨k, q, φ, h⟩ := h
  refine ⟨∏ i, (q i).den, Finset.prod_pos fun i _ => (q i).den_pos, fun c => ?_⟩
  have hz : ∀ i, ∃ z : ℤ, (z : ℝ) = (((∏ j, (q j).den) * c : ℕ) : ℝ) * (q i : ℝ) := by
    intro i
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)
    refine ⟨(q i).num * m * c, ?_⟩
    have hq : (q i : ℝ) = ((q i).num : ℝ) / ((q i).den : ℝ) := by
      exact_mod_cast (Rat.num_div_den (q i)).symm
    have hd : ((q i).den : ℝ) ≠ 0 := by exact_mod_cast (q i).den_ne_zero
    have hm' : (∏ j, ((q j).den : ℝ)) = ((q i).den : ℝ) * m := by exact_mod_cast hm
    rw [hq]
    push_cast
    rw [hm']
    field_simp
  choose z hz using hz
  refine ⟨∏ i, φ i ^ z i, ?_⟩
  rw [principalDivisor_prod, h]
  ext P
  simp only [DivisorWithCoeffs.coeff_apply, Finsupp.smul_apply, Finsupp.finset_sum_apply,
    principalDivisor_zpow, toRDivisor_apply', smul_eq_mul, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hz i]
  push_cast
  ring

end Aux

/-- **A common denominator for finitely many representatives** (Lazarsfeld §11.1): for finitely
many `Dᵢ ∈ 𝔈(L) = rationalLinearSystemOver sX L` on an integral normal scheme over a field and a
chosen index `i₀`, there are an integer `p ≥ 2` and units `ψᵢ` of `K(X)` with `ψ_{i₀} = 1`,
`p (Dᵢ - D_{i₀}) = div ψᵢ` and `⌊p Dᵢ⌋ = ⌊p D_{i₀}⌋ + div ψᵢ` for every `i`. -/
@[mmp "lem_ami_asymptotic_directed_denominator"]
public theorem exists_smul_sub_eq_principalDivisor_of_mem_rationalLinearSystemOver
    {k : Type u} [Field k]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    (sX : X ⟶ Spec (.of k)) (L : RDivisor X) {ι : Type*} [Finite ι] (D : ι → RDivisor X)
    (hD : ∀ i, D i ∈ rationalLinearSystemOver sX L) (i₀ : ι) :
    ∃ p : ℕ, 2 ≤ p ∧ ∃ ψ : ι → (RationalFunctions X)ˣ, ψ i₀ = 1 ∧
      ∀ i, (p : ℝ) • (D i - D i₀) = Divisor.toRDivisor (principalDivisor (ψ i)) ∧
        roundDown ((p : ℝ) • D i) = roundDown ((p : ℝ) • D i₀) + principalDivisor (ψ i) := by
  classical
  haveI : Fintype ι := Fintype.ofFinite ι
  have hQ : ∀ i, QLinearlyEquivalent (D i) L := fun i =>
    (qLinearlyEquivalentOver_iff_qLinearlyEquivalent sX _ _).1 (hD i).2
  choose N hN0 hN using fun i => exists_denominator (hQ i)
  have hdvd : ∀ i, ∃ c : ℕ, 2 * ∏ j, N j = N i * c := fun i => by
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem N (Finset.mem_univ i)
    exact ⟨2 * m, by rw [hm]; ring⟩
  choose c hc using hdvd
  have hpos : 0 < ∏ j, N j := Finset.prod_pos fun j _ => hN0 j
  choose ψ' hψ' using fun i => hN i (c i)
  have hψ'' : ∀ i, ((2 * ∏ j, N j : ℕ) : ℝ) • (D i - L) =
      Divisor.toRDivisor (principalDivisor (ψ' i)) := fun i => by rw [hc i]; exact hψ' i
  refine ⟨2 * ∏ j, N j, by omega, fun i => ψ' i * (ψ' i₀)⁻¹, by simp, fun i => ?_⟩
  generalize 2 * ∏ j, N j = p at hψ'' ⊢
  have hcoeff : ∀ P : PrimeDivisor X, (p : ℝ) * ((D i).coeff P - (D i₀).coeff P) =
      (principalDivisor (ψ' i * (ψ' i₀)⁻¹) P : ℝ) := by
    intro P
    have h1 := congrArg (fun E : RDivisor X => E.coeff P) (hψ'' i)
    have h2 := congrArg (fun E : RDivisor X => E.coeff P) (hψ'' i₀)
    simp only [DivisorWithCoeffs.coeff_apply, Finsupp.smul_apply, Finsupp.sub_apply,
      toRDivisor_apply', smul_eq_mul] at h1 h2
    rw [principalDivisor_mul, principalDivisor_inv]
    simp only [Finsupp.add_apply, Finsupp.neg_apply]
    push_cast
    rw [← h1, ← h2]
    simp only [DivisorWithCoeffs.coeff_apply]
    ring
  constructor
  · ext P
    simp only [DivisorWithCoeffs.coeff_apply, Finsupp.smul_apply, Finsupp.sub_apply,
      toRDivisor_apply', smul_eq_mul]
    have := hcoeff P
    simpa only [DivisorWithCoeffs.coeff_apply] using this
  · ext P
    simp only [DivisorWithCoeffs.coeff_apply, Finsupp.add_apply,
      MMP.Intersection.WeilRDivisor.coeff_roundDown, Finsupp.smul_apply, smul_eq_mul]
    have h3 := hcoeff P
    have h4 : (p : ℝ) * (D i).coeff P =
        (p : ℝ) * (D i₀).coeff P + ((principalDivisor (ψ' i * (ψ' i₀)⁻¹) P : ℤ) : ℝ) := by
      rw [← h3]; ring
    simp only [DivisorWithCoeffs.coeff_apply] at h4
    have e : ∀ E : RDivisor X, (roundDown E) P = ⌊E P⌋ := fun E => by
      simpa only [DivisorWithCoeffs.coeff_apply] using
        MMP.Intersection.WeilRDivisor.coeff_roundDown E P
    rw [e, e, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, h4,
      Int.floor_add_intCast]

end RDivisor

end MMP.Mori
