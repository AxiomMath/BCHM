module
public import MMP.AlgebraicGeometry.Positivity.AmpleHyperplaneDivisor
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.SubFixedPart
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrderEffectiveBound
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrderSubadditive
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrderSubApproximation

/-!
# Subtracting an effective divisor bounded by the numerical orders

Let `X` be a smooth projective variety over `ℂ`, `D` a pseudo-effective `ℝ`-divisor on `X`, and
write `σ_E(D)` for the numerical order of `D` along a divisor `E` over `X`. Let `F ≥ 0` be an
`ℝ`-divisor with `coeff_Γ(F) ≤ σ_Γ(D)` for every prime divisor `Γ` of `X`. Then for every divisor
`E` over `X`, `σ_E(D - F) = σ_E(D) - ord_E(F)`, with `+∞ - ord_E(F) = +∞` ([Nakayama2004],
III.1.8).

The inequality `σ_E(D) ≤ σ_E(D - F) + ord_E(F)` follows from subadditivity of `σ_E` and
`σ_E(F) ≤ ord_E(F)` for effective `F`. For the reverse inequality, let `H` be ample and `ε > 0`.
Then `D + εH` is big, and an effective `F' ≤ F` close to `F` satisfies `coeff_Γ(F') ≤ σ_Γ(D + εH)`
for every prime divisor `Γ`, so `DivisorOver.asymptoticOrder_sub_add_ord` applies to `D + εH` and
`F'`; the identity follows in the limit `ε → 0⁺`.

## Main results

* `DivisorOver.sigma_sub_add_ord`: `σ_E(D - F) + ord_E(F) = σ_E(D)`.

## Implementation notes

The numerical order `DivisorOver.sigma` takes values in `ℝ≥0∞`, and the order `DivisorOver.ord` in
`ℝ`. The identity is stated additively, `σ_E(D - F) + ord_E(F) = σ_E(D)`, with `ord_E(F)` entering
through `ENNReal.ofReal`. As `ord_E(F) ≥ 0` for the effective `F`, this is equivalent to the
subtractive form: if `σ_E(D) = +∞` it says `σ_E(D - F) = +∞`, and otherwise it is the real identity
`σ_E(D - F) = σ_E(D) - ord_E(F)`, which in addition records `ord_E(F) ≤ σ_E(D)`. For a prime
divisor `Γ`, `σ_Γ(D)` is the numerical order along `DivisorOver.ofPrimeDivisor ℂ hX Γ`, which needs
the normal variety structure `hX` of `X`. Smoothness is `AlgebraicGeometry.IsSmoothVariety ℂ sX`,
and pseudo-effectivity is `RDivisor.IsPseudoEffectiveOver` along `sX`, which contains projectivity.

## References

* [N. Nakayama, *Zariski-decomposition and abundance*][Nakayama2004], III.1.8
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.DivisorOver

/-- For an `ℝ`-divisor `F` there is an effective `S` (the indicator of the support of `F`) such
that every `0 ≤ F' ≤ F` with all coefficients of `F - F'` below `θ` satisfies `F - F' ≤ θ • S`. -/
public theorem exists_nonneg_sub_le_smul {X : Scheme.{0}} (F : RDivisor X) :
    ∃ S : RDivisor X, 0 ≤ S ∧ ∀ {F' : RDivisor X} {θ : ℝ}, 0 ≤ F' → F' ≤ F →
      (∀ Γ, (F - F') Γ < θ) → F - F' ≤ θ • S := by
  classical
  let S : RDivisor X := ∑ Γ ∈ F.support, Finsupp.single Γ (1 : ℝ)
  have hSap : ∀ Γ, S Γ = if Γ ∈ F.support then 1 else 0 := by
    intro Γ
    simp [S, Finsupp.finset_sum_apply, Finsupp.single_apply]
  refine ⟨S, fun Γ => by rw [hSap]; split_ifs <;> simp, fun {F' θ} hF'0 hF'le h1 Γ => ?_⟩
  have h2 := hF'0 Γ
  have h3 := hF'le Γ
  by_cases hΓ : Γ ∈ F.support
  · simp only [Finsupp.smul_apply, hSap, hΓ, if_true, smul_eq_mul, mul_one]
    exact (h1 Γ).le
  · have h0 : F Γ = 0 := by simpa using hΓ
    simp only [Finsupp.smul_apply, hSap, hΓ, if_false, smul_eq_mul, mul_zero]
    simp only [Finsupp.coe_sub, Pi.sub_apply]
    simp only [Finsupp.coe_zero, Pi.zero_apply] at h2
    rw [h0] at h3 ⊢
    linarith

/-- If an `ℝ`-divisor `G` satisfies `G ≤ θ • S`, then `ord_E(G) ≤ θ * ord_E(S)`. -/
public theorem ord_le_mul_ord_of_le_smul {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] (E : DivisorOver ℂ sX)
    (hCC : ∀ G : RDivisor X, MMP.Flips.IsCartierCombination G) {G S : RDivisor X} {θ : ℝ}
    (hG : G ≤ θ • S) : E.ord G ≤ θ * E.ord S := by
  have key : ∀ A B : RDivisor X, E.ord (A + B) = E.ord A + E.ord B := fun A B => by
    simpa using ord_smul_add_smul E (hCC A) (hCC B) 1 1
  have h1 := ord_nonneg E (sub_nonneg.2 hG)
  have h2 : E.ord (θ • S) = θ * E.ord S := by
    simpa using ord_smul_add_smul E (hCC S) (hCC S) θ 0
  have h3 : E.ord (θ • S) = E.ord G + E.ord (θ • S - G) := by
    rw [← key]
    congr 1
    abel
  linarith

/-- For a relatively ample `A` and `ε' > 0`, `σ_E(D - F + ε' A) + ord_E(F) ≤ σ_E(D)` whenever
`F ≥ 0` has coefficients bounded by the numerical orders of `D` along prime divisors. -/
public theorem asymptoticOrder_sub_add_ord_le_sigma {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    (hX : IsNormalVariety ℂ sX) (E : DivisorOver ℂ sX)
    (hCC : ∀ G : RDivisor X, MMP.Flips.IsCartierCombination G) {D F : RDivisor X}
    (hD : D.IsPseudoEffectiveOver sX) (hF₀ : 0 ≤ F)
    (hF : ∀ Γ : PrimeDivisor X,
      ENNReal.ofReal (F.coeff Γ) ≤ (ofPrimeDivisor ℂ hX Γ).sigma D)
    {A : RDivisor X} (hA : MMP.Flips.IsRelativelyAmple sX A) {ε' : ℝ} (hε' : 0 < ε') :
    E.asymptoticOrder (D - F + ε' • A) + ENNReal.ofReal (E.ord F) ≤ E.sigma D := by
  classical
  haveI : IsIntegral X := inferInstance
  have hP : IsGrothendieckProjective sX := hD.1
  have key : ∀ A B : RDivisor X, E.ord (A + B) = E.ord A + E.ord B := fun A B => by
    simpa using ord_smul_add_smul E (hCC A) (hCC B) 1 1
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  obtain ⟨S, hS0, hSle⟩ := exists_nonneg_sub_le_smul F
  have hc : 0 ≤ E.ord S := ord_nonneg E hS0
  have hδ' : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = (δ : ℝ) / (E.ord S + 1) := ⟨_, rfl⟩
  have hθ : 0 < θ := by rw [hθdef]; exact div_pos hδ' (by linarith)
  obtain ⟨ε, hε, -, F', hF'0, hF'le, hF'o, hdiff, hamp⟩ :=
    MMP.Mori.RDivisor.exists_approximation_of_coeff_le_sigma hX hP hF₀ hF hA hε' hθ
  have hbig : (D + ε • A).IsBigOver sX := hD.2 A hA ε hε
  have hsub := asymptoticOrder_sub_add_ord hX E hbig hF'0 hF'o
  have hamp' : E.asymptoticOrder (D - F + ε' • A) ≤
      E.asymptoticOrder (D + ε • A - F') := by
    have heq : D - F + ε' • A =
        (D + ε • A - F') + ((D - F + ε' • A) - (D + ε • A - F')) := by abel
    rw [heq]
    refine (asymptoticOrder_add_le E (hCC _) (hCC _)).trans ?_
    rw [asymptoticOrder_eq_zero_of_isRelativelyAmple hP E hamp, add_zero]
  have hle_sigma : E.asymptoticOrder (D + ε • A) ≤ E.sigma D := by
    unfold sigma
    exact le_iSup₂_of_le (ε • A) (hA.smul hε) le_rfl
  have hFsplit : E.ord F = E.ord F' + E.ord (F - F') := by
    rw [← key]
    congr 1
    abel
  have hdiffle : F - F' ≤ θ • S :=
    hSle hF'0 hF'le fun Γ => by simpa [DivisorWithCoeffs.coeff_apply] using hdiff Γ
  have hordd : E.ord (F - F') ≤ θ * E.ord S := ord_le_mul_ord_of_le_smul E hCC hdiffle
  have hθc : θ * E.ord S ≤ (δ : ℝ) := by
    rw [hθdef, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    exact mul_le_mul_of_nonneg_left (by linarith) δ.2
  calc E.asymptoticOrder (D - F + ε' • A) + ENNReal.ofReal (E.ord F)
      ≤ E.asymptoticOrder (D + ε • A - F') +
          (ENNReal.ofReal (E.ord F') + ENNReal.ofReal (θ * E.ord S)) := by
        refine add_le_add hamp' ?_
        rw [hFsplit, ENNReal.ofReal_add (ord_nonneg E hF'0)
          (ord_nonneg E (sub_nonneg.2 hF'le))]
        exact add_le_add_right (ENNReal.ofReal_le_ofReal hordd) _
    _ = E.asymptoticOrder (D + ε • A) + ENNReal.ofReal (θ * E.ord S) := by
        rw [← add_assoc, hsub]
    _ ≤ E.sigma D + δ := by
        refine add_le_add hle_sigma ?_
        exact (ENNReal.ofReal_le_ofReal hθc).trans (by simp)

/-- **Removing part of the negative part** ([Nakayama2004], III.1.8). Let `X` be a smooth
projective variety over `ℂ`, `D` a pseudo-effective `ℝ`-divisor on `X`, `F ≥ 0` an `ℝ`-divisor with
`coeff_Γ(F) ≤ σ_Γ(D)` for every prime divisor `Γ` of `X`, and `E` a divisor over `X`. Then
`σ_E(D - F) + ord_E(F) = σ_E(D)`, that is, `σ_E(D - F) = σ_E(D) - ord_E(F)` with
`+∞ - ord_E(F) = +∞`. -/
@[mmp "lem_nak_sigma_subtract"]
public theorem sigma_sub_add_ord {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    (hX : IsNormalVariety ℂ sX) (E : DivisorOver ℂ sX) {D F : RDivisor X}
    (hD : D.IsPseudoEffectiveOver sX) (hF₀ : 0 ≤ F)
    (hF : ∀ Γ : PrimeDivisor X,
      ENNReal.ofReal (F.coeff Γ) ≤ (ofPrimeDivisor ℂ hX Γ).sigma D) :
    E.sigma (D - F) + ENNReal.ofReal (E.ord F) = E.sigma D := by
  classical
  have hP : IsGrothendieckProjective sX := hD.1
  have hcart : ∀ G : Divisor X, G.IsCartier :=
    (Divisor.cartier_weil_dictionary_of_isSmoothVariety ℂ sX).1
  have hCC : ∀ G : RDivisor X, MMP.Flips.IsCartierCombination G := fun G =>
    Helpers_lem_bsl_snc_terminal.isCartierCombination_of_forall_isCartier hcart G
  apply le_antisymm
  · haveI : IsIntegral X := inferInstance
    obtain ⟨-, -, H, -, -, hHamp, -⟩ :=
      MMP.Flips.exists_isRelativelyAmpleCartier_divisorialSheaf_iso_pullback_twistOne sX hP
    have hA : MMP.Flips.IsRelativelyAmple sX (Divisor.toRDivisor H) :=
      ⟨1, fun _ => 1, fun _ => H, le_rfl, fun _ => one_pos, fun _ => hHamp, by simp⟩
    have ht := (tendsto_asymptoticOrder_add_smul hP E (D - F) hA).add_const
      (ENNReal.ofReal (E.ord F))
    exact le_of_tendsto ht (eventually_nhdsWithin_of_forall fun ε' hε' =>
      asymptoticOrder_sub_add_ord_le_sigma hX E hCC hD hF₀ hF hA hε')
  · have h1 := sigma_add_le E (D - F) F
    rw [sub_add_cancel] at h1
    exact h1.trans (add_le_add le_rfl (sigma_le_ofReal_ord hP E hF₀))

end MMP.Mori.DivisorOver

end
