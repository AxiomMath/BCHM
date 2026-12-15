module
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.Unbounded.RSupport

/-!
# Support of the divisors `Γ_t` of an unbounded datum

Let `X` be a variety with canonical divisor `K_X`, let `Δ = A + B` on `X` with `A ≥ 0` and `B ≥ 0`,
and let `D` be an unbounded datum (`BCHM.UnboundedDatum`) for `Δ` along `π : Y ⟶ X`. Write `m`, `ε`
and `c` for the numbers `UnboundedDatum.m`, `UnboundedDatum.ε` and `UnboundedDatum.c`, `C'` for the
reduced divisor `UnboundedDatum.C'`, `C = (1/c)C'` for `UnboundedDatum.C`, `Σ_Y` for the reduced
divisor `UnboundedDatum.S`, and `R_t`, `Φ_t = C + R_t`, `N_t` and `Γ_t = Φ_t - Φ_t ⊓ N_t` for the
divisors on `Y` defined by `D` (`UnboundedDatum.R`, `UnboundedDatum.Φ`, `UnboundedDatum.N`,
`UnboundedDatum.Γ`). For `t ∈ [0, m]` every component of `Γ_t` is a component of `C'` or of `Σ_Y`.

Coefficientwise `Γ_t = max(Φ_t - N_t, 0)`, so a component `P` of `Γ_t` has
`coeff_P Φ_t > coeff_P N_t`, where `N_t = (t + 1) N_σ + Θ_t⁻ + (π^*A')_exc`, with
`N_σ = N_σ(π^*(K_X + Δ))` given by `UnboundedDatum.Nσ`, `Θ_t` the crepant boundary
`UnboundedDatum.Θ`, and `(π^*A')_exc` the exceptional part `UnboundedDatum.pullbackA'Exc` of
`π^*A'`, for `A' = (ε/m)A`. If `P` is not a component of `Σ_Y`, then `P` is not exceptional, so
`coeff_P (π^*A')_exc = 0` and `coeff_P N_t ≥ 0`, and `coeff_P R_t = 0` since `Supp R_t ⊆ Σ_Y`;
hence `coeff_P C > 0` and `P` is a component of `C' = cC`.

## Main results

* `BCHM.UnboundedDatum.support_Γ_subset`: `Supp Γ_t ⊆ Supp C' ∪ Σ_Y` for `t ∈ [0, m]`.

## Implementation notes

Supports are the finite sets of components (`Finsupp.support`).
`BCHM.UnboundedDatum.support_Γ_subset` holds for all `t ∈ [0, m]`, where the crepant boundaries
`Θ_t` are defined, and not only for `t ∈ [0, m - ε]`, where `R_t ≥ 0`: on all of `[0, m]` the
inclusion `Supp R_t ⊆ Σ_Y` of `BCHM.UnboundedDatum.support_R_subset_support_S` replaces the
nonnegativity of `R_t`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

variable {𝕜 : Type u} [Field 𝕜] {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of 𝕜)}
  [AlgebraicGeometry.IsVariety 𝕜 sX] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
  [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]

open scoped Classical in
/-- For an unbounded datum with `A ≥ 0` and `B ≥ 0`, every component of
`Γ_t = Φ_t - Φ_t ⊓ N_t` is a component of `C'` or of `Σ_Y`, for `t ∈ [0, m]`. -/
@[mmp "lem_bnv_unbounded_gamma_support"]
public theorem UnboundedDatum.support_Γ_subset {n : ℕ} {K : Divisor X} {A : QDivisor X}
    {B : RDivisor X} {k : ℕ} {L : Divisor X} {π : Y ⟶ X}
    [AlgebraicGeometry.IsVariety 𝕜 (π ≫ sX)] [IsDominant π]
    (D : UnboundedDatum sX n K A B k L π) (hA : 0 ≤ A) (hB : 0 ≤ B) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) D.m) :
    (D.Γ t).support ⊆ D.C'.support ∪ D.S.support := by
  intro P hP
  by_contra hcon
  rw [Finset.mem_union, not_or] at hcon
  obtain ⟨hC', hS⟩ := hcon
  have hC'0 : D.C' P = 0 := by simpa using hC'
  have hS0 : D.S.coeff P ≠ 1 := fun h => hS (by
    rw [Finsupp.mem_support_iff]
    have h' : D.S P = 1 := h
    rw [h']
    exact one_ne_zero)
  have hex : ¬ IsExceptionalPrimeDivisor sX π P := fun h =>
    hS0 ((D.coeff_S_eq_one_iff P).2 (Or.inr h) )
  have h1 : D.pullbackA'Exc P = 0 := by
    rw [D.pullbackA'Exc_eq, Finsupp.filter_apply_neg _ _ hex]
  have hCP : D.C P = 0 := by
    rw [D.C_eq]
    have : Divisor.toRDivisor D.C' P = 0 := by
      show ((D.C' P : ℤ) : ℝ) = 0
      rw [hC'0]; simp
    simp [this]
  have hRP : D.R t P = 0 := by
    by_contra h
    exact hS (Finsupp.mem_support_iff.2 (by
      have := D.support_R_subset_support_S hA hB ht (Finsupp.mem_support_iff.2 h)
      simpa using Finsupp.mem_support_iff.1 this))
  have hΦ : D.Φ t P = 0 := by
    rw [D.Φ_eq]
    simp [hCP, hRP]
  have hNσ : 0 ≤ D.Nσ P := D.isSigmaNegativePart_Nσ.nonneg P
  have hΘ : 0 ≤ (D.Θ t)⁻ P := Finsupp.le_def.1 (negPart_nonneg (D.Θ t)) P
  have hN : 0 ≤ D.N t P := by
    rw [D.N_eq]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, h1, add_zero]
    have : 0 ≤ t + 1 := by linarith [ht.1]
    positivity
  have hΓ : D.Γ t P = 0 := by
    rw [D.Γ_eq, Finsupp.sub_apply, Finsupp.inf_apply, hΦ]
    simp [hN]
  exact (Finsupp.mem_support_iff.1 hP) hΓ

end MMP.BCHM

end
