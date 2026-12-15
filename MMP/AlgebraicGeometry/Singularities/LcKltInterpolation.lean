module
public import MMP.AlgebraicGeometry.MMP.Contraction.SmallContractionBasics

/-!
# Moving an lc pair towards a klt pair

Let $X$ be a normal variety with canonical divisor $K_X$, $(X, \Delta)$ a log canonical pair and
$(X, \Delta_0)$ a Kawamata log terminal pair. For $0 < t \le 1$ the pair
$(X, (1 - t) \Delta + t \Delta_0)$ is Kawamata log terminal: its log discrepancies are the convex
combinations $(1 - t) a_\ell(F, \Delta) + t a_\ell(F, \Delta_0)$, the first term nonnegative and
the second positive.

## Main results

* `IsLogCanonical.isKawamataLogTerminal_one_sub_smul_add_smul`: if $(X, \Delta)$ is log
  canonical and $(X, \Delta_0)$ is Kawamata log terminal, then $(X, (1 - t) \Delta + t \Delta_0)$
  is Kawamata log terminal for $0 < t \le 1$.

## Implementation notes

The normality of $X$ is part of `IsLogCanonical` (through `IsLogVariety`), so it is not a
separate hypothesis. Both pairs are taken with the same canonical divisor $K$ of the same
dimension $n$.
-/

universe u

open CategoryTheory AlgebraicGeometry
open scoped WithZero

namespace MMP.Flips

open MMP.Mori

private lemma cc_smul_add {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    {D₁ D₂ : RDivisor X} (h₁ : IsCartierCombination D₁) (h₂ : IsCartierCombination D₂)
    (a b : ℝ) : IsCartierCombination (a • D₁ + b • D₂) := by
  obtain ⟨m, r, L, hL, rfl⟩ := h₁
  obtain ⟨m', r', L', hL', rfl⟩ := h₂
  refine ⟨m + m', Fin.append (fun j => a * r j) (fun j => b * r' j), Fin.append L L',
    Fin.addCases (fun j => by simpa using hL j) (fun j => by simpa using hL' j), ?_⟩
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Finset.smul_sum, smul_smul]

private lemma isMultiplicityAlong_smul {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] {G G' : RDivisor X} {m : ℕ} {r : Fin m → ℝ}
    {L : Fin m → Divisor X} {F : Valuation X.functionField ℤᵐ⁰} {E : ProperDivisorOver k sX}
    {μ : ℝ} (h : IsMultiplicityAlong sX G r L F E μ) (c : ℝ) (hG' : G' = c • G) :
    IsMultiplicityAlong sX G' (fun j => c * r j) L F E (c * μ) := by
  obtain ⟨h1, h2, h3, h4, h5, hE⟩ := h
  refine ⟨h1, h2, h3, h4, ?_, ?_⟩
  · rw [hG', h5, Finset.smul_sum]
    simp only [smul_smul]
  · obtain ⟨L', h6, h7⟩ := hE
    exact ⟨L', h6, by rw [h7, Finset.mul_sum]; simp only [mul_assoc]⟩

private lemma exists_isMultiplicityAlong {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] {G : RDivisor X} {m : ℕ} {r : Fin m → ℝ}
    {L : Fin m → Divisor X} (hLc : ∀ j, (L j).IsCartier)
    (hG : G = ∑ j, r j • Divisor.toRDivisor (L j)) (hX : IsNormalVariety k sX)
    {F : Valuation X.functionField ℤᵐ⁰} (hF : HasNonemptyCenter k sX F)
    {E : ProperDivisorOver k sX} (hE : E.valuation = F) :
    ∃ μ : ℝ, IsMultiplicityAlong sX G r L F E μ := by
  have := E.isIntegral
  have := E.isLocallyNoetherian
  have := E.isNormal
  have := E.isDominant
  have : IsProper E.f := E.isProper
  have : CompactSpace E.Y := QuasiCompact.compactSpace_of_compactSpace E.f
  choose M hM using fun j => MMP.Threefold.Bridges.exists_isPullback_of_isDominant E.f (hLc j)
  exact ⟨_, hX, hF, hE, hLc, hG, M, fun j => ⟨_, hM j⟩, rfl⟩

/-- If `(X, Δ)` is log canonical and `(X, Δ₀)` is Kawamata log terminal (with the same canonical
divisor `K`), then `(X, (1 - t) Δ + t Δ₀)` is Kawamata log terminal for every `0 < t ≤ 1`. -/
@[mmp "lem_bfd_lc_klt_interpolation"]
public theorem IsLogCanonical.isKawamataLogTerminal_one_sub_smul_add_smul {k : Type u} [Field k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] {n : ℕ} {K : Divisor X} {Δ Δ₀ : RDivisor X}
    (hΔ : IsLogCanonical sX n K Δ) (hΔ₀ : IsKawamataLogTerminal sX n K Δ₀) {t : ℝ}
    (ht₀ : 0 < t) (ht₁ : t ≤ 1) :
    IsKawamataLogTerminal sX n K ((1 - t) • Δ + t • Δ₀) := by
  obtain ⟨hlv, hK, hC, hlc⟩ := hΔ
  obtain ⟨hlv₀, -, hC₀, hklt⟩ := hΔ₀
  have hKt : Divisor.toRDivisor K + ((1 - t) • Δ + t • Δ₀) =
      (1 - t) • (Divisor.toRDivisor K + Δ) + t • (Divisor.toRDivisor K + Δ₀) := by
    module
  have hD : Δ₀ - Δ =
      (1 : ℝ) • (Divisor.toRDivisor K + Δ₀) + (-1 : ℝ) • (Divisor.toRDivisor K + Δ) := by
    module
  have hΔt₀ : Δ₀ - ((1 - t) • Δ + t • Δ₀) = (1 - t) • (Δ₀ - Δ) := by module
  have hΔt : Δ - ((1 - t) • Δ + t • Δ₀) = (-t) • (Δ₀ - Δ) := by module
  refine ⟨⟨hlv.isNormalVariety, fun E => ?_⟩, hK, hKt ▸ cc_smul_add hC hC₀ _ _, ?_⟩
  · have h1 := hlv.isBoundary E
    have h2 := hlv₀.isBoundary E
    simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul, smul_eq_mul]
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  · intro F hF b hb
    obtain ⟨a, ha, rfl⟩ := hb
    have hcc : IsCartierCombination (Δ₀ - Δ) := hD ▸ cc_smul_add hC₀ hC 1 (-1)
    obtain ⟨-, -, -, E, ω, m₁, r₁, L₁, hE, -⟩ := id ha
    obtain ⟨m, r, L, hL, hsum⟩ := hcc
    obtain ⟨μ, hμ⟩ := exists_isMultiplicityAlong hL hsum hlv.isNormalVariety hF hE
    have h0 := hklt F hF _ ⟨_, IsDiscrepancy.sub_of_isMultiplicityAlong ha
      (isMultiplicityAlong_smul hμ (1 - t) hΔt₀), rfl⟩
    have h1 := hlc F hF _ (IsDiscrepancy.sub_of_isMultiplicityAlong ha
      (isMultiplicityAlong_smul hμ (-t) hΔt))
    have h2 : 0 ≤ 1 - t := by linarith
    nlinarith [mul_nonneg h2 (by linarith : (0:ℝ) ≤ a - (-t * μ) + 1), mul_pos ht₀ h0]

end MMP.Flips
