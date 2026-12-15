module
public import MMP.AlgebraicGeometry.Intersection.NumericalEquivalenceOver
public import MMP.AlgebraicGeometry.MMP.ConeTheorem.RealConeAmplePart
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.LcBoundaryLowering
public import MMP.AlgebraicGeometry.Intersection.RCartierPresentation

/-!
# A finite cone decomposition valid near an adjoint divisor with an ample part

Let `π : Y ⟶ U` be a morphism of complex normal projective varieties, `(Y, A + B)` a log
canonical pair with `A ≥ 0` a `π`-ample `ℝ`-Cartier divisor and `B ≥ 0`, and suppose some pair
`(Y, Ξ₀)` is Kawamata log terminal. Let `L ≡_U K_Y + A + B` and let `e₁, …, e_m` be `ℝ`-Cartier
divisors. Then there are an `ℝ`-divisor `Ξ₁` with `K_Y + Ξ₁` `ℝ`-Cartier, finitely many rational
curves `C₁, …, C_k` contracted by `π`, and `δ > 0` such that
`NE̅(Y/U) = NE̅(Y/U)_{(K_Y + Ξ₁) ≥ 0} + ∑ⱼ ℝ_{≥0} [Cⱼ]` and, whenever `|σᵢ| < δ` for all `i`, the
divisor `L + ∑ᵢ σᵢ eᵢ - (K_Y + Ξ₁)` is numerically equivalent over `U` to a `π`-ample
`ℝ`-Cartier divisor.

## Main results

* `IsLogCanonical.exists_relativeClosedConeOfCurves_eq_add_hull_and_isRelativelyAmple`:
  the cone decomposition of `NE̅(Y/U)` by `K_Y + Ξ₁` and finitely many rational curves, with
  `L + ∑ᵢ σᵢ eᵢ - (K_Y + Ξ₁)` numerically equivalent over `U` to a `π`-ample divisor for small `σ`.

## Implementation notes

The varieties are over `ℂ`, in universe `0`; the pairs `(Y, A + B)` and `(Y, Ξ₀)` share the
canonical divisor `K` of dimension `n`. The divisor `L` is not assumed `ℝ`-Cartier: this follows
from `L ≡_U K_Y + A + B`, since `K_Y + A + B` is `ℝ`-Cartier for a log canonical pair.

The pairing of the `ℝ`-Cartier divisor `K_Y + Ξ₁` with a class `z ∈ N₁(Y/U)` is computed from a
presentation `K_Y + Ξ₁ = ∑ᵢ rᵢ Mᵢ` by Cartier divisors `Mᵢ` as `∑ᵢ rᵢ (z · 𝒪_Y(Mᵢ))`; the cone
decomposition holds for every presentation, with the same curves. The curves are indexed by a
finite type `ι`, and `∑ⱼ ℝ_{≥0}[Cⱼ]` is the convex cone `PointedCone.hull ℝ` spanned by their
classes.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], proof of Theorem 3.11.1
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace Pointwise

namespace MMP.Flips

open MMP.Mori

/-- **A finite cone decomposition valid near an adjoint divisor with an ample part.** Let
`π : Y ⟶ U` be a morphism of complex normal projective varieties, `(Y, A + B)` a log canonical
pair with `A ≥ 0` a `π`-ample `ℝ`-Cartier divisor and `B ≥ 0`, `(Y, Ξ₀)` a Kawamata log terminal
pair, `L ≡_U K_Y + A + B`, and `e i` finitely many `ℝ`-Cartier divisors. Then there are an
`ℝ`-divisor `Ξ₁` with `K_Y + Ξ₁` `ℝ`-Cartier, finitely many rational curves `C j` contracted by
`π` and `δ > 0` such that, for every presentation `K_Y + Ξ₁ = ∑ᵢ rᵢ Mᵢ` by Cartier divisors,
`NE̅(Y/U)` is the sum of its part where `K_Y + Ξ₁` is non-negative and the convex cone spanned by
the classes `[C j]`, and such that `L + ∑ᵢ σᵢ eᵢ - (K_Y + Ξ₁)` is numerically equivalent over `U`
to a `π`-ample `ℝ`-Cartier divisor whenever `|σᵢ| < δ` for all `i`. -/
@[mmp "lem_bcv_poly_cone_package"]
public theorem IsLogCanonical.exists_relativeClosedConeOfCurves_eq_add_hull_and_isRelativelyAmple
    {Y U : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    [LocallyOfFiniteType sY] [IsNormal U]
    (hY : MMP.Mori.IsProjectiveVariety ℂ sY) (hU : MMP.Mori.IsProjectiveVariety ℂ sU)
    (π : Y ⟶ U) (hπ : π ≫ sU = sY) {n : ℕ} {K : Divisor Y}
    {A B Ξ₀ L : RDivisor Y} (hΞ : IsLogCanonical sY n K (A + B))
    (hA₀ : 0 ≤ A) (hA : IsRelativelyAmple π A) (hB : 0 ≤ B)
    (hΞ₀ : IsKawamataLogTerminal sY n K Ξ₀)
    (hL : IsWeilNumericallyEquivalentOver ℂ sY π L (Divisor.toRDivisor K + (A + B)))
    {m : ℕ} (e : Fin m → RDivisor Y) (he : ∀ i, IsCartierCombination (e i)) :
    ∃ Ξ₁ : RDivisor Y, IsCartierCombination (Divisor.toRDivisor K + Ξ₁) ∧
      ∃ (ι : Type) (_ : Finite ι) (C : ι → ProperCurve sY)
        (hC : ∀ j, (C j).IsContractedBy π),
        (∀ j, IsRationalCurve sY
          (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({(C j).point} : Set Y)))) ∧
        (∀ (p : ℕ) (r : Fin p → ℝ) (M : Fin p → Divisor Y) (hM : ∀ i, (M i).IsCartier),
          Divisor.toRDivisor K + Ξ₁ = ∑ i, r i • Divisor.toRDivisor (M i) →
          (relativeClosedConeOfCurves sY π : Set (RelativeNumericalCurveClasses sY π)) =
            {z | z ∈ relativeClosedConeOfCurves sY π ∧
              0 ≤ ∑ i, r i * (haveI := (hM i).isInvertibleModule_divisorialSheaf
                RelativeNumericalCurveClasses.degree sY π (M i).divisorialSheaf z)} +
            (PointedCone.hull ℝ (Set.range fun j => (C j).relativeClass π (hC j)) :
              Set (RelativeNumericalCurveClasses sY π))) ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ σ : Fin m → ℝ, (∀ i, |σ i| < δ) →
          ∃ H : RDivisor Y, IsRelativelyAmple π H ∧
            IsWeilNumericallyEquivalentOver ℂ sY π
              (L + ∑ i, σ i • e i - (Divisor.toRDivisor K + Ξ₁)) H := by
  classical
  haveI := hY
  haveI := hU
  haveI : AlgebraicGeometry.IsVariety ℂ sY := hY.toIsVariety
  haveI : AlgebraicGeometry.IsVariety ℂ sU := hU.toIsVariety
  have hYn : MMP.Mori.IsNormalVariety ℂ sY := ⟨inferInstance, inferInstance⟩
  have hUn : MMP.Mori.IsNormalVariety ℂ sU := ⟨inferInstance, inferInstance⟩
  haveI : QuasiCompact sY := quasiCompact_of_compactSpace sY
  haveI : IsSeparated sU := hU.toIsVariety.toIsSeparated
  haveI : IsProper sY := isProper_of_isProjectiveMorphism _ hY.isProjective
  haveI : IsProper π := by
    have : IsProper (π ≫ sU) := by rw [hπ]; infer_instance
    exact IsProper.of_comp π sU
  have hA' : IsRelativelyAmple π ((1 / 2 : ℝ) • A) := by
    obtain ⟨M, a, H, hM, ha, hH, hAeq⟩ := hA
    refine ⟨M, fun i => (1 / 2 : ℝ) * a i, H, hM, fun i => by have := ha i; positivity, hH, ?_⟩
    rw [hAeq, Finset.smul_sum]
    simp only [mul_smul]
  have hcartA : IsCartierCombination A := by
    obtain ⟨M, a, H, hM, ha, hH, hAeq⟩ := hA
    exact ⟨M, a, H, fun i => (hH i).1, hAeq⟩
  have hc : IsCartierCombination (Divisor.toRDivisor K + ((1 / 2 : ℝ) • A + B)) := by
    have h := hΞ.2.2.1.add (hcartA.smul (-(1 / 2 : ℝ)))
    have e : Divisor.toRDivisor K + (A + B) + (-(1 / 2 : ℝ)) • A =
        Divisor.toRDivisor K + ((1 / 2 : ℝ) • A + B) := by module
    rwa [e] at h
  have hA'₀ : 0 ≤ (1 / 2 : ℝ) • A := fun P => by
    have h : 0 ≤ A P := hA₀ P
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply]
    exact mul_nonneg (by norm_num) h
  have hlc : IsLogCanonical sY n K ((1 / 2 : ℝ) • A + B) :=
    hΞ.of_le (fun P => add_nonneg (hA'₀ P) (hB P)) (fun P => by
      have := hA₀ P
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      change 0 ≤ A P at this
      linarith) hc
  obtain ⟨ι, hfin, C, hC, hrat, hcone⟩ :=
    IsLogCanonical.exists_relativeClosedConeOfCurves_eq_add_hull_of_isRelativelyAmple hY hU hUn
      π hπ hlc hA' hA'₀ hB hΞ₀
  obtain ⟨δ, hδ, hpert⟩ :=
    exists_pos_isRelativelyAmple_add_sum_smul ℂ sY sU hYn hUn π hπ hA' e he
  refine ⟨(1 / 2 : ℝ) • A + B, hc, ι, hfin, C, hC, hrat,
    fun p r M hM hsum => (hcone p r M hM hsum).2, δ, hδ, fun σ hσ => ⟨_, hpert σ hσ, ?_⟩⟩
  have e : L + ∑ i, σ i • e i - (Divisor.toRDivisor K + ((1 / 2 : ℝ) • A + B)) -
      ((1 / 2 : ℝ) • A + ∑ i, σ i • e i) = L - (Divisor.toRDivisor K + (A + B)) := by
    module
  show IsNumericallyTrivialOver ℂ sY π _
  rw [e]
  exact hL

end MMP.Flips
