module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Discriminant.Defs
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.FormalSumPullback
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.SubLcOverGenericPoint
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.FiniteSurjectivePrimeImage
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.FiniteBaseChangeSubLc
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.FiniteBaseChangeThresholdMulSubset
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.FiniteBaseChangeThresholdSubsetMul
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.Attained
public import MMP.AlgebraicGeometry.Divisor.QCartierFiniteDescent
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.FiniteBaseChangeLocalEquations
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.FiniteBaseChangeSubLc

/-!
# Finite base change of the discriminant

Let `f₁ : X₁ ⟶ Y₁` and `f₂ : X₂ ⟶ Y₂` be proper surjective morphisms of normal varieties over a
field `k` of characteristic zero, `τ : Y₂ ⟶ Y₁` a finite surjective morphism and `ν : X₂ ⟶ X₁` a
generically finite surjective morphism with `f₁ ν = τ f₂`. Let `K_{X₁} = div(Ω)` for a nonzero
rational top form `Ω` on `X₁`, `B₁` a `ℚ`-divisor on `X₁` with `K_{X₁} + B₁` `ℚ`-Cartier such that
`(X₁, B₁)` is sub-lc over the generic point of `Y₁`, `K_{X₂} = div(ν^*Ω)` and
`B₂ = ν^*(K_{X₁} + B₁) - K_{X₂}`. Let `K_{Y₁} = div(ω)` for a nonzero rational top form `ω` on
`Y₁` and `K_{Y₂} = div(τ^*ω)`. If `f₁` is a contraction or `τ` is an isomorphism, then the
discriminants `B_{Y₁}`, `B_{Y₂}` of `f₁ : (X₁, B₁) → Y₁` and `f₂ : (X₂, B₂) → Y₂` satisfy
`τ^*(K_{Y₁} + B_{Y₁}) = K_{Y₂} + B_{Y₂}`.

At a prime divisor `P₂` of `Y₂` lying over `P₁ = τ(P₂)` with ramification index `e`, the
Hurwitz formula in characteristic zero gives `coeff_{P₂}(K_{Y₂}) = e coeff_{P₁}(K_{Y₁}) + e - 1`,
and comparing log discrepancies along `ν` shows that the log canonical thresholds `λᵢ` of
`fᵢ^*Pᵢ` with respect to `(Xᵢ, Bᵢ)` over the generic point of `Pᵢ` satisfy `λ₂ = e λ₁`.

## Main results

* `Flips.IsSubLcOverGenericPoint.formalSumPullback_add_discriminant`: the finite base change
  formula `τ^*(K_{Y₁} + B_{Y₁}) = K_{Y₂} + B_{Y₂}`.

## Implementation notes

* The discriminants are formal sums `Mori.PrimeDivisor Y → ℝ` (`Flips.discriminant`); the canonical
  divisors `K_{Y_i}` enter through their coefficient functions, and `τ^*` is
  `Mori.formalSumPullback` with real coefficients.
* `X₂` and `Y₂` are `k`-schemes through `ν ≫ s_{X₁}` and `τ ≫ s_{Y₁}`, and `f₁` is a
  `k`-morphism (`f₁ ≫ s_{Y₁} = s_{X₁}`); then `f₂` is a `k`-morphism as well.
* *Generically finite* is the finiteness of `k(X₂)` over `k(X₁)`. The morphism `ν` is taken to
  be proper; this follows from the other hypotheses (`f₁ ν = τ f₂` is proper and `f₁` is
  separated).
* The crepant pull-back `B₂ = ν^*(K_{X₁} + B₁) - K_{X₂}` is the `ℚ`-Cartier pull-back relation
  `div(ν^*Ω) + B₂ = ν^*(div(Ω) + B₁)` (`Mori.QDivisor.IsPullback`); the boundaries are regarded
  as `ℝ`-divisors through `Mori.QDivisor.toRDivisor` in the discriminants.
* [Ambro2004] works over `ℂ`; here `k` is any field of characteristic zero.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004]
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips.IsSubLcOverGenericPoint

open MMP.Mori

/-- **Finite base change of the discriminant.** Let `f₁ : X₁ ⟶ Y₁`, `f₂ : X₂ ⟶ Y₂` be proper
surjective morphisms of normal varieties over a field of characteristic zero, `τ : Y₂ ⟶ Y₁` finite
surjective and `ν : X₂ ⟶ X₁` generically finite surjective with `ν ≫ f₁ = f₂ ≫ τ`. Let
`K_{X₁} = div(Ω)`, `B₁` a `ℚ`-divisor with `K_{X₁} + B₁` `ℚ`-Cartier and `(X₁, B₁)` sub-lc over
the generic point of `Y₁`, `B₂` the `ℚ`-divisor with `div(ν^*Ω) + B₂ = ν^*(K_{X₁} + B₁)`,
`K_{Y₁} = div(ω)` and `K_{Y₂} = div(τ^*ω)`. If `f₁` is a contraction or `τ` is an isomorphism,
then `τ^*(K_{Y₁} + B_{Y₁}) = K_{Y₂} + B_{Y₂}`, where `B_{Y_i}` is the discriminant of
`f_i : (X_i, B_i) → Y_i`. -/
@[mmp "lem_cbf_finite_base_change"]
public theorem formalSumPullback_add_discriminant {k : Type u} [Field k] [CharZero k]
    {X₁ : Scheme.{u}} {sX₁ : X₁ ⟶ Spec (.of k)} [IsIntegral X₁] [IsLocallyNoetherian X₁]
    [IsNormal X₁] [CompactSpace X₁] [LocallyOfFiniteType sX₁] (hX₁ : IsNormalVariety k sX₁)
    {Y₁ : Scheme.{u}} {sY₁ : Y₁ ⟶ Spec (.of k)} [IsIntegral Y₁] [IsLocallyNoetherian Y₁]
    [IsNormal Y₁] [CompactSpace Y₁] [LocallyOfFiniteType sY₁] (hY₁ : IsNormalVariety k sY₁)
    {X₂ : Scheme.{u}} [IsIntegral X₂] [IsLocallyNoetherian X₂] [IsNormal X₂]
    {Y₂ : Scheme.{u}} [IsIntegral Y₂] [IsLocallyNoetherian Y₂] [IsNormal Y₂]
    (f₁ : X₁ ⟶ Y₁) [IsProper f₁] [Surjective f₁] (hf₁ : f₁ ≫ sY₁ = sX₁)
    (f₂ : X₂ ⟶ Y₂) [IsProper f₂] [Surjective f₂]
    (τ : Y₂ ⟶ Y₁) [IsFinite τ] [Surjective τ] (hY₂ : IsNormalVariety k (τ ≫ sY₁))
    (ν : X₂ ⟶ X₁) [IsProper ν] [Surjective ν] (hX₂ : IsNormalVariety k (ν ≫ sX₁))
    (hν : letI := functionFieldMapAlgebra ν
      Module.Finite X₁.functionField X₂.functionField)
    (hcomm : ν ≫ f₁ = f₂ ≫ τ)
    {n : ℕ} (Ω : RationalPluriForms sX₁ n 1) (hΩ : Ω ≠ 0)
    (hK : (divisorOfForm Ω).IsCanonicalDivisor sX₁ n)
    {m : ℕ} (ω : RationalPluriForms sY₁ m 1) (hω : ω ≠ 0)
    (hKY : (divisorOfForm ω).IsCanonicalDivisor sY₁ m)
    (B₁ : QDivisor X₁) (hKB : (Divisor.toQDivisor (divisorOfForm Ω) + B₁).IsQCartier)
    (hB₁ : IsSubLcOverGenericPoint sX₁ f₁ n (divisorOfForm Ω) (QDivisor.toRDivisor B₁))
    (hf₁τ : IsContraction k sY₁ sX₁ f₁ ∨ IsIso τ) (B₂ : QDivisor X₂) :
    haveI : CompactSpace X₂ := QuasiCompact.compactSpace_of_compactSpace ν
    haveI : CompactSpace Y₂ := QuasiCompact.compactSpace_of_compactSpace τ
    (∃ hB, (Divisor.toQDivisor (divisorOfForm Ω) + B₁).IsPullback ν hB
      (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX₁ ν Ω)) + B₂)) →
    formalSumPullback τ (⇑(Divisor.toRDivisor (divisorOfForm ω)) +
        discriminant sX₁ f₁ n (divisorOfForm Ω) (QDivisor.toRDivisor B₁)) =
      ⇑(Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sY₁ τ ω))) +
        discriminant (ν ≫ sX₁) f₂ n (divisorOfForm (pullbackRationalPluriForms sX₁ ν Ω))
          (QDivisor.toRDivisor B₂) := by
  haveI hCX : CompactSpace X₂ := QuasiCompact.compactSpace_of_compactSpace ν
  haveI hCY : CompactSpace Y₂ := QuasiCompact.compactSpace_of_compactSpace τ
  intro hpbex
  funext P₂
  obtain ⟨P₁, hP, hη⟩ := MMP.Mori.PrimeDivisor.exists_support_eq_image_of_isFinite hY₁.1 τ P₂
  obtain ⟨u, hu⟩ : ∃ u, u = Classical.epsilon
      fun u : Y₁.functionField => Y₁.ord u P₁.genericPoint = 1 := ⟨_, rfl⟩
  have hu1 : Y₁.ord u P₁.genericPoint = 1 :=
    hu ▸ Classical.epsilon_spec (exists_ord_genericPoint_eq_one P₁)
  obtain ⟨e, he⟩ : ∃ e : ℤ, Y₂.ord (functionFieldMap τ u) P₂.genericPoint = e := ⟨_, rfl⟩
  have hLHS : ∀ G : Mori.PrimeDivisor Y₁ → ℝ, formalSumPullback τ G P₂ = e • G P₁ := by
    intro G
    have h : Order.coheight (τ P₂.genericPoint) = 1 := by
      rw [hη]; exact P₁.coheight_genericPoint
    have hP1 : AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ h = P₁ :=
      AlgebraicGeometry.PrimeDivisor.genericPoint_injective
        ((AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ h).trans hη)
    simp only [formalSumPullback, AddMonoidHom.coe_mk, ZeroHom.coe_mk, dif_pos h]
    rw [hP1, ← hu, he]
  have hn : topologicalKrullDim X₁ = n := hK.topologicalKrullDim_eq
  have hm : topologicalKrullDim Y₁ = m := hKY.topologicalKrullDim_eq
  have hm₂ : topologicalKrullDim Y₂ = m :=
    (topologicalKrullDim_eq_of_isFinite_of_isDominant τ).trans hm
  have hHur := ordForm_pullbackRationalPluriForms_of_finite sY₁ τ hY₁ hY₂ hm hm₂ P₁ P₂ hη hu1
    (m := 1) (τ := ω) hω
  rw [he] at hHur
  have hcoe : ∀ {Z : Scheme.{u}} [IsIntegral Z] [IsLocallyNoetherian Z] (D : Divisor Z)
      (P : Mori.PrimeDivisor Z), (Divisor.toRDivisor D : RDivisor Z) P = (D.coeff P : ℝ) := by
    intro Z _ _ D P
    rw [← DivisorWithCoeffs.coeff_apply, Divisor.coeff_toRDivisor]
  have hB₂ := of_isPullback f₁ f₂ τ ν hX₂ hν hcomm Ω hΩ B₁ hKB hB₁ B₂ hpbex
  haveI : LocallyOfFiniteType (ν ≫ sX₁) := hX₂.1.toLocallyOfFiniteType
  have hn₂ : topologicalKrullDim X₂ = n :=
    (topologicalKrullDim_eq_of_finite_functionField' (sW := sX₁) ν hν).trans hn
  have hΩ₂ := pullbackRationalPluriForms_ne_zero_of_dim_eq' ν hn hn₂ hΩ
  have hT₁ := mem_lcThresholdSet_iff_le (sX := sX₁) f₁ Ω hΩ (QDivisor.toRDivisor B₁) hB₁ P₁
  have hT₂ := mem_lcThresholdSet_iff_le (sX := ν ≫ sX₁) f₂
    (pullbackRationalPluriForms sX₁ ν Ω) hΩ₂ (QDivisor.toRDivisor B₂) hB₂ P₂
  have hsub := lcThresholdSet_subset_smul_of_finiteBaseChange hY₁ f₁ hf₁ f₂ τ hY₂ ν hX₂ hν hcomm
    Ω hΩ B₁ hKB hB₁ hf₁τ B₂ P₂ P₁ hP u hu1 he hpbex
  have hsup := smul_lcThresholdSet_subset_of_finiteBaseChange f₁ f₂ τ ν hX₂ hν hcomm Ω hΩ B₁
    hKB B₂ P₂ P₁ hP u hu1 he hpbex
  have he1 : 1 ≤ e := he ▸ one_le_ord_functionFieldMap τ hη hu1
  have he0 : (0 : ℝ) < e := by exact_mod_cast he1
  have hlam : lcThresholdOver (ν ≫ sX₁) f₂ n (divisorOfForm (pullbackRationalPluriForms sX₁ ν Ω))
      (QDivisor.toRDivisor B₂) P₂ =
      e * lcThresholdOver sX₁ f₁ n (divisorOfForm Ω) (QDivisor.toRDivisor B₁) P₁ := by
    apply le_antisymm
    · have h1 := @hsub _ ((hT₂ _).mpr le_rfl)
      obtain ⟨s, hs, hse⟩ := Set.mem_smul_set.mp h1
      rw [smul_eq_mul] at hse
      have h2 := (hT₁ s).mp hs
      rw [← hse]
      exact mul_le_mul_of_nonneg_left h2 he0.le
    · have h1 := @hsup ((e : ℝ) * lcThresholdOver sX₁ f₁ n (divisorOfForm Ω)
        (QDivisor.toRDivisor B₁) P₁)
        (Set.mem_smul_set.mpr ⟨_, (hT₁ _).mpr le_rfl, smul_eq_mul _ _⟩)
      exact (hT₂ _).mp h1
  show formalSumPullback τ _ P₂ = _
  rw [hLHS, Pi.add_apply, Pi.add_apply, hcoe, hcoe]
  have hd₁ : discriminant sX₁ f₁ n (divisorOfForm Ω) (QDivisor.toRDivisor B₁) P₁ =
      1 - lcThresholdOver sX₁ f₁ n (divisorOfForm Ω) (QDivisor.toRDivisor B₁) P₁ := rfl
  have hd₂ : discriminant (ν ≫ sX₁) f₂ n (divisorOfForm (pullbackRationalPluriForms sX₁ ν Ω))
      (QDivisor.toRDivisor B₂) P₂ = 1 - lcThresholdOver (ν ≫ sX₁) f₂ n
        (divisorOfForm (pullbackRationalPluriForms sX₁ ν Ω)) (QDivisor.toRDivisor B₂) P₂ := rfl
  rw [hd₁, hd₂, hlam, coeff_divisorOfForm, coeff_divisorOfForm]
  have hHur' : ((P₂.ordForm (pullbackRationalPluriForms sY₁ τ ω) : ℤ) : ℝ) =
      e * (P₁.ordForm ω : ℝ) + (e - 1) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hHur
    simpa using this
  rw [hHur', zsmul_eq_mul]
  ring

end MMP.Flips.IsSubLcOverGenericPoint
