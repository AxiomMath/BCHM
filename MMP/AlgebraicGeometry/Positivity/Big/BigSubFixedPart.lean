module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.Defs
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Divisor.LinearEquivalence.RationalLinearSystem
public import MMP.AlgebraicGeometry.Positivity.Big.KodairaLemma
public import MMP.AlgebraicGeometry.Positivity.Big.AmplePlusEffectiveBig
public import MMP.AlgebraicGeometry.Positivity.Big.BigOpen
public import MMP.AlgebraicGeometry.Positivity.AmpleHyperplaneDivisor
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.AmpleZero
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.BigFinite
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.RepresentativeBound
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.Subadditive
public import MMP.AlgebraicGeometry.Divisor.SmoothWeilCartier
public import MMP.AlgebraicGeometry.MMP.ExceptionalCodimensionCartier

/-!
# Subtracting a divisor below the asymptotic orders keeps bigness

Let `X` be a smooth projective variety over `ℂ`, `D` a big `ℝ`-divisor on `X` and `F ≥ 0` an
`ℝ`-divisor with `coeff_Γ(F) ≤ o_Γ(D)` for every prime divisor `Γ` of `X`, where `o_Γ` is the
asymptotic order along `Γ`. Then `D - F` is big.

## Main results

* `Mori.RDivisor.IsBigOver.sub_of_coeff_le_asymptoticOrder`: if `D` is big and `0 ≤ F` has
  every coefficient at most the asymptotic order of `D` along the corresponding prime divisor,
  then `D - F` is big.

## Implementation notes

Bigness is `Mori.RDivisor.IsBigOver` along the structure morphism `sX : X ⟶ Spec ℂ`, which
contains the projectivity of `sX`. The asymptotic order `o_Γ(D)` is the asymptotic order along the
divisor `(X, 𝟙_X, Γ)` over `X`, `Mori.DivisorOver.ofPrimeDivisor`, which needs `X` to be a normal
variety; a smooth variety is one, as `IsSmoothVariety` contains `IsVariety` and `IsNormal X` is
assumed. The asymptotic order takes values in `[0, +∞]`, so the coefficient `coeff_Γ(F)` enters
through `ENNReal.ofReal`; since `F ≥ 0` this loses nothing.

## References

* [N. Nakayama, *Zariski-decomposition and abundance*][Nakayama2004], III.1
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RDivisor

/-- **Subtracting a divisor below the asymptotic orders keeps bigness.** Let `X` be a smooth
projective variety over `ℂ` with structure morphism `sX`, `D` a big `ℝ`-divisor and `F ≥ 0` an
`ℝ`-divisor with `coeff_Γ(F) ≤ o_Γ(D)` for every prime divisor `Γ` of `X`. Then `D - F` is
big. -/
@[mmp "lem_nak_big_subtract_fixed"]
public theorem IsBigOver.sub_of_coeff_le_asymptoticOrder {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {D F : RDivisor X} (hD : D.IsBigOver sX) (hF : 0 ≤ F)
    (hFD : ∀ Γ : PrimeDivisor X, ENNReal.ofReal (F.coeff Γ) ≤
      (DivisorOver.ofPrimeDivisor ℂ (⟨inferInstance, inferInstance⟩ : IsNormalVariety ℂ sX)
        Γ).asymptoticOrder D) :
    (D - F).IsBigOver sX := by
  classical
  have hXn : IsNormalVariety ℂ sX := ⟨inferInstance, inferInstance⟩
  have hcart : ∀ D : Divisor X, D.IsCartier :=
    (Divisor.cartier_weil_dictionary_of_isSmoothVariety ℂ sX).1
  have hCC : ∀ G : RDivisor X, MMP.Flips.IsCartierCombination G := fun G =>
    Helpers_lem_bsl_snc_terminal.isCartierCombination_of_forall_isCartier hcart G
  have hP : IsGrothendieckProjective sX := hD.1
  obtain ⟨-, -, H, -, -, hHamp, -⟩ :=
    MMP.Flips.exists_isRelativelyAmpleCartier_divisorialSheaf_iso_pullback_twistOne sX hP
  obtain ⟨δ, hδ, hpert⟩ := hD.exists_pos_isBigOver_add_sum_smul
    (ι := Unit) (fun _ => -Divisor.toRDivisor H)
  set s : ℝ := δ / 2 with hs
  have hs0 : 0 < s := by positivity
  have hD1 : (D - s • Divisor.toRDivisor H).IsBigOver sX := by
    have := hpert (fun _ => s) (fun _ => by
      rw [abs_of_pos hs0]; linarith)
    simpa [sub_eq_add_neg] using this
  have hA : MMP.Flips.IsRelativelyAmple sX (s • Divisor.toRDivisor H) :=
    ⟨1, fun _ => s, fun _ => H, le_rfl, fun _ => hs0, fun _ => hHamp, by simp⟩
  set D1 : RDivisor X := D - s • Divisor.toRDivisor H with hD1def
  -- a representative
  obtain ⟨m, hm, H', hH0, -, E', hE', k, q, φ, hq⟩ :=
    hD1.exists_qLinearlyEquivalent_inv_smul_add_nonneg
  have hmem : ((m : ℝ)⁻¹ • Divisor.toRDivisor H' + E') ∈ D1.rationalLinearSystem := by
    refine ⟨?_, k, fun i => -q i, φ, ?_⟩
    · have : (0 : RDivisor X) ≤ Divisor.toRDivisor H' := by
        intro p
        have h1 : (0 : ℤ) ≤ H'.coeff p := hH0 p
        have h2 := Divisor.coeff_toRDivisor H' p
        change (0 : ℝ) ≤ (Divisor.toRDivisor H').coeff p
        rw [h2]
        exact_mod_cast h1
      have hm' : (0 : ℝ) ≤ (m : ℝ)⁻¹ := by positivity
      exact add_nonneg (smul_nonneg hm' this) hE'
    · rw [← neg_sub, hq, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
  set D'' : RDivisor X := (m : ℝ)⁻¹ • Divisor.toRDivisor H' + E' with hD''
  have hdom : ∀ Γ : PrimeDivisor X, F.coeff Γ ≤ D''.coeff Γ := by
    intro Γ
    have h1 := hFD Γ
    have h2 : (DivisorOver.ofPrimeDivisor ℂ hXn Γ).asymptoticOrder D ≤
        (DivisorOver.ofPrimeDivisor ℂ hXn Γ).asymptoticOrder D1 := by
      have hsub := DivisorOver.asymptoticOrder_add_le
        (DivisorOver.ofPrimeDivisor ℂ hXn Γ) (hCC D1) (hCC (s • Divisor.toRDivisor H))
      rw [hD1def, sub_add_cancel,
        DivisorOver.asymptoticOrder_eq_zero_of_isRelativelyAmple hP _ hA, add_zero] at hsub
      exact hsub
    have h3 := DivisorOver.asymptoticOrder_ofPrimeDivisor_le_coeff hXn Γ hmem
    have h4 := (h1.trans h2).trans h3
    exact (ENNReal.ofReal_le_ofReal_iff (by exact hmem.1 Γ)).1 h4
  have hE : 0 ≤ D'' - F := fun Γ => sub_nonneg.2 (hdom Γ)
  refine isBigOver_of_rLinearlyEquivalent_ample_add_nonneg sX hP hA hE ?_
  refine ⟨k, fun i => (q i : ℝ), φ, ?_⟩
  have h5 : D - F - (s • Divisor.toRDivisor H + (D'' - F)) = D1 - D'' := by
    rw [hD1def]; abel
  rw [h5, hq]

end MMP.Mori.RDivisor
