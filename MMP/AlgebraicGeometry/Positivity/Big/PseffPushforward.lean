module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program
public import MMP.AlgebraicGeometry.Positivity.PseudoEffectiveDominant
public import MMP.AlgebraicGeometry.Divisor.QFactorialRCartier
public import MMP.AlgebraicGeometry.Positivity.BigPushforwardContraction
public import MMP.AlgebraicGeometry.Positivity.Big.AmplePlusEffectiveBigOver
public import MMP.AlgebraicGeometry.Positivity.Big.BigGivenAmplePlusEffective
public import MMP.Analysis.Complex.CauchyTransformRungeMontel

/-!
# Push-forward of a pseudo-effective divisor to a `ℚ`-factorial model

Let `π : X ⟶ U` and `π_Y : Y ⟶ U` be morphisms of normal varieties over a field `k`, with `U`
quasi-projective and `Y` `ℚ`-factorial, let `φ : X ⤏ Y` be a birational contraction over `U` and
let `D` be an `ℝ`-divisor on `X` which is pseudo-effective over `U`. Then `φ_* D` is
pseudo-effective over `U`.

## Main results

* `IsBirationalContractionOver.isPseudoEffectiveOver_transformDivisor`: the push-forward of a
  divisor pseudo-effective over `U` along a birational contraction over `U` onto a `ℚ`-factorial
  variety is pseudo-effective over `U`.

## Implementation notes

[BCHM] works with normal projective complex varieties. Here `k` is any field and `U` is a normal
quasi-projective variety over `k`. The normal varieties `X` and `Y` are integral, locally
Noetherian, quasi-compact normal schemes; `Y` is `ℚ`-factorial with respect to its structure
morphism `π_Y ≫ s_U` over `k`. Projectivity of `π` and `π_Y` is part of
`IsBirationalContractionOver`, and `X` is then a variety over `k` as well, so it is not a separate
hypothesis. The push-forward `φ_*` is `Mori.RationalMap.transformDivisor`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori

section Aux

/-- A projective morphism from a normal integral scheme carries a relatively ample Cartier
divisor. -/
private theorem exists_isRelativelyAmpleCartier_aux {X S : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] {f : X ⟶ S}
    (hf : IsGrothendieckProjective f) : ∃ H : Divisor X, MMP.Flips.IsRelativelyAmpleCartier f H := by
  obtain ⟨⟨L, hL, hrel, -⟩, -⟩ := MMP.Foundations.IsProjective.exists_isRelativelyAmple hf
  haveI := hL
  obtain ⟨H, hHc, ⟨e⟩⟩ := MMP.Mori.exists_isCartier_divisorialSheaf_iso_of_isInvertible L
  refine ⟨H, ?_⟩
  haveI := hHc.isInvertibleModule_divisorialSheaf
  refine ⟨hHc, fun U hU => ?_⟩
  exact (Stacks.RelativeVeryAmple.isAmple_congr _ _
    ((RingedSpaceModuleAdjunction.modulePullback (f ⁻¹ᵁ U).ι.toLRSHom.toShHom).mapIso e)).mpr
    (hrel.isAmple_preimage f L U hU)

/-- A sum of two relatively ample `ℝ`-divisors is relatively ample. -/
private theorem isRelativelyAmple_add_aux {Y Z : Scheme.{u}} [IsLocallyNoetherian Y] [IsNormal Y]
    [CompactSpace Y] {g : Y ⟶ Z} {A A' : RDivisor Y} (hA : MMP.Flips.IsRelativelyAmple g A)
    (hA' : MMP.Flips.IsRelativelyAmple g A') : MMP.Flips.IsRelativelyAmple g (A + A') := by
  obtain ⟨m, r, L, hm, hr, hL, rfl⟩ := hA
  obtain ⟨m', r', L', -, hr', hL', rfl⟩ := hA'
  refine ⟨m + m', Fin.append r r', Fin.append L L', by omega, fun j => ?_, fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hr j
    · simpa using hr' j
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL j
    · simpa using hL' j
  · rw [Fin.sum_univ_add]; simp

/-- A positive multiple of a relatively ample Cartier divisor is relatively ample. -/
private theorem isRelativelyAmple_smul_toRDivisor_aux {Y Z : Scheme.{u}} [IsLocallyNoetherian Y]
    [IsNormal Y] [CompactSpace Y] {g : Y ⟶ Z} {r : ℝ} (hr : 0 < r) {L : Divisor Y}
    (hL : MMP.Flips.IsRelativelyAmpleCartier g L) :
    MMP.Flips.IsRelativelyAmple g (r • Divisor.toRDivisor L) :=
  ⟨1, fun _ => r, fun _ => L, le_rfl, fun _ => hr, fun _ => hL, by simp⟩

/-- `ℝ`-linear equivalence over the base only depends on the difference. -/
private theorem rLinearlyEquivalentOver_of_sub_eq_aux {X U : Scheme.{u}} [IsLocallyNoetherian X]
    [CompactSpace X] [IsNormal X] {π : X ⟶ U} {D E D' E' : RDivisor X}
    (h : RDivisor.RLinearlyEquivalentOver π D E) (h' : D' - E' = D - E) :
    RDivisor.RLinearlyEquivalentOver π D' E' := by
  obtain ⟨k, l, r, φ, s, L, hL, heq⟩ := h
  exact ⟨k, l, r, φ, s, L, hL, h'.trans heq⟩

/-- A scheme separated over a field is separated. -/
private theorem isSeparated_of_isSeparated_aux {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [IsSeparated sX] : X.IsSeparated := by
  refine ⟨?_⟩
  rw [show (Limits.terminal.from X) = sX ≫ Limits.terminal.from (Spec (.of k)) from
    Limits.terminal.hom_ext _ _]
  infer_instance

/-- The birational transform is `ℝ`-linear. -/
private theorem transformDivisor_add_smul_aux {X Y : Scheme.{u}} (φ : X.RationalMap Y)
    (a : ℝ) (D₁ D₂ : RDivisor X) :
    Mori.RationalMap.transformDivisor φ (D₁ + a • D₂) =
      Mori.RationalMap.transformDivisor φ D₁ + a • Mori.RationalMap.transformDivisor φ D₂ := by
  simp only [← Mori.RationalMap.transformDivisorₗ_apply ℝ, map_add, map_smul]

end Aux

/-- **Push-forward of a pseudo-effective divisor to a `ℚ`-factorial model.** Let `π : X ⟶ U` and
`π_Y : Y ⟶ U` be morphisms of normal varieties over a field `k`, with `U` quasi-projective and `Y`
`ℚ`-factorial, and let `φ : X ⤏ Y` be a birational contraction over `U`. If the `ℝ`-divisor `D`
on `X` is pseudo-effective over `U`, then so is `φ_* D`. -/
@[mmp "lem_bfm_pseff_pushforward"]
public theorem IsBirationalContractionOver.isPseudoEffectiveOver_transformDivisor
    {k : Type u} [Field k] {X Y U : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [IsNormal U]
    {sU : U ⟶ Spec (.of k)} (hU : Mori.IsQuasiProjectiveVariety k sU)
    {π : X ⟶ U} {πY : Y ⟶ U} (hY : Fourfold.IsQFactorial (πY ≫ sU))
    {φ : X.RationalMap Y} (hφ : IsBirationalContractionOver π πY φ)
    {D : RDivisor X} (hD : D.IsPseudoEffectiveOver π) :
    RDivisor.IsPseudoEffectiveOver πY (Mori.RationalMap.transformDivisor φ D) := by
  classical
  refine ⟨hφ.isGrothendieckProjective_target, fun A' hA' ε hε => ?_⟩
  haveI : IsProper π := hφ.isGrothendieckProjective.isProper
  haveI : IsProper πY := hφ.isGrothendieckProjective_target.isProper
  haveI hUv : AlgebraicGeometry.IsVariety k sU := hU.toIsVariety
  haveI : U.IsSeparated := isSeparated_of_isSeparated_aux sU
  have hZ : MMP.Mori.IsNormalVariety k sU := ⟨hUv, inferInstance⟩
  have hXv : MMP.Mori.IsNormalVariety k (π ≫ sU) :=
    ⟨(MMP.Mori.isVariety_iff k (π ≫ sU)).mpr ⟨inferInstance, inferInstance, inferInstance,
      inferInstance⟩, inferInstance⟩
  obtain ⟨A, hA⟩ := exists_isRelativelyAmpleCartier_aux hφ.isGrothendieckProjective
  have hAamp : MMP.Flips.IsRelativelyAmple π (Divisor.toRDivisor A) :=
    ⟨1, fun _ => 1, fun _ => A, le_rfl, fun _ => one_pos, fun _ => hA, by simp⟩
  set B : RDivisor Y := Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor A) with hBdef
  have hB : MMP.Flips.IsCartierCombination B := hY.isCartierCombination B
  have hεA : MMP.Flips.IsRelativelyAmple πY (ε • A') := by
    obtain ⟨m, r, L, hm, hr, hL, rfl⟩ := hA'
    refine ⟨m, fun j => ε * r j, L, hm, fun j => mul_pos hε (hr j), hL, ?_⟩
    simp [Finset.smul_sum, mul_smul]
  obtain ⟨δ, hδ, hpert⟩ := MMP.Flips.exists_pos_isRelativelyAmple_add_sum_smul k (πY ≫ sU) sU
    hY.1 hZ πY rfl hεA (ι := Unit) (fun _ => B) (fun _ => hB)
  have hH₁ := hpert (fun _ => -(δ / 2)) (fun _ => by
    rw [abs_neg, abs_of_pos (by positivity)]; linarith)
  simp only [Finset.univ_unique, Finset.sum_singleton] at hH₁
  have hbigX : (D + (δ / 2) • Divisor.toRDivisor A).IsBigOver π :=
    hD.2 _ hAamp (δ / 2) (by positivity)
  have hbigY := IsBirationalContractionOver.isBigOver_transformDivisor hXv hY.1 hφ hbigX
  rw [transformDivisor_add_smul_aux] at hbigY
  haveI : IsDominant πY := hbigY.2.1
  obtain ⟨H₀, hH₀⟩ := exists_isRelativelyAmpleCartier_aux hφ.isGrothendieckProjective_target
  haveI := hU
  obtain ⟨ε₀, hε₀, B', hB', hlin⟩ := RDivisor.IsBigOver.exists_rLinearlyEquivalentOver_smul_add
    sU hbigY hH₀
  have hamp : MMP.Flips.IsRelativelyAmple πY
      (((ε₀ : ℚ) : ℝ) • Divisor.toRDivisor H₀ + (ε • A' + (-(δ / 2)) • B)) :=
    isRelativelyAmple_add_aux
      (isRelativelyAmple_smul_toRDivisor_aux (by exact_mod_cast hε₀) hH₀) hH₁
  refine RDivisor.isBigOver_of_rLinearlyEquivalentOver_add hUv πY
    hφ.isGrothendieckProjective_target hamp hB' ?_
  refine rLinearlyEquivalentOver_of_sub_eq_aux hlin ?_
  module

end MMP.BCHM.RationalMap
