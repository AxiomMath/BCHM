module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Morphisms.Birational.CommonResolution
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Morphisms.Birational.ResolveFinitelyManyMaps
public import MMP.AlgebraicGeometry.Positivity.NefPullback
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardPullback
public import MMP.AlgebraicGeometry.Divisor.Birational.PullbackCoefficient
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
public import MMP.AlgebraicGeometry.Divisor.Negativity.ProperBirational

/-!
# A prime divisor which is nef over the base is not contracted

Let `π : X ⟶ U` and `π_Y : Y ⟶ U` be projective morphisms of normal varieties over a field `k` of
characteristic zero, `φ : X ⤏ Y` a birational contraction over `U` and `P` a prime divisor of `X`
which is `ℝ`-Cartier and nef over `U`. Then `φ_* P ≠ 0`: the birational contraction `φ` does not
contract `P`.

Suppose `φ_* P = 0` and let `(W, p, q)` be a common resolution of `φ`. The pull-back `p^* P` is nef
over `U`, hence over `Y`, since `π ∘ p = π_Y ∘ q`. Its push-forward `q_* p^* P = φ_* p_* p^* P =
φ_* P` vanishes, so the negativity lemma applied to `B = -p^* P` gives `p^* P ≤ 0`; but `p^* P`
has coefficient `1` along the strict transform of `P`.

## Main results

* `BCHM.RationalMap.IsBirationalContractionOver.transformDivisor_single_ne_zero`:
  `φ_* P ≠ 0` for a prime divisor `P` which is `ℝ`-Cartier and nef over `U`.

## Implementation notes

The divisor `P` is the `ℝ`-divisor `Finsupp.single P 1`, and its push-forward is the birational
transform `Mori.RationalMap.transformDivisor φ`. That `P` is `ℝ`-Cartier and nef over `U` is the
single hypothesis `Flips.IsRelativelyNef k sX π`, which contains an `ℝ`-Cartier presentation of
`P`.

In [BCHM], `X`, `Y` and `U` are normal projective varieties. Here `U` is a separated `k`-scheme,
`π` and `π_Y` are morphisms over `k`, `X` is a normal variety and `Y` is a normal variety proper
over `k`: properness of `Y` is what makes a common resolution of `φ` exist, and separatedness of
`U` is what makes `π ∘ p = π_Y ∘ q`. Characteristic zero is the setting of [BCHM]; the negativity
lemma used here,
`Flips.isEffective_of_isRelativelyNef_neg_of_isEffective_transformDivisor_of_isProper`, holds
over any field.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

/-- **A prime divisor which is nef over the base is not contracted.** Let `π : X ⟶ U` and
`π_Y : Y ⟶ U` be morphisms over a field `k` of characteristic zero from normal varieties, with `Y`
proper over `k` and `U` separated, and let `φ : X ⤏ Y` be a birational contraction over `U`. If
the prime divisor `P` of `X` is `ℝ`-Cartier and nef over `U`, then `φ_* P ≠ 0`. -/
@[mmp "lem_bsl_nef_not_contracted"]
public theorem IsBirationalContractionOver.transformDivisor_single_ne_zero
    {k : Type u} [Field k] [CharZero k] {X Y U : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)}
    [QuasiCompact sX] [IsLocallyNoetherian X] [IsNormal X]
    (hX : Mori.IsNormalVariety k sX) (hY : Mori.IsNormalVariety k sY) [IsProper sY]
    [IsSeparated sU] {π : X ⟶ U} {πY : Y ⟶ U} (hπ : π ≫ sU = sX) (hπY : πY ≫ sU = sY)
    {φ : X.RationalMap Y} (hφ : IsBirationalContractionOver π πY φ)
    {P : Mori.PrimeDivisor X} (hP : Flips.IsRelativelyNef k sX π (Finsupp.single P 1)) :
    Mori.RationalMap.transformDivisor φ (Finsupp.single P (1 : ℝ)) ≠ 0 := by
  classical
  intro h0
  haveI : IsIntegral X := hX.1.toIsIntegral
  haveI : IsIntegral Y := hY.1.toIsIntegral
  haveI : IsSeparated sX := hX.1.toIsSeparated
  haveI : LocallyOfFiniteType sX := hX.1.toLocallyOfFiniteType
  haveI : IsSeparated sY := hY.1.toIsSeparated
  haveI : LocallyOfFiniteType sY := hY.1.toLocallyOfFiniteType
  haveI : QuasiCompact sY := hY.1.toQuasiCompact
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
  haveI : IsNormal Y := hY.2
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  haveI : U.IsSeparated := ⟨by rw [← Limits.terminal.comp_from sU]; infer_instance⟩
  haveI : IsSeparated (πY ≫ sU) := by rw [hπY]; infer_instance
  haveI : IsSeparated πY := IsSeparated.of_comp πY sU
  have hover : Flips.RationalMap.IsOver sX sY φ := by
    show φ.compHom sY = sX.toRationalMap
    rw [← hπY, ← Scheme.RationalMap.compHom_compHom, hφ.isOver,
      ← Scheme.Hom.toRationalMap_comp, hπ]
  obtain ⟨W, p, hWn, hp, hpb, h, hinv, hres⟩ :=
    exists_isNormalVariety_isBirationalMorphism_compHom_eq (k := k) hX.1 (ι := Unit)
      (Xi := fun _ => Y) (si := fun _ => sY) (fun _ => inferInstance) (fun _ => φ)
      (fun _ => hover)
  obtain ⟨q, hqs, hq⟩ := hres ()
  haveI : IsIntegral W := hWn.1.toIsIntegral
  haveI : LocallyOfFiniteType (p ≫ sX) := hWn.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (p ≫ sX)
  haveI : QuasiCompact (p ≫ sX) := hWn.1.toQuasiCompact
  haveI : IsNormal W := hWn.2
  haveI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace (p ≫ sX)
  haveI : IsDominant p := hpb.isDominant
  have hbase : p ≫ π = q ≫ πY :=
    Helpers_lem_voc_sections_non_positive.comp_eq_comp_of_isOver φ p q h hinv hq hφ.isOver
  have hqproj : IsGrothendieckProjective q :=
    IsProjective.of_comp_eq_comp p π q πY hp hφ.isGrothendieckProjective hbase
  have hqb : Mori.IsBirationalMorphism q :=
    .of_isInverse_of_compHom_eq hinv hφ.isBirational hq
  have hpq : Mori.IsCommonResolution sX sY φ p q :=
    ⟨hWn, hp, hpb, hqproj, hqb, hqs, h, hinv, hq⟩
  haveI : IsProper p := hp.isProper
  haveI : IsProper q := hqproj.isProper
  have hCC : Flips.IsCartierCombination (Finsupp.single P (1 : ℝ) : Mori.PrimeDivisor X →₀ ℝ) := by
    obtain ⟨m, r, L, hL, hD, -⟩ := hP
    exact ⟨m, r, L, hL, hD⟩
  obtain ⟨pD, hpD, -⟩ := Flips.existsUnique_isRCartierPullback p hCC
  have hnefπ : Flips.IsRelativelyNef k (p ≫ sX) (p ≫ π) pD :=
    Flips.IsRCartierPullback.isRelativelyNef_of_isRelativelyNef (hhs := rfl) (hπ := rfl) hpD hP
  have hnefq : Flips.IsRelativelyNef k (p ≫ sX) q pD := by
    rw [hbase] at hnefπ
    exact hnefπ.of_comp
  have hqpush : Mori.RationalMap.transformDivisor (X := W) q.toRationalMap (-pD) = 0 := by
    rw [map_neg, IsBirationalContractionOver.transformDivisor_of_isRCartierPullback hX hY hφ hpq
      hpD, h0, neg_zero]
  have heff : (-pD).IsEffective :=
    Flips.isEffective_of_isRelativelyNef_neg_of_isEffective_transformDivisor_of_isProper sY
      (p ≫ sX) hY hWn q hqs hqb (by rwa [neg_neg])
      (Mori.DivisorWithCoeffs.isEffective_iff_nonneg.2 hqpush.ge)
  haveI : IsSeparated (X ↘ ⊤_ Scheme) := by
    rw [show (X ↘ ⊤_ Scheme) = sX ≫ (Spec (.of k) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  obtain ⟨E, hE, -, -⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{u, 0} hX hWn hpb P
  have hEP := (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff p E P).2 hE
  have hcoeff := Flips.IsRCartierPullback.coeff_of_transformPrimeDivisor_eq_some hX hWn hpb hpD hEP
  have h2 := heff E
  rw [Mori.DivisorWithCoeffs.coeff_neg, hcoeff] at h2
  simp [Mori.DivisorWithCoeffs.coeff_apply] at h2
  linarith

end MMP.BCHM.RationalMap
