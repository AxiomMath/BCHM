module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalenceOver
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Divisor.RestrictAlongDominant
public import MMP.AlgebraicGeometry.Positivity.Big.AmplePlusEffectiveGrowth
public import MMP.AlgebraicGeometry.GenericFibre.Ample
public import MMP.AlgebraicGeometry.GenericFibre.Coefficients
public import MMP.AlgebraicGeometry.GenericFibre.Dimension
public import MMP.AlgebraicGeometry.GenericFibre.FunctionField
public import MMP.AlgebraicGeometry.GenericFibre.Integral
public import MMP.AlgebraicGeometry.GenericFibre.LinearEquivalence
public import MMP.AlgebraicGeometry.GenericFibre.Noetherian
public import MMP.AlgebraicGeometry.GenericFibre.Normal
public import MMP.AlgebraicGeometry.GenericFibre.RoundDown
public import MMP.AlgebraicGeometry.GenericFibre.Sections
public import MMP.AlgebraicGeometry.Dimension.IntegralLocallyOfFiniteType
public import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.BaseChange
public import MMP.AlgebraicGeometry.SpreadingOut.GeometricGenericFibre

/-!
# Ample plus effective over a base is big over the base

Let `π : X ⟶ U` be a dominant projective morphism from a normal variety `X` to a variety `U`
over a field `k`, let `A` be a `π`-ample `ℝ`-Cartier divisor on `X`, `B ≥ 0` an `ℝ`-divisor and
`D` an `ℝ`-divisor on `X` with `D ∼_{ℝ,U} A + B`. Then `D` is big over `U`.

The generic fibre `Y = X_η` of `π` is a normal integral scheme projective over the function field
`K = κ(η)` of `U`, of dimension `d = dim X - dim U`, and `D|_Y` is ample plus effective up to
`ℝ`-linear equivalence, so `h⁰(Y, 𝒪_Y(⌊m D|_Y⌋)) > c mᵈ` for some `c > 0` and infinitely many
`m`, and `h⁰(Y, 𝒪_Y(⌊m D|_Y⌋))` equals the generic rank `h⁰_η(𝒪_X(⌊mD⌋))` of `π`.

## Main results

* `Mori.RDivisor.isBigOver_of_rLinearlyEquivalentOver_add`: an `ℝ`-divisor `ℝ`-linearly equivalent
  over `U` to a `π`-ample `ℝ`-Cartier divisor plus an effective `ℝ`-divisor is big over `U`.

## Implementation notes

[BCHM] works over `ℂ`; `isBigOver_of_rLinearlyEquivalentOver_add` holds over an arbitrary field
`k`. The variety `U` is `IsVariety k sU` for a structure morphism `sU : U ⟶ Spec k`. The normal
variety `X` is a normal integral scheme that is locally Noetherian and quasi-compact. That `X` is
locally Noetherian, quasi-compact, separated and of finite type over `k` follows from the
projectivity of `π` and `U` being a variety. A `π`-ample `ℝ`-Cartier divisor is
`Flips.IsRelativelyAmple π A`, a positive real combination of `π`-ample Cartier divisors, and
`B ≥ 0` is `0 ≤ B`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, Definition 3.1.1(7)][BCHM]
-/

open CategoryTheory AlgebraicGeometry
open scoped ENNReal

universe u

namespace MMP.Mori

namespace RDivisor

section Helpers

open TopologicalSpace

private theorem restrictAlong_nonneg_aux' {Y Z : Scheme.{u}} [NoetherianSpace Y]
    [IrreducibleSpace Y] (q : Y ⟶ Z) [IsDominant q] {B : RDivisor Z} (hB : 0 ≤ B) :
    0 ≤ B.restrictAlong q := by
  intro Q
  change (0 : ℝ) ≤ (B.restrictAlong q).coeff Q
  rw [DivisorWithCoeffs.coeff_restrictAlong]
  split_ifs
  · exact hB _
  · exact le_rfl

/-- A Cartier divisor with ample divisorial sheaf is ample over `Spec k`. -/
private theorem isRelativelyAmpleCartier_of_isAmple' {k : Type u} [Field k] {Y : Scheme.{u}}
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] (sY : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType sY] [QuasiCompact sY] {L : Divisor Y} (hL : L.IsCartier)
    (hA : L.IsAmple hL) : Flips.IsRelativelyAmpleCartier sY L := by
  have := hL.isInvertibleModule_divisorialSheaf
  have h := (Stacks.AmpleRelativeFiniteType.tfae_six sY L.divisorialSheaf).out 1 2
  exact ⟨hL, (h.1 hA).2⟩

/-- If `a = d + b` in `WithBot ℕ∞` with `a, b` natural numbers, then `d = a - b`. -/
private theorem eq_natCast_sub_of_add_eq {a b : ℕ} {d : WithBot ℕ∞}
    (h : (a : WithBot ℕ∞) = d + b) : d = ((a - b : ℕ) : WithBot ℕ∞) := by
  induction d using WithBot.recBotCoe with
  | bot => simp at h
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      exfalso
      have h2 : ((a : ℕ∞) : WithBot ℕ∞) = ((⊤ + (b : ℕ∞) : ℕ∞) : WithBot ℕ∞) := by
        rw [← WithBot.coe_natCast] at h
        push_cast at h ⊢
        exact h
      rw [top_add] at h2
      exact ENat.coe_ne_top a (WithBot.coe_injective h2)
    | coe n =>
      have h2 : ((a : ℕ∞) : WithBot ℕ∞) = (((n + b : ℕ) : ℕ∞) : WithBot ℕ∞) := by
        push_cast at h ⊢
        exact_mod_cast h
      have h3 : a = n + b := by exact_mod_cast WithBot.coe_injective h2
      subst h3
      simp

end Helpers

/-- Let `π : X ⟶ U` be a dominant projective morphism from a normal variety `X` to a variety `U`
over a field `k`, `A` a `π`-ample `ℝ`-Cartier divisor on `X`, `B ≥ 0` an `ℝ`-divisor and `D` an
`ℝ`-divisor on `X` with `D ∼_{ℝ,U} A + B`. Then `D` is big over `U`. -/
@[mmp "lem_bpr_ample_plus_effective_big"]
public theorem isBigOver_of_rLinearlyEquivalentOver_add {k : Type u} [Field k]
    {X U : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    {sU : U ⟶ Spec (.of k)} (hU : IsVariety k sU) (π : X ⟶ U)
    (hπ : IsGrothendieckProjective π) [IsDominant π] {A B D : RDivisor X}
    (hA : Flips.IsRelativelyAmple π A) (hB : 0 ≤ B)
    (hD : RLinearlyEquivalentOver π D (A + B)) :
    IsBigOver π D := by
  classical
  haveI : IsIntegral U := hU.toIsIntegral
  haveI : LocallyOfFiniteType sU := hU.toLocallyOfFiniteType
  haveI : IsProper π := hπ.isProper
  haveI : QuasiCompact π := inferInstance
  haveI : LocallyOfFiniteType π := inferInstance
  haveI : LocallyOfFiniteType (π ≫ sU) := inferInstance
  haveI : IsIntegral (π.fiber (genericPoint U)) :=
    MMP.Scheme.Hom.isIntegral_fiber_genericPoint π
  haveI : IsNormal (π.fiber (genericPoint U)) := MMP.Scheme.Hom.isNormal_fiber_genericPoint π
  haveI : IsNoetherian (π.fiber (genericPoint U)) := MMP.Mori.isNoetherian_fiber π _
  haveI : IsLocallyNoetherian (π.fiber (genericPoint U)) :=
    (inferInstance : IsNoetherian (π.fiber (genericPoint U))).toIsLocallyNoetherian
  haveI : IsDominant (π.fiberι (genericPoint U)) := by
    obtain ⟨h1, -⟩ := MMP.Scheme.Hom.fiberι_genericPoint_eq_and_isIso_stalkMap π
    refine ⟨dense_iff_closure_eq.mpr (Set.eq_univ_of_forall fun y => ?_)⟩
    have hy : genericPoint X ⤳ y := (genericPoint_spec X).specializes trivial
    have hmem : genericPoint X ∈ Set.range (π.fiberι (genericPoint U)) := ⟨_, h1⟩
    exact closure_mono (Set.singleton_subset_iff.mpr hmem) (specializes_iff_mem_closure.mp hy)
  obtain ⟨a, ha⟩ := exists_topologicalKrullDim_eq_natCast_of_isIntegral (π ≫ sU)
  obtain ⟨b, hb⟩ := exists_topologicalKrullDim_eq_natCast_of_isIntegral sU
  have hdim := MMP.Mori.topologicalKrullDim_eq_fiber_genericPoint_add π sU
  rw [ha, hb] at hdim
  have hd : topologicalKrullDim (π.fiber (genericPoint U)) = ((a - b : ℕ) : WithBot ℕ∞) :=
    eq_natCast_sub_of_add_eq hdim
  have hgp : IsGrothendieckProjective (π.fiberToSpecResidueField (genericPoint U)) :=
    AlgebraicGeometry.IsProjective.of_isPullback
      (IsPullback.of_hasPullback π (U.fromSpecResidueField (genericPoint U))).flip hπ
  have hm := (isProjective_iff_isProjectiveMorphism_of_isAffine
    (π.fiberToSpecResidueField (genericPoint U))).1 hgp
  obtain ⟨n, i, hi, hie⟩ := id hm
  have hv : IsVariety (U.residueField (genericPoint U))
      (π.fiberToSpecResidueField (genericPoint U)) := by
    rw [MMP.Mori.isVariety_iff]
    refine ⟨inferInstance, hgp.isSeparated, ?_, ?_⟩
    · rw [← hie]; infer_instance
    · rw [← hie]; infer_instance
  have hY : IsProjectiveVariety (U.residueField (genericPoint U))
      (π.fiberToSpecResidueField (genericPoint U)) :=
    (AlgebraicGeometry.isProjectiveVariety_iff _ _).2 ⟨hv, ⟨n, i, hi, hie⟩⟩
  haveI : LocallyOfFiniteType (π.fiberToSpecResidueField (genericPoint U)) :=
    hv.toLocallyOfFiniteType
  haveI : QuasiCompact (π.fiberToSpecResidueField (genericPoint U)) := hv.toQuasiCompact
  haveI : CompactSpace (π.fiber (genericPoint U)) := inferInstance
  obtain ⟨q, t, ψ, hψ⟩ := hD.exists_restrictAlong_fiberι_sub_eq_sum
  obtain ⟨p, a', L, hp, ha', hL, hAeq⟩ := hA
  have hAy : Flips.IsRelativelyAmple (π.fiberToSpecResidueField (genericPoint U))
      (A.restrictAlong (π.fiberι (genericPoint U))) := by
    refine ⟨p, a', fun l => (L l).restrictAlong (π.fiberι (genericPoint U)), hp, ha',
      fun l => ?_, ?_⟩
    · obtain ⟨hc, hamp⟩ := (hL l).exists_isAmple_restrictAlong_fiberι
      exact isRelativelyAmpleCartier_of_isAmple' (k := U.residueField (genericPoint U))
        (π.fiberToSpecResidueField (genericPoint U)) hc hamp
    · rw [hAeq]
      simp [DivisorWithCoeffs.restrictAlong_sum]
  have hDy : D.restrictAlong (π.fiberι (genericPoint U)) =
      A.restrictAlong (π.fiberι (genericPoint U)) + B.restrictAlong (π.fiberι (genericPoint U)) +
        ∑ l, t l • Divisor.toRDivisor (principalDivisor (ψ l)) := by
    rw [DivisorWithCoeffs.restrictAlong_add] at hψ
    rw [← hψ]
    abel
  obtain ⟨c, hc, hinf⟩ := exists_pos_infinite_lt_h0_roundDown hY hd hAy
    (restrictAlong_nonneg_aux' _ hB) t ψ hDy
  have hsec : ∀ m : ℕ,
      relativeGenericRank π (DivisorWithCoeffs.roundDown ((m : ℝ) • D)).divisorialSheaf =
        Divisor.h0 (U.residueField (genericPoint U))
          (π.fiberToSpecResidueField (genericPoint U))
          (DivisorWithCoeffs.roundDown ((m : ℝ) • D.restrictAlong (π.fiberι (genericPoint U)))) := by
    intro m
    rw [Divisor.relativeGenericRank_divisorialSheaf_eq_h0_restrictAlong_fiberι]
    have := DivisorWithCoeffs.restrictAlong_roundDown_smul (π.fiberι (genericPoint U)) D (m : ℤ)
    rw [Int.cast_natCast] at this
    rw [this]
  refine ⟨hπ, inferInstance, a, b, ha, hb, ?_⟩
  refine lt_of_lt_of_le (ENNReal.ofReal_pos.2 hc) (Filter.le_limsup_of_frequently_le' ?_)
  rw [Nat.frequently_atTop_iff_infinite]
  refine Set.Infinite.mono (fun m hm => ?_) hinf
  obtain ⟨hm0, hlt⟩ := hm
  have hm0' : (m : ℝ≥0∞) ^ (a - b) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hm0.ne')
  have hmt : (m : ℝ≥0∞) ^ (a - b) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top m)
  change ENNReal.ofReal c ≤ _
  rw [hsec m, ENNReal.le_div_iff_mul_le (Or.inl hm0') (Or.inl hmt)]
  have h1 := ENNReal.ofReal_le_ofReal hlt.le
  rw [ENNReal.ofReal_mul hc.le, ENNReal.ofReal_pow (Nat.cast_nonneg m), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast] at h1
  exact h1

end RDivisor

end MMP.Mori
