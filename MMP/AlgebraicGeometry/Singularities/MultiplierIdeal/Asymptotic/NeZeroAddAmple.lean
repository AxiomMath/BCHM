module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.Asymptotic.Defs
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.Asymptotic.IsIdealSheaf
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.Asymptotic.NeZero
public import MMP.AlgebraicGeometry.Positivity.BigQEffective
public import MMP.AlgebraicGeometry.Positivity.Big.AmpleBig
public import MMP.AlgebraicGeometry.Positivity.Big.BigAddPseudoEffective
public import MMP.AlgebraicGeometry.Positivity.PseudoEffective.Smul

/-!
# Asymptotic multiplier ideals of `t D + A` are nonzero

Let `X` be a smooth projective variety over `ℂ`, `D` a pseudo-effective `ℝ`-divisor and `A` an
ample `ℝ`-divisor on `X`, and `t ≥ 0` a real number. Then the asymptotic multiplier ideal
`𝒥(‖t D + A‖)` is a nonzero coherent ideal sheaf of `𝒪_X`. Indeed `t D` is pseudo-effective and
`A` is big, so `t D + A` is big; hence `𝔈(t D + A) = |t D + A|_ℚ ≠ ∅`, and the asymptotic
multiplier ideal of a divisor with `𝔈 ≠ ∅` is a nonzero coherent ideal sheaf.

## Main results

* `IsPseudoEffectiveOver.asymptoticMultiplierIdeal_smul_add_exists_idealSheafData_ne_bot`:
  for `D` pseudo-effective, `A` ample and `t ≥ 0`, the sections of `𝒥(‖t D + A‖)` are regular
  functions, and on affine opens they are the sections of a nonzero ideal sheaf of `X`.

## Implementation notes

* `𝒥(‖L‖)` is `asymptoticMultiplierIdeal`, recorded by its sections over the opens of `X` as
  subsets of `K(X)`. "A coherent ideal sheaf" is expressed as for
  `asymptoticMultiplierIdeal_exists_idealSheafData`: the sections over every non-empty open are
  regular functions, and there is an `AlgebraicGeometry.Scheme.IdealSheafData` `I` (quasi-coherent,
  hence coherent on the Noetherian `X`) whose ideal on each non-empty affine open `U` is the set of
  sections of `𝒥(‖L‖)` over `U`. "Nonzero" is `I ≠ ⊥`.
* [lazarsfeld2004] takes an integer `m ≥ 1` in place of `t`; the statement holds for every real
  `t ≥ 0`, and is stated so.
* Pseudo-effectivity and bigness contain the projectivity of the structure morphism
  `sX : X ⟶ Spec ℂ`; ampleness of `A` is `Flips.IsRelativelyAmple sX A`.

## References

* [R. Lazarsfeld, *Positivity in algebraic geometry II*, §11.1][lazarsfeld2004]
-/

open CategoryTheory TopologicalSpace AlgebraicGeometry

namespace MMP.Mori.RDivisor

open MMP.Intersection (RCartierDivisor IsWeilRDivisorOf IsMultiplierIdeal)

private theorem isMultiplierIdeal_restrict {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
    [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] {sX : X ⟶ Spec (.of k)}
    {Dc : RCartierDivisor X} {J : X.Opens → Set X.functionField} (hJ : IsMultiplierIdeal sX Dc J)
    {W V : X.Opens} (hVW : V ≤ W) (hV : Nonempty V) : J W ⊆ J V := by
  obtain ⟨X', μ, -, hμ⟩ := hJ
  obtain ⟨_, _, _, hdom, K, wK, F, -, -, -, hJe⟩ := hμ
  subst hJe
  intro g hg
  have hne : (μ ⁻¹ᵁ V : X'.Opens) ≠ ⊥ := by
    intro h'
    obtain ⟨y, hy⟩ := hV
    obtain ⟨z, hz⟩ := (DenseRange.exists_mem_open (f := μ.base) (Scheme.Hom.denseRange μ) V.isOpen ⟨y, hy⟩)
    have : z ∈ (μ ⁻¹ᵁ V : X'.Opens) := hz
    rw [h'] at this
    exact this
  refine ⟨fun h => absurd h hne, fun P hP => hg.2 P ?_⟩
  · obtain ⟨z, hz1, hz2⟩ := hP
    exact ⟨z, hz1, (μ.preimage_mono hVW) hz2⟩

private theorem asymptoticMultiplierIdeal_restrict {k : Type} [Field k] {X : Scheme.{0}}
    [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] {sX : X ⟶ Spec (.of k)}
    {L : RDivisor X} {U V : X.Opens} (hVU : V ≤ U) (hV : Nonempty V) {g : X.functionField}
    (hg : g ∈ L.asymptoticMultiplierIdeal sX U) : g ∈ L.asymptoticMultiplierIdeal sX V := by
  obtain ⟨y, hy⟩ := hV
  refine ⟨fun h => ?_, fun z hz => ?_⟩
  · exact absurd h (by rintro rfl; exact hy.elim)
  · obtain ⟨W, hzW, hWU, hW⟩ := hg.2 z (hVU hz)
    refine ⟨W ⊓ V, ⟨hzW, hz⟩, inf_le_right, ?_⟩
    refine AddSubmonoid.closure_mono ?_ hW
    rintro h ⟨D, hD, Dc, hDc, J, hJ, hh⟩
    exact ⟨D, hD, Dc, hDc, J, hJ,
      isMultiplierIdeal_restrict hJ inf_le_left ⟨⟨z, hzW, hz⟩⟩ hh⟩

/-- **`𝒥(‖t D + A‖)` is a nonzero coherent ideal sheaf.** Let `X` be a smooth projective variety
over `ℂ` with structure morphism `sX`, `D` a pseudo-effective and `A` an ample `ℝ`-divisor on `X`,
and `t ≥ 0`. Then over every non-empty open `U` the sections of `𝒥(‖t D + A‖)` are regular
functions on `U`, and there is a nonzero ideal sheaf `I` of `X` whose ideal on each non-empty
affine open `U` is exactly the set of sections of `𝒥(‖t D + A‖)` over `U`. -/
@[mmp "lem_nud_asymptotic_ideal_nonzero"]
public theorem IsPseudoEffectiveOver.asymptoticMultiplierIdeal_smul_add_exists_idealSheafData_ne_bot
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X]
    [CompactSpace X] [IsNormal X] {D A : RDivisor X} (hD : D.IsPseudoEffectiveOver sX)
    (hA : Flips.IsRelativelyAmple sX A) {t : ℝ} (ht : 0 ≤ t) :
    (∀ (U : X.Opens) [Nonempty U],
      (t • D + A).asymptoticMultiplierIdeal sX U ⊆ Set.range (X.germToFunctionField U)) ∧
    ∃ I : X.IdealSheafData, I ≠ ⊥ ∧ ∀ (U : X.affineOpens) [Nonempty (U : X.Opens)],
      (t • D + A).asymptoticMultiplierIdeal sX U =
        X.germToFunctionField (U : X.Opens) '' (I.ideal U : Set Γ(X, U)) := by
  classical
  haveI hXv : IsVariety ℂ sX := inferInstance
  haveI : IsIntegral X := hXv.toIsIntegral
  have hAbig : A.IsBigOver sX := isBigOver_of_isRelativelyAmple sX hD.1 hA
  have hbig : (t • D + A).IsBigOver sX := by
    rcases ht.eq_or_lt with h0 | hpos
    · subst h0
      simpa using hAbig
    · have h := IsBigOver.add_of_isPseudoEffectiveOver hAbig (hD.smul hpos)
      rwa [add_comm] at h
  have hne := hbig.rationalLinearSystemOver_nonempty
  have hsm : IsSmoothScheme sX := (isSmoothScheme_iff sX).2 inferInstance
  obtain ⟨h1, I, hI⟩ := asymptoticMultiplierIdeal_exists_idealSheafData hXv hsm (t • D + A)
  refine ⟨h1, I, ?_, hI⟩
  intro hbot
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨U, hxU, g, hg, hg0⟩ :=
    exists_ne_zero_mem_asymptoticMultiplierIdeal hsm hne x
  obtain ⟨V, hVaff, hxV, hVU⟩ := (Opens.isBasis_iff_nbhd.1 X.isBasis_affineOpens) hxU
  haveI : Nonempty (V : X.Opens) := ⟨⟨x, hxV⟩⟩
  have hgV := asymptoticMultiplierIdeal_restrict hVU ⟨⟨x, hxV⟩⟩ hg
  have h2 := hI ⟨V, hVaff⟩
  rw [hbot] at h2
  simp only at h2
  rw [h2] at hgV
  obtain ⟨a, ha, hag⟩ := hgV
  have : a = 0 := by simpa using ha
  subst this
  exact hg0 (by simpa using hag.symm)

end MMP.Mori.RDivisor
