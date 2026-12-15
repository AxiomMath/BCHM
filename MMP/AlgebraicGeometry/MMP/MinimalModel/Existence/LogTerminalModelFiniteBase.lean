module
public import Mathlib
public import StacksFrontier.AlgebraicGeometry.FiniteMorphismProjective.Projective
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModel
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Morphisms.ProjectiveComp
public import MMP.AlgebraicGeometry.Morphisms.Birational.CompHomIso
public import MMP.AlgebraicGeometry.MMP.Contraction.NonPositiveContraction

/-!
# Log terminal models over a finite cover of the base

Let `X` be a normal variety over a field `k` with a divisor `K_X` and an `ℝ`-divisor `Δ`, let
`π : X ⟶ U` and `π' : X ⟶ Ũ` be morphisms, and let `ν : Ũ ⟶ U` be a finite morphism with
`π' ≫ ν = π`. A log terminal model `φ : X ⤏ Y` of `K_X + Δ` over `Ũ`, with structure morphism
`πY : Y ⟶ Ũ`, is also a log terminal model of `K_X + Δ` over `U`, with structure morphism
`πY ≫ ν`. Indeed `ν` is projective, so `π` and `πY ≫ ν` are projective; `φ` is still a map over
`U`; the negativity, `ℚ`-factoriality and dlt conditions do not involve the base; and since the
fibres of `ν` are finite, every curve of `Y` contracted by `πY ≫ ν` is contracted by `πY`, so
nefness over `Ũ` implies nefness over `U`.

## Main results

* `BCHM.RationalMap.IsLogTerminalModel.comp_of_isFinite`: a log terminal model over `Ũ` is a log
  terminal model over `U`.

## Implementation notes

In [BCHM], `U` is a quasi-projective complex variety, `X` and `Ũ` are normal varieties, and `π`
and `π'` are projective. Here the field `k` and the universe are arbitrary, and of `U` only
quasi-compactness and quasi-separatedness are assumed, which a quasi-projective variety has and
which is what makes a composite of projective morphisms to `U` projective. The normality of `Ũ`
is not used, the projectivity of `π'` is part of the hypothesis that `φ` is a log terminal model
over `Ũ`, and the projectivity of `π = π' ≫ ν` follows from it.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

/-- **Log terminal models over a finite cover of the base.** Let `ν : Ũ ⟶ U` be a finite morphism
to a quasi-compact quasi-separated scheme and `π' : X ⟶ Ũ` with `π' ≫ ν = π`. If `φ : X ⤏ Y` is a
log terminal model of `K + Δ` over `Ũ` with structure morphism `πY`, then `φ` is a log terminal
model of `K + Δ` over `U` with structure morphism `πY ≫ ν`. -/
@[mmp "lem_bmn_normal_base_ltm"]
public theorem IsLogTerminalModel.comp_of_isFinite {k : Type u} [Field k] {X Y Ũ U : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] [IsLocallyNoetherian Y] [IsNormal Y]
    [CompactSpace U] [QuasiSeparatedSpace U] {π' : X ⟶ Ũ} {πY : Y ⟶ Ũ} {n : ℕ} {K : Divisor X}
    {Δ : RDivisor X} {φ : X.RationalMap Y} (ν : Ũ ⟶ U) [IsFinite ν] {π : X ⟶ U}
    (hπ : π' ≫ ν = π) (h : IsLogTerminalModel sX sY π' πY n K Δ φ) :
    IsLogTerminalModel sX sY π (πY ≫ ν) n K Δ φ := by
  subst hπ
  have hbc := h.isNegative.isBirationalContractionOver
  have hY : MMP.IsGrothendieckProjective (πY ≫ ν) :=
    MMP.isProjective_comp hbc.isGrothendieckProjective_target
      (Stacks.FiniteMorphismProjective.isProjective_of_isFinite ν)
  have hX : MMP.IsGrothendieckProjective (π' ≫ ν) :=
    MMP.isProjective_comp hbc.isGrothendieckProjective
      (Stacks.FiniteMorphismProjective.isProjective_of_isFinite ν)
  have hover : Flips.RationalMap.IsOver (π' ≫ ν) (πY ≫ ν) φ := by
    unfold Flips.RationalMap.IsOver
    rw [← Scheme.RationalMap.compHom_compHom, Scheme.Hom.toRationalMap_comp]
    exact congrArg (fun ψ => ψ.compHom ν) hbc.isOver
  refine
    { isLogCanonical := h.isLogCanonical
      isQuasiProjectiveVariety_target := h.isQuasiProjectiveVariety_target
      isQFactorial_target := h.isQFactorial_target
      isNegative :=
        { isBirationalContractionOver :=
            { isGrothendieckProjective := hX
              isGrothendieckProjective_target := hY
              isBirational := hbc.isBirational
              isOver := hover
              isMorphismInCodimOne := hbc.isMorphismInCodimOne
              not_isInverseExceptional := hbc.not_isInverseExceptional }
          exists_commonResolution := h.isNegative.exists_commonResolution }
      isDivisoriallyLogTerminal := h.isDivisoriallyLogTerminal
      isRelativelyNef := ?_ }
  haveI : QuasiCompact sY := h.isQuasiProjectiveVariety_target.toIsVariety.toQuasiCompact
  obtain ⟨m, r, L, hL, hD, hC⟩ := h.isRelativelyNef
  refine ⟨m, r, L, hL, hD, fun C hC' x hx => hC C ?_ x hx⟩
  intro z hz
  exact ((ν.isDiscrete_preimage_singleton (ν (πY C.point))).eq_of_specializes
    ((specializes_iff_mem_closure.mpr hz).map πY.continuous) rfl
    ((hC' z hz).trans (hC' _ (subset_closure rfl)).symm)).symm

end MMP.BCHM.RationalMap
