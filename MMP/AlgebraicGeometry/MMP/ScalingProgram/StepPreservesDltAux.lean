module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.DivisorOfFunctionFieldTransport
public import MMP.AlgebraicGeometry.Singularities.Snc.RestrictOpen
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyExistence
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakLcModelComparison

/-!
Helpers of card `lem_bcv_scaling_one_step_dlt`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bcv_scaling_one_step_dlt` is a card.
-/

@[expose] public section

namespace Helpers_lem_bcv_scaling_one_step_dlt

open CategoryTheory AlgebraicGeometry
open scoped WithZero
open MMP.Mori
variable {X U Z Y : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)} {sZ : Z ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]




/-! ### Transport of log smoothness along an open immersion -/

section LogSmoothTransport

/-- A point of a scheme locally of finite type over a field which is closed after an open
immersion into it is closed. -/
theorem isClosed_singleton_image_of_isOpenImmersion {V X : Scheme.{0}}
    (sX : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType sX] (j : V ⟶ X) [IsOpenImmersion j] {x : V}
    (hx : IsClosed ({x} : Set V)) : IsClosed ({j x} : Set X) := by
  have := LocallyOfFiniteType.jacobsonSpace sX
  refine isClosed_singleton_of_isLocallyClosed_singleton ?_
  have h1 : ({j x} : Set X) = j '' {x} := by simp
  rw [h1]
  exact (hx.isLocallyClosed).image j.isOpenEmbedding.toIsInducing
    j.isOpenEmbedding.isOpen_range.isLocallyClosed

/-- Being a simple normal crossing divisor passes to the restriction along an open immersion into
an open subscheme on which the divisor is snc. -/
theorem isSNCDivisor_comap_of_forall_mem {V X : Scheme.{0}}
    [IsLocallyNoetherian V] [IsNormal V] [IsLocallyNoetherian X] [IsNormal X]
    (sX : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType sX]
    (j : V ⟶ X) [IsOpenImmersion j] (U : X.Opens) (hjU : ∀ v, j v ∈ U)
    {S : Divisor X} (hS : MMP.Intersection.IsReducedEffective S)
    (hU : MMP.Flips.IsSNCDivisor (U.ι ≫ sX) (S.restrictOpen U)) :
    MMP.Flips.IsSNCDivisor (j ≫ sX)
      (Finsupp.comapDomain (OpenWeilRestriction.primeDivisorMap j) S
        (OpenWeilRestriction.primeDivisorMap_injective j).injOn) := by
  haveI : LocallyOfFinitePresentation sX :=
    (LocallyOfFinitePresentation.iff_locallyOfFiniteType (f := sX)).mpr inferInstance
  refine ⟨fun E => hS (OpenWeilRestriction.primeDivisorMap j E), fun E' hE' => ?_, fun p hp => ?_⟩
  · set P := OpenWeilRestriction.primeDivisorMap j E' with hP
    have hSP : S P ≠ 0 := by
      have := (Finsupp.mem_support_iff (f := Finsupp.comapDomain
        (OpenWeilRestriction.primeDivisorMap j) S
        (OpenWeilRestriction.primeDivisorMap_injective j).injOn)).mp hE'
      exact this
    have hlfp : LocallyOfFinitePresentation (P.idealSheaf.subschemeι ≫ sX) :=
      (LocallyOfFinitePresentation.iff_locallyOfFiniteType
        (f := P.idealSheaf.subschemeι ≫ sX)).mpr inferInstance
    refine (MMP.Threefold.Mori.OpenRestriction.isSmoothScheme_comap_iff j sX P.idealSheaf
      E'.idealSheaf
      (MMP.Threefold.Mori.OpenRestriction.idealSheaf_comap_primeDivisorMap j E')).mpr ?_
    intro z hz
    have hxU : P.idealSheaf.subschemeι z ∈ U := by
      obtain ⟨v, hv⟩ := hz
      rw [← hv]; exact hjU v
    have hxP : P.idealSheaf.subschemeι z ∈ P.support := by
      have : P.idealSheaf.subschemeι z ∈ Set.range P.idealSheaf.subschemeι := ⟨z, rfl⟩
      rwa [Scheme.IdealSheafData.range_subschemeι] at this
    obtain ⟨EU, hEU⟩ :=
      MMP.Threefold.Mori.OpenRestriction.exists_primeDivisorMap_eq_of_mem_support U.ι P
        ⟨_, hxU⟩ hxP
    have hEUs : EU ∈ (S.restrictOpen U).support := by
      rw [Finsupp.mem_support_iff]
      change S (OpenWeilRestriction.primeDivisorMap U.ι EU) ≠ 0
      rw [hEU]; exact hSP
    have hsm := hU.2.1 EU hEUs
    exact ((MMP.Threefold.Mori.OpenRestriction.isSmoothScheme_comap_iff U.ι sX P.idealSheaf
      EU.idealSheaf (by
        rw [← hEU]
        exact MMP.Threefold.Mori.OpenRestriction.idealSheaf_comap_primeDivisorMap U.ι EU)).mp hsm)
      z ⟨⟨_, hxU⟩, rfl⟩
  · have hxc : IsClosed ({j p} : Set X) := isClosed_singleton_image_of_isOpenImmersion sX j hp
    let q : U := ⟨j p, hjU p⟩
    have hq : IsClosed ({q} : Set U) := by
      have : ({q} : Set U) = U.ι ⁻¹' {j p} := by
        ext y
        simp only [Set.mem_singleton_iff, Set.mem_preimage]
        exact ⟨fun h => h ▸ rfl, fun h => U.ι.isOpenEmbedding.injective h⟩
      rw [this]
      exact hxc.preimage U.ι.continuous
    have h1 := (MMP.Threefold.Mori.OpenRestriction.sncStalk_restrict_iff U.ι S q).mp
      (hU.2.2 q hq)
    have e : U.ι q = j p := rfl
    rw [e] at h1
    exact (MMP.Threefold.Mori.OpenRestriction.sncStalk_restrict_iff j S p).mpr h1





end LogSmoothTransport

end Helpers_lem_bcv_scaling_one_step_dlt
