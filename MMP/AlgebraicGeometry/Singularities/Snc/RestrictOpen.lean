module

public import MMP.AlgebraicGeometry.MMP.Basic
public import MMP.AlgebraicGeometry.MMP.Threefold.Canonical

/-!
# Simple normal crossing divisors on open subschemes

Let `X` be a scheme locally of finite type over a field `k`. Being a simple normal crossing
divisor is local on `X`: if `S` is a reduced effective divisor on `X` and `𝒰` is a family of open
subschemes of `X` with `S|_U` snc on every `U ∈ 𝒰`, then `S|_O` is snc on every open `O ⊆ X`
covered by `𝒰`. Indeed, a component of `S|_O` is smooth near each of its points, as the
restriction of a component of some `S|_U`, and a closed point of `O` is a closed point of some
`U ∈ 𝒰`, where the local condition holds. Taking reduced divisors commutes with restriction to
an open subscheme, so the same holds for divisors with snc support.

## Main results

* `MMP.Intersection.reducedDivisor_restrictOpen`: `(Δ|_U)_red = (Δ_red)|_U`.
* `MMP.Flips.isSNCDivisor_restrictOpen_of_forall_mem`: being an snc divisor is local on `X`.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Intersection

open MMP.Mori (DivisorWithCoeffs)

variable {X : Scheme.{u}}

/-- The reduced divisor of the restriction of `Δ` to an open subscheme `U` is the restriction of
the reduced divisor of `Δ`. -/
theorem reducedDivisor_restrictOpen {R : Type*} [Zero R] (U : X.Opens)
    (Δ : DivisorWithCoeffs R X) :
    reducedDivisor (DivisorWithCoeffs.restrictOpen U Δ) =
      (reducedDivisor Δ).restrictOpen U := by
  classical
  ext P
  rw [DivisorWithCoeffs.coeff_restrictOpen]
  simp only [reducedDivisor, coeff_reducedDivisorOf, Finsupp.mem_support_iff]
  rfl

end MMP.Intersection

namespace MMP.Flips

open MMP.Mori MMP.Threefold.Mori.OpenRestriction

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [LocallyOfFiniteType sX]

/-- Being a simple normal crossing divisor is local: if the restrictions of a reduced effective
divisor `S` to the members of a family `𝒰` of open subschemes are snc, so is the restriction of
`S` to any open subscheme `O` covered by `𝒰`. -/
theorem isSNCDivisor_restrictOpen_of_forall_mem {S : Divisor X}
    (hS : MMP.Intersection.IsReducedEffective S) (𝒰 : Set X.Opens) (O : X.Opens)
    (hO : ∀ x ∈ O, ∃ U ∈ 𝒰, x ∈ U)
    (h𝒰 : ∀ U ∈ 𝒰, IsSNCDivisor (U.ι ≫ sX) (S.restrictOpen U)) :
    IsSNCDivisor (O.ι ≫ sX) (S.restrictOpen O) := by
  haveI : LocallyOfFinitePresentation sX :=
    (LocallyOfFinitePresentation.iff_locallyOfFiniteType (f := sX)).mpr inferInstance
  refine ⟨fun E => hS _, fun E' hE' => ?_, fun p hp => ?_⟩
  · set P := OpenWeilRestriction.primeDivisorMap O.ι E'
    have hSP : S P ≠ 0 := (Finsupp.mem_support_iff (f := S.restrictOpen O)).mp hE'
    have : LocallyOfFinitePresentation (P.idealSheaf.subschemeι ≫ sX) :=
      (LocallyOfFinitePresentation.iff_locallyOfFiniteType
        (f := P.idealSheaf.subschemeι ≫ sX)).mpr inferInstance
    refine (isSmoothScheme_comap_iff O.ι sX P.idealSheaf E'.idealSheaf
      (idealSheaf_comap_primeDivisorMap O.ι E')).mpr fun z hz => ?_
    have hxO : P.idealSheaf.subschemeι z ∈ O := by
      rw [← SetLike.mem_coe, ← Scheme.Opens.range_ι O]; exact hz
    obtain ⟨U, hU𝒰, hxU⟩ := hO _ hxO
    have hxP : P.idealSheaf.subschemeι z ∈ P.support := by
      have : P.idealSheaf.subschemeι z ∈ Set.range P.idealSheaf.subschemeι := ⟨z, rfl⟩
      rwa [Scheme.IdealSheafData.range_subschemeι] at this
    obtain ⟨EU, hEU⟩ := exists_primeDivisorMap_eq_of_mem_support U.ι P ⟨_, hxU⟩ hxP
    have hEUs : EU ∈ (S.restrictOpen U).support := by
      rw [Finsupp.mem_support_iff]
      change S (OpenWeilRestriction.primeDivisorMap U.ι EU) ≠ 0
      rwa [hEU]
    exact ((isSmoothScheme_comap_iff U.ι sX P.idealSheaf EU.idealSheaf
      (hEU ▸ idealSheaf_comap_primeDivisorMap U.ι EU)).mp ((h𝒰 U hU𝒰).2.1 EU hEUs))
      z ⟨⟨_, hxU⟩, rfl⟩
  · have := LocallyOfFiniteType.jacobsonSpace sX
    obtain ⟨U, hU𝒰, hxU⟩ := hO (O.ι p) p.2
    have hpX : O.ι p ∈ closedPoints X := by
      rw [← Set.mem_preimage, O.ι.isOpenEmbedding.preimage_closedPoints]; exact hp
    have hq : (⟨O.ι p, hxU⟩ : U) ∈ closedPoints U := by
      rw [← U.ι.isOpenEmbedding.preimage_closedPoints]; exact hpX
    exact (sncStalk_restrict_iff O.ι S p).mpr
      ((sncStalk_restrict_iff U.ι S _).mp ((h𝒰 U hU𝒰).2.2 _ hq))

end MMP.Flips
