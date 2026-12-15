module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Morphisms.Birational.RationalMap
public import MMP.AlgebraicGeometry.Positivity.RestrictOpenBase
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyWithRestrictOpen
public import MMP.AlgebraicGeometry.Morphisms.FiniteCoheight

/-!
# Bigness over a finite birational modification of the base

Let `π : X ⟶ Ũ` be a morphism from a normal variety `X` and `ν : Ũ ⟶ U` a finite birational
morphism, with `π ≫ ν` projective (for instance `ν` the normalization of a quasi-projective variety
`U`). An `ℝ`-divisor `D` on `X` is big over `U` along `π ≫ ν` if and only if it is big over `Ũ`
along `π`.

Since `ν` is finite and birational it is surjective, an isomorphism over a neighbourhood of the
generic point `η` of `U`, and the generic point `η̃` of `Ũ` is the only point over `η`. Hence
`dim Ũ = dim U`, `π` is dominant if and only if `π ≫ ν` is, `κ(η̃) = κ(η)`, and for every coherent
`𝒪_X`-module `ℱ` the stalks `((π ≫ ν)_* ℱ)_η` and `(π_* ℱ)_η̃` agree. Consequently the growth rates
defining `Mori.RDivisor.IsBigOver` over `U` and over `Ũ` coincide.

## Main results

* `Mori.RDivisor.isBigOver_comp_iff`: `D` is big over `U` along `π ≫ ν` if and only if it is big
  over `Ũ` along `π`.

## Implementation notes

Birkar, Cascini, Hacon and McKernan show bigness of `D` over `U` equivalent to bigness over `Ũ` for
`U` a quasi-projective variety, `Ũ` a normal variety, `ν` an isomorphism over the nonsingular locus
of `U`, `π ≫ ν` dominant and both `π ≫ ν` and `π` projective. Here `ν` is only assumed finite
(`AlgebraicGeometry.IsFinite`) and birational (`Mori.IsBirationalMorphism`), `Ũ` irreducible, and
`π ≫ ν` projective. Projectivity of `π` follows, as `ν` is separated
(`AlgebraicGeometry.IsProjective.of_comp`); dominance of the structure morphism is part of
`Mori.RDivisor.IsBigOver` over both `U` and `Ũ`; a birational morphism is an isomorphism over a
dense open subset, which replaces the nonsingular locus.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of log
  general type*][BCHM]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RDivisor

section Aux

/-- Two points of a finite scheme over `Y` in the same fibre, one specializing to the other, are
equal: the fibres of a finite morphism are discrete. -/
private theorem eq_of_specializes_of_map_eq {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
    {x x' : X} (h : x ⤳ x') (hf : f x = f x') : x = x' := by
  haveI : LocallyQuasiFinite f := inferInstance
  have hd := Scheme.Hom.isDiscrete_preimage_singleton f (f x)
  have hx : x ∈ f ⁻¹' {f x} := rfl
  have hx' : x' ∈ f ⁻¹' {f x} := hf.symm
  have hd' : DiscreteTopology (f ⁻¹' {f x}) := hd.to_subtype
  have h1 : (⟨x, hx⟩ : f ⁻¹' {f x}) ⤳ ⟨x', hx'⟩ :=
    (Topology.IsInducing.subtypeVal.specializes_iff (x := (⟨x, hx⟩ : f ⁻¹' {f x}))
      (y := ⟨x', hx'⟩)).mp h
  have h2 : (⟨x, hx⟩ : f ⁻¹' {f x}) = ⟨x', hx'⟩ := by
    rw [specializes_iff_mem_closure, (isClosed_discrete _).closure_eq] at h1
    exact (Set.mem_singleton_iff.mp h1).symm
  exact congrArg Subtype.val h2

/-- A finite birational morphism `ν : Ũ ⟶ U` from an irreducible scheme is an isomorphism over a
nonempty open subset `V` of `U` whose preimage is nonempty. -/
private theorem exists_isIso_morphismRestrict {Ũ U : Scheme.{u}} [IrreducibleSpace Ũ]
    (ν : Ũ ⟶ U) [IsFinite ν] (hν : IsBirationalMorphism ν) :
    ∃ V : U.Opens, IsIso (ν ∣_ V) ∧ (ν ⁻¹ᵁ V : Set Ũ).Nonempty := by
  obtain ⟨e, he⟩ := hν
  rw [Scheme.PartialIso.toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff] at he
  obtain ⟨W, hW, hWe, hWf, h⟩ := he
  simp only [Scheme.PartialMap.restrict, Scheme.PartialIso.toPartialMap_hom,
    Scheme.Hom.toPartialMap_hom] at h
  have hWe' : W ≤ e.source := hWe
  have hg : W.ι ≫ ν = Ũ.homOfLE hWe' ≫ e.iso.hom ≫ e.target.ι := by
    have hWf' : W ≤ ⊤ := le_top
    have h' : Ũ.homOfLE hWe' ≫ e.iso.hom ≫ e.target.ι = Ũ.homOfLE hWf' ≫ Ũ.topIso.hom ≫ ν := h
    rw [h', ← Category.assoc (Ũ.homOfLE hWf')]
    congr 1
    simp
  haveI : IsOpenImmersion (W.ι ≫ ν) := by rw [hg]; infer_instance
  have hZ : IsClosed (ν '' ((W : Set Ũ)ᶜ)) := ν.isClosedMap _ W.isOpen.isClosed_compl
  let V : U.Opens :=
    ⟨Set.range (W.ι ≫ ν) ∩ (ν '' ((W : Set Ũ)ᶜ))ᶜ,
      (W.ι ≫ ν).isOpenEmbedding.isOpen_range.inter hZ.isOpen_compl⟩
  have hle : ν ⁻¹ᵁ V ≤ W := by
    intro y hy
    by_contra hyW
    exact hy.2 ⟨y, hyW, rfl⟩
  have hη : genericPoint Ũ ∈ W := by
    haveI : Nonempty Ũ := ⟨genericPoint Ũ⟩
    obtain ⟨x, hx⟩ := hW.nonempty
    exact ((genericPoint_spec Ũ).mem_open_set_iff W.isOpen).mpr ⟨x, trivial, hx⟩
  have hηV : genericPoint Ũ ∈ ν ⁻¹ᵁ V := by
    refine ⟨⟨⟨genericPoint Ũ, hη⟩, rfl⟩, ?_⟩
    rintro ⟨z, hz, hzη⟩
    exact hz (eq_of_specializes_of_map_eq ν (genericPoint_specializes z) hzη.symm ▸ hη)
  refine ⟨V, ?_, ⟨_, hηV⟩⟩
  rw [isIso_iff_isOpenImmersion_and_surjective]
  have hcomp : (ν ∣_ V) ≫ V.ι = Ũ.homOfLE hle ≫ (W.ι ≫ ν) := by
    rw [morphismRestrict_ι, ← Category.assoc, Scheme.homOfLE_ι]
  haveI : IsOpenImmersion ((ν ∣_ V) ≫ V.ι) := by rw [hcomp]; infer_instance
  refine ⟨IsOpenImmersion.of_comp (ν ∣_ V) V.ι, ⟨fun v => ?_⟩⟩
  obtain ⟨⟨w, hwW⟩, hw⟩ := v.2.1
  have hwV : ν w ∈ V := by
    have : ν w = v.1 := hw
    rw [this]; exact v.2
  refine ⟨⟨w, hwV⟩, V.ι.isOpenEmbedding.injective ?_⟩
  have e1 : ((ν ∣_ V) ≫ V.ι) ⟨w, hwV⟩ = ((ν ⁻¹ᵁ V).ι ≫ ν) ⟨w, hwV⟩ := by
    rw [morphismRestrict_ι]
  exact e1.trans hw

/-- The fibre rank of the direct image along an isomorphism `e` at `e z` is the fibre rank at
`z`. -/
private theorem fiberRank_pushforward_of_isIso {Z T : Scheme.{u}} (e : Z ⟶ T) [IsIso e]
    (N : Z.Modules) (z : Z) :
    ((Scheme.Modules.pushforward e).obj N).fiberRank (e z) = N.fiberRank z := by
  haveI : IsIso ((Scheme.Modules.restrictAdjunction e).counit.app N) := inferInstance
  rw [← Stacks.FiniteLocallyFree.Reduced.fiberRank_restrict e]
  exact Scheme.Modules.fiberRank_eq_of_iso
    (asIso ((Scheme.Modules.restrictAdjunction e).counit.app N)) z

/-- The generic rank is unchanged by composing with an isomorphism. -/
private theorem relativeGenericRank_comp_of_isIso {Y Z T : Scheme.{u}} [IrreducibleSpace Y]
    (g : Y ⟶ Z) (e : Z ⟶ T) [IsIso e] (F : Y.Modules) :
    relativeGenericRank (g ≫ e) F = relativeGenericRank g F := by
  unfold relativeGenericRank
  rw [Scheme.Hom.comp_apply]
  rw [Scheme.Modules.fiberRank_eq_of_iso ((Scheme.Modules.pushforwardComp g e).symm.app F)]
  exact fiberRank_pushforward_of_isIso e _ _

end Aux

/-- **Bigness over a finite birational modification of the base.** Let `X` be a normal
irreducible locally Noetherian scheme, `π : X ⟶ Ũ` a morphism to an irreducible scheme and
`ν : Ũ ⟶ U` a finite birational morphism such that `π ≫ ν` is projective. An `ℝ`-divisor `D`
on `X` is big over `U` along `π ≫ ν` if and only if it is big over `Ũ` along `π`. -/
@[mmp "lem_bmn_normal_base_big"]
public theorem isBigOver_comp_iff {X Ũ U : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    [IrreducibleSpace X] [IrreducibleSpace Ũ] {π : X ⟶ Ũ} {ν : Ũ ⟶ U} [IsFinite ν]
    (hν : IsBirationalMorphism ν) (hπ : IsGrothendieckProjective (π ≫ ν)) (D : RDivisor X) :
    D.IsBigOver (π ≫ ν) ↔ D.IsBigOver π := by
  haveI : IsReduced X := inferInstance
  haveI : IsIntegral X := isIntegral_of_irreducibleSpace_of_isReduced X
  have hπ' : IsGrothendieckProjective π := IsProjective.of_comp π ν hπ
  haveI : IsDominant ν := hν.isDominant
  obtain ⟨V, hV, y, hy⟩ := exists_isIso_morphismRestrict ν hν
  have hdim : topologicalKrullDim Ũ = topologicalKrullDim U :=
    topologicalKrullDim_eq_of_isFinite_of_isDominant ν
  haveI : Nonempty (ν ⁻¹ᵁ V) := ⟨⟨y, hy⟩⟩
  haveI : IsDominant (ν ⁻¹ᵁ V).ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty _
  have hdom : IsDominant (π ≫ ν) → IsDominant π := by
    intro hd
    haveI : Nonempty (π ⁻¹ᵁ (ν ⁻¹ᵁ V)) := by
      obtain ⟨x, hx⟩ := hd.denseRange.exists_mem_open V.isOpen ⟨ν y, hy⟩
      exact ⟨⟨x, hx⟩⟩
    haveI : Nonempty ((π ≫ ν) ⁻¹ᵁ V) := inferInstanceAs (Nonempty (π ⁻¹ᵁ (ν ⁻¹ᵁ V)))
    haveI : IsDominant (π ≫ ν) := hd
    haveI h1 : IsDominant ((π ≫ ν) ∣_ V) := IsDominant.morphismRestrict (π ≫ ν) V
    have h2 : IsDominant ((π ∣_ (ν ⁻¹ᵁ V)) ≫ (ν ∣_ V)) := by
      rwa [← morphismRestrict_comp]
    haveI : IsDominant (π ∣_ (ν ⁻¹ᵁ V)) :=
      IsDominant.of_comp_of_isOpenImmersion _ (ν ∣_ V)
    haveI : IsDominant ((π ∣_ (ν ⁻¹ᵁ V)) ≫ (ν ⁻¹ᵁ V).ι) := inferInstance
    haveI : IsDominant ((π ⁻¹ᵁ (ν ⁻¹ᵁ V)).ι ≫ π) := by
      rw [← morphismRestrict_ι]; infer_instance
    exact IsDominant.of_comp (π ⁻¹ᵁ (ν ⁻¹ᵁ V)).ι π
  have hrank : IsDominant π → ∀ m : ℕ,
      relativeGenericRank (π ≫ ν) (DivisorWithCoeffs.roundDown ((m : ℝ) • D)).divisorialSheaf =
        relativeGenericRank π (DivisorWithCoeffs.roundDown ((m : ℝ) • D)).divisorialSheaf := by
    intro hd m
    haveI : Nonempty (π ⁻¹ᵁ (ν ⁻¹ᵁ V)) := by
      obtain ⟨x, hx⟩ := hd.denseRange.exists_mem_open (ν ⁻¹ᵁ V).isOpen ⟨y, hy⟩
      exact ⟨⟨x, hx⟩⟩
    haveI : Nonempty ((π ≫ ν) ⁻¹ᵁ V) := inferInstanceAs (Nonempty (π ⁻¹ᵁ (ν ⁻¹ᵁ V)))
    haveI : IsIntegral (π ⁻¹ᵁ (ν ⁻¹ᵁ V)).toScheme :=
      isIntegral_of_isOpenImmersion (π ⁻¹ᵁ (ν ⁻¹ᵁ V)).ι
    have h1 : relativeGenericRank ((π ∣_ (ν ⁻¹ᵁ V)) ≫ (ν ∣_ V))
        (DivisorWithCoeffs.roundDown ((m : ℝ) •
          DivisorWithCoeffs.restrictOpen (π ⁻¹ᵁ (ν ⁻¹ᵁ V)) D)).divisorialSheaf =
        relativeGenericRank (π ≫ ν)
          (DivisorWithCoeffs.roundDown ((m : ℝ) • D)).divisorialSheaf := by
      have := relativeGenericRank_morphismRestrict_roundDown_smul (π ≫ ν) V D m
      rwa [morphismRestrict_comp] at this
    rw [← h1, relativeGenericRank_comp_of_isIso]
    exact relativeGenericRank_morphismRestrict_roundDown_smul π (ν ⁻¹ᵁ V) D m
  unfold IsBigOver
  constructor
  · rintro ⟨-, hd, a, b, ha, hb, hl⟩
    have hd' := hdom hd
    refine ⟨hπ', hd', a, b, ha, hdim.trans hb, ?_⟩
    simpa only [hrank hd'] using hl
  · rintro ⟨-, hd, a, b, ha, hb, hl⟩
    refine ⟨hπ, inferInstance, a, b, ha, hdim.symm.trans hb, ?_⟩
    simpa only [← hrank hd] using hl

end MMP.Mori.RDivisor

end
