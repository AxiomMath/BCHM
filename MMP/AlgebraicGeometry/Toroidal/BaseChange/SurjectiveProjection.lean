module
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.Defs
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.DenseComplBoundary
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.SmoothOffBoundary
public import MMP.AlgebraicGeometry.Singularities.Snc.SncPairProdAux

/-!
# The projection of a base change is surjective

Let `(W, D_W, f)` be a log smooth `B`-scheme over an SNC base `(B, D_B)` and
`β : (B'', D'') ⟶ (B, D_B)` a base modification. The projection `g : W'' ⟶ W` of the base
change `W''` (the normalization of the closure of `W ×_B (B'' ∖ D'')` in `W ×_B B''`) is
surjective. Its image is closed, since `g` is the composite of the integral morphism
`W'' ⟶ W ×_B B''` with the base change of the proper morphism `β`. Writing
`B° := β(B'' ∖ D'')`, the morphism `β` is an isomorphism over `B°`, so the image of `g` contains
`f⁻¹(B°)`, as a normalization is surjective. Each connected component of the normal scheme `W`
meets `f⁻¹(B°)`: off the boundary `f` is smooth, hence open, and the complement of the boundary
is dense. So the image of `g` is closed and dense.

## Main results

* `IsNormalizedBaseChange.surjective`: the projection `g : W'' ⟶ W` of the base change of a log
  smooth `B`-scheme along a base modification is surjective.

## Implementation notes

* The base field `k` is any field of characteristic zero; Abramovich and Karu [AK00] work
  over `ℂ`. The characteristic enters through the smoothness of a log smooth morphism off its
  boundary.
* No finiteness hypothesis on `W` is imposed: closedness of the image of `g` only needs `g` to
  be universally closed, which holds without `W` being quasi-compact or quasi-separated.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace MMP

/-- The generic point of an integral scheme lies on no divisor. -/
private theorem genericPoint_notMem_supp {X : Scheme.{u}} [IsIntegral X] (D : Mori.Divisor X) :
    genericPoint X ∉ (D.supp : Set X) := by
  intro hx
  obtain ⟨E, -, hE⟩ := Mori.DivisorWithCoeffs.mem_supp_iff.mp hx
  apply Helpers_lem_tsr_tor_snc_product.support_ne_univ E
  have hcl : IsClosed (E.support : Set X) := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact isClosed_closure
  have := hcl.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hE)
  rw [(genericPoint_spec X).def] at this
  exact Set.univ_subset_iff.mp this

/-- A smooth morphism is an open map. -/
private theorem isOpenMap_of_smooth {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] :
    IsOpenMap f := by
  haveI : Flat f := inferInstance
  haveI : LocallyOfFinitePresentation f := inferInstance
  haveI : UniversallyOpen f := UniversallyOpen.of_flat f
  exact f.isOpenMap

/-- **The projection of a base change is surjective.** Let `(W, D_W, f)` be a log smooth
`B`-scheme over a field of characteristic zero and `β : (B'', D'') ⟶ (B, D_B)` a base
modification. If `W''` with `g : W'' ⟶ W`, `f'' : W'' ⟶ B''` and boundary `D_W''` is the base
change of `(W, D_W, f)` along `β`, then `g` is surjective. -/
@[mmp "lem_tzn1_al_base_change_surjective"]
public theorem IsNormalizedBaseChange.surjective {k : Type u} [Field k] [CharZero k]
    {B B'' W W'' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {sB'' : B'' ⟶ Spec (.of k)}
    {D_B : Mori.Divisor B} {D'' : Mori.Divisor B''} {β : B'' ⟶ B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {g : W'' ⟶ W} {f'' : W'' ⟶ B''} {DW'' : W''.IdealSheafData}
    (hβ : IsBaseModification sB sB'' D_B D'' β) (hW : IsLogSmoothOver sB D_B f DW)
    (h : IsNormalizedBaseChange f DW β D'' g f'' DW'') :
    Surjective g := by
  obtain ⟨hqc, e, hg, -, -⟩ := h
  haveI : IsProper (pullback.fst f β) :=
    (IsProjective.pullback_fst f hβ.isGrothendieckProjective).isProper
  haveI hint : IsIntegralHom (@Scheme.Hom.fromNormalization _ _
      (pullback.snd f β ⁻¹ᵁ D''.supp.compl).ι hqc (instQuasiSeparatedOfMonoScheme _)) :=
    @Scheme.Hom.instIsIntegralHomFromNormalization _ _
      (pullback.snd f β ⁻¹ᵁ D''.supp.compl).ι hqc (instQuasiSeparatedOfMonoScheme _)
  haveI huc : UniversallyClosed g := by
    rw [← hg]
    infer_instance
  haveI hvB'' := hβ.isSNCBase_source.isVariety
  haveI hvB := hβ.isSNCBase.isVariety
  have hη := genericPoint_notMem_supp D''
  set O : Set B := β '' (D''.supp : Set B'')ᶜ with hO
  have hOopen : IsOpen O := hβ.isOpen_image_compl_supp
  have hOne : O.Nonempty := ⟨β (genericPoint B''), genericPoint B'', hη, rfl⟩
  have hOdense : Dense O := hOopen.dense hOne
  have hsub : f ⁻¹' O ⊆ Set.range g := by
    rintro w ⟨b, hb, hwb⟩
    obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := β) w b
      hwb.symm
    have hz : z ∈ (pullback.snd f β ⁻¹ᵁ D''.supp.compl) := by
      show (pullback.snd f β) z ∈ D''.supp.compl
      rw [hz2]; exact hb
    obtain ⟨y, hy⟩ : z ∈ Set.range (pullback.snd f β ⁻¹ᵁ D''.supp.compl).ι := by
      rw [Scheme.Opens.range_ι]; exact hz
    refine ⟨e.inv ((@Scheme.Hom.toNormalization _ _
      (pullback.snd f β ⁻¹ᵁ D''.supp.compl).ι hqc (instQuasiSeparatedOfMonoScheme _)) y), ?_⟩
    rw [← hg]
    have := @Scheme.Hom.toNormalization_fromNormalization _ _
      (pullback.snd f β ⁻¹ᵁ D''.supp.compl).ι hqc (instQuasiSeparatedOfMonoScheme _)
    rw [← hz1, ← hy]
    have he : ∀ x, e.hom (e.inv x) = x := fun x => by
      rw [← Scheme.Hom.comp_apply]; simp
    have key : (@Scheme.Hom.fromNormalization _ _
      (pullback.snd f β ⁻¹ᵁ D''.supp.compl).ι hqc (instQuasiSeparatedOfMonoScheme _))
      ((@Scheme.Hom.toNormalization _ _
      (pullback.snd f β ⁻¹ᵁ D''.supp.compl).ι hqc (instQuasiSeparatedOfMonoScheme _)) y) =
      (pullback.snd f β ⁻¹ᵁ D''.supp.compl).ι y := by
      rw [← Scheme.Hom.comp_apply, this]
    simp only [Scheme.Hom.comp_apply, he, key]
  have hdW := hW.dense_compl_support
  haveI := hW.smooth_compl_boundary
  have hopen : IsOpenMap ((Scheme.Opens.ι DW.support.compl) ≫ f) :=
    isOpenMap_of_smooth ((Scheme.Opens.ι DW.support.compl) ≫ f)
  have hdense : Dense (f ⁻¹' O) := by
    rw [dense_iff_inter_open]
    intro U hU hUne
    obtain ⟨w0, hw0U, hw0⟩ := hdW.inter_open_nonempty U hU hUne
    have hw0' : w0 ∈ Set.range (Scheme.Opens.ι DW.support.compl) := by
      rw [Scheme.Opens.range_ι]; exact hw0
    obtain ⟨x0, hx0⟩ := hw0'
    have hUo : IsOpen ((Scheme.Opens.ι DW.support.compl) ⁻¹' U) :=
      hU.preimage (Scheme.Opens.ι DW.support.compl).continuous
    have hV := hopen _ hUo
    have hVne : (((Scheme.Opens.ι DW.support.compl) ≫ f) ''
        ((Scheme.Opens.ι DW.support.compl) ⁻¹' U)).Nonempty :=
      ⟨_, x0, by simpa [hx0] using hw0U, rfl⟩
    obtain ⟨b, ⟨x, hxU, rfl⟩, hbO⟩ := hOdense.inter_open_nonempty _ hV hVne
    exact ⟨(Scheme.Opens.ι DW.support.compl) x, hxU, hbO⟩
  refine ⟨fun w => ?_⟩
  have hcl : IsClosed (Set.range g) := (Scheme.Hom.isClosedMap g).isClosed_range
  have : w ∈ closure (f ⁻¹' O) := by rw [hdense.closure_eq]; trivial
  exact hcl.closure_subset_iff.mpr hsub this

end MMP
