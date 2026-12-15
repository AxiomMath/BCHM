module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.Defs
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Normal
public import MMP.AlgebraicGeometry.Morphisms.Smooth.IrreducibleComponents
public import MMP.AlgebraicGeometry.StalkValuationRing
public import MMP.AlgebraicGeometry.Variety.SmoothEmbedding

/-!
# The projection of a base change is projective

Let `(W, D_W, f)` be a log smooth `B`-scheme over an SNC base `(B, D_B)` and
`β : (B'', D'') ⟶ (B, D_B)` a base modification. The base change `W''` is the normalization of
the closure `Z` of `W ×_B (B'' ∖ D'')` in `W ×_B B''`, and its projection `g : W'' ⟶ W` is
projective: `g` factors as the normalization `W'' ⟶ Z`, which is finite because `Z` is of finite
type over a field and hence Nagata, the closed immersion `Z ⟶ W ×_B B''`, and the projection
`W ×_B B'' ⟶ W`, which is the base change of the projective morphism `β`. Finite morphisms and
closed immersions are projective, and so are base changes and, over a quasi-compact and
quasi-separated target, composites of projective morphisms.

## Main results

* `IsNormalizedBaseChange.isGrothendieckProjective`: the projection `g : W'' ⟶ W` of the base
  change of a log smooth `B`-scheme along a base modification is projective.

## Implementation notes

* Projectivity is `IsGrothendieckProjective` (closed immersion into the projective bundle of a
  quasi-coherent module of finite type). Composites of such morphisms are projective over a
  quasi-compact and quasi-separated target, so `W` is assumed quasi-compact and quasi-separated;
  in Abramovich–Karu `W` is quasi-projective over the base field.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
* [Stacks, Tag 035S], [Stacks, Section 01W7]
-/

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace MMP

private theorem isNagataScheme_of_toAffineSpacePullback {U V A B' : Scheme.{u}} {u : V ⟶ A}
    (hu : Smooth u) {v : B' ⟶ A} {n : Type u} [Finite n]
    (ψ : U ⟶ 𝔸(n; pullback u v)) (hψ : Etale ψ) (h : IsNagataScheme B') :
    IsNagataScheme U := by
  haveI := hu
  haveI := hψ
  exact isNagataScheme_of_locallyOfFiniteType ψ
    (isNagataScheme_of_locallyOfFiniteType ((𝔸(n; pullback u v) ↘ _) ≫ pullback.snd u v) h)

/-- The source of a toroidal chart is a Nagata scheme. -/
private theorem isNagataScheme_chart_source {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}
    (c : ToroidalChartOverBase sB DB f DW w) : IsNagataScheme c.U := by
  haveI := AddMonoidAlgebra.finiteType_of_fg k c.Q
  have hN : IsNagataScheme (Spec (.of (AddMonoidAlgebra k c.Q))) := by
    have hQ : LocallyOfFiniteType
        (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k c.Q)))) := by
      rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
      exact RingHom.finiteType_algebraMap.mpr inferInstance
    exact isNagataScheme_of_locallyOfFiniteType_over_field k
      (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k c.Q))))
  exact isNagataScheme_of_toAffineSpacePullback c.isBaseChart.smooth c.ψ c.etale_ψ hN

/-- A log smooth scheme is a Nagata scheme: it has an étale cover by the sources of toroidal
charts, which are étale over a scheme of finite type over `Spec k[Q]`. -/
private theorem isNagataScheme_of_isLogSmoothOver {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (h : IsLogSmoothOver sB DB f DW) : IsNagataScheme W := by
  let c : ∀ w : W, ToroidalChartOverBase sB DB f DW w :=
    fun w => (h.nonempty_toroidalChartOverBase w).some
  let 𝒰 : Scheme.Cover Scheme.etalePrecoverage W :=
    Scheme.Cover.mkOfCovers W (fun w => (c w).U) (fun w => (c w).φ)
      (fun w => by
        obtain ⟨x, hx⟩ := (c w).mem_range
        exact ⟨w, x, hx⟩)
      (fun w => (c w).etale_φ)
  refine AlgebraicGeometry.isNagataScheme_isLocal_etale.of_presieve 𝒰.mem₀ ?_
  rintro Y g ⟨i⟩
  exact isNagataScheme_chart_source (c i)

/-- The inclusion of `B'' ∖ D''` into the base `B` is an open immersion. -/
private theorem isOpenImmersion_compl_ι_comp {k : Type u} [Field k] {B B'' : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {sB'' : B'' ⟶ Spec (.of k)} {D_B : Mori.Divisor B}
    {D'' : Mori.Divisor B''} {β : B'' ⟶ B} (hβ : IsBaseModification sB sB'' D_B D'' β)
    (U : B''.Opens) (hU : (U : Set B'') = (D''.supp : Set B'')ᶜ) :
    IsOpenImmersion (U.ι ≫ β) := by
  let O : B.Opens := ⟨β '' (D''.supp : Set B'')ᶜ, hβ.isOpen_image_compl_supp⟩
  have hle : U ≤ β ⁻¹ᵁ O := by
    intro x hx
    exact ⟨x, hU ▸ hx, rfl⟩
  have : IsIso (β ∣_ O) := hβ.isBiregular
  have e : U.ι ≫ β = B''.homOfLE hle ≫ (β ∣_ O) ≫ O.ι := by
    rw [morphismRestrict_ι, ← Category.assoc, Scheme.homOfLE_ι]
  rw [e]
  infer_instance

/-- The preimage in `W ×_B B''` of the open `B'' ∖ D''` maps by an open immersion to `W`. -/
private theorem isOpenImmersion_ι_comp_fst {k : Type u} [Field k] {B B'' W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {sB'' : B'' ⟶ Spec (.of k)} {D_B : Mori.Divisor B}
    {D'' : Mori.Divisor B''} {β : B'' ⟶ B} (f : W ⟶ B)
    (hβ : IsBaseModification sB sB'' D_B D'' β) (U : B''.Opens)
    (hU : (U : Set B'') = (D''.supp : Set B'')ᶜ) :
    IsOpenImmersion ((pullback.snd f β ⁻¹ᵁ U).ι ≫ pullback.fst f β) := by
  have hU := isOpenImmersion_compl_ι_comp hβ U hU
  have h1 : IsPullback (pullback.snd f β ⁻¹ᵁ U).ι (pullback.snd f β ∣_ U)
      (pullback.snd f β) U.ι := (isPullback_morphismRestrict _ _).flip
  have h2 := h1.paste_horiz (IsPullback.of_hasPullback f β)
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) h2.flip hU

/-- The preimage in `W ×_B B''` of the open `B'' ∖ D''` is reduced when `W` is log smooth. -/
private theorem isReduced_preimage_compl {k : Type u} [Field k] {B B'' W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {sB'' : B'' ⟶ Spec (.of k)} {D_B : Mori.Divisor B}
    {D'' : Mori.Divisor B''} {β : B'' ⟶ B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (hβ : IsBaseModification sB sB'' D_B D'' β) (hW : IsLogSmoothOver sB D_B f DW)
    (U : B''.Opens) (hU : (U : Set B'') = (D''.supp : Set B'')ᶜ) :
    IsReduced (pullback.snd f β ⁻¹ᵁ U).toScheme := by
  haveI := hW.isNormal
  haveI := isOpenImmersion_ι_comp_fst f hβ U hU
  exact isReduced_of_isOpenImmersion ((pullback.snd f β ⁻¹ᵁ U).ι ≫ pullback.fst f β)

/-- **The projection of a base change is projective.** Let `(W, D_W, f)` be a log smooth
`B`-scheme with `W` quasi-compact and quasi-separated, and `β : (B'', D'') ⟶ (B, D_B)` a base
modification. If `W''` with `g : W'' ⟶ W`, `f'' : W'' ⟶ B''` and boundary `D_W''` is the base
change of `(W, D_W, f)` along `β`, then `g` is projective. -/
@[mmp "lem_tzn1_base_change_projective"]
public theorem IsNormalizedBaseChange.isGrothendieckProjective {k : Type u} [Field k]
    {B B'' W W'' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {sB'' : B'' ⟶ Spec (.of k)}
    {D_B : Mori.Divisor B} {D'' : Mori.Divisor B''} {β : B'' ⟶ B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {g : W'' ⟶ W} {f'' : W'' ⟶ B''} {DW'' : W''.IdealSheafData}
    [CompactSpace W] [QuasiSeparatedSpace W]
    (hβ : IsBaseModification sB sB'' D_B D'' β) (hW : IsLogSmoothOver sB D_B f DW)
    (h : IsNormalizedBaseChange f DW β D'' g f'' DW'') :
    IsGrothendieckProjective g := by
  obtain ⟨hqc, e, hg, -, -⟩ := h
  haveI hvar : IsVariety k sB'' := hβ.isSNCBase_source.isVariety
  haveI : LocallyOfFiniteType (β ≫ sB) := by rw [hβ.comp_eq]; infer_instance
  haveI : LocallyOfFiniteType β := LocallyOfFiniteType.of_comp (f := β) (g := sB) inferInstance
  have hNW : IsNagataScheme W := isNagataScheme_of_isLogSmoothOver hW
  have hP : IsNagataScheme (pullback f β) :=
    isNagataScheme_of_locallyOfFiniteType (pullback.fst f β) hNW
  haveI := isReduced_preimage_compl hβ hW D''.supp.compl rfl
  have hfin : IsFinite (@Scheme.Hom.fromNormalization _ _
      (pullback.snd f β ⁻¹ᵁ D''.supp.compl).ι hqc (instQuasiSeparatedOfMonoScheme _)) :=
    isFinite_fromNormalization_of_locallyOfFiniteType _ hP
  haveI : IsFinite (e.hom ≫ @Scheme.Hom.fromNormalization _ _
      (pullback.snd f β ⁻¹ᵁ D''.supp.compl).ι hqc (instQuasiSeparatedOfMonoScheme _)) := by
    haveI := hfin
    infer_instance
  have h1 := Stacks.FiniteMorphismProjective.isProjective_of_isFinite
    (e.hom ≫ @Scheme.Hom.fromNormalization _ _
      (pullback.snd f β ⁻¹ᵁ D''.supp.compl).ι hqc (instQuasiSeparatedOfMonoScheme _))
  have h2 : IsProjective (pullback.fst f β) :=
    IsProjective.pullback_fst f hβ.isGrothendieckProjective
  rw [← hg, ← Category.assoc]
  exact IsProjective.comp h1 h2

end MMP
