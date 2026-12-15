module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.Defs
public import MMP.AlgebraicGeometry.Toroidal.SncBase.BaseModification
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.Defs
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.BaseChange
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.Chart
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.LogSmooth
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Normal
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.DenseComplBoundary
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.BaseBoundary
public import MMP.AlgebraicGeometry.Normalization.NormalConnectedComponents
import all MMP.AlgebraicGeometry.Toroidal.BaseChange.StrictSmooth
import all MMP.AlgebraicGeometry.Toroidal.TorifiedSlice.CompareTorifiedModel

/-!
# Base change of a `B`-submanifold is the restricted base change

Let `(W, D_W, f)` be a log smooth scheme over `(B, D_B)`, `H ⊆ W` a `B`-submanifold
(`IsSubmanifoldOverBase`), `β : (B'', D'') ⟶ (B, D_B)` a base modification (`IsBaseModification`)
and `(W'', D_W'', f'')` with `g : W'' ⟶ W` the base change of `(W, D_W, f)` along `β`
(`IsNormalizedBaseChange`). Then the closed subscheme `H_{W''} = V(𝓘_H 𝒪_{W''})`, with the boundary
`(D_W'' ∩ H_{W''})_red` and the morphism `f''|_{H_{W''}}` to `B''`, is the base change of
`(H, D_H, f|_H)` along `β`, the restriction `H_{W''} ⟶ H` of `g` being the projection.

## Main results

* `IsSubmanifoldOverBase.isNormalizedBaseChange_comap`: the preimage `H_{W''}` of a `B`-submanifold
  `H` in the base change `W''` is the base change of `H` along `β`.

## Implementation notes

* The closed subscheme `H_{W''} = V(𝓘_H 𝒪_{W''})` is the ideal sheaf `H.comap g`, with
  underlying scheme `(H.comap g).subscheme`.
* As in `IsSubmanifoldOverBase`, the boundary of a closed subscheme `Z` of a scheme with boundary
  `D` is `(D.comap Z.subschemeι).radical` and its structure morphism is the composite of
  `Z.subschemeι` with the structure morphism; this gives `D_H`, `f|_H` and the boundary and
  morphism of `H_{W''}`.
* The restriction of `g` to `H_{W''} ⟶ H` is
  `AlgebraicGeometry.Scheme.IdealSheafData.subschemeMap`, applied to
  `AlgebraicGeometry.Scheme.IdealSheafData.le_map_comap`.
* Abramovich and Karu work over `ℂ`; the ground field is taken algebraically closed of
  characteristic zero, as in `IsSubmanifoldOverBase.comap_of_isNormalizedBaseChange`.
* The scheme `H_{W''}` is the base change of the relative normalization `W''` along the closed
  immersion `H ×_B B'' ⟶ W ×_B B''`, so the projection `H_{W''} ⟶ H ×_B B''` is integral and an
  isomorphism over `B'' ∖ D''`. Being log smooth over `B''`, `H_{W''}` is normal and locally
  noetherian, and the preimage of `B'' ∖ D''` is dense in it. A normal scheme is its own relative
  normalization in a dense open subscheme, and relative normalization is unchanged when composing
  with an integral morphism, so `H_{W''}` is the relative normalization of `H ×_B B''` in
  `H ×_B (B'' ∖ D'')`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

/-- The relative normalization of a quasi-compact open immersion `U ⟶ X` is an isomorphism over
`U`. -/
private theorem isIso_snd_fromNormalization_opens {X : Scheme.{u}} (U : X.Opens)
    [QuasiCompact U.ι] [QuasiSeparated U.ι] :
    IsIso (pullback.snd (Scheme.Hom.fromNormalization U.ι) U.ι) := by
  haveI : IsIso (pullback.snd U.ι U.ι) := inferInstance
  haveI : QuasiCompact (pullback.snd U.ι U.ι) := inferInstance
  haveI : QuasiSeparated (pullback.snd U.ι U.ι) := instQuasiSeparatedOfMonoScheme _
  haveI : IsIso (Scheme.Hom.toNormalization (pullback.snd U.ι U.ι)) := inferInstance
  haveI h1 : IsIso (Scheme.Hom.fromNormalization (pullback.snd U.ι U.ι)) := by
    have : Scheme.Hom.fromNormalization (pullback.snd U.ι U.ι) =
        inv (Scheme.Hom.toNormalization (pullback.snd U.ι U.ι)) ≫ pullback.snd U.ι U.ι := by
      rw [IsIso.eq_inv_comp, Scheme.Hom.toNormalization_fromNormalization]
    rw [this]; infer_instance
  have h2 := Scheme.Hom.normalizationPullback_snd U.ι U.ι
  haveI : IsIso (U.ι.normalizationPullback U.ι ≫
      pullback.snd (Scheme.Hom.fromNormalization U.ι) U.ι) := by
    rw [h2]; exact h1
  exact IsIso.of_isIso_comp_left (U.ι.normalizationPullback U.ι) _

/-- The relative normalization of a quasi-compact open immersion with dense image into a normal
locally noetherian scheme is an isomorphism. -/
private theorem isIso_fromNormalization_of_dense {Z : Scheme.{u}} [IsNormal Z]
    [IsLocallyNoetherian Z] (T : Z.Opens) (hT : Dense (T : Set Z))
    [QuasiCompact T.ι] [QuasiSeparated T.ι] :
    IsIso (Scheme.Hom.fromNormalization T.ι) := by
  obtain ⟨⟨U, hU, hUi, -⟩, -⟩ := exists_opens_connectedComponents_isIntegral_of_isNormal (X := Z)
  have hcov : ⨆ c, U c = ⊤ := by
    refine top_unique fun x _ => ?_
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨ConnectedComponents.mk x, by
      have : x ∈ (U (ConnectedComponents.mk x) : Set Z) := by rw [hU]; rfl
      exact this⟩
  let 𝒰 := Z.openCoverOfIsOpenCover U hcov
  have key := (IsZariskiLocalAtTarget.iff_of_openCover (P := MorphismProperty.isomorphisms Scheme)
    (f := Scheme.Hom.fromNormalization T.ι) 𝒰).mpr
  refine key fun c => ?_
  haveI : IsIntegral (U c) := (hUi c).1
  haveI : IsNormal (U c) := (hUi c).2
  show IsIso (pullback.snd (Scheme.Hom.fromNormalization T.ι) (U c).ι)
  haveI : Nonempty ((U c).ι ⁻¹ᵁ T) := by
    obtain ⟨x, hx1, hx2⟩ := hT.inter_open_nonempty (U c : Set Z) (U c).isOpen
      (by obtain ⟨y⟩ := (inferInstance : Nonempty (U c)); exact ⟨y.1, y.2⟩)
    exact ⟨⟨⟨x, hx1⟩, hx2⟩⟩
  haveI : QuasiCompact ((U c).ι ⁻¹ᵁ T).ι := inferInstance
  haveI : QuasiSeparated ((U c).ι ⁻¹ᵁ T).ι := instQuasiSeparatedOfMonoScheme _
  have h0 := isIso_fromNormalization_opens_ι ((U c).ι ⁻¹ᵁ T)
  have hsq := isPullback_morphismRestrict (U c).ι T
  haveI : QuasiCompact (pullback.snd T.ι (U c).ι) := inferInstance
  haveI : QuasiSeparated (pullback.snd T.ι (U c).ι) := instQuasiSeparatedOfMonoScheme _
  haveI : IsIso (Scheme.Hom.fromNormalization (pullback.snd T.ι (U c).ι)) :=
    isIso_fromNormalization_of_iso _ _ hsq.isoPullback.symm hsq.isoPullback_inv_snd
  have h2 := Scheme.Hom.normalizationPullback_snd T.ι (U c).ι
  haveI : IsIso (T.ι.normalizationPullback (U c).ι ≫
      pullback.snd (Scheme.Hom.fromNormalization T.ι) (U c).ι) := by
    rw [h2]; infer_instance
  exact IsIso.of_isIso_comp_left (T.ι.normalizationPullback (U c).ι) _

/-- If `u : V ⟶ Z` is its own relative normalization and `h : Z ⟶ Y` is integral, then `Z` is the
relative normalization of `u ≫ h`. -/
private theorem isIso_normalizationDesc_of_isIso_fromNormalization {V Z Y : Scheme.{u}}
    (j : V ⟶ Y) (u : V ⟶ Z) (h : Z ⟶ Y) [IsIntegralHom h]
    [QuasiCompact j] [QuasiSeparated j] [QuasiCompact u] [QuasiSeparated u]
    (hu : u ≫ h = j) [IsIso (Scheme.Hom.fromNormalization u)] :
    IsIso (Scheme.Hom.normalizationDesc j u h hu.symm) := by
  set D := Scheme.Hom.normalizationDesc j u h hu.symm with hD
  have hD1 : Scheme.Hom.toNormalization j ≫ D = u :=
    Scheme.Hom.toNormalization_normalizationDesc _ _ _ _
  have hD2 : D ≫ h = Scheme.Hom.fromNormalization j := Scheme.Hom.normalizationDesc_comp _ _ _ _
  haveI : IsIntegralHom (D ≫ h) := by rw [hD2]; infer_instance
  haveI : IsIntegralHom D := IsIntegralHom.of_comp D h
  set E := Scheme.Hom.normalizationDesc u (Scheme.Hom.toNormalization j) D hD1.symm with hE
  have hE1 : Scheme.Hom.toNormalization u ≫ E = Scheme.Hom.toNormalization j :=
    Scheme.Hom.toNormalization_normalizationDesc _ _ _ _
  have hE2 : E ≫ D = Scheme.Hom.fromNormalization u := Scheme.Hom.normalizationDesc_comp _ _ _ _
  set F := Scheme.Hom.fromNormalization u with hF
  have hF1 : Scheme.Hom.toNormalization u ≫ F = u := Scheme.Hom.toNormalization_fromNormalization u
  have hu' : u ≫ inv F = Scheme.Hom.toNormalization u := by
    rw [IsIso.comp_inv_eq]; exact hF1.symm
  refine ⟨⟨inv F ≫ E, ?_, ?_⟩⟩
  · refine Scheme.Hom.normalization.hom_ext j _ _ (Scheme.Hom.fromNormalization j) ?_ ?_ ?_
    · rw [← Category.assoc, hD1, ← Category.assoc, hu', hE1]; simp
    · have : E ≫ Scheme.Hom.fromNormalization j = F ≫ h := by rw [← hD2, ← Category.assoc, hE2]
      simp only [Category.assoc]
      rw [this, IsIso.inv_hom_id_assoc, hD2]
    · simp
  · rw [Category.assoc, hE2]; simp

/-- A normal locally noetherian scheme `Z`, integral over `Y` and isomorphic to `Y` over an open
`V` in which its preimage is dense, is the relative normalization of `Y` in `V`. -/
private theorem exists_iso_normalization_of_isIso_restrict {Y Z : Scheme.{u}} (V : Y.Opens)
    [QuasiCompact V.ι] [QuasiSeparated V.ι] (h : Z ⟶ Y) [IsIntegralHom h] [IsNormal Z]
    [IsLocallyNoetherian Z] (hd : Dense ((h ⁻¹ᵁ V : Z.Opens) : Set Z))
    [IsIso (h ∣_ V)] :
    ∃ e : Z ≅ (Scheme.Hom.normalization V.ι),
      e.hom ≫ Scheme.Hom.fromNormalization V.ι = h := by
  set T := h ⁻¹ᵁ V with hT
  haveI : QuasiCompact T.ι := inferInstance
  haveI : QuasiSeparated T.ι := instQuasiSeparatedOfMonoScheme _
  haveI := isIso_fromNormalization_of_dense T hd
  let φ : T.toScheme ≅ V.toScheme := asIso (h ∣_ V)
  let u : V.toScheme ⟶ Z := φ.inv ≫ T.ι
  have hu : u ≫ h = V.ι := by
    simp only [u, Category.assoc]
    rw [← morphismRestrict_ι]
    simp [φ]
  haveI : QuasiCompact u := inferInstance
  haveI : QuasiSeparated u := instQuasiSeparatedOfMonoScheme _
  haveI : IsIso (Scheme.Hom.fromNormalization u) :=
    isIso_fromNormalization_of_iso u T.ι φ.symm rfl
  haveI := isIso_normalizationDesc_of_isIso_fromNormalization V.ι u h hu
  refine ⟨(asIso (Scheme.Hom.normalizationDesc V.ι u h hu.symm)).symm, ?_⟩
  simp [Scheme.Hom.normalizationDesc_comp]

/-- Base change of a restriction over an open `U`, along which the relative normalization is
trivial. -/
private theorem isIso_morphismRestrict_of_isPullback {Z XH N X : Scheme.{u}} {h : Z ⟶ XH}
    {σ : Z ⟶ N} {c : XH ⟶ X} {π : N ⟶ X} (hp : IsPullback h σ c π) (U : X.Opens)
    [IsIso (pullback.snd π U.ι)] : IsIso (h ∣_ (c ⁻¹ᵁ U)) := by
  set V := c ⁻¹ᵁ U with hV
  have B := isPullback_morphismRestrict h V
  have hcU : (c ∣_ U) ≫ U.ι = V.ι ≫ c := morphismRestrict_ι c U
  have O : IsPullback ((h ⁻¹ᵁ V).ι ≫ σ) (h ∣_ V) π (V.ι ≫ c) := B.flip.paste_horiz hp.flip
  have R : IsPullback (pullback.fst π U.ι) (pullback.snd π U.ι) π U.ι :=
    IsPullback.of_hasPullback π U.ι
  have hw : ((h ⁻¹ᵁ V).ι ≫ σ) ≫ π = ((h ∣_ V) ≫ (c ∣_ U)) ≫ U.ι := by
    rw [O.w, Category.assoc, hcU]
  let w : (h ⁻¹ᵁ V).toScheme ⟶ pullback π U.ι :=
    pullback.lift ((h ⁻¹ᵁ V).ι ≫ σ) ((h ∣_ V) ≫ (c ∣_ U)) hw
  have L : IsPullback w (h ∣_ V) (pullback.snd π U.ι) (c ∣_ U) := by
    refine IsPullback.of_right (h₁₁ := w) (h₁₂ := pullback.fst π U.ι) (h₂₁ := c ∣_ U)
      (h₂₂ := U.ι) (v₁₁ := h ∣_ V) (v₁₂ := pullback.snd π U.ι) (v₁₃ := π) ?_ ?_ R
    · rw [pullback.lift_fst, hcU]; exact O
    · exact pullback.lift_snd _ _ _
  exact L.isIso_snd_of_isIso

/-- Pulling back along a closed subscheme `H ⊆ W` commutes with the fibre product over `B`. -/
private theorem exists_isPullback_map {B W H B'' : Scheme.{u}} (ι : H ⟶ W) (f : W ⟶ B)
    (β : B'' ⟶ B) :
    ∃ c : pullback (ι ≫ f) β ⟶ pullback f β,
      IsPullback (pullback.fst (ι ≫ f) β) c ι (pullback.fst f β) ∧
        c ≫ pullback.snd f β = pullback.snd (ι ≫ f) β := by
  refine ⟨pullback.map (ι ≫ f) β f β ι (𝟙 _) (𝟙 _) (by simp) (by simp), ?_, by simp⟩
  have O : IsPullback (pullback.snd (ι ≫ f) β) (pullback.fst (ι ≫ f) β) β (ι ≫ f) :=
    (IsPullback.of_hasPullback (ι ≫ f) β).flip
  have R : IsPullback (pullback.snd f β) (pullback.fst f β) β f :=
    (IsPullback.of_hasPullback f β).flip
  have := IsPullback.of_right (h₁₁ := pullback.map (ι ≫ f) β f β ι (𝟙 _) (𝟙 _) (by simp) (by simp))
    (h₁₂ := pullback.snd f β) (h₂₁ := ι) (h₂₂ := f) (v₁₁ := pullback.fst (ι ≫ f) β)
    (v₁₂ := pullback.fst f β) (v₁₃ := β) (by simpa using O) (by simp) R
  exact this.flip

/-- The base change of a log smooth scheme along a base modification is log smooth: a chart of
`W` at `g w''` gives a chart of `W''` at `w''`. -/
private theorem isLogSmoothOver_of_isNormalizedBaseChange {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {B W B'' W'' : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {sB'' : B'' ⟶ Spec (.of k)} {DB : Mori.Divisor B} {D'' : Mori.Divisor B''} {f : W ⟶ B}
    {DW : W.IdealSheafData} {β : B'' ⟶ B} {g : W'' ⟶ W} {f'' : W'' ⟶ B''}
    {DW'' : W''.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW)
    (hβ : IsBaseModification sB sB'' DB D'' β)
    (hbc : IsNormalizedBaseChange f DW β D'' g f'' DW'') :
    IsLogSmoothOver sB'' D'' f'' DW'' := by
  refine ⟨?_, fun w'' => ?_⟩
  · obtain ⟨-, -, -, -, hDW⟩ := hbc
    rw [hDW]
    exact Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _
  · obtain ⟨c⟩ := hW.nonempty_toroidalChartOverBase (g.base w'')
    obtain ⟨c'', -⟩ := ToroidalChartOverBase.exists_chart_of_isNormalizedBaseChange hW hβ hbc w'' c
    exact ⟨c''⟩

/-- The boundary of the closed subscheme `Z` of the base change, in terms of the boundaries of the
base change and of the closed subscheme `H` of the base. -/
private theorem boundary_eq {W W'' Z H B'' : Scheme.{u}} (D'' : Mori.Divisor B'')
    (DW : W.IdealSheafData) (DW'' : W''.IdealSheafData) (g : W'' ⟶ W) (f'' : W'' ⟶ B'')
    (ιZ : Z ⟶ W'') (ιH : H ⟶ W) (gH : Z ⟶ H) (hcomm : gH ≫ ιH = ιZ ≫ g)
    (hDW : DW'' = Scheme.IdealSheafData.vanishingIdeal
      (DW.support.preimage g.continuous ⊔ D''.supp.preimage f''.continuous)) :
    (DW''.comap ιZ).radical = Scheme.IdealSheafData.vanishingIdeal
      ((DW.comap ιH).radical.support.preimage gH.continuous ⊔
        D''.supp.preimage (ιZ ≫ f'').continuous) := by
  rw [← Scheme.IdealSheafData.vanishingIdeal_support (I := DW''.comap ιZ)]
  refine congrArg Scheme.IdealSheafData.vanishingIdeal (SetLike.ext fun z => ?_)
  have hS : ∀ w : W'', w ∈ DW''.support ↔ g.base w ∈ DW.support ∨ f''.base w ∈ D''.supp := by
    intro w
    rw [← SetLike.mem_coe, hDW, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact Iff.rfl
  have hc : ιH.base (gH.base z) = g.base (ιZ.base z) := by
    have := congrArg (fun φ => φ.base z) hcomm
    exact this
  rw [Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_radical,
    Scheme.IdealSheafData.support_comap]
  show ιZ.base z ∈ DW''.support ↔ _
  rw [hS, ← hc]
  exact Iff.rfl

/-- **Submanifolds under base change.** Let `(W, D_W, f)` be log smooth over `(B, D_B)`,
`β : (B'', D'') ⟶ (B, D_B)` a base modification over an algebraically closed field of
characteristic `0`, and `(W'', D_W'', f'')` with `g : W'' ⟶ W` the base change of `(W, D_W, f)`
along `β`. If `H` is a `B`-submanifold of `W`, then `H_{W''} = V(𝓘_H 𝒪_{W''})` with the boundary
`(D_W'' ∩ H_{W''})_red` and the morphism `f''|_{H_{W''}}` is the base change of
`(H, (D_W ∩ H)_red, f|_H)` along `β`, with projection the restriction `H_{W''} ⟶ H` of `g`. -/
@[mmp "lem_tzn1_al_submanifold_base_change"]
public theorem IsSubmanifoldOverBase.isNormalizedBaseChange_comap {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {B W B'' W'' : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {sB'' : B'' ⟶ Spec (.of k)} {DB : Mori.Divisor B} {D'' : Mori.Divisor B''} {f : W ⟶ B}
    {DW : W.IdealSheafData} {β : B'' ⟶ B} {g : W'' ⟶ W} {f'' : W'' ⟶ B''}
    {DW'' : W''.IdealSheafData} {H : W.IdealSheafData} {n : ℕ}
    (hH : IsSubmanifoldOverBase sB DB f DW H n) (hW : IsLogSmoothOver sB DB f DW)
    (hβ : IsBaseModification sB sB'' DB D'' β)
    (hbc : IsNormalizedBaseChange f DW β D'' g f'' DW'') :
    IsNormalizedBaseChange (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical β D''
      ((H.comap g).subschemeMap H g (H.le_map_comap g)) ((H.comap g).subschemeι ≫ f'')
      (DW''.comap (H.comap g).subschemeι).radical := by
  classical
  have hH'' := IsSubmanifoldOverBase.comap_of_isNormalizedBaseChange hH hW hβ hbc
  have hW'' := isLogSmoothOver_of_isNormalizedBaseChange hW hβ hbc
  have hZ := hW''.subscheme_of_isSubmanifoldOverBase hH''
  haveI hZn : IsNormal (H.comap g).subscheme := hZ.isNormal
  haveI hZl : IsLocallyNoetherian (H.comap g).subscheme :=
    isLocallyNoetherian_of_isLogSmoothOver_aux hZ
  obtain ⟨hqc, eN, hg, hf'', hDW⟩ := hbc
  haveI : QuasiSeparated (pullback.snd f β ⁻¹ᵁ D''.supp.compl).ι :=
    instQuasiSeparatedOfMonoScheme _
  have hcond : g ≫ f = f'' ≫ β := by
    rw [← hg, ← hf'']; simp [pullback.condition]
  obtain ⟨c, sqc, hcsnd⟩ := exists_isPullback_map H.subschemeι f β
  have sqZ : IsPullback (H.comap g).subschemeι
      ((H.comap g).subschemeMap H g (H.le_map_comap g)) g H.subschemeι := by
    refine IsPullback.of_iso_pullback ⟨?_⟩ (H.comapIso g) (H.comapIso_hom_fst g)
      (H.comapIso_hom_snd g)
    rw [Scheme.IdealSheafData.subschemeMap_subschemeι]
  let h : (H.comap g).subscheme ⟶ pullback (H.subschemeι ≫ f) β :=
    pullback.lift ((H.comap g).subschemeMap H g (H.le_map_comap g))
      ((H.comap g).subschemeι ≫ f'') (by
        rw [← Category.assoc, Scheme.IdealSheafData.subschemeMap_subschemeι, Category.assoc,
          hcond, Category.assoc])
  have hh_fst : h ≫ pullback.fst (H.subschemeι ≫ f) β =
      (H.comap g).subschemeMap H g (H.le_map_comap g) := pullback.lift_fst _ _ _
  have hh_snd : h ≫ pullback.snd (H.subschemeι ≫ f) β = (H.comap g).subschemeι ≫ f'' :=
    pullback.lift_snd _ _ _
  set U := pullback.snd f β ⁻¹ᵁ D''.supp.compl with hU
  set π' := Scheme.Hom.fromNormalization U.ι with hπ'
  have hp : IsPullback h (H.comap g).subschemeι c (eN.hom ≫ π') := by
    refine IsPullback.of_right (h₁₁ := h) (h₁₂ := pullback.fst (H.subschemeι ≫ f) β)
      (h₂₁ := eN.hom ≫ π') (h₂₂ := pullback.fst f β) (v₁₁ := (H.comap g).subschemeι)
      (v₁₂ := c) (v₁₃ := H.subschemeι) ?_ ?_ sqc
    · rw [hh_fst, Category.assoc, hg]; exact sqZ.flip
    · apply pullback.hom_ext
      · simp only [Category.assoc]
        rw [hg, ← sqc.w, ← Category.assoc, hh_fst,
          Scheme.IdealSheafData.subschemeMap_subschemeι]
      · simp only [Category.assoc]
        rw [hf'', hcsnd, hh_snd]
  have hp' : IsPullback h ((H.comap g).subschemeι ≫ eN.hom) c π' :=
    hp.of_iso (Iso.refl _) (Iso.refl _) eN (Iso.refl _) (by simp) (by simp) (by simp) (by simp)
  haveI : IsIso (pullback.snd π' U.ι) := isIso_snd_fromNormalization_opens U
  haveI hres : IsIso (h ∣_ (c ⁻¹ᵁ U)) := isIso_morphismRestrict_of_isPullback hp' U
  haveI hint : IsIntegralHom h :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsIntegralHom) hp'.flip
      (inferInstance : IsIntegralHom π')
  haveI hqcV : QuasiCompact (c ⁻¹ᵁ U).ι :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @QuasiCompact)
      (isPullback_morphismRestrict c U) hqc
  have hV : c ⁻¹ᵁ U = pullback.snd (H.subschemeι ≫ f) β ⁻¹ᵁ D''.supp.compl := by
    rw [hU, ← Scheme.Hom.comp_preimage, hcsnd]
  rw [hV] at hres hqcV
  haveI : QuasiSeparated (pullback.snd (H.subschemeι ≫ f) β ⁻¹ᵁ D''.supp.compl).ι :=
    instQuasiSeparatedOfMonoScheme _
  have hd : Dense (((h ⁻¹ᵁ (pullback.snd (H.subschemeι ≫ f) β ⁻¹ᵁ D''.supp.compl)) :
      (H.comap g).subscheme.Opens) : Set (H.comap g).subscheme) := by
    refine hZ.dense_compl_support.mono ?_
    intro z hz hm
    have e : (pullback.snd (H.subschemeι ≫ f) β).base (h.base z) =
        ((H.comap g).subschemeι ≫ f'').base z := congrArg (fun φ => φ.base z) hh_snd
    refine hz (hZ.preimage_supp_subset_support ?_)
    show ((H.comap g).subschemeι ≫ f'').base z ∈ (D''.supp : Set B'')
    rw [← e]; exact hm
  obtain ⟨e, he⟩ := exists_iso_normalization_of_isIso_restrict
    (pullback.snd (H.subschemeι ≫ f) β ⁻¹ᵁ D''.supp.compl) h hd
  refine ⟨hqcV, e, ?_, ?_, ?_⟩
  · rw [← Category.assoc, he, hh_fst]
  · rw [← Category.assoc, he, hh_snd]
  · exact boundary_eq D'' DW DW'' g f'' (H.comap g).subschemeι H.subschemeι
      ((H.comap g).subschemeMap H g (H.le_map_comap g))
      (Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _) hDW

end MMP
