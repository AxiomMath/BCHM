module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.Defs
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.Defs
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.LogDerivations
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.LogSmooth
public import MMP.AlgebraicGeometry.Morphisms.Etale.DerivationExtension
public import MMP.AlgebraicGeometry.Morphisms.Etale.DerivationExtensionIdeal
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.LogDerivationsLiftPrincipalOpen

/-!
# Lifting logarithmic derivations from a `B`-submanifold

Let `(W, D_W, f)` be a log smooth `B`-scheme (`IsLogSmoothOver`) and `H ⊆ W` a `B`-submanifold
(`IsSubmanifoldOverBase`), which is again a log smooth `B`-scheme with boundary
`D_H = (D_W ∩ H)_red` and structure morphism `f|_H`
(`IsLogSmoothOver.subscheme_of_isSubmanifoldOverBase`). Every logarithmic derivation `δ̄` of `H`
relative to `B` defined near a point `h ∈ H` lifts locally: there is a logarithmic derivation `δ`
of `W` relative to `B` on an open neighbourhood `W₀` of `h` with `δ(𝓘_H) ⊆ 𝓘_H`, whose induced
derivation `δ_H` on `W₀ ∩ H` (`existsUnique_logDerivation_subscheme`) agrees with `δ̄` where both
are defined.

## Main results

* `IsLogSmoothOver.exists_logDerivation_lift_of_isSubmanifoldOverBase`: sections of `𝒟_{H/B}` lift
  locally to sections of `𝒟_{W/B}` preserving `𝓘_H`.

## Implementation notes

* Sections of `𝒟_{W/B}` over an open `W₀` are derivations of `𝒪_{W₀}` relative to `W₀.ι ≫ f`
  satisfying `IsLogDerivation (D_W.comap W₀.ι)`; sections of `𝒟_{H/B}` over an open `H₀` of
  `H.subscheme` are derivations relative to `H₀.ι ≫ H.subschemeι ≫ f` satisfying
  `IsLogDerivation ((D_W.comap H.subschemeι).radical.comap H₀.ι)`. The condition `δ(𝓘_H) ⊆ 𝓘_H` is
  `IsLogDerivation (H.comap W₀.ι) δ`.
* The induced derivation `δ_H` is the unique derivation with `δ_H (ā) = \overline{δ a}` for local
  sections `a` of `𝒪_{W₀}` (`existsUnique_logDerivation_subscheme`). Its agreement with `δ̄` on
  `H₀ ∩ W₀` is therefore stated as `δ̄ (ā) = \overline{δ a}` for every local section `a` of `𝒪_W`
  over an open `V ⊆ W₀` and every open `U ⊆ H₀` mapping into `V`, where `ā` and `\overline{δ a}`
  are the pull-backs to `U` along `H₀ ↪ H ↪ W`. Local sections of `𝒪_{W₀}` are identified with
  those of `𝒪_W` by `Scheme.Hom.appIso`. Since `H ⟶ W` is a closed immersion, restrictions of
  sections of `𝒪_W` generate `𝒪_H` locally, so this determines `δ̄` on `H₀ ∩ W₀`, which is a
  neighbourhood of `h` in `H`.
* Abramovich–Temkin–Włodarczyk work over `ℂ`; here the ground field `k` is only assumed to have
  characteristic zero.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace MMP

namespace LiftAux

/-- Restriction of a derivation of `𝒪_{H₀}` to a smaller open `Ha ⊆ H₀`, with its formula in terms
of `appIso`, preserving logarithmic derivations. -/
private theorem exists_restrict_of_le {Y S : Scheme.{u}} (g : Y ⟶ S) {H₀ Ha : Y.Opens}
    (hle : Ha ≤ H₀)
    (δbar : (PresheafOfModulesOfCommRing.unit H₀.toScheme.presheaf).Derivation (H₀.ι ≫ g).c) :
    ∃ δ' : (PresheafOfModulesOfCommRing.unit Ha.toScheme.presheaf).Derivation (Ha.ι ≫ g).c,
      (∀ (V : Ha.toScheme.Opens) (s : Γ(Ha.toScheme, V)),
        δ'.d (X := op V) s = ((Y.homOfLE hle).appIso V).hom
          (δbar.d (X := op ((Y.homOfLE hle) ''ᵁ V)) (((Y.homOfLE hle).appIso V).inv s))) ∧
      ∀ D : H₀.toScheme.IdealSheafData, IsLogDerivation D δbar →
        IsLogDerivation (D.comap (Y.homOfLE hle)) δ' := by
  obtain ⟨δU, hδU, -⟩ := Etale.existsUnique_derivation_extension (Y.homOfLE hle) (H₀.ι ≫ g) δbar
  have hform : ∀ (V : Ha.toScheme.Opens) (s : Γ(Ha.toScheme, V)),
      δU.d (X := op V) s = ((Y.homOfLE hle).appIso V).hom
          (δbar.d (X := op ((Y.homOfLE hle) ''ᵁ V)) (((Y.homOfLE hle).appIso V).inv s)) := by
    intro V s
    have h1 := hδU ((Y.homOfLE hle) ''ᵁ V) (((Y.homOfLE hle).appIso V).inv s)
    have e1 : ((Y.homOfLE hle).appIso V).hom (((Y.homOfLE hle).appIso V).inv s) = s :=
      Iso.inv_hom_id_apply _ _
    generalize ((Y.homOfLE hle).appIso V).inv s = a at h1 e1
    subst e1
    rw [Scheme.Hom.appIso_hom, CommRingCat.comp_apply]
    erw [δU.d_map, h1]
    rfl
  have hlog : ∀ D : H₀.toScheme.IdealSheafData, IsLogDerivation D δbar →
      IsLogDerivation (D.comap (Y.homOfLE hle)) δU :=
    fun D hD => Etale.derivation_d_mem_ideal_comap _ _ δbar D hD δU hδU
  have e : Y.homOfLE hle ≫ H₀.ι ≫ g = Ha.ι ≫ g := by rw [← Category.assoc, Scheme.homOfLE_ι]
  rw [← e]
  exact ⟨δU, hform, hlog⟩

private theorem appLE_congr_hom {X Y : Scheme.{u}} {p q : X ⟶ Y} (e : p = q) {U : Y.Opens}
    {V : X.Opens} (h : V ≤ p ⁻¹ᵁ U) (h' : V ≤ q ⁻¹ᵁ U) :
    p.appLE U V h = q.appLE U V h' := by
  subst e; rfl

private theorem le_image_of_le_preimage {Y W : Scheme.{u}} (ι : Y ⟶ W) (Wa : W.Opens)
    {H₀ : Y.Opens} (hHa : ι ⁻¹ᵁ Wa ≤ H₀) (V : Wa.toScheme.Opens) (U : H₀.toScheme.Opens)
    (hU : U ≤ (H₀.ι ≫ ι) ⁻¹ᵁ (Wa.ι ''ᵁ V)) : U ≤ (Y.homOfLE hHa) ''ᵁ ((ι ∣_ Wa) ⁻¹ᵁ V) := by
  intro z hz
  obtain ⟨v, hv, hvz⟩ := hU hz
  have hvz' : Wa.ι v = ι (H₀.ι z) := hvz
  have hzW : (H₀.ι z) ∈ ι ⁻¹ᵁ Wa := by
    show ι (H₀.ι z) ∈ Wa
    rw [← hvz']; exact v.2
  let x : (ι ⁻¹ᵁ Wa).toScheme := ⟨H₀.ι z, hzW⟩
  have hx1 : Wa.ι ((ι ∣_ Wa) x) = Wa.ι v := by
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
    exact hvz'.symm
  have hx2 : H₀.ι (Y.homOfLE hHa x) = H₀.ι z := by
    rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]; rfl
  refine ⟨x, ?_, H₀.ι.isOpenEmbedding.injective hx2⟩
  show (ι ∣_ Wa) x ∈ V
  rw [Wa.ι.isOpenEmbedding.injective hx1]; exact hv

private theorem image_le_preimage {Y W : Scheme.{u}} (ι : Y ⟶ W) (Wa : W.Opens)
    {H₀ : Y.Opens} (hHa : ι ⁻¹ᵁ Wa ≤ H₀) (V : Wa.toScheme.Opens) :
    (Y.homOfLE hHa) ''ᵁ ((ι ∣_ Wa) ⁻¹ᵁ V) ≤ (H₀.ι ≫ ι) ⁻¹ᵁ (Wa.ι ''ᵁ V) := by
  have hjg : (Y.homOfLE hHa) ≫ (H₀.ι ≫ ι) = (ι ∣_ Wa) ≫ Wa.ι := by
    simp only [← Category.assoc, Scheme.homOfLE_ι, morphismRestrict_ι]
  rintro z ⟨x, hx, rfl⟩
  have : (H₀.ι ≫ ι) ((Y.homOfLE hHa) x) = Wa.ι ((ι ∣_ Wa) x) := by
    rw [← Scheme.Hom.comp_apply, hjg, Scheme.Hom.comp_apply]
  show (H₀.ι ≫ ι) ((Y.homOfLE hHa) x) ∈ ((Wa.ι ''ᵁ V : W.Opens) : Set W)
  rw [this]
  exact ⟨_, hx, rfl⟩

/-- Agreement of the restricted derivation with the derivation induced on `ι⁻¹ W₀`, in terms of
the original `δbar`. -/
private theorem agree {Y W S : Scheme.{u}} (ι : Y ⟶ W) (f : W ⟶ S) (Wa : W.Opens)
    {H₀ : Y.Opens} (hHa : ι ⁻¹ᵁ Wa ≤ H₀)
    (δbar : (PresheafOfModulesOfCommRing.unit H₀.toScheme.presheaf).Derivation
      (H₀.ι ≫ ι ≫ f).c)
    (δ' : (PresheafOfModulesOfCommRing.unit (ι ⁻¹ᵁ Wa).toScheme.presheaf).Derivation
      ((ι ⁻¹ᵁ Wa).ι ≫ ι ≫ f).c)
    (hform : ∀ (V : (ι ⁻¹ᵁ Wa).toScheme.Opens) (s : Γ((ι ⁻¹ᵁ Wa).toScheme, V)),
        δ'.d (X := op V) s = ((Y.homOfLE hHa).appIso V).hom
          (δbar.d (X := op ((Y.homOfLE hHa) ''ᵁ V)) (((Y.homOfLE hHa).appIso V).inv s)))
    (δ : (PresheafOfModulesOfCommRing.unit Wa.toScheme.presheaf).Derivation (Wa.ι ≫ f).c)
    (hdl : ∀ (V : Wa.toScheme.Opens) (s : Γ(Wa.toScheme, V)),
        δ'.d (X := op ((ι ∣_ Wa) ⁻¹ᵁ V)) ((ι ∣_ Wa).app V s) = (ι ∣_ Wa).app V (δ.d (X := op V) s)) :
    ∀ (V : Wa.toScheme.Opens) (U : H₀.toScheme.Opens)
      (hU : U ≤ (H₀.ι ≫ ι) ⁻¹ᵁ (Wa.ι ''ᵁ V)) (a : Γ(W, Wa.ι ''ᵁ V)),
      δbar.d (X := op U) ((H₀.ι ≫ ι).appLE (Wa.ι ''ᵁ V) U hU a) =
        (H₀.ι ≫ ι).appLE (Wa.ι ''ᵁ V) U hU
          ((Wa.ι.appIso V).inv (δ.d (X := op V) ((Wa.ι.appIso V).hom a))) := by
  intro V U hU x
  have hUQ := le_image_of_le_preimage ι Wa hHa V U hU
  have hQg0 := image_le_preimage ι Wa hHa V
  set j := Y.homOfLE hHa with hjdef
  set β := ι ∣_ Wa with hβdef
  set VH : (ι ⁻¹ᵁ Wa).toScheme.Opens := β ⁻¹ᵁ V with hVHdef
  set Q : H₀.toScheme.Opens := j ''ᵁ VH with hQdef
  set g := H₀.ι ≫ ι with hgdef
  have hjg : j ≫ g = β ≫ Wa.ι := by
    simp only [g, j, ← Category.assoc, Scheme.homOfLE_ι, β, morphismRestrict_ι]
  have hQg : Q ≤ g ⁻¹ᵁ (Wa.ι ''ᵁ V) := hQg0
  have hVH' : VH ≤ (β ≫ Wa.ι) ⁻¹ᵁ (Wa.ι ''ᵁ V) := by
    intro x hx
    exact ⟨β x, hx, by simp [Scheme.Hom.comp_apply]⟩
  have hVH : VH ≤ (j ≫ g) ⁻¹ᵁ (Wa.ι ''ᵁ V) := by
    rw [hjg]; exact hVH'
  have L1 : ∀ y : Γ(W, Wa.ι ''ᵁ V), (j.appIso VH).hom (g.appLE _ Q hQg y) =
      β.app V ((Wa.ι.appIso V).hom y) := by
    intro y
    rw [Scheme.Hom.appIso_hom', ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE,
      Scheme.Hom.appIso_hom', Scheme.Hom.app_eq_appLE,
      ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
    rw [appLE_congr_hom hjg hVH hVH']
  have hres : ∀ y : Γ(W, Wa.ι ''ᵁ V),
      H₀.toScheme.presheaf.map (homOfLE hUQ).op (g.appLE _ Q hQg y) = g.appLE _ U hU y := by
    intro y
    rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
  have hform' : ∀ (V : (ι ⁻¹ᵁ Wa).toScheme.Opens) (s : Γ((ι ⁻¹ᵁ Wa).toScheme, V)),
      δ'.d (X := op V) s = (j.appIso V).hom
        (δbar.d (X := op (j ''ᵁ V)) ((j.appIso V).inv s)) := hform
  have hC : ∀ y : Γ(W, Wa.ι ''ᵁ V), (j.appIso VH).hom (δbar.d (X := op Q) (g.appLE _ Q hQg y)) =
      δ'.d (X := op VH) ((j.appIso VH).hom (g.appLE _ Q hQg y)) := by
    intro y
    have := hform' VH ((j.appIso VH).hom (g.appLE _ Q hQg y))
    rw [this, Iso.hom_inv_id_apply (j.appIso VH)]
  have hmain : δbar.d (X := op Q) (g.appLE _ Q hQg x) = g.appLE _ Q hQg
      ((Wa.ι.appIso V).inv (δ.d (X := op V) ((Wa.ι.appIso V).hom x))) := by
    obtain ⟨t, ht⟩ : ∃ t : Γ(Wa.toScheme, V),
        δ.d (X := op V) ((Wa.ι.appIso V).hom x) = t := ⟨_, rfl⟩
    rw [ht]
    have e2 := hdl V ((Wa.ι.appIso V).hom x)
    rw [ht] at e2
    have e1 := L1 ((Wa.ι.appIso V).inv t)
    rw [Iso.inv_hom_id_apply] at e1
    apply (ConcreteCategory.bijective_of_isIso (j.appIso VH).hom).1
    rw [e1, hC x, L1 x]
    exact e2
  have hdm : ∀ z, δbar.d (X := op U) (H₀.toScheme.presheaf.map (homOfLE hUQ).op z) =
      H₀.toScheme.presheaf.map (homOfLE hUQ).op (δbar.d (X := op Q) z) :=
    fun z => δbar.d_map (homOfLE hUQ).op z
  rw [← hres, ← hres, hdm, hmain]

end LiftAux

open LiftAux

/-- **Lifting logarithmic derivations from a `B`-submanifold.** Let `H` be a `B`-submanifold of a
log smooth `B`-scheme `(W, D_W, f)`, `h ∈ H`, and `δ̄` a logarithmic derivation of `H` relative to
`B` (a section of `𝒟_{H/B}`) on an open neighbourhood `H₀` of `h`. Then there are an open
neighbourhood `W₀` of `h` in `W` and a logarithmic derivation `δ` of `W` relative to `B` on `W₀`
(a section of `𝒟_{W/B}`) with `δ(𝓘_H) ⊆ 𝓘_H`, such that `δ̄ (ā) = \overline{δ a}` on `H₀ ∩ W₀`
for every local section `a` of `𝒪_W` over an open contained in `W₀`; that is, the derivation
induced by `δ` on `W₀ ∩ H` agrees with `δ̄` on `H₀ ∩ W₀`. -/
@[mmp "lem_tzn1_submanifold_derivations_lift"]
public theorem IsLogSmoothOver.exists_logDerivation_lift_of_isSubmanifoldOverBase {k : Type u}
    [Field k] [CharZero k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW)
    {H : W.IdealSheafData} {n : ℕ} (hH : IsSubmanifoldOverBase sB DB f DW H n)
    (h : H.subscheme) {H₀ : H.subscheme.Opens} (hh : h ∈ H₀)
    (δbar : (PresheafOfModulesOfCommRing.unit H₀.toScheme.presheaf).Derivation
      (H₀.ι ≫ H.subschemeι ≫ f).c)
    (hδbar : IsLogDerivation ((DW.comap H.subschemeι).radical.comap H₀.ι) δbar) :
    ∃ (W₀ : W.Opens) (δ : (PresheafOfModulesOfCommRing.unit W₀.toScheme.presheaf).Derivation
        (W₀.ι ≫ f).c),
      H.subschemeι h ∈ W₀ ∧ IsLogDerivation (DW.comap W₀.ι) δ ∧
        IsLogDerivation (H.comap W₀.ι) δ ∧
        ∀ (V : W₀.toScheme.Opens) (U : H₀.toScheme.Opens)
          (hU : U ≤ (H₀.ι ≫ H.subschemeι) ⁻¹ᵁ (W₀.ι ''ᵁ V)) (a : Γ(W, W₀.ι ''ᵁ V)),
          δbar.d (X := op U) ((H₀.ι ≫ H.subschemeι).appLE (W₀.ι ''ᵁ V) U hU a) =
            (H₀.ι ≫ H.subschemeι).appLE (W₀.ι ''ᵁ V) U hU
              ((W₀.ι.appIso V).inv (δ.d (X := op V) ((W₀.ι.appIso V).hom a))) := by
  classical
  obtain ⟨R, hR, hyR, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp B.isBasis_affineOpens)
    (show f (H.subschemeι h) ∈ (⊤ : B.Opens) from trivial)
  obtain ⟨O, hOopen, hOeq⟩ : ∃ O : Set W, IsOpen O ∧ H.subschemeι ⁻¹' O = (H₀ : Set H.subscheme) :=
    (H.subschemeι.isClosedEmbedding.isInducing.isOpen_iff).1 H₀.isOpen
  have hyO : H.subschemeι h ∈ O := by
    have : h ∈ H.subschemeι ⁻¹' O := by rw [hOeq]; exact hh
    exact this
  obtain ⟨U₀, hU₀, hyU₀, hU₀le⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp W.isBasis_affineOpens)
    (show H.subschemeι h ∈ (⟨O, hOopen⟩ : W.Opens) ⊓ f ⁻¹ᵁ R from ⟨hyO, hyR⟩)
  obtain ⟨a, haW, hlift⟩ := hW.exists_basicOpen_logDerivation_lift_of_isSubmanifoldOverBase hH
    ⟨R, hR⟩ ⟨U₀, hU₀⟩ (fun x hx => (hU₀le hx).2) h hyU₀
  have hWaU : W.basicOpen a ≤ U₀ := W.basicOpen_le a
  have hHa : H.subschemeι ⁻¹ᵁ W.basicOpen a ≤ H₀ := by
    intro z hz
    have h1 : H.subschemeι z ∈ (⟨O, hOopen⟩ : W.Opens) := (hU₀le (hWaU hz)).1
    have h2 : z ∈ H.subschemeι ⁻¹' O := h1
    rw [hOeq] at h2
    exact h2
  obtain ⟨δ', hform, hlogδ'⟩ := exists_restrict_of_le (H.subschemeι ≫ f) hHa δbar
  have hδ'log : IsLogDerivation ((DW.comap H.subschemeι).radical.comap
      (H.subschemeι ⁻¹ᵁ W.basicOpen a).ι) δ' := by
    have := hlogδ' _ hδbar
    rwa [← Scheme.IdealSheafData.comap_comp, Scheme.homOfLE_ι] at this
  obtain ⟨δ, hδ1, hδ2, hdl⟩ := hlift δ' hδ'log
  refine ⟨W.basicOpen a, δ, haW, hδ1, hδ2, ?_⟩
  exact agree H.subschemeι f (W.basicOpen a) hHa δbar δ' hform δ hdl

end MMP
