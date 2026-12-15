module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.LogSmooth

/-!
# Base changes compose

Let `(W, D_W, f)` be a log smooth `B`-scheme over `(B, D_B)`, and let
`β : (B'', D'') ⟶ (B, D_B)` and `β' : (B''', D''') ⟶ (B'', D'')` be base modifications. If
`(W'', D_{W''}, f'')` with `g : W'' ⟶ W` is the base change of `W` along `β`, and
`(W''', D_{W'''}, f''')` with `g' : W''' ⟶ W''` is the base change of `W''` along `β'`, then
`(W''', D_{W'''}, f''')` with `g' ≫ g : W''' ⟶ W` is the base change of `W` along `β' ≫ β`: the
iterated base change has the same projections to `W` and `B'''` and the same boundary as the base
change along the composite.

## Main results

* `IsNormalizedBaseChange.comp`: the base change along `β'` of the base change along `β` is the
  base change along `β' ≫ β`.

## Implementation notes

* Base changes are given by the characteristic predicate `IsNormalizedBaseChange`, which determines
  `(W'', g, f'', D_{W''})` up to isomorphism. The statement therefore says that every iterated base
  change satisfies the predicate of the base change along the composite, with the composite
  `g' ≫ g` as projection to `W` and `f'''` as projection to `B'''`.
* The predicate `IsNormalizedBaseChange` does not require its input to be log smooth, so the base
  change of `W''` along `β'` is meaningful without first knowing that `W''` is log smooth (which is
  `IsNormalizedBaseChange.isLogSmoothOver`).

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

namespace BaseChangeCompositeAux

/-- The normalization of `f` in `X` is invariant under replacing `X` by an isomorphic scheme. -/
private theorem exists_iso_normalization_of_iso {X₁ X₂ Y : Scheme.{u}} (i : X₁ ≅ X₂) (f : X₂ ⟶ Y)
    (f₁ : X₁ ⟶ Y) (hf : i.hom ≫ f = f₁)
    [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f₁] [QuasiSeparated f₁] :
    ∃ e : f₁.normalization ≅ f.normalization,
      e.hom ≫ f.fromNormalization = f₁.fromNormalization := by
  subst hf
  have h1 : i.hom ≫ f = (i.hom ≫ f.toNormalization) ≫ f.fromNormalization := by simp
  have h2 : f = (i.inv ≫ (i.hom ≫ f).toNormalization) ≫ (i.hom ≫ f).fromNormalization := by simp
  let e₁ := Scheme.Hom.normalizationDesc (i.hom ≫ f) (i.hom ≫ f.toNormalization)
    f.fromNormalization h1
  let e₂ := Scheme.Hom.normalizationDesc f (i.inv ≫ (i.hom ≫ f).toNormalization)
    (i.hom ≫ f).fromNormalization h2
  have he₁ : e₁ ≫ f.fromNormalization = (i.hom ≫ f).fromNormalization :=
    Scheme.Hom.normalizationDesc_comp _ _ _ _
  have he₂ : e₂ ≫ (i.hom ≫ f).fromNormalization = f.fromNormalization :=
    Scheme.Hom.normalizationDesc_comp _ _ _ _
  have te₁ : (i.hom ≫ f).toNormalization ≫ e₁ = i.hom ≫ f.toNormalization :=
    Scheme.Hom.toNormalization_normalizationDesc _ _ _ _
  have te₂ : f.toNormalization ≫ e₂ = i.inv ≫ (i.hom ≫ f).toNormalization :=
    Scheme.Hom.toNormalization_normalizationDesc _ _ _ _
  refine ⟨⟨e₁, e₂, ?_, ?_⟩, he₁⟩
  · refine Scheme.Hom.normalization.hom_ext (i.hom ≫ f) _ _ (i.hom ≫ f).fromNormalization ?_ ?_ ?_
    · rw [← Category.assoc, te₁, Category.assoc, te₂]; simp
    · rw [Category.assoc, he₂, he₁]
    · simp
  · refine Scheme.Hom.normalization.hom_ext f _ _ f.fromNormalization ?_ ?_ ?_
    · rw [← Category.assoc, te₂, Category.assoc, te₁]; simp
    · rw [Category.assoc, he₁, he₂]
    · simp

/-- Normalizing in `U` over an integral `P' ⟶ P` is the same as normalizing the normalization
over `P'`. -/
private theorem exists_iso_normalization_comp {U P' P : Scheme.{u}} (i : U ⟶ P') (π : P' ⟶ P)
    [IsIntegralHom π] [QuasiCompact i] [QuasiSeparated i]
    [QuasiCompact (i ≫ π)] [QuasiSeparated (i ≫ π)] :
    ∃ e : (i ≫ π).normalization ≅ i.normalization,
      e.hom ≫ i.fromNormalization ≫ π = (i ≫ π).fromNormalization := by
  let a := Scheme.Hom.normalizationDesc (i ≫ π) i π rfl
  have ha : a ≫ π = (i ≫ π).fromNormalization := Scheme.Hom.normalizationDesc_comp _ _ _ _
  have hta : (i ≫ π).toNormalization ≫ a = i := Scheme.Hom.toNormalization_normalizationDesc _ _ _ _
  let φ := Scheme.Hom.normalizationDesc i (i ≫ π).toNormalization a hta.symm
  have hφ : φ ≫ a = i.fromNormalization := Scheme.Hom.normalizationDesc_comp _ _ _ _
  have htφ : i.toNormalization ≫ φ = (i ≫ π).toNormalization :=
    Scheme.Hom.toNormalization_normalizationDesc _ _ _ _
  let ψ := Scheme.Hom.normalizationDesc (i ≫ π) i.toNormalization (i.fromNormalization ≫ π)
    (by simp)
  have hψ : ψ ≫ i.fromNormalization ≫ π = (i ≫ π).fromNormalization :=
    Scheme.Hom.normalizationDesc_comp _ _ _ _
  have htψ : (i ≫ π).toNormalization ≫ ψ = i.toNormalization :=
    Scheme.Hom.toNormalization_normalizationDesc _ _ _ _
  have hψa : ψ ≫ i.fromNormalization = a := by
    refine Scheme.Hom.normalization.hom_ext (i ≫ π) _ _ π ?_ ?_ ?_
    · rw [← Category.assoc, htψ, hta, Scheme.Hom.toNormalization_fromNormalization]
    · simpa using hψ
    · exact ha
  refine ⟨⟨ψ, φ, ?_, ?_⟩, hψ⟩
  · refine Scheme.Hom.normalization.hom_ext (i ≫ π) _ _ (i ≫ π).fromNormalization ?_ ?_ ?_
    · rw [← Category.assoc, htψ, htφ]; simp
    · rw [Category.assoc]
      calc _ = ψ ≫ φ ≫ a ≫ π := by rw [ha]
        _ = _ := by rw [← Category.assoc φ, hφ, hψ]
    · simp
  · refine Scheme.Hom.normalization.hom_ext i _ _ i.fromNormalization ?_ ?_ ?_
    · rw [← Category.assoc, htφ, htψ]; simp
    · rw [Category.assoc, hψa, hφ]
    · simp

private theorem exists_iso_normalization_of_comp_eq {U₂ U P' P : Scheme.{u}} (r : U₂ ≅ U)
    (j : U ⟶ P) (j₂ : U₂ ⟶ P') (π : P' ⟶ P) [IsIntegralHom π] (h : j₂ ≫ π = r.hom ≫ j)
    [QuasiCompact j₂] [QuasiSeparated j₂] [QuasiCompact j] [QuasiSeparated j] :
    ∃ e : j₂.normalization ≅ j.normalization,
      e.hom ≫ j.fromNormalization = j₂.fromNormalization ≫ π := by
  have : QuasiCompact (j₂ ≫ π) := inferInstance
  have : QuasiSeparated (j₂ ≫ π) :=
    MorphismProperty.comp_mem (W := @QuasiSeparated) _ _ ‹_›
      (AlgebraicGeometry.IsSeparated.instQuasiSeparated π)
  obtain ⟨e1, he1⟩ := exists_iso_normalization_comp j₂ π
  obtain ⟨e2, he2⟩ := exists_iso_normalization_of_iso r j (j₂ ≫ π) h.symm
  refine ⟨e1.symm ≪≫ e2, ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [he2, ← he1]; simp

private theorem isIso_fromNormalization_of_isIso {X Y : Scheme.{u}} (k : X ⟶ Y) [IsIso k]
    [QuasiCompact k] [QuasiSeparated k] : IsIso k.fromNormalization := by
  have h : k.toNormalization ≫ k.fromNormalization = k :=
    Scheme.Hom.toNormalization_fromNormalization k
  have : IsIso k.toNormalization := Scheme.Hom.instIsIsoToNormalizationOfIsIntegralHom k
  have : IsIso (k.toNormalization ≫ k.fromNormalization) := by rw [h]; infer_instance
  exact IsIso.of_isIso_comp_left k.toNormalization _

/-- Normalization is an isomorphism over an open on which the normalized map is an isomorphism. -/
private theorem isIso_snd_fromNormalization {X Y O : Scheme.{u}} (j : X ⟶ Y) [QuasiCompact j]
    [QuasiSeparated j] (m : O ⟶ Y) [Smooth m] [IsIso (pullback.snd j m)] :
    IsIso (pullback.snd j.fromNormalization m) := by
  haveI : QuasiCompact (pullback.snd j m) := inferInstance
  haveI : QuasiSeparated (pullback.snd j m) := instQuasiSeparatedOfMonoScheme _
  have h : j.normalizationPullback m ≫ pullback.snd _ _ = (pullback.snd j m).fromNormalization :=
    Scheme.Hom.normalizationPullback_snd j m
  have : IsIso (pullback.snd j m).fromNormalization := isIso_fromNormalization_of_isIso _
  have : IsIso (j.normalizationPullback m ≫ pullback.snd _ _) := by rw [h]; infer_instance
  exact IsIso.of_isIso_comp_left (j.normalizationPullback m) _

private theorem isIso_of_isPullback_comp {C : Type*} [Category C] [HasPullbacks C]
    {A Cc O E T T₀ : C} {ρ : A ⟶ Cc} {m : O ⟶ Cc} {x₀ : T₀ ⟶ A} {y₀ : T₀ ⟶ O}
    (h₀ : IsPullback x₀ y₀ ρ m) [IsIso y₀]
    (c : E ⟶ O) {x : T ⟶ A} {y : T ⟶ E} (h : IsPullback x y ρ (c ≫ m)) : IsIso y := by
  have h' := (IsPullback.of_hasPullback y₀ c).paste_horiz h₀
  let e := h.isoIsPullback _ _ h'
  have he : e.hom ≫ pullback.snd y₀ c = y := h.isoIsPullback_hom_snd _ _ h'
  rw [← he]; infer_instance

end BaseChangeCompositeAux

/-- **Base changes compose.** Let `(W, D_W, f)` be a log smooth `B`-scheme and let
`β : (B'', D'') ⟶ (B, D_B)` and `β' : (B''', D''') ⟶ (B'', D'')` be base modifications. If
`(W'', D_{W''}, f'')` with `g : W'' ⟶ W` is the base change of `W` along `β`, and
`(W''', D_{W'''}, f''')` with `g' : W''' ⟶ W''` is the base change of `W''` along `β'`, then
`(W''', D_{W'''}, f''')` with `g' ≫ g : W''' ⟶ W` is the base change of `W` along `β' ≫ β`. -/
@[mmp "lem_tzn1_base_change_composite"]
public theorem IsNormalizedBaseChange.comp {k : Type u} [Field k]
    {B W B'' W'' B''' W''' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {sB'' : B'' ⟶ Spec (.of k)}
    {sB''' : B''' ⟶ Spec (.of k)} {DB : Mori.Divisor B} {D'' : Mori.Divisor B''}
    {D''' : Mori.Divisor B'''} {f : W ⟶ B} {DW : W.IdealSheafData} {β : B'' ⟶ B}
    {β' : B''' ⟶ B''} {g : W'' ⟶ W} {f'' : W'' ⟶ B''} {DW'' : W''.IdealSheafData}
    {g' : W''' ⟶ W''} {f''' : W''' ⟶ B'''} {DW''' : W'''.IdealSheafData}
    (hbc : IsNormalizedBaseChange f DW β D'' g f'' DW'')
    (hbc' : IsNormalizedBaseChange f'' DW'' β' D''' g' f''' DW''')
    (hW : IsLogSmoothOver sB DB f DW) (hβ : IsBaseModification sB sB'' DB D'' β)
    (hβ' : IsBaseModification sB'' sB''' D'' D''' β') :
    IsNormalizedBaseChange f DW (β' ≫ β) D''' (g' ≫ g) f''' DW''' := by
  obtain ⟨qc1, e1, hg1, hf1, hD1⟩ := hbc
  obtain ⟨qc2, e2, hg2, hf2, hD2⟩ := hbc'
  let O := pullback.snd f β ⁻¹ᵁ D''.supp.compl
  let U := pullback.snd f (β' ≫ β) ⁻¹ᵁ D'''.supp.compl
  let U₂ := pullback.snd f'' β' ⁻¹ᵁ D'''.supp.compl
  haveI qs1 : QuasiSeparated O.ι := instQuasiSeparatedOfMonoScheme _
  haveI qs2 : QuasiSeparated U₂.ι := instQuasiSeparatedOfMonoScheme _
  haveI qsU : QuasiSeparated U.ι := instQuasiSeparatedOfMonoScheme _
  let ρ' := O.ι.fromNormalization
  let ρ : W'' ⟶ pullback f β := e1.hom ≫ ρ'
  have hρ1 : ρ ≫ pullback.fst f β = g := by rw [Category.assoc]; exact hg1
  have hρ2 : ρ ≫ pullback.snd f β = f'' := by rw [Category.assoc]; exact hf1
  have hgf : g ≫ f = f'' ≫ β := by
    calc g ≫ f = (ρ ≫ pullback.fst f β) ≫ f := by rw [hρ1]
      _ = (ρ ≫ pullback.snd f β) ≫ β := by
        rw [Category.assoc ρ (pullback.fst f β) f, Category.assoc ρ (pullback.snd f β) β,
          pullback.condition]
      _ = f'' ≫ β := by rw [hρ2]
  let π : pullback f'' β' ⟶ pullback f (β' ≫ β) :=
    pullback.lift (pullback.fst f'' β' ≫ g) (pullback.snd f'' β')
      (by rw [Category.assoc, hgf, ← Category.assoc, pullback.condition, Category.assoc])
  let a : pullback f (β' ≫ β) ⟶ pullback f β :=
    pullback.lift (pullback.fst f (β' ≫ β)) (pullback.snd f (β' ≫ β) ≫ β')
      (by rw [pullback.condition, Category.assoc])
  have hπfst : π ≫ pullback.fst f (β' ≫ β) = pullback.fst f'' β' ≫ g := pullback.lift_fst _ _ _
  have hπsnd : π ≫ pullback.snd f (β' ≫ β) = pullback.snd f'' β' := pullback.lift_snd _ _ _
  have haqf : a ≫ pullback.fst f β = pullback.fst f (β' ≫ β) := pullback.lift_fst _ _ _
  have haQ : a ≫ pullback.snd f β = pullback.snd f (β' ≫ β) ≫ β' := pullback.lift_snd _ _ _
  have hP : IsPullback a (pullback.snd f (β' ≫ β)) (pullback.snd f β) β' := by
    refine IsPullback.of_right (h₁₂ := pullback.fst f β) (h₂₂ := β) ?_ ?_
      (IsPullback.of_hasPullback f β)
    · rw [haqf]; exact IsPullback.of_hasPullback f (β' ≫ β)
    · exact haQ
  have hw : π ≫ a = pullback.fst f'' β' ≫ ρ := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, haqf, hρ1, hπfst]
    · rw [Category.assoc, Category.assoc, haQ, hρ2, ← Category.assoc, hπsnd, pullback.condition]
  have hπ : IsPullback π (pullback.fst f'' β') a ρ := by
    refine IsPullback.of_right (h₁₂ := pullback.snd f (β' ≫ β)) (h₂₂ := pullback.snd f β) ?_ hw
      hP.flip
    rw [hπsnd, hρ2]
    exact (IsPullback.of_hasPullback f'' β').flip
  haveI hρint : IsIntegralHom ρ := inferInstance
  haveI hπint : IsIntegralHom π := MorphismProperty.of_isPullback hπ.flip hρint
  have hρiso : ∃ (T₀ : Scheme.{u}) (x₀ : T₀ ⟶ W'') (y₀ : T₀ ⟶ O),
      IsPullback x₀ y₀ ρ O.ι ∧ IsIso y₀ := by
    haveI : IsIso (pullback.snd O.ι O.ι) := inferInstance
    haveI : IsIso (pullback.snd ρ' O.ι) := BaseChangeCompositeAux.isIso_snd_fromNormalization _ _
    refine ⟨pullback ρ' O.ι, pullback.fst ρ' O.ι ≫ e1.inv, pullback.snd ρ' O.ι, ?_, inferInstance⟩
    refine (IsPullback.of_hasPullback ρ' O.ι).of_iso (Iso.refl _) e1.symm (Iso.refl _)
      (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp [ρ]
    · simp
  obtain ⟨T₀, x₀, y₀, hρ₀, hy₀⟩ := hρiso
  have hβ'sub : β' ⁻¹' (D''.supp : Set B'') ⊆ D'''.supp := hβ'.preimage_supp_subset
  have hrange : Set.range ⇑(U.ι ≫ a) ⊆ Set.range ⇑O.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hx : pullback.snd f (β' ≫ β) x.1 ∈ D'''.supp.compl := x.2
    show pullback.snd f β (a x.1) ∈ D''.supp.compl
    intro hmem
    apply hx
    apply hβ'sub
    rw [← Scheme.Hom.comp_apply, haQ, Scheme.Hom.comp_apply] at hmem
    exact hmem
  let c : (U : Scheme.{u}) ⟶ (O : Scheme.{u}) := IsOpenImmersion.lift O.ι (U.ι ≫ a) hrange
  have hc : c ≫ O.ι = U.ι ≫ a := IsOpenImmersion.lift_fac _ _ _
  have hU2 : π ⁻¹ᵁ U = U₂ := by
    ext x
    show π x ∈ U ↔ pullback.snd f'' β' x ∈ D'''.supp.compl
    show pullback.snd f (β' ≫ β) (π x) ∈ D'''.supp.compl ↔ _
    rw [← Scheme.Hom.comp_apply, hπsnd]
  let r : (U₂ : Scheme.{u}) ⟶ (U : Scheme.{u}) := (Scheme.isoOfEq _ hU2).inv ≫ (π ∣_ U)
  have hr : IsPullback U₂.ι r π U.ι := by
    refine (isPullback_morphismRestrict π U).flip.of_iso (Scheme.isoOfEq _ hU2) (Iso.refl _)
      (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · simp [r]
    · simp
    · simp
  have hr' : IsPullback (U₂.ι ≫ pullback.fst f'' β') r ρ (U.ι ≫ a) := hr.paste_horiz hπ.flip
  rw [← hc] at hr'
  haveI hrIso : IsIso r := BaseChangeCompositeAux.isIso_of_isPullback_comp hρ₀ c hr'
  haveI qcU : QuasiCompact U.ι := by
    have h : U.ι = inv r ≫ (U₂.ι ≫ π) := by rw [hr.w]; simp
    rw [h]; infer_instance
  obtain ⟨E, hE⟩ := BaseChangeCompositeAux.exists_iso_normalization_of_comp_eq (asIso r) U.ι
    U₂.ι π hr.w
  have hfst : (e2 ≪≫ E).hom ≫ U.ι.fromNormalization ≫ pullback.fst f (β' ≫ β) = g' ≫ g := by
    rw [Iso.trans_hom, Category.assoc, ← Category.assoc E.hom, hE, Category.assoc, hπfst,
      ← hg2]
    simp only [Category.assoc]
    rfl
  have hsnd : (e2 ≪≫ E).hom ≫ U.ι.fromNormalization ≫ pullback.snd f (β' ≫ β) = f''' := by
    rw [Iso.trans_hom, Category.assoc, ← Category.assoc E.hom, hE, Category.assoc, hπsnd, hf2]
  have hsupp : (DW''.support : Set W'') = g ⁻¹' (DW.support : Set W) ∪ f'' ⁻¹' (D''.supp : Set B'')
    := by
    rw [hD1, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  refine ⟨qcU, e2 ≪≫ E, hfst, hsnd, ?_⟩
  rw [hD2]
  congr 1
  refine TopologicalSpace.Closeds.ext ?_
  ext x
  have hcomm : g' ≫ f'' = f''' ≫ β' := by
    calc g' ≫ f'' = (e2.hom ≫ U₂.ι.fromNormalization ≫ pullback.fst f'' β') ≫ f'' := by
          rw [hg2]
      _ = (e2.hom ≫ U₂.ι.fromNormalization ≫ pullback.snd f'' β') ≫ β' := by
          simp only [Category.assoc, pullback.condition]
      _ = f''' ≫ β' := by rw [hf2]
  have hpt : f''.base (g'.base x) = β'.base (f'''.base x) := by
    rw [← Scheme.Hom.comp_apply, hcomm, Scheme.Hom.comp_apply]
  rw [TopologicalSpace.Closeds.coe_sup, TopologicalSpace.Closeds.coe_sup]
  show (g'.base x ∈ (DW''.support : Set W'') ∨ f'''.base x ∈ (D'''.supp : Set B''')) ↔
    ((g' ≫ g).base x ∈ (DW.support : Set W) ∨ f'''.base x ∈ (D'''.supp : Set B'''))
  rw [hsupp]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl h
    · refine Or.inr (hβ'sub ?_)
      show β'.base (f'''.base x) ∈ (D''.supp : Set B'')
      rw [← hpt]; exact h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h

end MMP
