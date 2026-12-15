module
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.DerivativeIdeal.ChartGeneratorsAux

/-!
# Coproducts of étale morphisms

Let `(Y, D_Y, f)` be a log smooth `B`-scheme (`IsLogSmoothOver`), `A` an arbitrary index type,
`g_β : Y_β → Y` (`β ∈ A`) étale morphisms, `Ȳ = ∐_β Y_β` with summand inclusions `ι_β`, and
`g : Ȳ → Y` the morphism with `ι_β ≫ g = g_β`. Give `Ȳ` and the `Y_β` the structures
`(Ȳ, g⁻¹(D_Y)_red, g ≫ f)` and `(Y_β, g_β⁻¹(D_Y)_red, g_β ≫ f)`, which are log smooth by
`IsLogSmoothOver.comp_of_smooth`. Then

* the `ι_β` are open immersions whose images cover `Ȳ`, `g` is étale (so `Ȳ` is log smooth), and
  the image of `g` is the union of the images of the `g_β`;
* `ι_β⁻¹(g⁻¹(D_Y)_red) = g_β⁻¹(D_Y)_red` for every `β`;
* if `(Y', D_{Y'}, f')` is a second log smooth `B`-scheme and `g'_β : Y_β → Y'` are étale morphisms
  with `g'_β ≫ f' = g_β ≫ f` and `g'_β⁻¹(D_{Y'})_red = g_β⁻¹(D_Y)_red`, and `g'` is the morphism
  with `ι_β ≫ g' = g'_β`, then `g' ≫ f' = g ≫ f` and `g'⁻¹(D_{Y'})_red = g⁻¹(D_Y)_red`, and for
  ideal sheaves `J` on `Y` and `J'` on `Y'` with `g_β^* J = g'_β^* J'` for every `β`,
  `g^* J = g'^* J'`.

## Main results

* `IsLogSmoothOver.etale_coproduct`: for étale `g_β : Y_β → Y` into a log smooth `B`-scheme, the
  induced `g : ∐_β Y_β → Y` is étale with log smooth source, the summand inclusions are open
  immersions covering the coproduct and pull `g⁻¹(D_Y)_red` back to `g_β⁻¹(D_Y)_red`, and a second
  such family `g'_β` inducing the same structures on the `Y_β` induces the same structure on the
  coproduct and the same pullbacks of ideal sheaves.

## Implementation notes

* `Ȳ` is `∐ Yβ`, `ι_β` is `Limits.Sigma.ι Yβ β`, `g` is `Limits.Sigma.desc g` and `g'` is
  `Limits.Sigma.desc g'`. Coproducts of schemes over an arbitrary `A : Type u` exist in
  `Scheme.{u}`.
* The reduced preimage `g⁻¹(D_Y)_red` is `(D_Y.comap g).radical` and the pullback `g^* J` of an
  ideal sheaf is `J.comap g`.
* That the images of the `ι_β` cover `Ȳ` is `⨆ β, (Limits.Sigma.ι Yβ β).opensRange = ⊤`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185], §2.9
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

namespace EtaleCoproductAux

/-- An inclusion of ideal sheaves can be checked after restriction to the members of a family of
open immersions whose images cover the scheme. -/
theorem idealSheafData_le_of_comap_le {X : Scheme.{u}} {ι : Type*} {Y : ι → Scheme.{u}}
    (g : ∀ i, Y i ⟶ X) [∀ i, IsOpenImmersion (g i)] (hg : ⨆ i, (g i).opensRange = ⊤)
    {I J : X.IdealSheafData} (h : ∀ i, I.comap (g i) ≤ J.comap (g i)) : I ≤ J := by
  refine Scheme.IdealSheafData.le_of_iSup_eq_top (ι := Σ i, (Y i).affineOpens)
    (fun V ↦ ⟨g V.1 ''ᵁ V.2.1, V.2.2.image_of_isOpenImmersion _⟩) ?_ ?_
  · refine eq_top_iff.2 fun x _ ↦ ?_
    have hx : x ∈ ⨆ i, (g i).opensRange := by rw [hg]; trivial
    obtain ⟨i, y, rfl⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
    obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := ⊤) trivial
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨i, ⟨V, hV⟩⟩, ⟨y, hyV, rfl⟩⟩
  · rintro ⟨i, V⟩
    have hle := Scheme.IdealSheafData.le_def.1 (h i) V
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
      Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion] at hle
    exact (Ideal.comap_le_comap_iff_of_surjective _
      ((g i).appIso V).commRingCatIsoToRingEquiv.symm.surjective _ _).1 hle

/-- Ideal sheaves are determined by their restrictions to the members of a family of open
immersions whose images cover the scheme. -/
theorem idealSheafData_ext_of_comap_eq {X : Scheme.{u}} {ι : Type*} {Y : ι → Scheme.{u}}
    (g : ∀ i, Y i ⟶ X) [∀ i, IsOpenImmersion (g i)] (hg : ⨆ i, (g i).opensRange = ⊤)
    {I J : X.IdealSheafData} (h : ∀ i, I.comap (g i) = J.comap (g i)) : I = J :=
  le_antisymm (idealSheafData_le_of_comap_le g hg fun i ↦ (h i).le)
    (idealSheafData_le_of_comap_le g hg fun i ↦ (h i).ge)

end EtaleCoproductAux

open EtaleCoproductAux in
/-- **Coproducts of étale morphisms.** Let `(Y, D_Y, f)` be a log smooth `B`-scheme,
`g_β : Y_β ⟶ Y` (`β ∈ A`, an arbitrary index type) étale morphisms, `Ȳ = ∐ Y_β` with summand
inclusions `ι_β` and `g = Sigma.desc g_β : Ȳ ⟶ Y`. Then (i) the `ι_β` are open immersions covering
`Ȳ`, `g` is étale, `(Ȳ, g⁻¹(D_Y)_red, g ≫ f)` is log smooth and the image of `g` is the union of
the images of the `g_β`; (ii) `ι_β⁻¹(g⁻¹(D_Y)_red) = g_β⁻¹(D_Y)_red`; (iii) for étale
`g'_β : Y_β ⟶ Y'` to a second log smooth `B`-scheme `(Y', D_{Y'}, f')` inducing on each `Y_β` the
same structure as `g_β`, with `g' = Sigma.desc g'_β`: `g' ≫ f' = g ≫ f`,
`g'⁻¹(D_{Y'})_red = g⁻¹(D_Y)_red`, and `g^* J = g'^* J'` whenever `g_β^* J = g'_β^* J'` for every
`β`. -/
@[mmp "lem_tzn1_al_maximal_order_value_etale_coproduct"]
public theorem IsLogSmoothOver.etale_coproduct {k : Type u} [Field k] {B Y : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : Y ⟶ B} {DY : Y.IdealSheafData}
    (hY : IsLogSmoothOver sB DB f DY) {A : Type u} {Yβ : A → Scheme.{u}} (g : ∀ β, Yβ β ⟶ Y)
    [∀ β, Etale (g β)] :
    -- (i) the summand inclusions are open immersions covering `Ȳ`; `g` is étale, `Ȳ` is log
    -- smooth, and the image of `g` is the union of the images of the `g_β`
    (∀ β, IsOpenImmersion (Limits.Sigma.ι Yβ β)) ∧
    (⨆ β, (Limits.Sigma.ι Yβ β).opensRange = ⊤) ∧
    Etale (Limits.Sigma.desc g) ∧
    IsLogSmoothOver sB DB (Limits.Sigma.desc g ≫ f) (DY.comap (Limits.Sigma.desc g)).radical ∧
    Set.range (Limits.Sigma.desc g).base = ⋃ β, Set.range (g β).base ∧
    -- (ii) the boundary of `Ȳ` restricts summandwise
    (∀ β, (DY.comap (Limits.Sigma.desc g)).radical.comap (Limits.Sigma.ι Yβ β) =
      (DY.comap (g β)).radical) ∧
    -- (iii) summandwise equal structures and ideal pullbacks agree on `Ȳ`
    ∀ {Y' : Scheme.{u}} {f' : Y' ⟶ B} {DY' : Y'.IdealSheafData},
      IsLogSmoothOver sB DB f' DY' → ∀ (g' : ∀ β, Yβ β ⟶ Y'), (∀ β, Etale (g' β)) →
      (∀ β, g' β ≫ f' = g β ≫ f) →
      (∀ β, (DY'.comap (g' β)).radical = (DY.comap (g β)).radical) →
      Limits.Sigma.desc g' ≫ f' = Limits.Sigma.desc g ≫ f ∧
      (DY'.comap (Limits.Sigma.desc g')).radical = (DY.comap (Limits.Sigma.desc g)).radical ∧
      ∀ (J : Y.IdealSheafData) (J' : Y'.IdealSheafData),
        (∀ β, J.comap (g β) = J'.comap (g' β)) →
        J.comap (Limits.Sigma.desc g) = J'.comap (Limits.Sigma.desc g') := by
  have hcov : ⨆ β, (Limits.Sigma.ι Yβ β).opensRange = ⊤ := (sigmaOpenCover Yβ).iSup_opensRange
  have hJ : ∀ {Z Z' : Scheme.{u}} (h : ∀ β, Yβ β ⟶ Z) (h' : ∀ β, Yβ β ⟶ Z')
      (J : Z.IdealSheafData) (J' : Z'.IdealSheafData),
      (∀ β, J.comap (h β) = J'.comap (h' β)) →
      J.comap (Limits.Sigma.desc h) = J'.comap (Limits.Sigma.desc h') := by
    intro Z Z' h h' J J' hβ
    refine idealSheafData_ext_of_comap_eq (Limits.Sigma.ι Yβ) hcov fun β ↦ ?_
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      Limits.Sigma.ι_desc, Limits.Sigma.ι_desc, hβ β]
  have hrad : ∀ {Z T : Scheme.{u}} {D : Z.IdealSheafData}, IsReduced D.subscheme →
      ∀ (h : T ⟶ Z) [Etale h], (D.comap h).radical = D.comap h := fun hD h _ ↦
    Helpers_lem_tzn1_cb_monomial_center_derivations_chart_generators.radical_comap_eq hD h
  have : IsZariskiLocalAtSource @Etale := HasRingHomProperty.instIsZariskiLocalAtSource
  haveI hEt : Etale (Limits.Sigma.desc g) :=
    IsZariskiLocalAtSource.sigmaDesc (P := @Etale) fun β ↦ inferInstance
  refine ⟨fun β ↦ inferInstance, hcov, hEt, hY.comp_of_smooth _, ?_, fun β ↦ ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨⟨β, y⟩, rfl⟩ := (sigmaMk Yβ).surjective x
      rw [sigmaMk_mk]
      exact Set.mem_iUnion.2 ⟨β, y, by rw [← Scheme.Hom.comp_apply, Limits.Sigma.ι_desc]⟩
    · intro hx
      obtain ⟨β, y, rfl⟩ := Set.mem_iUnion.1 hx
      exact ⟨Limits.Sigma.ι Yβ β y, by rw [← Scheme.Hom.comp_apply, Limits.Sigma.ι_desc]⟩
  · rw [hrad hY.isReduced, hrad hY.isReduced, ← Scheme.IdealSheafData.comap_comp,
      Limits.Sigma.ι_desc]
  · intro Y' f' DY' hY' g' hg' hf hD
    haveI := hg'
    haveI : Etale (Limits.Sigma.desc g') :=
      IsZariskiLocalAtSource.sigmaDesc (P := @Etale) fun β ↦ hg' β
    have hD' : ∀ β, DY.comap (g β) = DY'.comap (g' β) := fun β ↦ by
      rw [← hrad hY.isReduced, ← hrad hY'.isReduced, hD β]
    refine ⟨Limits.Sigma.hom_ext _ _ fun β ↦ ?_, ?_, hJ g g'⟩
    · rw [Limits.Sigma.ι_desc_assoc, Limits.Sigma.ι_desc_assoc, hf β]
    · rw [hrad hY.isReduced, hrad hY'.isReduced]
      exact (hJ g g' DY DY' hD').symm

end MMP

end
