module
public import MMP.AlgebraicGeometry.MMP.MinimalModel.SemiampleModel
public import MMP.AlgebraicGeometry.MMP.AmpleModel.AmpleModelOneResolution
public import MMP.AlgebraicGeometry.Morphisms.Birational.CommonResolutionOver
public import MMP.AlgebraicGeometry.Divisor.Birational.ExceptionalEffectiveFixed

/-!
# Ample models from semiample models

Let `π : X ⟶ U` be a morphism of normal projective varieties, `D` an `ℝ`-Cartier divisor on `X`
and `f : X ⤏ Y` a semiample model of `D` over `U`, with structure morphism `π_Y : Y ⟶ U`. Let
`h : Y ⟶ Z` be a contraction onto a normal variety `Z` with a projective morphism `π_Z : Z ⟶ U`
such that `π_Z ∘ h = π_Y`, and let `H` be an `ℝ`-Cartier divisor on `Z` ample over `U` such that
the push-forward `f_* D` is `ℝ`-linearly equivalent over `U` to the pull-back `h^* H`, written
`f_* D ∼_{ℝ,U} h^* H`. Then `(h ∘ f, H)` is an ample model of `D` over `U`.

## Main results

* `BCHM.RationalMap.IsSemiampleModel.isAmpleModel_compHom`: if `f` is a semiample model of `D` over
  `U` and `f_* D ∼_{ℝ,U} h^* H` for a contraction `h : Y ⟶ Z` over `U` and an `ℝ`-divisor `H` ample
  over `U`, then `(h ∘ f, H)` is an ample model of `D` over `U`.

## Implementation notes

The composite `h ∘ f` is `AlgebraicGeometry.Scheme.RationalMap.compHom f h`. The pull-back `h^* H`
is an `ℝ`-divisor `G` on `Y` with `Flips.IsRCartierPullback h H G`, and the hypothesis
`f_* D ∼_{ℝ,U} h^* H` is stated for this `G`. The normality of `Z` is the instance `[IsNormal Z]`;
together with the variety condition contained in `Flips.IsContraction` it makes `Z` a normal
variety. The `ℝ`-Cartier condition on `H` is part of `Flips.IsRelativelyAmple`, and that on `D` is
part of the pull-back data in `BCHM.RationalMap.IsNonPositive`, hence of the semiample model.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, Lemma 3.6.6(3)][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

/-- A scheme with a separated structure morphism to `Spec k` is separated. -/
private theorem scheme_isSeparated' {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} (_ : IsSeparated sX) : X.IsSeparated :=
  ⟨by rw [← Limits.terminal.comp_from sX]; infer_instance⟩

/-- The inverse of a birational morphism `p` composed with `p` is the identity rational map. -/
private theorem compHom_eq_id' {X W : Scheme.{u}} [IsReduced W] [X.IsSeparated]
    {p : W ⟶ X} {h : X.RationalMap W}
    (H : Mori.RationalMap.IsInverse (X := W) p.toRationalMap h) :
    h.compHom p = Scheme.Hom.toRationalMap (𝟙 X) := by
  obtain ⟨e, he, rfl⟩ := H
  rw [Scheme.PartialIso.toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff] at he
  obtain ⟨W₁, hW₁, hs, ht, heq⟩ := he
  have hs' : W₁ ≤ e.source := hs
  have ht' : W₁ ≤ ⊤ := le_top
  have key : e.iso.hom ≫ e.target.ι = e.source.ι ≫ p := by
    have heq' : W.homOfLE hs' ≫ (e.iso.hom ≫ e.target.ι) = W.homOfLE ht' ≫ (W.topIso.hom ≫ p) :=
      heq
    have r1 : W.homOfLE ht' ≫ W.topIso.hom ≫ p = W₁.ι ≫ p := by
      rw [Scheme.topIso_hom, Scheme.homOfLE_ι_assoc]
    have r2 : W.homOfLE hs' ≫ e.source.ι ≫ p = W₁.ι ≫ p := by rw [Scheme.homOfLE_ι_assoc]
    haveI : IsDominant (W.homOfLE hs') :=
      AlgebraicGeometry.Opens.isDominant_homOfLE hW₁ hs'
    exact ext_of_isDominant (W.homOfLE hs')
      (heq'.trans (r1.trans r2.symm))
  rw [Scheme.PartialIso.toRationalMap, ← Scheme.RationalMap.compHom_toRationalMap]
  change _ = (Scheme.Hom.toPartialMap (𝟙 X)).toRationalMap
  rw [Scheme.PartialMap.toRationalMap_eq_iff]
  refine ⟨e.target, e.dense_target, le_rfl, le_top, ?_⟩
  change X.homOfLE le_rfl ≫ (e.iso.inv ≫ e.source.ι) ≫ p = X.homOfLE le_top ≫ (X.topIso.hom ≫ 𝟙 X)
  rw [Scheme.topIso_hom, Category.comp_id, Scheme.homOfLE_ι, Scheme.homOfLE_rfl, Category.id_comp,
    Category.assoc, ← key, Iso.inv_hom_id_assoc]

private theorem compHom_comp_eq' {X Y Z T : Scheme.{u}} (h : X.RationalMap Y) (a : Y ⟶ Z)
    (p : Z ⟶ T) : (h.compHom a).compHom p = h.compHom (a ≫ p) := by
  obtain ⟨f, rfl⟩ := h.exists_rep
  rw [← Scheme.RationalMap.compHom_toRationalMap, ← Scheme.RationalMap.compHom_toRationalMap,
    ← Scheme.RationalMap.compHom_toRationalMap]
  rfl

/-- A contraction is dominant: `𝒪_Z ⟶ q_* 𝒪_W` being an isomorphism forces `q` to be
surjective. -/
private theorem isDominant_of_isContraction' {k : Type u} [Field k] {Z W : Scheme.{u}}
    {sZ : Z ⟶ Spec (.of k)} {sW : W ⟶ Spec (.of k)} {q : W ⟶ Z}
    (hc : IsContraction k sZ sW q) : IsDominant q := by
  haveI := hc.isProper
  haveI : IsIntegral Z := hc.isVariety_target.toIsIntegral
  have hcl : IsClosed (Set.range q) := q.isClosedMap.isClosed_range
  have hsurj : Set.range q = Set.univ := by
    by_contra hne
    obtain ⟨z, hz⟩ := not_forall.1 (mt Set.eq_univ_of_forall hne)
    let U : Z.Opens := ⟨(Set.range q)ᶜ, hcl.isOpen_compl⟩
    have hbot : q ⁻¹ᵁ U = ⊥ := by
      refine TopologicalSpace.Opens.ext (Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩)
      · exact absurd ⟨x, rfl⟩ (show q x ∈ (Set.range q)ᶜ from hx)
      · exact hx.elim
    haveI : Nonempty U := ⟨⟨z, hz⟩⟩
    haveI : IsDomain Γ(Z, U) := IsIntegral.component_integral U
    haveI := hc.isIso_app U
    haveI : Subsingleton Γ(W, q ⁻¹ᵁ U) := by rw [hbot]; infer_instance
    have hb := (ConcreteCategory.isIso_iff_bijective (q.app U)).1 (hc.isIso_app U)
    haveI : Subsingleton Γ(Z, U) := hb.1.subsingleton
    exact not_subsingleton Γ(Z, U) ‹_›
  exact ⟨by rw [DenseRange, hsurj]; exact dense_univ⟩

private theorem isCartierCombination_of_isRCartierPullback_fst {X Y : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : Y ⟶ X} {D : RDivisor X} {G : RDivisor Y} (h : IsRCartierPullback f D G) :
    IsCartierCombination D := by
  obtain ⟨m, r, L, L', hL, hD, -, -⟩ := h
  exact ⟨m, r, L, hL, by rw [hD]; simp only [toRDivisor_eq_mapCoeffs]⟩

private theorem isCartierCombination_of_isRCartierPullback_snd {X Y : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : Y ⟶ X} {D : RDivisor X} {G : RDivisor Y} (h : IsRCartierPullback f D G) :
    IsCartierCombination G := by
  obtain ⟨m, r, L, L', hL, -, hpb, rfl⟩ := h
  exact ⟨m, r, L', fun j => Divisor.IsPullback.isCartier (hpb j).2 (hL j), rfl⟩

private theorem rLE_congr' {X U : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    {π : X ⟶ U} {A B A' B' : RDivisor X}
    (h : RDivisor.RLinearlyEquivalentOver π A B) (e : A' - B' = A - B) :
    RDivisor.RLinearlyEquivalentOver π A' B' := by
  obtain ⟨k, l, r, φ, s, L, hL, hAB⟩ := h
  exact ⟨k, l, r, φ, s, L, hL, by rw [e]; exact hAB⟩

/-- **A semiample model gives the ample model.** Let `π : X ⟶ U` be a morphism of normal
projective varieties and `f : X ⤏ Y` a semiample model of `D` over `U`. If `h : Y ⟶ Z` is a
contraction onto a normal variety with `π_Z ∘ h = π_Y` for a projective `π_Z : Z ⟶ U`, and `H` is
ample over `U` with `f_* D ∼_{ℝ,U} h^* H`, then `(h ∘ f, H)` is an ample model of `D` over `U`. -/
@[mmp "lem_bcv_ample_iii"]
public theorem IsSemiampleModel.isAmpleModel_compHom {k : Type u} [Field k]
    {X Y Z U : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y]
    [IsLocallyNoetherian Z] [CompactSpace Z] [IsNormal Z]
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} {sZ : Z ⟶ Spec (.of k)}
    {sU : U ⟶ Spec (.of k)} {π : X ⟶ U} {πY : Y ⟶ U} {πZ : Z ⟶ U}
    {f : X.RationalMap Y} {h : Y ⟶ Z} {D : RDivisor X} {H : RDivisor Z} {G : RDivisor Y}
    (hXn : IsNormalVariety k sX) (hXp : Mori.IsProjectiveVariety k sX)
    (hUn : IsNormalVariety k sU) (hUp : Mori.IsProjectiveVariety k sU) (hπ : π ≫ sU = sX)
    (hf : IsSemiampleModel sX sY π πY f D)
    (hh : IsContraction k sZ sY h) (hπZ : IsGrothendieckProjective πZ) (hhπ : h ≫ πZ = πY)
    (hH : IsRelativelyAmple πZ H) (hG : IsRCartierPullback h H G)
    (hDG : RDivisor.RLinearlyEquivalentOver πY (Mori.RationalMap.transformDivisor f D) G) :
    IsAmpleModel sX sZ π πZ (f.compHom h) D H := by
  classical
  haveI := hXp
  haveI := hUp
  haveI hXs : X.IsSeparated := scheme_isSeparated' hXp.toIsSeparated
  haveI hUs : U.IsSeparated := scheme_isSeparated' hUp.toIsSeparated
  have hYnv := hf.isNormalVariety
  have hnp := hf.isNonPositive
  have hbc := hnp.isBirationalContractionOver
  haveI : IsIntegral Y := hYnv.1.toIsIntegral
  haveI hZsep : IsSeparated sZ := hh.isVariety_target.toIsSeparated
  have hZ : IsNormalVariety k sZ := ⟨hh.isVariety_target, inferInstance⟩
  haveI : IsIntegral Z := hZ.1.toIsIntegral
  obtain ⟨W₀, p₀, q₀, hres, hLN, hNorm, pD, qD', hpD, hqD', hE0, hexc⟩ :=
    hnp.exists_commonResolution
  haveI := hLN
  haveI := hNorm
  have hW₀ := hres.isNormalVariety
  haveI : IsIntegral W₀ := hW₀.1.toIsIntegral
  haveI : IsReduced W₀ := inferInstance
  haveI : QuasiCompact (p₀ ≫ sX) := hW₀.1.toQuasiCompact
  haveI : CompactSpace W₀ := QuasiCompact.compactSpace_of_compactSpace (p₀ ≫ sX)
  have hp₀b := hres.isBirationalMorphism_fst
  have hq₀b := hres.isBirationalMorphism_snd
  haveI : IsDominant p₀ := hp₀b.isDominant
  haveI : IsDominant q₀ := hq₀b.isDominant
  haveI : IsProper q₀ := hres.isGrothendieckProjective_snd.isProper
  haveI : IsDominant h := isDominant_of_isContraction' hh
  have hW₀' : IsNormalVariety k (q₀ ≫ sY) := by
    rw [hres.comp_eq_comp]; exact hW₀
  have hq₀iso := (MMP.Resolution.Bridges.isIso_app_and_isConnected_of_isBirationalMorphism
    (q₀ ≫ sY) sY hW₀'.1 hYnv q₀ hq₀b).1
  have hcontr : IsContraction k sZ (p₀ ≫ sX) (q₀ ≫ h) := by
    refine ⟨hh.isVariety_target, hW₀.1, ?_, ?_, fun V => ?_⟩
    · rw [Category.assoc, hh.comp_eq, hres.comp_eq_comp]
    · haveI := hh.isProper
      infer_instance
    · have i1 : IsIso (h.app V) := hh.isIso_app V
      have i2 : IsIso (q₀.app (h ⁻¹ᵁ V)) := hq₀iso _
      rw [Scheme.Hom.comp_app]
      exact @IsIso.comp_isIso _ _ _ _ _ (h.app V) (q₀.app (h ⁻¹ᵁ V)) i1 i2
  have hbase : p₀ ≫ π = q₀ ≫ πY :=
    IsCommonResolution.comp_eq_comp_of_isOver hres hbc.isOver
  obtain ⟨G'', hG'', -⟩ := existsUnique_isRCartierPullback q₀
    (isCartierCombination_of_isRCartierPullback_snd hG)
  have hqH : IsRCartierPullback (q₀ ≫ h) H G'' := (IsRCartierPullback.comp_iff hG).2 hG''
  have hpush : RDivisor.RLinearlyEquivalentOver (q₀ ≫ πY) qD' G'' :=
    RDivisor.RLinearlyEquivalentOver.pullback hDG hqD' hG''
  have hlin : RDivisor.RLinearlyEquivalentOver (p₀ ≫ π) pD (G'' + (pD - qD')) := by
    rw [hbase]
    exact rLE_congr' hpush (by abel)
  have hfix : ∀ C ∈ RDivisor.realLinearSystemOver (p₀ ≫ π) pD, pD - qD' ≤ C := by
    intro C hC
    rw [hbase] at hC
    have hC' : C ∈ RDivisor.realLinearSystemOver (q₀ ≫ πY) (qD' + (pD - qD')) := by
      rw [show qD' + (pD - qD') = pD by abel]; exact hC
    exact RDivisor.le_of_mem_realLinearSystemOver hYnv hW₀' hq₀b πY hqD' hE0
      (fun P hP => hexc P (Finsupp.mem_support_iff.1 hP)) hC'
  obtain ⟨h₀, hinv, hh₀⟩ := hres.exists_isInverse_compHom
  have hq₀ : ∃ h' : Scheme.RationalMap X W₀,
      Mori.RationalMap.IsInverse (X := W₀) p₀.toRationalMap h' ∧ h'.compHom (q₀ ≫ h) = f.compHom h :=
    ⟨h₀, hinv, by rw [← compHom_comp_eq', hh₀]⟩
  have hg : Flips.RationalMap.IsOver π πZ (f.compHom h) := by
    change (f.compHom h).compHom πZ = π.toRationalMap
    rw [compHom_comp_eq', hhπ]
    exact hbc.isOver
  have hfk : f.compHom sY = Scheme.Hom.toRationalMap sX := by
    rw [← hh₀, compHom_comp_eq', hres.comp_eq_comp, ← compHom_comp_eq', compHom_eq_id' hinv,
      ← Scheme.RationalMap.compHom_toRationalMap]
    simp [Scheme.Hom.toRationalMap]
  have hgk : Flips.RationalMap.IsOver sX sZ (f.compHom h) := by
    change (f.compHom h).compHom sZ = Scheme.Hom.toRationalMap sX
    rw [compHom_comp_eq', hh.comp_eq]
    exact hfk
  exact IsAmpleModel.of_resolution hXp hUp hπ (isCartierCombination_of_isRCartierPullback_fst hpD)
    hZ hπZ hg hgk hH hW₀ hres.isGrothendieckProjective_fst hp₀b hq₀ hcontr hpD hqH hE0 hlin hfix

end MMP.BCHM.RationalMap
