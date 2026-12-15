module
public import MMP.AlgebraicGeometry.MMP.MinimalModel.AmpleModel
public import MMP.AlgebraicGeometry.Morphisms.Birational.ResolveFinitelyManyMaps
public import MMP.AlgebraicGeometry.Intersection.LinearEquivalenceNumerical
public import MMP.AlgebraicGeometry.MMP.AmpleModel.AmpleModelFixedPartMinimal
public import MMP.AlgebraicGeometry.Divisor.Birational.NumericallyTrivialPullbacks
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleContractedCurve
public import MMP.AlgebraicGeometry.MMP.Contraction.CurveFactorization
public import MMP.AlgebraicGeometry.Singularities.ExceptionalPullback
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleMemberAvoiding
public import MMP.AlgebraicGeometry.Divisor.Birational.PullbackAvoidsComponents
public import MMP.AlgebraicGeometry.Divisor.Birational.PullbackLinearEquivalence
public import MMP.AlgebraicGeometry.Curves.ProperCurveProjective

/-!
# Uniqueness of ample models

Let `π : X ⟶ U` be a morphism of projective varieties over a field `k`, with `X` normal, and let
`D` be an `ℝ`-Cartier divisor on `X`. Ample models of `D` over `U`, in the sense of `IsAmpleModel`,
are unique up to isomorphism: let `X₁` and `X₂` be projective varieties over `U`, with structure
morphisms `π₁ : X₁ ⟶ U` and `π₂ : X₂ ⟶ U`, and let `g₁ : X ⤏ X₁` and `g₂ : X ⤏ X₂` be rational maps
that are ample models of `D` over `U`. Then there is an isomorphism `χ : X₁ ≅ X₂` over `U` with
`g₂ = χ ∘ g₁`.

## Main results

* `IsAmpleModel.exists_iso`: two ample models of the same divisor over `U` are isomorphic over
  `U`, compatibly with the rational maps from `X`.

## Implementation notes

All schemes are varieties over `k` through their structure morphisms `s_X`, `s_U`, `s_{Xᵢ}` to
`Spec k`, and `π`, `πᵢ` are morphisms over `k`: `π ≫ s_U = s_X` and `πᵢ ≫ s_U = s_{Xᵢ}`. The
identity `g₂ = χ ∘ g₁` is `g₁.compHom χ.hom = g₂`. The field `k` is arbitrary, and normality of `U`
is not assumed. The `ℝ`-Cartier condition on `D` and the projectivity of the `πᵢ` are part of
`IsAmpleModel`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, Lemma 3.6.6(1)][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

section RationalMaps

/-- A scheme with a separated structure morphism to `Spec k` is separated. -/
private theorem scheme_isSeparated {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} (_ : IsSeparated sX) : X.IsSeparated :=
  ⟨by rw [← Limits.terminal.comp_from sX]; infer_instance⟩

/-- A morphism out of a reduced scheme into a separated one is determined by its composite with the
inverse `h'` of a birational morphism `p'`. -/
private theorem eq_of_compHom_eq {X W' Y : Scheme.{u}} [IsReduced X] [IsReduced W']
    [Y.IsSeparated] {p' : W' ⟶ X} {h' : X.RationalMap W'}
    (H : Mori.RationalMap.IsInverse (X := W') p'.toRationalMap h')
    {φ₁ φ₂ : W' ⟶ Y} (h : h'.compHom φ₁ = h'.compHom φ₂) : φ₁ = φ₂ := by
  obtain ⟨e, -, rfl⟩ := H
  rw [Scheme.PartialIso.toRationalMap, ← Scheme.RationalMap.compHom_toRationalMap,
    ← Scheme.RationalMap.compHom_toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff] at h
  obtain ⟨V, hV, hV1, hV2, heq⟩ := h
  simp only [Scheme.PartialMap.restrict_hom, Scheme.PartialMap.compHom_hom,
    Category.assoc] at heq
  have h1 : e.iso.inv ≫ e.source.ι ≫ φ₁ = e.iso.inv ≫ e.source.ι ≫ φ₂ := by
    haveI : IsDominant (X.homOfLE (show V ≤ e.target from hV1)) :=
      AlgebraicGeometry.Opens.isDominant_homOfLE hV hV1
    refine ext_of_isDominant (X.homOfLE (show V ≤ e.target from hV1)) ?_
    exact heq
  have h2 : e.source.ι ≫ φ₁ = e.source.ι ≫ φ₂ := (cancel_epi _).1 h1
  haveI : IsDominant e.source.ι := AlgebraicGeometry.Opens.isDominant_ι e.dense_source
  exact ext_of_isDominant e.source.ι h2

/-- The inverse of a birational morphism `p` composed with `p` is the identity rational map. -/
private theorem compHom_eq_id {X W : Scheme.{u}} [IsReduced W] [X.IsSeparated]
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

private theorem compHom_comp_eq {X Y Z T : Scheme.{u}} (h : X.RationalMap Y) (a : Y ⟶ Z)
    (p : Z ⟶ T) : (h.compHom a).compHom p = h.compHom (a ≫ p) := by
  obtain ⟨f, rfl⟩ := h.exists_rep
  rw [← Scheme.RationalMap.compHom_toRationalMap, ← Scheme.RationalMap.compHom_toRationalMap,
    ← Scheme.RationalMap.compHom_toRationalMap]
  rfl

/-- The inverse `h` of a birational morphism `p : W ⟶ X` is a map over `Y` when `X ⟶ Y` is the
structure morphism and `W` has the structure morphism `p ≫ s`. -/
private theorem isOver_of_isInverse {X W Y : Scheme.{u}} [IsReduced W] [X.IsSeparated]
    {p : W ⟶ X} {h : X.RationalMap W}
    (H : Mori.RationalMap.IsInverse (X := W) p.toRationalMap h) (s : X ⟶ Y) :
    Flips.RationalMap.IsOver s (p ≫ s) h := by
  change h.compHom (p ≫ s) = Scheme.Hom.toRationalMap s
  rw [← compHom_comp_eq, compHom_eq_id H, ← Scheme.RationalMap.compHom_toRationalMap]
  simp [Scheme.Hom.toRationalMap]

end RationalMaps

section Divisor

variable {X U : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

private theorem rLE_symm {π : X ⟶ U} {A B : RDivisor X}
    (h : RDivisor.RLinearlyEquivalentOver π A B) : RDivisor.RLinearlyEquivalentOver π B A := by
  obtain ⟨k, l, r, φ, s, L, hL, h⟩ := h
  refine ⟨k, l, fun i => -r i, φ, fun j => -s j, L, hL, ?_⟩
  rw [← neg_sub, h]
  simp only [neg_smul, Finset.sum_neg_distrib, neg_add_rev]
  abel

private theorem rLE_congr {π : X ⟶ U} {A B A' B' : RDivisor X}
    (h : RDivisor.RLinearlyEquivalentOver π A B) (e : A' - B' = A - B) :
    RDivisor.RLinearlyEquivalentOver π A' B' := by
  obtain ⟨k, l, r, φ, s, L, hL, h⟩ := h
  exact ⟨k, l, r, φ, s, L, hL, by rw [e]; exact h⟩

private theorem rLE_trans {π : X ⟶ U} {A B C : RDivisor X}
    (h1 : RDivisor.RLinearlyEquivalentOver π A B) (h2 : RDivisor.RLinearlyEquivalentOver π B C) :
    RDivisor.RLinearlyEquivalentOver π A C := by
  obtain ⟨k, l, r, φ, s, L, hL, h1⟩ := h1
  obtain ⟨k', l', r', φ', s', L', hL', h2⟩ := h2
  refine ⟨k + k', l + l', Fin.append r r', Fin.append φ φ', Fin.append s s', Fin.append L L',
    fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL j
    · simpa using hL' j
  · rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [← sub_add_sub_cancel A B C, h1, h2]
    abel

private theorem isCartierCombination_of_rLE {π : X ⟶ U} {A B : RDivisor X}
    (h : RDivisor.RLinearlyEquivalentOver π A B) (hB : IsCartierCombination B) :
    IsCartierCombination A := by
  obtain ⟨k, l, r, φ, s, L, hL, hAB⟩ := h
  obtain ⟨m, r', L', hL', hB⟩ := hB
  refine ⟨m + (k + l), Fin.append r' (Fin.append r s),
    Fin.append L' (Fin.append (fun i => principalDivisor (φ i)) L), fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL' j
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simpa using Divisor.isCartier_principalDivisor (φ i)
      · simpa using (hL i).1
  · have : A = B + (A - B) := by abel
    rw [this, hAB, hB, Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, toRDivisor_eq_mapCoeffs]

end Divisor

/-- **The fixed part of an ample model is minimal.** Let `h : W ⟶ T` be a dominant morphism over
`U` with `T` projective over `k`, and let `E` lie below every member of the `ℝ`-linear system of
`D` over `U`. If `D` is `ℝ`-linearly equivalent over `U` to `hH + E'`, where `hH` is a pull-back
of a divisor `H'` ample over `U` and `E' ≥ 0`, then `E ≤ E'`. -/
private theorem le_of_rLinearlyEquivalentOver_pullback_add'
    {k : Type u} [Field k] {W T U : Scheme.{u}}
    [IsIntegral W] [IsLocallyNoetherian W] [CompactSpace W] [IsNormal W]
    [IsLocallyNoetherian T] [CompactSpace T] [IsNormal T]
    {sT : T ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)}
    (hT : Mori.IsProjectiveVariety k sT) (hU : Mori.IsProjectiveVariety k sU)
    {πT : T ⟶ U} (hπT : πT ≫ sU = sT) {πW : W ⟶ U} (h : W ⟶ T) [IsDominant h]
    (hπ : h ≫ πT = πW) {D E : RDivisor W}
    (hE : ∀ C ∈ RDivisor.realLinearSystemOver πW D, E ≤ C)
    {H' : RDivisor T} (hH' : IsRelativelyAmple πT H') {hH : RDivisor W}
    (hhH : IsRCartierPullback h H' hH) {E' : RDivisor W} (hE' : 0 ≤ E')
    (hD : RDivisor.RLinearlyEquivalentOver πW D (hH + E')) :
    E ≤ E' := by
  classical
  haveI : IsIntegral T := hT.toIsIntegral
  haveI : IsIntegral U := hU.toIsIntegral
  have hTn : Mori.IsNormalVariety k sT := ⟨hT.toIsVariety, inferInstance⟩
  have hUq : Mori.IsQuasiProjectiveVariety k sU :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety k sU
  obtain ⟨CT, ⟨hCT0, hCTl⟩, hCTZ⟩ :=
    IsRelativelyAmple.exists_mem_realLinearSystemOver_forall_not_subset_supp hTn hUq hπT hH'
      (ι := {G : Mori.PrimeDivisor W // G ∈ E.support})
      (fun G => h '' (G.1.support : Set W)) fun G =>
        ⟨_, G.1.genericPoint, primeDivisor_genericPoint_mem_support G.1, rfl⟩
  have hCTc : IsCartierCombination CT :=
    isCartierCombination_of_rLE hCTl hhH.isCartierCombination
  obtain ⟨G, hG, -⟩ := existsUnique_isRCartierPullback h hCTc
  have hG0 : 0 ≤ G :=
    (MMP.Fourfold.isEffective_of_isRCartierPullback h hG.isRCartier hCT0).2 G hG
  have hGH : RDivisor.RLinearlyEquivalentOver (h ≫ πT) G hH :=
    RDivisor.RLinearlyEquivalentOver.pullback hCTl hG hhH
  rw [hπ] at hGH
  have hmem : G + E' ∈ RDivisor.realLinearSystemOver πW D :=
    ⟨add_nonneg hG0 hE', rLE_trans (rLE_congr hGH (by abel)) (rLE_symm hD)⟩
  have hle := hE _ hmem
  rw [Finsupp.le_def] at hle ⊢
  intro P
  by_cases hP : P ∈ E.support
  · have h0 : G.coeff P = 0 :=
      IsRCartierPullback.coeff_eq_zero_of_not_image_subset_supp hG P (hCTZ ⟨P, hP⟩)
    have h1 := hle P
    rw [DivisorWithCoeffs.coeff_apply] at h0
    simpa [h0] using h1
  · rw [Finsupp.notMem_support_iff.1 hP]
    exact hE' P

section Curves

attribute [-instance] AlgebraicGeometry.IsVariety.toIsIntegral

/-- A Cartier divisor with a pull-back has a Cartier pull-back. -/
private theorem isCartier_of_isPullback {S X : Scheme.{u}} [IsLocallyNoetherian S] [IsNormal S]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace S] [CompactSpace X] [IsIntegral S]
    {g : S ⟶ X}
    {B : Divisor X}
    (hBc : B.IsCartier)
    {hB : ∀ Z : irreducibleComponents S, g (componentGenericPoint S Z) ∉ B.supp}
    {B' : Divisor S} (h : B.IsPullback g hB B') : B'.IsCartier := by
  rw [← h.pullback_eq hBc]
  exact hBc.isCartier_pullback g hB

/-- The intersection number of an invertible sheaf with a projective curve is its degree
along the curve. -/
private theorem lineBundleCurveIntersection_eq_degreeOn' {k : Type u} [Field k] {S : Scheme.{u}}
    {sS : S ⟶ Spec (.of k)} [QuasiCompact sS] (L : S.Modules)
    [hL : Stacks.Ample.IsInvertibleModule S L] (C : ProperCurve sS)
    (hC : IsProjectiveMorphism (C.ι ≫ sS)) :
    MMP.Resolution.lineBundleCurveIntersection L C = MMP.Mori.degreeOn k sS C.ι C.dim_le L := by
  have : SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L := hL
  have hcurve : AlgebraicGeometry.IsCurve k (C.ι ≫ sS) :=
    { toIsIntegral := inferInstance
      toIsSeparated := inferInstance
      toLocallyOfFiniteType := inferInstance
      toQuasiCompact := inferInstance
      topologicalKrullDim_eq_one := C.dim_eq }
  have : AlgebraicGeometry.IsProjectiveVariety k (C.ι ≫ sS) :=
    { toIsVariety := hcurve.toIsVariety
      isProjective := hC }
  have : Stacks.Ample.IsInvertibleModule C.scheme
      ((Scheme.Modules.pullback C.ι).obj L) :=
    MMP.Mori.isInvertible_pullback_obj C.ι _
  unfold MMP.Resolution.lineBundleCurveIntersection
  rw [MMP.Resolution.degree_eq_invertibleCurveDegree (C.ι ≫ sS) _ C.dim_le,
    ← MMP.Mori.degreeOn_eq_invertibleCurveDegree]

/-- **Degree of a pulled-back Cartier divisor on a curve.** Let `g : S ⟶ X` be a morphism of normal
varieties, `B` a Cartier divisor on `X` with pull-back `B'`, and `C ⊆ S` a projective curve. If `C`
is contracted by `g` then `(B' · C) = 0`; otherwise `(B' · C) = r (B · Γ)` for the projective curve
`Γ = g(C)`, where `r > 0` is the residue field degree, independent of `B`. -/
private theorem degreeOn_pullback' {k : Type u} [Field k] {S X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sS : S ⟶ Spec (.of k)) (g : S ⟶ X) (hs : g ≫ sX = sS)
    [AlgebraicGeometry.IsVariety k sX] [AlgebraicGeometry.IsVariety k sS]
    [IsNormal S] [IsNormal X] [IsLocallyNoetherian S] [IsLocallyNoetherian X] [CompactSpace S]
    [CompactSpace X] [IsIntegral S]
    (B : Divisor X) (hBc : B.IsCartier)
    (hB : ∀ Z : irreducibleComponents S, g (componentGenericPoint S Z) ∉ B.supp)
    (B' : Divisor S) (hB' : B.IsPullback g hB B') (hB'c : B'.IsCartier)
    (C : ProperCurve sS) (hC : IsProjectiveMorphism (C.ι ≫ sS)) :
    (C.IsContractedBy g → B'.degreeOn k sS C.ι C.dim_le hB'c = 0) ∧
    (¬ C.IsContractedBy g → Stacks.HProjective.IsQuasiProjective sX →
      ∃ Γ : ProperCurve sX, Γ.point = g C.point ∧
        closure ({Γ.point} : Set X) = g '' closure ({C.point} : Set S) ∧
        IsProjectiveMorphism (Γ.ι ≫ sX) ∧ 0 < residueFieldDegree g C.point ∧
        B'.degreeOn k sS C.ι C.dim_le hB'c =
          (residueFieldDegree g C.point : ℤ) * B.degreeOn k sX Γ.ι Γ.dim_le hBc) := by
  subst hs
  have : QuasiCompact sX := AlgebraicGeometry.IsVariety.toQuasiCompact
  have : QuasiCompact (g ≫ sX) := AlgebraicGeometry.IsVariety.toQuasiCompact
  have : LocallyOfFiniteType sX := AlgebraicGeometry.IsVariety.toLocallyOfFiniteType
  have : LocallyOfFiniteType (g ≫ sX) := AlgebraicGeometry.IsVariety.toLocallyOfFiniteType
  have hinv := hBc.isInvertibleModule_divisorialSheaf
  have hinv' := hB'c.isInvertibleModule_divisorialSheaf
  have e := hB'.divisorialSheafIso (hBc := hBc)
  have hdeg : B'.degreeOn k (g ≫ sX) C.ι C.dim_le hB'c =
      MMP.Resolution.lineBundleCurveIntersection
        ((Scheme.Modules.pullback g).obj B.divisorialSheaf) C := by
    have : Stacks.Ample.IsInvertibleModule S ((Scheme.Modules.pullback g).obj B.divisorialSheaf) :=
      MMP.Mori.isInvertible_pullback_obj g _
    rw [lineBundleCurveIntersection_eq_degreeOn' _ C hC]
    unfold Divisor.degreeOn
    exact MMP.Mori.degreeOn_eq_of_iso k (g ≫ sX) C.ι C.dim_le e
  obtain ⟨h1, h2⟩ := MMP.Resolution.lineBundleCurveIntersection_pullback (sX' := g ≫ sX) g rfl
    B.divisorialSheaf C hC
  refine ⟨fun hc => hdeg.trans (h1 hc), fun hnc hqp => ?_⟩
  obtain ⟨hΓ, hcl, hΓp, hfin, hval⟩ := h2 hnc hqp
  have hpos : 0 < residueFieldDegree g C.point := by
    unfold residueFieldDegree
    letI := (g.residueFieldMap C.point).hom.toAlgebra
    haveI := hfin
    exact Module.finrank_pos
  refine ⟨⟨g C.point, hΓ⟩, rfl, hcl, hΓp, hpos, ?_⟩
  rw [hdeg, hval,
    lineBundleCurveIntersection_eq_degreeOn' _ (⟨g C.point, hΓ⟩ : ProperCurve sX) hΓp]
  rfl

/-- A presentation of an `ℝ`-Cartier divisor by Cartier divisors has an intersection number with
every proper curve. -/
private theorem isRIntersectionNumber_of_presentation {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [QuasiCompact sX] [IsLocallyNoetherian X] [IsNormal X]
    (D : RDivisor X) {m : ℕ} (r : Fin m → ℝ) (L : Fin m → Divisor X)
    (hL : ∀ j, (L j).IsCartier) (hD : D = ∑ j, r j • Divisor.toRDivisor (L j))
    (C : ProperCurve sX) :
    IsRIntersectionNumber k sX D r L C
      (∑ j, r j * (((L j).degreeOn k sX C.ι C.dim_le (hL j) : ℤ) : ℝ)) :=
  ⟨hL, fun j => (L j).degreeOn k sX C.ι C.dim_le (hL j), hD,
    fun j => (isCartierIntersectionNumber_iff_eq_degreeOn C (L j) (hL j) _).2 rfl, rfl⟩

/-- **Intersection numbers of a pull-back with a curve.** Let `g : S ⟶ X` be a morphism of normal
varieties, `G` a pull-back of `D` and `C ⊆ S` a proper curve. If `C` is contracted by `g`, every
intersection number `G · C` vanishes. Otherwise, if `X` is quasi-projective, `G · C = e (D · Γ)`
for the curve `Γ = g(C)` and a positive natural number `e`. -/
private theorem isRIntersectionNumber_pullback' {k : Type u} [Field k] {S X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {sS : S ⟶ Spec (.of k)} (g : S ⟶ X) (hs : g ≫ sX = sS)
    [AlgebraicGeometry.IsVariety k sX] [AlgebraicGeometry.IsVariety k sS] [IsNormal S]
    [IsNormal X] [IsLocallyNoetherian S] [IsLocallyNoetherian X] [CompactSpace S]
    [CompactSpace X] [IsIntegral S] {D : RDivisor X} {G : RDivisor S}
    (h : IsRCartierPullback g D G) (C : ProperCurve sS) :
    (C.IsContractedBy g → ∀ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor S) (x : ℝ),
      IsRIntersectionNumber k sS G r L C x → x = 0) ∧
    (¬ C.IsContractedBy g → Stacks.HProjective.IsQuasiProjective sX →
      ∃ Γ : ProperCurve sX, Γ.point = g C.point ∧
        closure ({Γ.point} : Set X) = g '' closure ({C.point} : Set S) ∧
        ∃ (e : ℕ) (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X) (x' : ℝ), 0 < e ∧
          IsRIntersectionNumber k sX D r L Γ x' ∧
          ∀ (m' : ℕ) (r' : Fin m' → ℝ) (L' : Fin m' → Divisor S) (x : ℝ),
            IsRIntersectionNumber k sS G r' L' C x → x = e * x') := by
  have : QuasiCompact sX := AlgebraicGeometry.IsVariety.toQuasiCompact
  have : QuasiCompact sS := AlgebraicGeometry.IsVariety.toQuasiCompact
  obtain ⟨m, r, L, L', hL, hD, hpb, hG⟩ := h
  choose hB hpull using hpb
  have hL'c : ∀ j, (L' j).IsCartier := fun j => isCartier_of_isPullback (hL j) (hpull j)
  have hC : IsProjectiveMorphism (C.ι ≫ sS) :=
    MMP.isProjectiveMorphism_of_isProper_of_dim_le_one (C.ι ≫ sS) C.dim_le
  have hdp := fun j =>
    degreeOn_pullback' sX sS g hs (L j) (hL j) (hB j) (L' j) (hpull j) (hL'c j) C hC
  have hx₀ := isRIntersectionNumber_of_presentation (sX := sS) G r L' hL'c hG C
  refine ⟨fun hc m' r' L'' x hx => ?_, fun hnc hqp => ?_⟩
  · have := (IsRIntersectionNumber.eq_and_linear k sS C).1 G r L' r' L'' _ x hx₀ hx
    rw [← this]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [(hdp j).1 hc]
    simp
  · have hB0 : ∀ Z : irreducibleComponents S,
        g (componentGenericPoint S Z) ∉ (0 : Divisor X).supp := fun Z => by
      simp only [DivisorWithCoeffs.supp, Finsupp.support_zero, Finset.sup_empty]
      exact fun h => h
    have hp0 := Divisor.isPullback_pullback (f := g) (Divisor.isCartier_zero (X := X)) hB0
    obtain ⟨Γ, hΓpt, hΓcl, -, hepos, -⟩ :=
      (degreeOn_pullback' sX sS g hs 0 Divisor.isCartier_zero hB0 _ hp0
        (isCartier_of_isPullback Divisor.isCartier_zero hp0) C hC).2 hnc hqp
    have hdj : ∀ j, (L' j).degreeOn k sS C.ι C.dim_le (hL'c j) =
        (residueFieldDegree g C.point : ℤ) * (L j).degreeOn k sX Γ.ι Γ.dim_le (hL j) :=
      fun j => by
        obtain ⟨Γj, hpt, -, -, -, hd⟩ := (hdp j).2 hnc hqp
        obtain rfl : Γj = Γ := ProperCurve.ext (hpt.trans hΓpt.symm)
        exact hd
    refine ⟨Γ, hΓpt, hΓcl, residueFieldDegree g C.point, m, r, L, _, hepos,
      isRIntersectionNumber_of_presentation (sX := sX) D r L hL hD Γ,
      fun m' r' L'' x hx => ?_⟩
    have := (IsRIntersectionNumber.eq_and_linear k sS C).1 G r L' r' L'' _ x hx₀ hx
    rw [← this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hdj j]
    push_cast
    ring

/-- A pull-back of an `ℝ`-Cartier divisor is a real combination of Cartier divisors. -/
private theorem exists_presentation_of_isRCartierPullback {S X : Scheme.{u}}
    [IsLocallyNoetherian S] [IsNormal S] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace S]
    [CompactSpace X] [IsIntegral S] {g : S ⟶ X} {D : RDivisor X} {G : RDivisor S}
    (h : IsRCartierPullback g D G) :
    ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor S), (∀ j, (L j).IsCartier) ∧
      G = ∑ j, r j • Divisor.toRDivisor (L j) := by
  obtain ⟨m, r, L, L', hL, -, hpb, hG⟩ := h
  choose hB hpull using hpb
  exact ⟨m, r, L', fun j => isCartier_of_isPullback (hL j) (hpull j), hG⟩

/-- An `f`-ample Cartier divisor is ample over an affine neighbourhood of every point. -/
private theorem isRelativelyAmple_of_isRelativelyAmpleCartier {X Y : Scheme.{u}}
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] {f : Y ⟶ X} {W : Divisor Y}
    (hW : IsRelativelyAmpleCartier f W) : W.IsRelativelyAmple f hW.1 := by
  obtain ⟨hWc, hamp⟩ := hW
  have := hWc.isInvertibleModule_divisorialSheaf
  intro y
  obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (Set.mem_univ y)
  exact ⟨V, hV, hyV, hamp V hV⟩

/-- An `f`-ample `ℝ`-divisor is `ℝ`-Cartier. -/
private theorem isCartierCombination_of_isRelativelyAmple {X Y : Scheme.{u}}
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] {f : Y ⟶ X} {A : RDivisor Y}
    (h : IsRelativelyAmple f A) : IsCartierCombination A := by
  obtain ⟨m, r, L, -, -, hL, rfl⟩ := h
  exact ⟨m, r, L, fun j => (hL j).1, by simp only [toRDivisor_eq_mapCoeffs]⟩

/-- A `π`-ample `ℝ`-divisor has positive intersection number with every proper curve contracted
by `π`. -/
private theorem pos_of_isRelativelyAmple {k : Type u} [Field k] {Y U : Scheme.{u}}
    {sY : Y ⟶ Spec (.of k)} [QuasiCompact sY] [IsLocallyNoetherian Y] [IsNormal Y]
    [CompactSpace Y] {π : Y ⟶ U} {H : RDivisor Y} (hH : IsRelativelyAmple π H)
    (Γ : ProperCurve sY) (hΓ : Γ.IsContractedBy π) {m : ℕ} {r : Fin m → ℝ}
    {L : Fin m → Divisor Y} {x : ℝ} (hx : IsRIntersectionNumber k sY H r L Γ x) : 0 < x := by
  obtain ⟨m', a, A, hm', ha, hA, hHA⟩ := hH
  have hAc : ∀ j, (A j).IsCartier := fun j => (hA j).1
  have h1 := isRIntersectionNumber_of_presentation (sX := sY) H a A hAc hHA Γ
  rw [(IsRIntersectionNumber.eq_and_linear k sY Γ).1 H r L a A x _ hx h1]
  obtain ⟨j₀⟩ : Nonempty (Fin m') := ⟨⟨0, hm'⟩⟩
  have hpos : ∀ j, 0 < ((A j).degreeOn k sY Γ.ι Γ.dim_le (hAc j) : ℝ) := fun j => by
    have := (hAc j).isInvertibleModule_divisorialSheaf
    exact_mod_cast MMP.Threefold.Resolution.degreeOn_pos_of_isRelativelyAmple_of_isContractedBy π _
      (isRelativelyAmple_of_isRelativelyAmpleCartier (hA j)) Γ hΓ
  exact Finset.sum_pos (fun j _ => mul_pos (ha j) (hpos j)) ⟨j₀, Finset.mem_univ _⟩

/-- **A numerically trivial pull-back contracts only curves contracted by the map.** Let
`q₁ : W ⟶ Y₁` and `q₂ : W ⟶ Y₂` be morphisms of varieties with `q₁ ≫ π₁ = q₂ ≫ π₂ = r`, and `G₁`,
`G₂` pull-backs along `q₁`, `q₂` of `ℝ`-divisors, `H₂` being `π₂`-ample, with `G₁ ∼_{ℝ,U} G₂`.
Then every proper curve of `W` contracted by `q₁` is contracted by `q₂`. -/
private theorem isContractedBy_of_isContractedBy {k : Type u} [Field k] {W Y₁ Y₂ U : Scheme.{u}}
    {sW : W ⟶ Spec (.of k)} {s₁ : Y₁ ⟶ Spec (.of k)} {s₂ : Y₂ ⟶ Spec (.of k)}
    [AlgebraicGeometry.IsVariety k sW] [AlgebraicGeometry.IsVariety k s₁]
    [AlgebraicGeometry.IsVariety k s₂] [IsNormal W] [IsNormal Y₁] [IsNormal Y₂]
    [IsLocallyNoetherian W] [IsLocallyNoetherian Y₁] [IsLocallyNoetherian Y₂]
    [CompactSpace W] [CompactSpace Y₁] [CompactSpace Y₂] [IsIntegral W]
    {q₁ : W ⟶ Y₁} {q₂ : W ⟶ Y₂} {π₁ : Y₁ ⟶ U} {π₂ : Y₂ ⟶ U} {r : W ⟶ U}
    (h₁ : q₁ ≫ s₁ = sW) (h₂ : q₂ ≫ s₂ = sW) (hr₁ : q₁ ≫ π₁ = r) (hr₂ : q₂ ≫ π₂ = r)
    {H₁ : RDivisor Y₁} {H₂ : RDivisor Y₂} {G₁ G₂ : RDivisor W}
    (hH₂ : IsRelativelyAmple π₂ H₂) (hG₁ : IsRCartierPullback q₁ H₁ G₁)
    (hG₂ : IsRCartierPullback q₂ H₂ G₂) (hlin : RDivisor.RLinearlyEquivalentOver r G₁ G₂)
    (hq₂ : Stacks.HProjective.IsQuasiProjective s₂) (C : ProperCurve sW)
    (hC : C.IsContractedBy q₁) : C.IsContractedBy q₂ := by
  classical
  by_contra hnc
  have : QuasiCompact sW := AlgebraicGeometry.IsVariety.toQuasiCompact
  have hrπ₁ : ∀ y, r y = π₁ (q₁ y) := fun y => by rw [← hr₁, Scheme.Hom.comp_apply]
  have hrπ₂ : ∀ y, r y = π₂ (q₂ y) := fun y => by rw [← hr₂, Scheme.Hom.comp_apply]
  have hcr : C.IsContractedBy r := fun x hx => by rw [hrπ₁, hrπ₁, hC x hx]
  have hnum : IsNumericallyTrivialOver k sW r (G₁ - G₂) :=
    RDivisor.RLinearlyEquivalentOver.isWeilNumericallyEquivalentOver (k := k) (sX := sW) hlin
  obtain ⟨m₁, a₁, L₁, hL₁, e₁⟩ := exists_presentation_of_isRCartierPullback hG₁
  obtain ⟨m₂, a₂, L₂, hL₂, e₂⟩ := exists_presentation_of_isRCartierPullback hG₂
  have hx₁ := isRIntersectionNumber_of_presentation (sX := sW) G₁ a₁ L₁ hL₁ e₁ C
  have hx₂ := isRIntersectionNumber_of_presentation (sX := sW) G₂ a₂ L₂ hL₂ e₂ C
  have h10 := (isRIntersectionNumber_pullback' q₁ h₁ hG₁ C).1 hC _ _ _ _ hx₁
  have hlin' := (IsRIntersectionNumber.eq_and_linear k sW C).2 G₁ G₂ a₁ L₁ a₂ L₂ _ _ 1 (-1)
    hx₁ hx₂
  have eD : (1 : ℝ) • G₁ + (-1 : ℝ) • G₂ = G₁ - G₂ := by
    rw [one_smul, neg_one_smul, sub_eq_add_neg]
  rw [eD] at hlin'
  have h0 : IsRIntersectionNumber k sW (0 : RDivisor W) (Fin.elim0 : Fin 0 → ℝ)
      (Fin.elim0 : Fin 0 → Divisor W) C 0 :=
    ⟨fun j => j.elim0, Fin.elim0, by simp, fun j => j.elim0, by simp⟩
  have hsum := hnum.2.2 C hcr _ _ _ _ _ _ _ _ hlin' h0
  rw [h10] at hsum
  obtain ⟨Γ, hΓpt, hΓcl, e, m, r', L, x', hepos, hx', hxe⟩ :=
    (isRIntersectionNumber_pullback' q₂ h₂ hG₂ C).2 hnc hq₂
  have hΓc : Γ.IsContractedBy π₂ := by
    intro y hy
    rw [hΓcl] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [hΓpt, ← hrπ₂, ← hrπ₂, hcr z hz]
  have hxpos := pos_of_isRelativelyAmple hH₂ Γ hΓc hx'
  have hx₂e := hxe _ _ _ _ hx₂
  have : (0 : ℝ) < e * x' := mul_pos (by exact_mod_cast hepos) hxpos
  rw [← hx₂e] at this
  linarith

end Curves

section Factorization

/-- **Two contractions with the same contracted curves are isomorphic.** Let `q : X ⟶ V` and
`q' : X ⟶ V'` be projective surjections of projective `k`-varieties with `𝒪_V = q_* 𝒪_X` and
`𝒪_{V'} = q'_* 𝒪_X`. If `q` and `q'` contract the same proper curves, then `q' = q ≫ φ` for an
isomorphism `φ : V ≅ V'`. -/
private theorem exists_iso_comp_eq_of_isContractedBy_iff {k : Type u} [Field k]
    {X V V' : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sV : V ⟶ Spec (.of k)}
    {sV' : V' ⟶ Spec (.of k)} (hX : MMP.Mori.IsProjectiveVariety k sX)
    (hV : MMP.Mori.IsProjectiveVariety k sV) (hV' : MMP.Mori.IsProjectiveVariety k sV')
    {q : X ⟶ V} {q' : X ⟶ V'} (hq : IsProjectiveMorphism q) (hq' : IsProjectiveMorphism q')
    [Surjective q] [Surjective q'] [IsIso q.c] [IsIso q'.c] (hqV : q ≫ sV = sX)
    (hqV' : q' ≫ sV' = sX)
    (hcurves : ∀ C : ProperCurve sX, C.IsContractedBy q ↔ C.IsContractedBy q') :
    ∃ φ : V ≅ V', q ≫ φ.hom = q' := by
  obtain ⟨φ, hφ, -⟩ := MMP.Mori.existsUnique_comp_eq_of_isContractedBy hX hV hV' hq hqV hqV'
    fun C hC => (hcurves C).mp hC
  obtain ⟨ψ, hψ, -⟩ := MMP.Mori.existsUnique_comp_eq_of_isContractedBy hX hV' hV hq' hqV' hqV
    fun C hC => (hcurves C).mpr hC
  have h1 : φ ≫ ψ = 𝟙 V :=
    (MMP.Mori.existsUnique_comp_eq_of_isContractedBy hX hV hV hq hqV hqV fun C hC => hC).unique
      (by rw [← Category.assoc, hφ, hψ]) (Category.comp_id q)
  have h2 : ψ ≫ φ = 𝟙 V' :=
    (MMP.Mori.existsUnique_comp_eq_of_isContractedBy hX hV' hV' hq' hqV' hqV'
      fun C hC => hC).unique (by rw [← Category.assoc, hψ, hφ]) (Category.comp_id q')
  exact ⟨⟨φ, ψ, h1, h2⟩, hφ⟩

/-- A contraction from a projective variety to a variety with separated structure morphism is a
projective surjection with `𝒪 = q_* 𝒪`. -/
private theorem contraction_facts {k : Type u} [Field k] {W Z : Scheme.{u}}
    {sW : W ⟶ Spec (.of k)} {sZ : Z ⟶ Spec (.of k)} (hW : MMP.Mori.IsProjectiveVariety k sW)
    (hZ : IsSeparated sZ) {q : W ⟶ Z} (hc : IsContraction k sZ sW q) :
    IsProjectiveMorphism q ∧ IsIso q.c ∧ Surjective q := by
  have hqp : IsProjectiveMorphism q :=
    IsProjectiveMorphism.of_comp q sZ (hc.comp_eq ▸ hW.isProjective)
  haveI : IsProper q := isProper_of_isProjectiveMorphism _ hqp
  haveI : ∀ V, IsIso (q.c.app V) := fun V => hc.isIso_app V.unop
  haveI : IsIso q.c := NatIso.isIso_of_isIso_app _
  exact ⟨hqp, inferInstance, VectorBundleCodimensionOne.surjective_of_isIso_cMap q inferInstance⟩

end Factorization

/-- **Uniqueness of the ample model.** Let `π : X ⟶ U` be a morphism of projective varieties over
`k`, with `X` normal, and let `(g₁, H₁)` and `(g₂, H₂)` be ample models of the same `ℝ`-divisor
`D` over `U`, with `gᵢ : X ⤏ Xᵢ` and `πᵢ : Xᵢ ⟶ U`. Then there is an isomorphism `χ : X₁ ≅ X₂`
with `χ ≫ π₂ = π₁` and `g₂ = χ ∘ g₁`. -/
@[mmp "lem_bcv_ample_i"]
public theorem IsAmpleModel.exists_iso {k : Type u} [Field k] {X X₁ X₂ U : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian X₁] [CompactSpace X₁] [IsNormal X₁]
    [IsLocallyNoetherian X₂] [CompactSpace X₂] [IsNormal X₂]
    {sX : X ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)}
    {s₁ : X₁ ⟶ Spec (.of k)} {s₂ : X₂ ⟶ Spec (.of k)}
    (hX : Mori.IsProjectiveVariety k sX) (hU : Mori.IsProjectiveVariety k sU)
    {π : X ⟶ U} {π₁ : X₁ ⟶ U} {π₂ : X₂ ⟶ U}
    (hπ : π ≫ sU = sX) (hπ₁ : π₁ ≫ sU = s₁) (hπ₂ : π₂ ≫ sU = s₂)
    {g₁ : X.RationalMap X₁} {g₂ : X.RationalMap X₂} {D : RDivisor X}
    {H₁ : RDivisor X₁} {H₂ : RDivisor X₂}
    (h₁ : IsAmpleModel sX s₁ π π₁ g₁ D H₁) (h₂ : IsAmpleModel sX s₂ π π₂ g₂ D H₂) :
    ∃ χ : X₁ ≅ X₂, χ.hom ≫ π₂ = π₁ ∧ g₁.compHom χ.hom = g₂ := by
  classical
  haveI := hX
  haveI := hU
  haveI hXs : X.IsSeparated := scheme_isSeparated hX.toIsSeparated
  haveI hUs : U.IsSeparated := scheme_isSeparated hU.toIsSeparated
  have hn₁ := h₁.isNormalVariety
  have hn₂ := h₂.isNormalVariety
  haveI : IsIntegral X₁ := hn₁.1.toIsIntegral
  haveI : IsIntegral X₂ := hn₂.1.toIsIntegral
  have hX₁ : Mori.IsProjectiveVariety k s₁ :=
    Mori.IsProjectiveVariety.of_isProjective hU h₁.isGrothendieckProjective hπ₁
  have hX₂ : Mori.IsProjectiveVariety k s₂ :=
    Mori.IsProjectiveVariety.of_isProjective hU h₂.isGrothendieckProjective hπ₂
  haveI : IsProper s₁ := isProper_of_isProjectiveMorphism _ hX₁.isProjective
  haveI : IsProper s₂ := isProper_of_isProjectiveMorphism _ hX₂.isProjective
  -- a common resolution
  obtain ⟨W, p, hWn, hp, hpb, h, hinv, hres⟩ :=
    exists_isNormalVariety_isBirationalMorphism_compHom_eq (k := k) hX.toIsVariety
      (ι := Bool) (Xi := fun b => Bool.rec (motive := fun _ => Scheme.{u}) X₂ X₁ b)
      (si := fun b => Bool.rec (motive := fun b =>
        (Bool.rec (motive := fun _ => Scheme.{u}) X₂ X₁ b) ⟶ Spec (.of k)) s₂ s₁ b)
      (fun b => by cases b <;> infer_instance)
      (fun b => Bool.rec (motive := fun b =>
        X.RationalMap (Bool.rec (motive := fun _ => Scheme.{u}) X₂ X₁ b)) g₂ g₁ b)
      (fun b => by
        cases b
        · exact h₂.isOver_spec
        · exact h₁.isOver_spec)
  obtain ⟨q₁, hq₁s, hq₁⟩ : ∃ q : W ⟶ X₁, q ≫ s₁ = p ≫ sX ∧ h.compHom q = g₁ := hres true
  obtain ⟨q₂, hq₂s, hq₂⟩ : ∃ q : W ⟶ X₂, q ≫ s₂ = p ≫ sX ∧ h.compHom q = g₂ := hres false
  haveI : IsIntegral W := hWn.1.toIsIntegral
  haveI : LocallyOfFiniteType (p ≫ sX) := hWn.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (p ≫ sX)
  haveI : QuasiCompact (p ≫ sX) := hWn.1.toQuasiCompact
  haveI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace (p ≫ sX)
  haveI : IsNormal W := hWn.2
  haveI : IsDominant p := hpb.isDominant
  haveI : IsSeparated (p ≫ sX) := hWn.1.toIsSeparated
  have hW : Mori.IsProjectiveVariety k (p ≫ sX) :=
    Mori.IsProjectiveVariety.of_isProjective hX hp rfl
  haveI : AlgebraicGeometry.IsVariety k (p ≫ sX) := hWn.1
  haveI : AlgebraicGeometry.IsVariety k s₁ := hn₁.1
  haveI : AlgebraicGeometry.IsVariety k s₂ := hn₂.1
  -- the contractions and their fixed parts
  obtain ⟨hc₁, hres₁⟩ := h₁.forall_resolution W p q₁ hWn hp hpb ⟨h, hinv, hq₁⟩
  obtain ⟨hc₂, hres₂⟩ := h₂.forall_resolution W p q₂ hWn hp hpb ⟨h, hinv, hq₂⟩
  obtain ⟨hqp₁, hqc₁, hqs₁⟩ := contraction_facts hW hX₁.toIsSeparated hc₁
  obtain ⟨hqp₂, hqc₂, hqs₂⟩ := contraction_facts hW hX₂.toIsSeparated hc₂
  haveI := hqc₁
  haveI := hqc₂
  haveI := hqs₁
  haveI := hqs₂
  -- the structure morphisms over `U`
  have hbase₁ : q₁ ≫ π₁ = p ≫ π := by
    refine eq_of_compHom_eq hinv ?_
    have e : g₁.compHom π₁ = Scheme.Hom.toRationalMap π := h₁.isOver
    rw [← compHom_comp_eq, hq₁, e]
    exact (isOver_of_isInverse hinv π : h.compHom (p ≫ π) = _).symm
  have hbase₂ : q₂ ≫ π₂ = p ≫ π := by
    refine eq_of_compHom_eq hinv ?_
    have e : g₂.compHom π₂ = Scheme.Hom.toRationalMap π := h₂.isOver
    rw [← compHom_comp_eq, hq₂, e]
    exact (isOver_of_isInverse hinv π : h.compHom (p ≫ π) = _).symm
  -- pull-backs
  obtain ⟨pD, hpD, -⟩ := existsUnique_isRCartierPullback p h₁.isCartierCombination
  obtain ⟨G₁, hG₁, -⟩ := existsUnique_isRCartierPullback q₁
    (isCartierCombination_of_isRelativelyAmple h₁.isRelativelyAmple)
  obtain ⟨G₂, hG₂, -⟩ := existsUnique_isRCartierPullback q₂
    (isCartierCombination_of_isRelativelyAmple h₂.isRelativelyAmple)
  obtain ⟨E₁, hE₁0, hlin₁, hfix₁⟩ := hres₁ pD G₁ hpD hG₁
  obtain ⟨E₂, hE₂0, hlin₂, hfix₂⟩ := hres₂ pD G₂ hpD hG₂
  -- the fixed parts agree
  have hle₁₂ : E₁ ≤ E₂ :=
    le_of_rLinearlyEquivalentOver_pullback_add' hX₂ hU hπ₂ q₂ hbase₂ hfix₁
      h₂.isRelativelyAmple hG₂ hE₂0 hlin₂
  have hle₂₁ : E₂ ≤ E₁ :=
    le_of_rLinearlyEquivalentOver_pullback_add' hX₁ hU hπ₁ q₁ hbase₁ hfix₂
      h₁.isRelativelyAmple hG₁ hE₁0 hlin₁
  have hE : E₂ = E₁ := le_antisymm hle₂₁ hle₁₂
  rw [hE] at hlin₂
  have hlinG : RDivisor.RLinearlyEquivalentOver (p ≫ π) G₁ G₂ :=
    rLE_congr (rLE_trans (rLE_symm hlin₁) hlin₂) (by abel)
  -- the same curves are contracted
  have hcurves : ∀ C : ProperCurve (p ≫ sX), C.IsContractedBy q₁ ↔ C.IsContractedBy q₂ := fun C =>
    ⟨isContractedBy_of_isContractedBy hq₁s hq₂s hbase₁ hbase₂ h₂.isRelativelyAmple hG₁ hG₂
      hlinG
      (AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety k s₂).isQuasiProjective C,
     isContractedBy_of_isContractedBy hq₂s hq₁s hbase₂ hbase₁ h₁.isRelativelyAmple hG₂ hG₁
      (rLE_symm hlinG)
      (AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety k s₁).isQuasiProjective C⟩
  -- factorization
  obtain ⟨χ, hχ⟩ := exists_iso_comp_eq_of_isContractedBy_iff hW hX₁ hX₂ hqp₁ hqp₂ hq₁s hq₂s
    hcurves
  refine ⟨χ, ?_, ?_⟩
  · refine ext_of_isDominant q₁ ?_
    rw [← Category.assoc, hχ, hbase₂, hbase₁]
  · rw [← hq₁, compHom_comp_eq, hχ, hq₂]

end MMP.BCHM.RationalMap
