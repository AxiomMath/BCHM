module
public import MMP.AlgebraicGeometry.MMP.MinimalModel.AmpleModel
public import MMP.AlgebraicGeometry.Morphisms.Birational.ResolveFinitelyManyMaps
public import MMP.AlgebraicGeometry.Divisor.Birational.ExceptionalNumericallyTrivial
public import MMP.AlgebraicGeometry.Intersection.LinearEquivalenceNumerical
public import MMP.AlgebraicGeometry.Divisor.Birational.PullbackLinearEquivalence
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardLinearEquivalence
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackPushforward
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackComp
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective

/-!
# One resolution suffices for an ample model

Let `π : X ⟶ U` be a morphism of projective varieties over a field `k`, with `X` normal, let `D`
be an `ℝ`-Cartier divisor on `X`, let `g : X ⤏ Z` be a rational map over `U` to a normal variety
`Z` with a projective morphism `π_Z : Z ⟶ U`, and let `H` be an `ℝ`-divisor on `Z` ample over
`U`. Suppose that for a single normal variety `W₀` and projective birational morphism
`p₀ : W₀ ⟶ X` with `q₀ = g ∘ p₀` a morphism, `q₀` is a contraction and there is an `ℝ`-divisor
`E₀ ≥ 0` on `W₀` with `p₀^* D ∼_{ℝ,U} q₀^* H + E₀` and `E₀ ≤ C` for every `C ∈ |p₀^* D/U|_ℝ`.
Then `(g, H)` is an ample model of `D` over `U`, so these conditions hold for every resolution of
`g` by a normal variety.

## Main results

* `IsAmpleModel.of_resolution`: the conditions of an ample model on one resolution `p₀ : W₀ ⟶ X` of
  `g` imply that `(g, H)` is an ample model of `D` over `U`.

## Implementation notes

All schemes are varieties over `k` through their structure morphisms to `Spec k`, and `π` is a
morphism over `k`: `π ≫ s_U = s_X`. The variety `W₀` has structure morphism `p₀ ≫ s_X`, and
`q₀ = g ∘ p₀` is stated, as in `IsAmpleModel`, as `g = q₀ ∘ p₀⁻¹`. The pull-backs `p₀^* D` and
`q₀^* H` are given as `ℝ`-divisors `pD`, `qH` on `W₀` with `IsRCartierPullback`; pull-backs of
`ℝ`-Cartier divisors along dominant morphisms are unique (`IsRCartierPullback.eq`), so this is no
loss. The ampleness of `H` over `U` contains its being `ℝ`-Cartier. Normality of `U` is not
assumed; it is not used.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §3.6][BCHM]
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
    exact ext_of_isDominant (X.homOfLE (show V ≤ e.target from hV1)) heq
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

private theorem isBirationalMorphism_of_isOpenImmersion_comp {O Γ Y : Scheme.{u}}
    [IrreducibleSpace Γ] [IrreducibleSpace Y] [Nonempty O] (j : O ⟶ Γ) [IsOpenImmersion j]
    (f : Γ ⟶ Y) [IsOpenImmersion (j ≫ f)] : Mori.IsBirationalMorphism f := by
  have hle : j.opensRange ≤ f ⁻¹ᵁ (j ≫ f).opensRange := by
    rintro _ ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  obtain ⟨o⟩ := ‹Nonempty O›
  refine Flips.isBirationalMorphism_of_isIso_resLE f j.opensRange (j ≫ f).opensRange
    ⟨j o, o, rfl⟩ ⟨(j ≫ f) o, o, rfl⟩ hle ?_
  have e : (Scheme.Hom.isoOpensRange j).hom ≫ f.resLE _ _ hle =
      (Scheme.Hom.isoOpensRange (j ≫ f)).hom := by
    rw [← cancel_mono (j ≫ f).opensRange.ι, Category.assoc, Scheme.Hom.resLE_comp_ι,
      Scheme.Hom.isoOpensRange_hom_ι_assoc, Scheme.Hom.isoOpensRange_hom_ι]
  have h : f.resLE _ _ hle =
      (Scheme.Hom.isoOpensRange j).inv ≫ (Scheme.Hom.isoOpensRange (j ≫ f)).hom := by
    rw [← e, Iso.inv_hom_id_assoc]
  rw [h]
  infer_instance

/-- If `h'` and `h` invert birational morphisms `p'` and `p` and `a` is a morphism with
`h' ∘ a = h`, then `a` is birational. -/
private theorem isBirationalMorphism_of_compHom_eq {X W W' : Scheme.{u}} [IsIntegral X]
    [IsIntegral W'] [IsIntegral W] {p' : W' ⟶ X} {p : W ⟶ X} {h' : X.RationalMap W'}
    {h : X.RationalMap W}
    (H' : Mori.RationalMap.IsInverse (X := W') p'.toRationalMap h')
    (H : Mori.RationalMap.IsInverse (X := W) p.toRationalMap h) {a : W' ⟶ W}
    (hh : h'.compHom a = h) : Mori.IsBirationalMorphism a := by
  obtain ⟨e', -, rfl⟩ := H'
  obtain ⟨e, -, rfl⟩ := H
  rw [Scheme.PartialIso.toRationalMap, ← Scheme.RationalMap.compHom_toRationalMap,
    Scheme.PartialIso.toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff] at hh
  obtain ⟨V, hV, hV1, hV2, heq⟩ := hh
  simp only [Scheme.PartialMap.restrict_hom, Scheme.PartialMap.compHom_hom,
    Category.assoc] at heq
  have hV1' : V ≤ e'.target := hV1
  have hV2' : V ≤ e.target := hV2
  haveI : Nonempty V := hV.nonempty.to_subtype
  let j : V.toScheme ⟶ W' := X.homOfLE hV1' ≫ e'.iso.inv ≫ e'.source.ι
  have hj : j ≫ a = X.homOfLE hV2' ≫ e.iso.inv ≫ e.source.ι := by
    simp only [j, Category.assoc]
    exact heq
  haveI : IsOpenImmersion j := by
    simp only [j]
    infer_instance
  haveI : IsOpenImmersion (j ≫ a) := by
    rw [hj]
    infer_instance
  exact isBirationalMorphism_of_isOpenImmersion_comp j a

/-- A contraction is dominant: `𝒪_Z ⟶ q_* 𝒪_W` being an isomorphism forces `q` to be
surjective. -/
private theorem isDominant_of_isContraction {k : Type u} [Field k] {Z W : Scheme.{u}}
    {sZ : Z ⟶ Spec (.of k)} {sW : W ⟶ Spec (.of k)} {q : W ⟶ Z}
    (hc : IsContraction k sZ sW q) : IsDominant q := by
  haveI := hc.isProper
  haveI : IsIntegral Z := hc.isVariety_target.toIsIntegral
  have hcl : IsClosed (Set.range q) := q.isClosedMap.isClosed_range
  have hsurj : Set.range q = Set.univ := by
    by_contra hne
    obtain ⟨z, hz⟩ : ∃ z, z ∉ Set.range q := by
      by_contra h
      exact hne (Set.eq_univ_of_forall fun z => by_contra fun hz => h ⟨z, hz⟩)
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

end RationalMaps

section Divisor

variable {k : Type u} [Field k] {W V U : Scheme.{u}}
  [IsLocallyNoetherian V] [CompactSpace V] [IsNormal V]
  [IsLocallyNoetherian W] [CompactSpace W] [IsNormal W]

private theorem rLE_symm {X U : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    {π : X ⟶ U} {A B : RDivisor X} (h : RDivisor.RLinearlyEquivalentOver π A B) :
    RDivisor.RLinearlyEquivalentOver π B A := by
  obtain ⟨k, l, r, φ, s, L, hL, h⟩ := h
  refine ⟨k, l, fun i => -r i, φ, fun j => -s j, L, hL, ?_⟩
  rw [← neg_sub, h]
  simp only [neg_smul, Finset.sum_neg_distrib, neg_add_rev]
  abel

private theorem rLE_congr {X U : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    {π : X ⟶ U} {A B A' B' : RDivisor X}
    (h : RDivisor.RLinearlyEquivalentOver π A B) (e : A' - B' = A - B) :
    RDivisor.RLinearlyEquivalentOver π A' B' := by
  obtain ⟨k, l, r, φ, s, L, hL, hAB⟩ := h
  exact ⟨k, l, r, φ, s, L, hL, by rwa [e]⟩

private theorem rLE_trans {X U : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    {π : X ⟶ U} {A B C : RDivisor X}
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

private theorem isCartierCombination_of_rLE {X U : Scheme.{u}} [IsLocallyNoetherian X]
    [CompactSpace X] [IsNormal X] {π : X ⟶ U} {A B : RDivisor X}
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

private theorem isCartierCombination_sub {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    {D D' : RDivisor X} (h : IsCartierCombination D) (h' : IsCartierCombination D') :
    IsCartierCombination (D - D') := by
  obtain ⟨m, r, L, hL, rfl⟩ := h
  obtain ⟨m', r', L', hL', rfl⟩ := h'
  refine ⟨m + m', Fin.append r (-r'), Fin.append L L', fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL j
    · simpa using hL' j
  · rw [Fin.sum_univ_add]
    simp [sub_eq_add_neg, Finset.sum_neg_distrib, neg_smul]

private theorem isCartierCombination_of_isRCartierPullback {X Y : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : Y ⟶ X} {D : RDivisor X} {G : RDivisor Y} (h : IsRCartierPullback f D G) :
    IsCartierCombination D := by
  obtain ⟨m, r, L, L', hL, hD, -, -⟩ := h
  exact ⟨m, r, L, hL, by simpa only [toRDivisor_eq_mapCoeffs] using hD⟩

private theorem isCartierCombination_of_isRCartierPullback' {X Y : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : Y ⟶ X} {D : RDivisor X} {G : RDivisor Y} (h : IsRCartierPullback f D G) :
    IsCartierCombination G := by
  obtain ⟨m, r, L, L', hL, -, hpb, rfl⟩ := h
  exact ⟨m, r, L', fun j => Divisor.IsPullback.isCartier (hpb j).2 (hL j), rfl⟩

private theorem isRCartier_of_isCartierCombination {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] {D : RDivisor X} (h : IsCartierCombination D) :
    MMP.Fourfold.RDivisor.IsRCartier D := by
  obtain ⟨m, r, L, hL, hD⟩ := h
  have hD' : D = ∑ j, r j • Divisor.toRDivisor (L j) := by
    simpa only [toRDivisor_eq_mapCoeffs] using hD
  exact ⟨m, r, L, hL, fun Γ => by rw [hD', MMP.Fourfold.coeff_sum_smul_toRDivisor]⟩

private theorem transformDivisor_nonneg {k : Type u} [Field k] {W Y : Scheme.{u}}
    {sY : Y ⟶ Spec (.of k)} [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y]
    [IsLocallyNoetherian W] [CompactSpace W] [IsNormal W]
    (hY : IsNormalVariety k sY) {q : W ⟶ Y} [IsProper q] (hW : IsNormalVariety k (q ≫ sY))
    (hq : IsBirationalMorphism q) {E : RDivisor W} (hE : 0 ≤ E) :
    0 ≤ RationalMap.transformDivisor (X := W) q.toRationalMap E := by
  rw [Finsupp.le_def]
  intro P
  obtain ⟨E', -, -, htr⟩ := MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply
    hY hW hq P
  rw [htr]
  exact (Finsupp.le_def.1 hE) E'

private theorem isNumericallyTrivialOver_of_rLE {sW : W ⟶ Spec (.of k)} [QuasiCompact sW]
    {b : W ⟶ V} {π₀ : V ⟶ U} {N : RDivisor W}
    (hN : RDivisor.RLinearlyEquivalentOver (b ≫ π₀) N 0) :
    IsNumericallyTrivialOver k sW b N := by
  have hnum := RDivisor.RLinearlyEquivalentOver.isWeilNumericallyEquivalentOver (k := k)
    (sX := sW) hN
  have h : IsNumericallyTrivialOver k sW (b ≫ π₀) (N - 0) := hnum
  rw [sub_zero] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1, h2, fun Γ hΓ => h3 Γ (fun x hx => by
    change π₀ (b x) = π₀ (b Γ.point)
    rw [hΓ x hx])⟩

/-- A member of the real linear system of a pull-back along a proper birational morphism is the
pull-back of a member of the real linear system downstairs. -/
private theorem exists_isRCartierPullback_of_mem_realLinearSystemOver
    {sV : V ⟶ Spec (.of k)} (hV : IsNormalVariety k sV) {b : W ⟶ V} [IsProper b]
    (hW : IsNormalVariety k (b ≫ sV)) (hb : IsBirationalMorphism b) {π₀ : V ⟶ U}
    {B : RDivisor V} {B' C' : RDivisor W} (hB : IsRCartierPullback b B B')
    (hC : C' ∈ RDivisor.realLinearSystemOver (b ≫ π₀) B') :
    ∃ C : RDivisor V, C ∈ RDivisor.realLinearSystemOver π₀ B ∧ IsRCartierPullback b C C' := by
  classical
  haveI : IsIntegral V := hV.1.toIsIntegral
  haveI : IsIntegral W := hW.1.toIsIntegral
  haveI : IsDominant b := hb.isDominant
  haveI : QuasiCompact (b ≫ sV) := hW.1.toQuasiCompact
  obtain ⟨hC0, hCl⟩ := hC
  have hpush := RDivisor.RLinearlyEquivalentOver.transformDivisor hV hW hb hCl
  rw [transformDivisor_of_isRCartierPullback hV hW hb hB] at hpush
  have hC0' : 0 ≤ RationalMap.transformDivisor (X := W) b.toRationalMap C' :=
    transformDivisor_nonneg hV hW hb hC0
  have hCc := isCartierCombination_of_rLE hpush (isCartierCombination_of_isRCartierPullback hB)
  obtain ⟨G', hG', -⟩ := existsUnique_isRCartierPullback b hCc
  have hGG' := RDivisor.RLinearlyEquivalentOver.pullback hpush hG' hB
  have hN : RDivisor.RLinearlyEquivalentOver (b ≫ π₀) (C' - G') 0 :=
    rLE_congr (rLE_trans hCl (rLE_symm hGG')) (by rw [sub_zero])
  have hnt := isNumericallyTrivialOver_of_rLE (sW := b ≫ sV) hN
  have hpush0 : RationalMap.transformDivisor (X := W) b.toRationalMap (C' - G') = 0 := by
    rw [map_sub, transformDivisor_of_isRCartierPullback hV hW hb hG', sub_self]
  have hN0 := IsNumericallyTrivialOver.eq_zero_of_transformDivisor_eq_zero (sW := b ≫ sV) hV hW
    rfl hb hnt hpush0
  have : C' = G' := sub_eq_zero.1 hN0
  exact ⟨_, ⟨hC0', hpush⟩, this ▸ hG'⟩

/-- **Fixed parts pull back.** If `E₀` lies below every member of `|B/U|_ℝ` and `B ∼_{ℝ,U} F + E₀`,
then the pull-back `E'` of `E₀` along a proper birational morphism `b` lies below every member of
`|b^*B/U|_ℝ` and `b^*B ∼_{ℝ,U} b^*F + E'`. -/
private theorem fixed_part_pullback
    {sV : V ⟶ Spec (.of k)} (hV : IsNormalVariety k sV) {b : W ⟶ V} [IsProper b]
    (hW : IsNormalVariety k (b ≫ sV)) (hb : IsBirationalMorphism b) {π₀ : V ⟶ U}
    {B F E₀ : RDivisor V} {B' F' E' : RDivisor W}
    (hB : IsRCartierPullback b B B') (hF : IsRCartierPullback b F F')
    (hE : IsRCartierPullback b E₀ E') (hE₀ : 0 ≤ E₀)
    (hlin : RDivisor.RLinearlyEquivalentOver π₀ B (F + E₀))
    (hfix : ∀ C ∈ RDivisor.realLinearSystemOver π₀ B, E₀ ≤ C) :
    0 ≤ E' ∧ RDivisor.RLinearlyEquivalentOver (b ≫ π₀) B' (F' + E') ∧
      ∀ C' ∈ RDivisor.realLinearSystemOver (b ≫ π₀) B', E' ≤ C' := by
  classical
  haveI : IsIntegral V := hV.1.toIsIntegral
  haveI : IsIntegral W := hW.1.toIsIntegral
  haveI : IsDominant b := hb.isDominant
  have hE₀c := isCartierCombination_of_isRCartierPullback hE
  refine ⟨(MMP.Fourfold.isEffective_of_isRCartierPullback b
    (isRCartier_of_isCartierCombination hE₀c) hE₀).2 E' hE,
    RDivisor.RLinearlyEquivalentOver.pullback hlin hB (MMP.Fourfold.isRCartierPullback_add hF hE),
    fun C' hC' => ?_⟩
  obtain ⟨C, hC, hCp⟩ := exists_isRCartierPullback_of_mem_realLinearSystemOver hV hW hb hB hC'
  have hle := hfix C hC
  have hCc := isCartierCombination_of_isRCartierPullback hCp
  have hdc := isCartierCombination_sub hCc hE₀c
  obtain ⟨G'', hG'', -⟩ := existsUnique_isRCartierPullback b hdc
  have hG0 : 0 ≤ G'' :=
    (MMP.Fourfold.isEffective_of_isRCartierPullback b (isRCartier_of_isCartierCombination hdc)
      (sub_nonneg.2 hle)).2 G'' hG''
  have h2 := MMP.Fourfold.isRCartierPullback_add hE hG''
  rw [add_sub_cancel] at h2
  have := IsRCartierPullback.eq b hCp h2
  rw [this]
  exact le_add_of_nonneg_right hG0

/-- **Fixed parts push forward.** If `E'` lies below every member of `|a^*B/U|_ℝ` and
`a^*B ∼_{ℝ,U} a^*F + E'`, then `a_*E'` lies below every member of `|B/U|_ℝ` and
`B ∼_{ℝ,U} F + a_*E'`. -/
private theorem fixed_part_pushforward
    {sV : V ⟶ Spec (.of k)} (hV : IsNormalVariety k sV) {a : W ⟶ V} [IsProper a]
    (hW : IsNormalVariety k (a ≫ sV)) (ha : IsBirationalMorphism a) {π₀ : V ⟶ U}
    {B F : RDivisor V} {B' F' E' : RDivisor W}
    (hB : IsRCartierPullback a B B') (hF : IsRCartierPullback a F F')
    (hE' : 0 ≤ E') (hlin : RDivisor.RLinearlyEquivalentOver (a ≫ π₀) B' (F' + E'))
    (hfix : ∀ C' ∈ RDivisor.realLinearSystemOver (a ≫ π₀) B', E' ≤ C') :
    0 ≤ RationalMap.transformDivisor (X := W) a.toRationalMap E' ∧
      RDivisor.RLinearlyEquivalentOver π₀ B
        (F + RationalMap.transformDivisor (X := W) a.toRationalMap E') ∧
      ∀ C ∈ RDivisor.realLinearSystemOver π₀ B,
        RationalMap.transformDivisor (X := W) a.toRationalMap E' ≤ C := by
  classical
  haveI : IsIntegral V := hV.1.toIsIntegral
  haveI : IsIntegral W := hW.1.toIsIntegral
  haveI : IsDominant a := ha.isDominant
  refine ⟨transformDivisor_nonneg hV hW ha hE', ?_, fun C hC => ?_⟩
  · have h := RDivisor.RLinearlyEquivalentOver.transformDivisor hV hW ha hlin
    rwa [map_add, transformDivisor_of_isRCartierPullback hV hW ha hB,
      transformDivisor_of_isRCartierPullback hV hW ha hF] at h
  · obtain ⟨hC0, hCl⟩ := hC
    have hCc := isCartierCombination_of_rLE hCl (isCartierCombination_of_isRCartierPullback hB)
    obtain ⟨G', hG', -⟩ := existsUnique_isRCartierPullback a hCc
    have hG0 : 0 ≤ G' :=
      (MMP.Fourfold.isEffective_of_isRCartierPullback a (isRCartier_of_isCartierCombination hCc)
        hC0).2 G' hG'
    have hG'B := RDivisor.RLinearlyEquivalentOver.pullback hCl hG' hB
    have hle := hfix G' ⟨hG0, hG'B⟩
    have h1 : 0 ≤ RationalMap.transformDivisor (X := W) a.toRationalMap (G' - E') :=
      transformDivisor_nonneg hV hW ha (sub_nonneg.2 hle)
    rw [map_sub, transformDivisor_of_isRCartierPullback hV hW ha hG'] at h1
    exact sub_nonneg.1 h1

end Divisor

/-- If `a ≫ q = b ≫ q₀` with `q₀` a contraction and `a`, `b` having `𝒪 ≅ a_* 𝒪`, `𝒪 ≅ b_* 𝒪`,
then `q` is a contraction. -/
private theorem isContraction_of_comp_eq {k : Type u} [Field k] {Z W W₀ W' : Scheme.{u}}
    {sZ : Z ⟶ Spec (.of k)} {sW : W ⟶ Spec (.of k)} {s₀ : W₀ ⟶ Spec (.of k)}
    {q : W ⟶ Z} {q₀ : W₀ ⟶ Z} {a : W' ⟶ W} {b : W' ⟶ W₀} [IsProper sW]
    (hZ : IsNormalVariety k sZ) (hW : IsNormalVariety k sW) (hcomp : q ≫ sZ = sW)
    (hq₀c : IsContraction k sZ s₀ q₀) (E3 : a ≫ q = b ≫ q₀)
    (hia : ∀ V, IsIso (a.app V)) (hib : ∀ V, IsIso (b.app V)) : IsContraction k sZ sW q := by
  haveI := hZ.1.toIsSeparated
  haveI : IsProper (q ≫ sZ) := by rw [hcomp]; infer_instance
  refine ⟨hZ.1, hW.1, hcomp, IsProper.of_comp q sZ, fun V => ?_⟩
  have i1 : IsIso (q₀.app V) := hq₀c.isIso_app V
  have i2 : IsIso (b.app (q₀ ⁻¹ᵁ V)) := hib _
  have i3 : IsIso (a.app (q ⁻¹ᵁ V)) := hia _
  have h1 : IsIso ((a ≫ q).app V) := by
    rw [E3, Scheme.Hom.comp_app]
    exact @IsIso.comp_isIso _ _ _ _ _ (q₀.app V) (b.app (q₀ ⁻¹ᵁ V)) i1 i2
  rw [Scheme.Hom.comp_app] at h1
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ (q.app V) (a.app (q ⁻¹ᵁ V)) i3 h1

/-- The fixed-part conditions on a resolution `W₀` transfer to any other resolution `W`, through a
common resolution `W'`. -/
private theorem exists_fixed_part_of_common_resolution
    {k : Type u} [Field k] {X Z U W₀ W W' : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian Z] [CompactSpace Z] [IsNormal Z]
    [IsLocallyNoetherian W₀] [CompactSpace W₀] [IsNormal W₀]
    [IsLocallyNoetherian W] [CompactSpace W] [IsNormal W]
    [IsLocallyNoetherian W'] [CompactSpace W'] [IsNormal W']
    [IsIntegral X] [IsIntegral Z] [IsIntegral W₀] [IsIntegral W] [IsIntegral W']
    {sX : X ⟶ Spec (.of k)} {π : X ⟶ U} {p₀ : W₀ ⟶ X} {p : W ⟶ X} {q₀ : W₀ ⟶ Z} {q : W ⟶ Z}
    {a : W' ⟶ W} {b : W' ⟶ W₀} [IsDominant p₀] [IsDominant q₀] [IsDominant p] [IsDominant q]
    [IsDominant a] [IsDominant b] [IsProper a] [IsProper b]
    (hW₀ : IsNormalVariety k (p₀ ≫ sX)) (hWn : IsNormalVariety k (p ≫ sX))
    (hWa : IsNormalVariety k (a ≫ (p ≫ sX))) (hWb : IsNormalVariety k (b ≫ (p₀ ≫ sX)))
    (ha_bir : IsBirationalMorphism a) (hb_bir : IsBirationalMorphism b)
    (hab : a ≫ p = b ≫ p₀) (E3 : a ≫ q = b ≫ q₀)
    {D : RDivisor X} {H : RDivisor Z} (hD : IsCartierCombination D)
    {pD qH E₀ : RDivisor W₀} {pDW qHW : RDivisor W}
    (hpD : IsRCartierPullback p₀ D pD) (hqH : IsRCartierPullback q₀ H qH) (hE₀ : 0 ≤ E₀)
    (hlin : RDivisor.RLinearlyEquivalentOver (p₀ ≫ π) pD (qH + E₀))
    (hpDW : IsRCartierPullback p D pDW) (hqHW : IsRCartierPullback q H qHW)
    (hfix : ∀ C ∈ RDivisor.realLinearSystemOver (p₀ ≫ π) pD, E₀ ≤ C) :
    ∃ E : RDivisor W, 0 ≤ E ∧ RDivisor.RLinearlyEquivalentOver (p ≫ π) pDW (qHW + E) ∧
      ∀ C ∈ RDivisor.realLinearSystemOver (p ≫ π) pDW, E ≤ C := by
  classical
  have hE₀c : IsCartierCombination E₀ := by
    have h1 : RDivisor.RLinearlyEquivalentOver (p₀ ≫ π) E₀ (pD - qH) :=
      rLE_congr (rLE_symm hlin) (by abel)
    exact isCartierCombination_of_rLE h1 (isCartierCombination_sub
      (isCartierCombination_of_isRCartierPullback' hpD)
      (isCartierCombination_of_isRCartierPullback' hqH))
  obtain ⟨pD', hpD', -⟩ := existsUnique_isRCartierPullback (b ≫ p₀) hD
  obtain ⟨qH', hqH', -⟩ := existsUnique_isRCartierPullback (b ≫ q₀)
    (isCartierCombination_of_isRCartierPullback hqH)
  obtain ⟨E', hE', -⟩ := existsUnique_isRCartierPullback b hE₀c
  have hpD'b : IsRCartierPullback b pD pD' := (IsRCartierPullback.comp_iff hpD).1 hpD'
  have hqH'b : IsRCartierPullback b qH qH' := (IsRCartierPullback.comp_iff hqH).1 hqH'
  have hpD'a : IsRCartierPullback a pDW pD' :=
    (IsRCartierPullback.comp_iff hpDW).1 (by rwa [hab])
  have hqH'a : IsRCartierPullback a qHW qH' :=
    (IsRCartierPullback.comp_iff hqHW).1 (by rwa [E3])
  obtain ⟨hE'0, hlin', hfix'⟩ :=
    fixed_part_pullback (sV := p₀ ≫ sX) hW₀ hWb hb_bir hpD'b hqH'b hE' hE₀ hlin hfix
  have hbase : a ≫ (p ≫ π) = b ≫ (p₀ ≫ π) := by
    rw [← Category.assoc, ← Category.assoc, hab]
  rw [← hbase] at hlin' hfix'
  obtain ⟨h1, h2, h3⟩ :=
    fixed_part_pushforward (sV := p ≫ sX) hWn hWa ha_bir hpD'a hqH'a hE'0 hlin' hfix'
  exact ⟨_, h1, h2, h3⟩

/-- **One resolution suffices for an ample model.** Let `π : X ⟶ U` be a morphism of projective
varieties over `k` with `X` normal, `D` an `ℝ`-Cartier divisor on `X`, `g : X ⤏ Z` a rational
map over `U` to a normal variety `Z` with `π_Z : Z ⟶ U` projective, and `H` an `ℝ`-divisor on `Z`
ample over `U`. If for one projective birational morphism `p₀ : W₀ ⟶ X` from a normal variety,
with `q₀ = g ∘ p₀` a morphism, `q₀` is a contraction and `p₀^* D ∼_{ℝ,U} q₀^* H + E₀` for some
`E₀ ≥ 0` lying below every member of `|p₀^* D/U|_ℝ`, then `(g, H)` is an ample model of `D`
over `U`. -/
@[mmp "lem_bcv_model_ample_criterion"]
public theorem IsAmpleModel.of_resolution {k : Type u} [Field k] {X Z U W₀ : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian Z] [CompactSpace Z] [IsNormal Z]
    [IsLocallyNoetherian W₀] [CompactSpace W₀] [IsNormal W₀]
    {sX : X ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)} {sZ : Z ⟶ Spec (.of k)}
    (hX : Mori.IsProjectiveVariety k sX) (hU : Mori.IsProjectiveVariety k sU)
    {π : X ⟶ U} {πZ : Z ⟶ U} (hπ : π ≫ sU = sX)
    {g : X.RationalMap Z} {D : RDivisor X} {H : RDivisor Z}
    (hD : IsCartierCombination D) (hZ : IsNormalVariety k sZ)
    (hπZ : IsGrothendieckProjective πZ) (hg : Flips.RationalMap.IsOver π πZ g)
    (hgk : Flips.RationalMap.IsOver sX sZ g) (hH : IsRelativelyAmple πZ H)
    {p₀ : W₀ ⟶ X} {q₀ : W₀ ⟶ Z} (hW₀ : IsNormalVariety k (p₀ ≫ sX))
    (hp₀ : IsGrothendieckProjective p₀) (hp₀b : IsBirationalMorphism p₀)
    (hq₀ : ∃ h : Scheme.RationalMap X W₀,
      Mori.RationalMap.IsInverse (X := W₀) p₀.toRationalMap h ∧ h.compHom q₀ = g)
    (hq₀c : IsContraction k sZ (p₀ ≫ sX) q₀)
    {pD qH E₀ : RDivisor W₀} (hpD : IsRCartierPullback p₀ D pD)
    (hqH : IsRCartierPullback q₀ H qH) (hE₀ : 0 ≤ E₀)
    (hlin : RDivisor.RLinearlyEquivalentOver (p₀ ≫ π) pD (qH + E₀))
    (hfix : ∀ C ∈ RDivisor.realLinearSystemOver (p₀ ≫ π) pD, E₀ ≤ C) :
    IsAmpleModel sX sZ π πZ g D H := by
  classical
  haveI := hX
  haveI := hU
  haveI hXsep : IsSeparated sX := hX.toIsSeparated
  haveI hXs : X.IsSeparated := scheme_isSeparated hXsep
  haveI hZsep : IsSeparated sZ := hZ.1.toIsSeparated
  haveI hZs : Z.IsSeparated := scheme_isSeparated hZsep
  haveI : IsIntegral Z := hZ.1.toIsIntegral
  haveI : IsIntegral W₀ := hW₀.1.toIsIntegral
  haveI : IsDominant p₀ := hp₀b.isDominant
  haveI : IsSeparated (p₀ ≫ sX) := hW₀.1.toIsSeparated
  haveI hW₀proj : Mori.IsProjectiveVariety k (p₀ ≫ sX) :=
    Mori.IsProjectiveVariety.of_isProjective hX hp₀ rfl
  haveI : IsProper (p₀ ≫ sX) := inferInstance
  haveI : IsProper p₀ := hp₀.isProper
  haveI : IsDominant q₀ := isDominant_of_isContraction hq₀c
  obtain ⟨h₀, hinv₀, hh₀⟩ := hq₀
  refine ⟨hD, hZ, hπZ, hg, hgk, hH, ?_⟩
  intro W p q hWn hpp hpb hq
  obtain ⟨h, hinv, hhq⟩ := hq
  haveI : IsIntegral W := hWn.1.toIsIntegral
  haveI : IsDominant p := hpb.isDominant
  haveI : IsSeparated (p ≫ sX) := hWn.1.toIsSeparated
  haveI hWproj : Mori.IsProjectiveVariety k (p ≫ sX) :=
    Mori.IsProjectiveVariety.of_isProjective hX hpp rfl
  haveI : IsProper (p ≫ sX) := inferInstance
  obtain ⟨W', p', hW'n, hp'p, hp'b, h', hinv', hres⟩ :=
    exists_isNormalVariety_isBirationalMorphism_compHom_eq (k := k) hX.toIsVariety
      (ι := Bool) (Xi := fun b => Bool.rec (motive := fun _ => Scheme.{u}) W₀ W b)
      (si := fun b => Bool.rec (motive := fun b =>
        (Bool.rec (motive := fun _ => Scheme.{u}) W₀ W b) ⟶ Spec (.of k)) (p₀ ≫ sX) (p ≫ sX) b)
      (fun b => by cases b <;> infer_instance)
      (fun b => Bool.rec (motive := fun b =>
        X.RationalMap (Bool.rec (motive := fun _ => Scheme.{u}) W₀ W b)) h₀ h b)
      (fun b => by
        cases b
        · exact isOver_of_isInverse hinv₀ sX
        · exact isOver_of_isInverse hinv sX)
  obtain ⟨a, ha1, ha2⟩ : ∃ a : W' ⟶ W, a ≫ (p ≫ sX) = p' ≫ sX ∧ h'.compHom a = h := hres true
  obtain ⟨b, hb1, hb2⟩ : ∃ b : W' ⟶ W₀, b ≫ (p₀ ≫ sX) = p' ≫ sX ∧ h'.compHom b = h₀ :=
    hres false
  haveI : IsIntegral W' := hW'n.1.toIsIntegral
  haveI : LocallyOfFiniteType (p' ≫ sX) := hW'n.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian W' := LocallyOfFiniteType.isLocallyNoetherian (p' ≫ sX)
  haveI : QuasiCompact (p' ≫ sX) := hW'n.1.toQuasiCompact
  haveI : CompactSpace W' := QuasiCompact.compactSpace_of_compactSpace (p' ≫ sX)
  haveI : IsNormal W' := hW'n.2
  haveI hW'proj : Mori.IsProjectiveVariety k (p' ≫ sX) :=
    Mori.IsProjectiveVariety.of_isProjective hX hp'p rfl
  have hid' : h'.compHom p' = Scheme.Hom.toRationalMap (𝟙 X) := compHom_eq_id hinv'
  have E1 : a ≫ p = p' :=
    eq_of_compHom_eq hinv' (by rw [← compHom_comp_eq, ha2, compHom_eq_id hinv, hid'])
  have E2 : b ≫ p₀ = p' :=
    eq_of_compHom_eq hinv' (by rw [← compHom_comp_eq, hb2, compHom_eq_id hinv₀, hid'])
  have E3 : a ≫ q = b ≫ q₀ :=
    eq_of_compHom_eq hinv'
      (by rw [← compHom_comp_eq, ha2, hhq, ← compHom_comp_eq, hb2, hh₀])
  have ha_bir : IsBirationalMorphism a := isBirationalMorphism_of_compHom_eq hinv' hinv ha2
  have hb_bir : IsBirationalMorphism b := isBirationalMorphism_of_compHom_eq hinv' hinv₀ hb2
  haveI : IsDominant a := ha_bir.isDominant
  haveI : IsDominant b := hb_bir.isDominant
  haveI : IsProper (a ≫ (p ≫ sX)) := by
    rw [ha1]
    infer_instance
  haveI : IsProper a := IsProper.of_comp a (p ≫ sX)
  haveI : IsProper (b ≫ (p₀ ≫ sX)) := by
    rw [hb1]
    infer_instance
  haveI : IsProper b := IsProper.of_comp b (p₀ ≫ sX)
  have hWa : IsNormalVariety k (a ≫ (p ≫ sX)) := by rwa [ha1]
  have hWb : IsNormalVariety k (b ≫ (p₀ ≫ sX)) := by rwa [hb1]
  have hia := MMP.Resolution.Bridges.isIso_app_and_isConnected_of_isBirationalMorphism
    (a ≫ (p ≫ sX)) (p ≫ sX) hWa.1 hWn a ha_bir
  have hib := MMP.Resolution.Bridges.isIso_app_and_isConnected_of_isBirationalMorphism
    (b ≫ (p₀ ≫ sX)) (p₀ ≫ sX) hWb.1 hW₀ b hb_bir
  haveI : IsDominant (a ≫ q) := by rw [E3]; infer_instance
  haveI : IsDominant q := IsDominant.of_comp a q
  have hcomp : q ≫ sZ = p ≫ sX := by
    refine ext_of_isDominant a ?_
    rw [← Category.assoc, ← Category.assoc, E3, E1, Category.assoc, hq₀c.comp_eq,
      ← Category.assoc, E2]
  refine ⟨isContraction_of_comp_eq hZ hWn hcomp hq₀c E3 hia.1 hib.1, ?_⟩
  intro _ _ _ pDW qHW hpDW hqHW
  exact exists_fixed_part_of_common_resolution (sX := sX) (π := π)
    hW₀ hWn hWa hWb ha_bir hb_bir (E1.trans E2.symm) E3 hD hpD hqH hE₀ hlin hpDW hqHW hfix

end MMP.BCHM.RationalMap
