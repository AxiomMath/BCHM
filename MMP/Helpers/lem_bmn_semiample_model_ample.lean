module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.Negativity.ProperBirational
public import MMP.AlgebraicGeometry.Morphisms.SteinFactorization
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties

/-!
Helpers of card `lem_bmn_semiample_model_ample`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bmn_semiample_model_ample` is a card.
-/

@[expose] public section

namespace Helpers_lem_bmn_semiample_model_ample

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MMP.Mori MMP.Flips





/-- A scheme with a separated structure morphism to `Spec k` is separated. -/
theorem scheme_isSeparated {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} (_ : IsSeparated sX) : X.IsSeparated :=
  ⟨by rw [← Limits.terminal.comp_from sX]; infer_instance⟩

/-- A partial isomorphism representing a morphism `p` is compatible with `p`. -/
theorem partialIso_key {X W : Scheme.{u}} [IsReduced W] [X.IsSeparated]
    {p : W ⟶ X} (e : W.PartialIso X) (he : e.toRationalMap = p.toRationalMap) :
    e.iso.hom ≫ e.target.ι = e.source.ι ≫ p := by
  rw [Scheme.PartialIso.toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff] at he
  obtain ⟨W₁, hW₁, hs, ht, heq⟩ := he
  have hs' : W₁ ≤ e.source := hs
  have ht' : W₁ ≤ ⊤ := le_top
  have heq' : W.homOfLE hs' ≫ (e.iso.hom ≫ e.target.ι) = W.homOfLE ht' ≫ (W.topIso.hom ≫ p) :=
    heq
  have r1 : W.homOfLE ht' ≫ W.topIso.hom ≫ p = W₁.ι ≫ p := by
    rw [Scheme.topIso_hom, Scheme.homOfLE_ι_assoc]
  have r2 : W.homOfLE hs' ≫ e.source.ι ≫ p = W₁.ι ≫ p := by rw [Scheme.homOfLE_ι_assoc]
  haveI : IsDominant (W.homOfLE hs') :=
    AlgebraicGeometry.Opens.isDominant_homOfLE hW₁ hs'
  exact ext_of_isDominant (W.homOfLE hs') (heq'.trans (r1.trans r2.symm))





theorem compHom_comp_eq {X Y Z T : Scheme.{u}} (h : X.RationalMap Y) (a : Y ⟶ Z)
    (p : Z ⟶ T) : (h.compHom a).compHom p = h.compHom (a ≫ p) := by
  obtain ⟨f, rfl⟩ := h.exists_rep
  rw [← Scheme.RationalMap.compHom_toRationalMap, ← Scheme.RationalMap.compHom_toRationalMap,
    ← Scheme.RationalMap.compHom_toRationalMap]
  rfl

/-- A contraction is dominant: `𝒪_Z ⟶ q_* 𝒪_W` being an isomorphism forces `q` to be
surjective. -/
theorem isDominant_of_isContraction {k : Type u} [Field k] {Z W : Scheme.{u}}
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

section Divisor

variable {k : Type u} [Field k] {W V U : Scheme.{u}} [IsLocallyNoetherian V] [CompactSpace V] [IsNormal V] [IsLocallyNoetherian W] [CompactSpace W] [IsNormal W]





theorem isCartierCombination_sub {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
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

theorem isCartierCombination_of_isRCartierPullback {X Y : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : Y ⟶ X} {D : RDivisor X} {G : RDivisor Y} (h : IsRCartierPullback f D G) :
    IsCartierCombination D := by
  obtain ⟨m, r, L, L', hL, hD, -, -⟩ := h
  exact ⟨m, r, L, hL, by rw [hD]; simp only [toRDivisor_eq_mapCoeffs]⟩



theorem transformDivisor_nonneg {k : Type u} [Field k] {W Y : Scheme.{u}}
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





end Divisor



end Helpers_lem_bmn_semiample_model_ample
