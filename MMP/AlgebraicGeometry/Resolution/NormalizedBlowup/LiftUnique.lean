module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.Defs
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.IsoOffCentre

/-!
# Lifts to a normalized blow-up are unique

Let `Z` be a normal scheme, `I ⊆ 𝒪_Z` an ideal sheaf and `π_I : Z_I ⟶ Z` the normalized
blow-up. Let `T` be a reduced scheme and `h : T ⟶ Z` a morphism such that
`h⁻¹(Z ∖ V(I))` is dense in `T`. Then there is at most one morphism `h' : T ⟶ Z_I` with
`π_I ∘ h' = h`: two such lifts agree on the dense open `h⁻¹(Z ∖ V(I))`, because `π_I` is an
isomorphism over `Z ∖ V(I)`, and `π_I` is separated while `T` is reduced.

## Main results

* `ext_of_comp_normalizedBlowUp`: two lifts of `h` through `π_I` are equal.

## Implementation notes

The statement is usually given for `Z` a normal variety and `I ≠ 0` coherent. Here `Z` is a normal,
locally Noetherian scheme, so that every ideal sheaf is coherent and the blow-up is proper; the
finiteness condition `hI` under which the normalization of `Bl_I Z` is formed is an argument, as in
`normalizedBlowUp`. The hypothesis `I ≠ 0` is not needed: for `I = ⊥` the open `Z ∖ V(I)` is
empty, and the density hypothesis forces `T` to be empty. The open `Z ∖ V(I)` is `I.support.compl`,
and its preimage under `h` is `h ⁻¹ᵁ I.support.compl`.

## References

* [Stacks Project, Tag 035E](https://stacks.math.columbia.edu/tag/035E)
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP

/-- Let `Z` be a normal locally Noetherian scheme, `I` an ideal sheaf on `Z`, `T` a reduced scheme
and `h : T ⟶ Z` a morphism such that `h⁻¹(Z ∖ V(I))` is dense in `T`. If `h₁ h₂ : T ⟶ Z_I` both
satisfy `π_I ∘ hᵢ = h`, where `π_I : Z_I ⟶ Z` is `normalizedBlowUp I hI`, then `h₁ = h₂`. -/
@[mmp "lem_tsr_ak_normalized_blowup_unique"]
public theorem ext_of_comp_normalizedBlowUp {Z T : Scheme.{u}} [IsNormal Z]
    [IsLocallyNoetherian Z] [IsReduced T] (I : Z.IdealSheafData)
    (hI : ∀ U : (blowUp I).Opens, IsCompact (U : Set (blowUp I)) →
      (irreducibleComponents U).Finite)
    (h : T ⟶ Z) (hdense : Dense ((h ⁻¹ᵁ I.support.compl : T.Opens) : Set T))
    {h₁ h₂ : T ⟶ Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp I) hI}
    (e₁ : h₁ ≫ normalizedBlowUp I hI = h) (e₂ : h₂ ≫ normalizedBlowUp I hI = h) :
    h₁ = h₂ := by
  have : IsProper (blowUpToBase I) := isProper_blowUpToBase I
  have : IsAffineHom (Stacks.AlgebraicGeometry.Normalization.normalization (blowUp I) hI) :=
    inferInstance
  have hsep : IsSeparated (normalizedBlowUp I hI) := by
    unfold MMP.normalizedBlowUp
    infer_instance
  haveI := isIso_normalizedBlowUp_restrict_compl_support I hI
  set U : Z.Opens := I.support.compl with hU
  set π := normalizedBlowUp I hI with hπ
  have hlift : ∀ (g : T ⟶ Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp I) hI),
      g ≫ π = h → ∃ a : (h ⁻¹ᵁ U).toScheme ⟶ (π ⁻¹ᵁ U).toScheme,
        a ≫ (π ⁻¹ᵁ U).ι = (h ⁻¹ᵁ U).ι ≫ g := by
    intro g hg
    refine ⟨IsOpenImmersion.lift (π ⁻¹ᵁ U).ι ((h ⁻¹ᵁ U).ι ≫ g) ?_, IsOpenImmersion.lift_fac _ _ _⟩
    rintro _ ⟨x, rfl⟩
    have hx : h x.1 ∈ U := x.2
    simp only [Scheme.Opens.range_ι]
    show π (g x.1) ∈ U
    rw [← Scheme.Hom.comp_apply, hg]
    exact hx
  obtain ⟨a₁, ha₁⟩ := hlift h₁ e₁
  obtain ⟨a₂, ha₂⟩ := hlift h₂ e₂
  have key : a₁ ≫ (π ∣_ U) = a₂ ≫ (π ∣_ U) := by
    rw [← cancel_mono U.ι]
    simp only [Category.assoc, morphismRestrict_ι]
    rw [reassoc_of% ha₁, reassoc_of% ha₂, e₁, e₂]
  have ha : a₁ = a₂ := (cancel_mono (π ∣_ U)).1 key
  haveI : IsDominant (h ⁻¹ᵁ U).ι := Opens.isDominant_ι hdense
  refine ext_of_isDominant_of_isSeparated π (by rw [e₁, e₂]) (h ⁻¹ᵁ U).ι ?_
  rw [← ha₁, ← ha₂, ha]

end MMP

end
