module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.Defs
public import MMP.AlgebraicGeometry.Divisor.Basic
public import MMP.AlgebraicGeometry.Resolution.Blowup.VarietyNonzeroIdeal
public import MMP.AlgebraicGeometry.Morphisms.Birational.NormalizationFinite
public import MMP.AlgebraicGeometry.Variety.SmoothEmbedding
public import MMP.Analysis.Convex.RationalCone.Defs

/-!
# Normalized blow-ups of varieties are normal varieties

Let `X` be a variety over a field `k` and `I ⊆ 𝒪_X` a nonzero ideal sheaf. The blow-up
`Bl_I X` is again a variety over `k`, and its normalization `X_I` is a normal variety over `k`,
with structure morphism `π_I ≫ f`, where `π_I : X_I ⟶ X` is the normalized blow-up and
`f : X ⟶ Spec k` the structure morphism of `X`.

## Main results

* `isNormalVariety_normalizedBlowUp`: `X_I` is a normal variety over `k`.

## Implementation notes

The ideal sheaf is an `AlgebraicGeometry.Scheme.IdealSheafData`, which is quasi-coherent; on the
Noetherian scheme `X` it is coherent, so coherence is not assumed separately. The normalization of
`Bl_I X` is only defined given that every quasi-compact open of `Bl_I X` has finitely many
irreducible components; this is the argument `hI` of `normalizedBlowUp`, which holds here because
`Bl_I X` is Noetherian. The hypothesis `I ≠ ⊥` is needed: the blow-up along the zero ideal is
empty, hence not integral. The base `k` is an arbitrary field: finitely generated algebras over a
field are Nagata rings.

## References

* [Stacks Project, Tag 035E](https://stacks.math.columbia.edu/tag/035E)
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP

/-- **Normalized blow-ups of varieties are normal varieties.** For a variety `f : X ⟶ Spec k`
and a nonzero ideal sheaf `I` on `X`, the source `X_I` of the normalized blow-up
`π_I : X_I ⟶ X` is a normal variety over `k`, with structure morphism `π_I ≫ f`. -/
@[mmp "lem_tsr_blow_projective"]
public theorem isNormalVariety_normalizedBlowUp {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (hX : IsVariety k f) (I : X.IdealSheafData) (hI₀ : I ≠ ⊥)
    (hI : ∀ U : (blowUp I).Opens, IsCompact (U : Set (blowUp I)) →
      (irreducibleComponents U).Finite) :
    Mori.IsNormalVariety k (normalizedBlowUp I hI ≫ f) := by
  obtain ⟨hV, -, -, -⟩ :=
    isVariety_blowUp_and_isGrothendieckProjective_blowUpToBase f hX I hI₀
  have : LocallyOfFiniteType (blowUpToBase I ≫ f) := hV.toLocallyOfFiniteType
  haveI : IsVariety k (blowUpToBase I ≫ f) := hV
  have h1 : IsVariety k (normalizationOverField k (blowUpToBase I ≫ f) ≫ blowUpToBase I ≫ f) :=
    isVariety_normalizationOverField k (blowUpToBase I ≫ f)
  have h2 : IsNormal (normalizationSchemeOverField k (blowUpToBase I ≫ f)) :=
    Scheme.isNormal_normalizationScheme _ hI
  exact ⟨h1, h2⟩

end MMP

end
