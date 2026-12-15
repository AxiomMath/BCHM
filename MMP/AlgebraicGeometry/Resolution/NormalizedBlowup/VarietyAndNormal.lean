module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.Defs
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.NormalVariety

/-!
# Normalized blow-ups of varieties are normal varieties

Let `X` be a variety over a field `k` and `I ⊆ 𝒪_X` a non-zero ideal sheaf. The normalized
blow-up `π_I : X_I ⟶ X` is the normalization of the blow-up `Bl_I X` followed by the blow-up
`Bl_I X ⟶ X`. Then `X_I`, with structure morphism `π_I ≫ f`, is a normal variety over `k`.

## Main results

* `isVariety_normalizedBlowUp_and_isNormal`: `X_I` is a variety over `k` and is normal.

## Implementation notes

Normality of `X` is not assumed: the statement holds for every variety `X`, since the normalization
of the integral finite-type `k`-scheme `Bl_I X` is integral, normal and finite over `Bl_I X`. Ideal
sheaves are `Scheme.IdealSheafData`, and "non-zero" is `I ≠ ⊥`. A variety is locally noetherian, so
every ideal sheaf on it is coherent. The normalization of `Bl_I X` needs every quasi-compact open
of `Bl_I X` to have finitely many irreducible components; this holds since `Bl_I X` is noetherian,
and it is taken as the argument `hI` of `normalizedBlowUp`.

## References

* [Stacks Project, Tag 035E](https://stacks.math.columbia.edu/tag/035E)
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP

/-- **The normalized blow-up of a variety is a normal variety.** Let `X` be a variety over `k`
with structure morphism `f` and `I ≠ ⊥` an ideal sheaf on `X`. Then the domain `X_I` of the
normalized blow-up `π_I = normalizedBlowUp I hI`, with structure morphism `π_I ≫ f`, is a variety
over `k`, and `X_I` is normal. -/
@[mmp "lem_tsr_ak_normalized_blowup_basic"]
public theorem isVariety_normalizedBlowUp_and_isNormal
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsVariety k f]
    (I : X.IdealSheafData) (hI0 : I ≠ ⊥)
    (hI : ∀ U : (blowUp I).Opens, IsCompact (U : Set (blowUp I)) →
      (irreducibleComponents U).Finite) :
    IsVariety k (normalizedBlowUp I hI ≫ f) ∧
      IsNormal (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp I) hI) := by
  obtain ⟨h1, h2⟩ := isNormalVariety_normalizedBlowUp f ‹_› I hI0 hI
  exact ⟨h1, h2⟩

end MMP

end
