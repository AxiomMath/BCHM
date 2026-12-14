module
public import MMP.AlgebraicGeometry.MMP.Contraction.CurveFactorization

/-!
# A contraction is determined by the curves it contracts

Let `f₁ : Y ⟶ Z₁` and `f₂ : Y ⟶ Z₂` be contractions of a projective variety `Y` over a field
`k`. If a proper curve of `Y` is contracted by `f₁` if and only if it is contracted by `f₂`, then
`f₂ = f₁ ≫ η.hom` for an isomorphism `η : Z₁ ≅ Z₂`.

## Main results

* `Flips.IsContraction.exists_iso_comp_eq_of_isContractedBy_iff`: if a proper curve of a
  projective variety `Y` is contracted by a contraction `f₁` of `Y` if and only if it is contracted
  by a contraction `f₂` of `Y`, then `f₁` and `f₂` differ by an isomorphism of their targets.

## Implementation notes

Proper curves on a variety are `Mori.ProperCurve`s, and `Mori.ProperCurve.IsContractedBy` expresses
that a morphism maps such a curve to a point.

## References

* [C. Birkar, P. Cascini, C. D. Hacon, J. McKernan, *Existence of minimal models for varieties
  of log general type*][BCHM], §3.7
-/

namespace MMP.Flips

open CategoryTheory AlgebraicGeometry MMP.Mori

universe u

/-- **A contraction is determined by the curves it contracts.** Let `Y`, `Z₁`, `Z₂` be projective
`k`-varieties and `f₁ : Y ⟶ Z₁`, `f₂ : Y ⟶ Z₂` contractions. If a proper curve of `Y` is
contracted by `f₁` if and only if it is contracted by `f₂`, then there is an isomorphism
`η : Z₁ ≅ Z₂` with `f₁ ≫ η.hom = f₂`. -/
@[mmp "lem_bcv_poly_same_curves_isomorphic"]
public theorem IsContraction.exists_iso_comp_eq_of_isContractedBy_iff {k : Type u} [Field k]
    {Y Z₁ Z₂ : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} {sZ₁ : Z₁ ⟶ Spec (.of k)}
    {sZ₂ : Z₂ ⟶ Spec (.of k)} (hY : Mori.IsProjectiveVariety k sY)
    (hZ₁ : Mori.IsProjectiveVariety k sZ₁) (hZ₂ : Mori.IsProjectiveVariety k sZ₂)
    {f₁ : Y ⟶ Z₁} {f₂ : Y ⟶ Z₂} (hf₁ : IsContraction k sZ₁ sY f₁)
    (hf₂ : IsContraction k sZ₂ sY f₂)
    (hcurves : ∀ C : ProperCurve sY, C.IsContractedBy f₁ ↔ C.IsContractedBy f₂) :
    ∃ η : Z₁ ≅ Z₂, f₁ ≫ η.hom = f₂ := by
  have facts : ∀ {Z : Scheme.{u}} {sZ : Z ⟶ Spec (.of k)} {q : Y ⟶ Z},
      Mori.IsProjectiveVariety k sZ → IsContraction k sZ sY q →
      IsProjectiveMorphism q ∧ IsIso q.c ∧ Surjective q := by
    intro Z sZ q hZ hc
    haveI : IsSeparated sZ := hZ.toIsSeparated
    have hqp : IsProjectiveMorphism q :=
      IsProjectiveMorphism.of_comp q sZ (hc.comp_eq ▸ hY.isProjective)
    haveI : IsProper q := isProper_of_isProjectiveMorphism _ hqp
    haveI : ∀ V, IsIso (q.c.app V) := fun V => hc.isIso_app V.unop
    haveI : IsIso q.c := NatIso.isIso_of_isIso_app _
    exact ⟨hqp, inferInstance,
      VectorBundleCodimensionOne.surjective_of_isIso_cMap q inferInstance⟩
  obtain ⟨hq₁, hc₁, hs₁⟩ := facts hZ₁ hf₁
  obtain ⟨hq₂, hc₂, hs₂⟩ := facts hZ₂ hf₂
  haveI := hc₁
  haveI := hc₂
  haveI := hs₁
  haveI := hs₂
  obtain ⟨φ, hφ, -⟩ := MMP.Mori.existsUnique_comp_eq_of_isContractedBy hY hZ₁ hZ₂ hq₁
    hf₁.comp_eq hf₂.comp_eq fun C hC => (hcurves C).mp hC
  obtain ⟨ψ, hψ, -⟩ := MMP.Mori.existsUnique_comp_eq_of_isContractedBy hY hZ₂ hZ₁ hq₂
    hf₂.comp_eq hf₁.comp_eq fun C hC => (hcurves C).mpr hC
  have h1 : φ ≫ ψ = 𝟙 Z₁ :=
    (MMP.Mori.existsUnique_comp_eq_of_isContractedBy hY hZ₁ hZ₁ hq₁ hf₁.comp_eq hf₁.comp_eq
      fun C hC => hC).unique
      (by rw [← Category.assoc, hφ, hψ]) (Category.comp_id f₁)
  have h2 : ψ ≫ φ = 𝟙 Z₂ :=
    (MMP.Mori.existsUnique_comp_eq_of_isContractedBy hY hZ₂ hZ₂ hq₂ hf₂.comp_eq hf₂.comp_eq
      fun C hC => hC).unique
      (by rw [← Category.assoc, hψ, hφ]) (Category.comp_id f₂)
  exact ⟨⟨φ, ψ, h1, h2⟩, hφ⟩

end MMP.Flips
