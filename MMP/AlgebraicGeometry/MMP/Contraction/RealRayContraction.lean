module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.MMP.Contraction.RelativeContraction
public import MMP.AlgebraicGeometry.MMP.Abundance.FiniteRepresentationGeneration
public import MMP.AlgebraicGeometry.MMP.ConeTheorem.NegativeRayRationalVertex

/-!
# Contraction of a negative extremal ray for real boundaries

Let `π : X ⟶ U` be a morphism of projective varieties over an algebraically closed field of
characteristic zero, with `X` normal. Let `(X, Δ)` be a log canonical pair and `(X, Δ₀)` a
Kawamata log terminal pair, with real boundaries. Then every `(K_X + Δ)`-negative extremal ray
`R` of the relative closed cone of curves `NE̅(X/U)` has a contraction over `U`: morphisms
`ψ : X ⟶ Z` and `g : Z ⟶ U` with `g` projective, `ψ ≫ g = π` and `ψ_* 𝒪_X = 𝒪_Z`, such that a
curve contracted by `π` is contracted by `ψ` exactly when its class lies in `R`.

## Main results

* `IsLogCanonical.exists_isRelativeContractionOfFace_of_isExtremalRay`: a `(K_X + Δ)`-negative
  extremal ray of `NE̅(X/U)` of a log canonical pair with real boundary admits a contraction
  over `U`.

## Implementation notes

The intersection number `(K_X + Δ) · u` of the `ℝ`-Cartier divisor `K_X + Δ` with a class
`u ∈ N₁(X/U)` is computed from a presentation `K_X + Δ = ∑ⱼ rⱼ Lⱼ` by Cartier divisors `Lⱼ`, as
`∑ⱼ rⱼ deg_u 𝒪_X(Lⱼ)`. That `K_X + Δ` is negative on `R` is stated as the existence of one such
presentation on which this number is negative at every nonzero class of `R`. Both pairs
`(X, Δ)` and `(X, Δ₀)` are stated with one canonical divisor `K` of `X` and one dimension `n` of
`X`. The schemes live in universe `0`.
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-- **Contraction of a negative extremal ray, real boundaries.** Let `π : X ⟶ U` be a morphism
of projective varieties over an algebraically closed field of characteristic zero, `(X, Δ)` log
canonical and `(X, Δ₀)` Kawamata log terminal (with the same canonical divisor `K`), and let `R`
be an extremal ray of `NE̅(X/U)` on which `K + Δ` is negative: for a presentation
`K + Δ = ∑ⱼ rⱼ Lⱼ` by Cartier divisors, `∑ⱼ rⱼ deg_u 𝒪_X(Lⱼ) < 0` for every `0 ≠ u ∈ R`. Then
`R` has a contraction `(ψ, g)` over `U`, with `ψ : X ⟶ Z` and `g : Z ⟶ U`. -/
@[mmp "thm_bfd_real_ray_contraction"]
public theorem IsLogCanonical.exists_isRelativeContractionOfFace_of_isExtremalRay
    {k : Type} [Field k] {X U : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] {π : X ⟶ U} (hπ : IsProjectiveSetting k sX sU π)
    {n : ℕ} {K : Divisor X} {Δ Δ₀ : RDivisor X}
    (hΔ : IsLogCanonical sX n K Δ) (hΔ₀ : IsKawamataLogTerminal sX n K Δ₀)
    {R : Set (RelativeNumericalCurveClasses sX π)}
    (hR : IsExtremalRay ℝ
      (relativeClosedConeOfCurves sX π : Set (RelativeNumericalCurveClasses sX π)) R)
    (hneg : ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X) (hL : ∀ j, (L j).IsCartier),
      Divisor.toRDivisor K + Δ = ∑ j, r j • Divisor.toRDivisor (L j) ∧
        ∀ u ∈ R, u ≠ 0 →
          ∑ j, r j * (haveI := (hL j).isInvertibleModule_divisorialSheaf
            RelativeNumericalCurveClasses.degree sX π (L j).divisorialSheaf u) < 0) :
    ∃ (Z : Scheme.{0}) (ψ : X ⟶ Z) (g : Z ⟶ U), IsRelativeContractionOfFace π R ψ g := by
  haveI := hπ.charZero
  haveI : QuasiCompact sX := quasiCompact_of_compactSpace sX
  obtain ⟨Δ', hΔ'eff, -, hKΔ', hkltΔ', hnegR⟩ :=
    hΔ.exists_isKawamataLogTerminal_isNegativeRelativeExtremalRayOf π hΔ₀ hR hneg
  obtain ⟨hcart, hRray, hnegform⟩ := hnegR
  have hklt : IsKltPair sX n K Δ' :=
    (MMP.Fourfold.isKawamataLogTerminal_iff_isKltPair sX n K Δ' hΔ₀.1.1 hΔ₀.2.1
      hkltΔ'.1.isBoundary hKΔ').mp hkltΔ'
  refine exists_isRelativeContractionOfFace_of_isNegativeExtremalFace hπ hklt hΔ'eff ?_
  obtain ⟨hface, v, hv0, hRv⟩ := hRray
  refine ⟨hface, hface.2.2.1, fun z hz hz0 => ?_⟩
  have := hnegform z hz hz0
  have heq : ∀ u : RelativeNumericalCurveClasses sX π,
      MMP.Fourfold.QDivisor.relativeCurveForm sX π (Divisor.toQDivisor K + Δ') hcart u =
        (MMP.Fourfold.QDivisor.curveForm sX (Divisor.toQDivisor K + Δ') hcart)
          (relativeToAbsolute sX π u) := by
    intro u
    obtain ⟨Z, rfl⟩ := relativeNumericalClass_surjective sX π u
    simp only [MMP.Fourfold.QDivisor.relativeCurveForm, MMP.Fourfold.QDivisor.curveForm,
      Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply]
    rfl
  rw [LinearMap.comp_apply, ← heq]
  exact this

end MMP.Flips
