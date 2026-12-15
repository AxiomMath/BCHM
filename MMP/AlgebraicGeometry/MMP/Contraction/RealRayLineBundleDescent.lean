module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.MMP.Abundance.FiniteRepresentationGeneration
public import MMP.AlgebraicGeometry.MMP.Contraction.RelativeLineBundleDescent
public import MMP.AlgebraicGeometry.MMP.ConeTheorem.NegativeRayRationalVertex
public import MMP.AlgebraicGeometry.MMP.ConeTheorem.DltNegativeFace

/-!
# Descent of line bundles along the contraction of a negative extremal ray

Let `π : X ⟶ U` be a morphism of projective varieties over an algebraically closed field of
characteristic zero, with `X` normal and canonical divisor `K_X`. Let `Δ` be an `ℝ`-divisor on `X`
such that `(X, Δ)` is a log canonical pair, and suppose that `(X, Δ₀)` is a Kawamata log terminal
pair for some `ℝ`-divisor `Δ₀` on `X`. Let `R` be a `(K_X + Δ)`-negative extremal ray of the
relative closed cone of curves `NE̅(X/U)`, and let a scheme `Z` with morphisms `ψ : X ⟶ Z` and
`g : Z ⟶ U` be a contraction of `R` over `U`. Then every invertible sheaf `L` on `X` of degree
zero on every curve `C` with `π(C)` a point and `[C] ∈ R` is isomorphic to the pullback `ψ^* L_Z`
of an invertible sheaf `L_Z` on `Z`.

## Main results

* `Flips.IsLogCanonical.exists_isInvertible_iso_pullback_of_isRelativeContractionOfFace`: an
  invertible sheaf of degree zero on the curves of a `(K_X + Δ)`-negative extremal ray `R` is the
  pullback of an invertible sheaf along the contraction of `R`.

## Implementation notes

The `ℝ`-divisor `K_X + Δ` pairs with the space `N₁(X/U)` of relative numerical curve classes
through a presentation `K_X + Δ = ∑ⱼ rⱼ Lⱼ` with `rⱼ ∈ ℝ` and Cartier divisors `Lⱼ`: the ray `R` is
`(K_X + Δ)`-negative when `∑ⱼ rⱼ (u · 𝒪_X(Lⱼ)) < 0` for every nonzero `u ∈ R`. The predicates
`Flips.IsLogCanonical` and `Flips.IsKawamataLogTerminal` take a canonical Weil divisor and the
dimension of `X` as arguments, and both pairs are stated with the same canonical divisor `K_X`. A
contraction over `U` is `Mori.IsRelativeContractionOfFace`, a line bundle is an invertible sheaf
of `𝒪_X`-modules, `ψ^*` is `AlgebraicGeometry.Scheme.Modules.pullback ψ`, and the degree `(L · C)`
of `L` on a curve `C` is `Mori.ProperCurve.degree`.

## References

* J. Kollár, S. Mori, *Birational geometry of algebraic varieties*, Cambridge Tracts in
  Mathematics 134, Cambridge University Press, 1998, Theorem 3.25(4)
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-- **Descent of line bundles along the contraction of a negative extremal ray.** Let
`π : X ⟶ U` be a morphism of projective varieties with `X` normal, and let `Δ`, `Δ₀` be
`ℝ`-divisors with `(X, Δ)` log canonical and `(X, Δ₀)` Kawamata log terminal, `R` a
`(K_X + Δ)`-negative extremal ray of `NE̅(X/U)` (for a Cartier presentation
`K_X + Δ = ∑ⱼ rⱼ Lⱼ`, `∑ⱼ rⱼ (u · 𝒪_X(Lⱼ)) < 0` for every nonzero `u ∈ R`), and let
`ψ : X ⟶ Z` and `g : Z ⟶ U` be a contraction of `R` over `U`. If `L` is an invertible sheaf on `X`
with `(L · C) = 0` for every curve `C` with `π(C)` a point and `[C] ∈ R`, then `L ≅ ψ^* L_Z` for
an invertible sheaf `L_Z` on `Z`. -/
@[mmp "thm_bfd_real_ray_line_bundle_descent"]
public theorem IsLogCanonical.exists_isInvertible_iso_pullback_of_isRelativeContractionOfFace
    {k : Type} [Field k] {X U : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] {sX : X ⟶ Spec (.of k)} [LocallyOfFiniteType sX] {sU : U ⟶ Spec (.of k)}
    {π : X ⟶ U} (hπ : IsProjectiveSetting k sX sU π)
    {n : ℕ} {K : Divisor X} {Δ Δ₀ : RDivisor X}
    (hΔ : IsLogCanonical sX n K Δ) (hΔ₀ : IsKawamataLogTerminal sX n K Δ₀)
    {R : Set (RelativeNumericalCurveClasses sX π)}
    (hR : IsExtremalRay ℝ
      (relativeClosedConeOfCurves sX π : Set (RelativeNumericalCurveClasses sX π)) R)
    (hneg : ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X) (hL : ∀ j, (L j).IsCartier),
      Divisor.toRDivisor K + Δ = ∑ j, r j • Divisor.toRDivisor (L j) ∧
        ∀ u ∈ R, u ≠ 0 →
          ∑ j, r j * (haveI := (hL j).isInvertibleModule_divisorialSheaf
            RelativeNumericalCurveClasses.degree sX π (L j).divisorialSheaf u) < 0)
    {Z : Scheme.{0}} {ψ : X ⟶ Z} {g : Z ⟶ U} (hψ : IsRelativeContractionOfFace π R ψ g)
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : ∀ (C : ProperCurve sX) (hC : C.IsContractedBy π), C.relativeClass π hC ∈ R →
      C.degree k L = 0) :
    ∃ LZ : Z.Modules, SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 LZ ∧
      Nonempty (L ≅ (Scheme.Modules.pullback ψ).obj LZ) := by
  haveI := hπ.charZero
  haveI : QuasiCompact sX := quasiCompact_of_compactSpace sX
  obtain ⟨Δ', hΔ'eff, -, hKΔ'q, hΔ'klt, hq, hRay, hRneg⟩ :=
    IsLogCanonical.exists_isKawamataLogTerminal_isNegativeRelativeExtremalRayOf π hΔ hΔ₀ hR hneg
  have hKcan : K.IsCanonicalDivisor sX n := hΔ₀.2.1
  have hklt : MMP.Mori.IsKltPair sX n K Δ' :=
    (MMP.Fourfold.isKawamataLogTerminal_iff_isKltPair sX n K Δ' hΔ₀.1.isNormalVariety hKcan
      hΔ'klt.1.isBoundary hKΔ'q).1 hΔ'klt
  have hΔ'0 : 0 ≤ Δ' := DivisorWithCoeffs.isEffective_iff_nonneg.1 hΔ'eff
  have hF : IsNegativeExtremalFace ℝ
      (relativeClosedConeOfCurves sX π : Set (RelativeNumericalCurveClasses sX π))
      ((MMP.Fourfold.QDivisor.curveForm sX (Divisor.toQDivisor K + Δ') hklt.1.2.2).comp
        (relativeToAbsolute sX π)) R := by
    refine ⟨hRay.1, hRay.1.2.2.1, fun z hz hz0 => ?_⟩
    have := hRneg z hz hz0
    rwa [MMP.Mori.QDivisor.relativeCurveForm_eq_comp] at this
  exact MMP.Mori.exists_isInvertible_iso_pullback_of_isRelativeContractionOfFace
    hπ hklt hΔ'0 hF hψ L hL

end MMP.Flips
