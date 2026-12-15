module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Divisor.Canonical.Compatible
public import MMP.AlgebraicGeometry.Curves.PluricanonicalSectionsSeparatePoints
public import MMP.AlgebraicGeometry.Intersection.QCartierCurveProjection
public import MMP.AlgebraicGeometry.Resolution.SNCWeight.Subtraction

/-!
# Crepant coefficients of a klt pair

The crepant boundary of a Kawamata log terminal (klt) pair on a proper birational model has all
its coefficients smaller than `1`.

Let `(X, Δ)` be a klt pair over a perfect field with canonical divisor `K_X`, let `f : Y ⟶ X` be a
proper birational morphism from a normal variety, and let `K_Y` be a canonical divisor of `Y` whose
push-forward `f_* K_Y` is `K_X`. If `Γ` is an `ℝ`-divisor on `Y` such that `K_Y + Γ` is the
pull-back `f^*(K_X + Δ)`, then every coefficient of `Γ` is smaller than `1`: the coefficient of `Γ`
along a prime divisor `E` of `Y` is `1` minus the log discrepancy of `(X, Δ)` at the divisorial
valuation of `E`, and this log discrepancy is positive since `(X, Δ)` is klt.

## Main results

* `Flips.IsKawamataLogTerminal.coeff_lt_one_of_isRCartierPullback`: the coefficients of the
  crepant boundary of a klt pair are `< 1`.

## Implementation notes

The pull-back `f^*(K_X + Δ)` is `Flips.IsRCartierPullback`, and `f_*` is the birational transform
`Mori.RationalMap.transformDivisor` of `f` regarded as a rational map. The base field is assumed
perfect, so that canonical divisors are unique up to linear equivalence.

## References

* [J. Kollár et al., *Flips and abundance for algebraic threefolds*][KollarFlips], 2.13.5
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-- **Crepant coefficients of a klt pair are smaller than one.** Let `(X, Δ)` be a klt pair with
canonical divisor `K` over a perfect field, `f : Y ⟶ X` a proper birational morphism from a normal
variety, `K_Y` a canonical divisor of `Y` with `f_* K_Y = K`, and `Γ` an `ℝ`-divisor on `Y` with
`K_Y + Γ = f^*(K + Δ)`. Then every coefficient of `Γ` is `< 1`. -/
@[mmp "lem_bfd_klt_crepant_coefficients"]
public theorem IsKawamataLogTerminal.coeff_lt_one_of_isRCartierPullback {k : Type u} [Field k]
    [PerfectField k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] {n : ℕ}
    {K : Divisor X} {Δ : RDivisor X} (hklt : IsKawamataLogTerminal sX n K Δ)
    {Y : Scheme.{u}} [IsLocallyNoetherian Y] [IsNormal Y] (f : Y ⟶ X) [IsProper f]
    (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f) {K_Y : Divisor Y}
    (hKY : K_Y.IsCanonicalDivisor (f ≫ sX) n)
    (hpush : RationalMap.transformDivisor (X := Y) f.toRationalMap K_Y = K) {Γ : RDivisor Y}
    (hΓ : IsRCartierPullback f (Divisor.toRDivisor K + Δ) (Divisor.toRDivisor K_Y + Γ))
    (E : Mori.PrimeDivisor Y) :
    Γ.coeff E < 1 := by
  obtain ⟨hlog, hK, hKΔ, hall⟩ := hklt
  have hX := hlog.isNormalVariety
  haveI : IsIntegral Y := hY.1.toIsIntegral
  haveI : LocallyOfFiniteType (f ≫ sX) := hY.1.toLocallyOfFiniteType
  haveI : IsDominant f := hf.isDominant
  haveI : CompactSpace Y := by
    haveI := hY.1.toQuasiCompact
    exact QuasiCompact.compactSpace_of_compactSpace (f ≫ sX)
  obtain ⟨ω, hω0, hωK, hωKY⟩ :=
    MMP.Positivity.exists_divisorOfForm_eq_of_transformDivisor_eq hX hY hf hK hKY hpush
  subst hωK hωKY
  have hσ0 := MMP.Fourfold.SNCWeight.SNCModel.pullbackRationalPluriForms_ne_zero' f
    hf.functionFieldMap_bijective
    (toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX) hK.topologicalKrullDim_eq) hω0
  have hKDY : IsCartierCombination
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f ω)) + Γ) := by
    obtain ⟨m', r', L', L'', hLc, -, hpb, heq⟩ := hΓ
    refine ⟨m', r', L'', fun j => (hpb j).2.isCartier (hLc j), ?_⟩
    rw [heq]
    simp only [toRDivisor_eq_mapCoeffs]
  let ER : ProperDivisorOver k (f ≫ sX) :=
    ⟨DivisorOver.ofPrimeDivisor k hY E, (inferInstance : IsProper (𝟙 Y))⟩
  have hER : ER.valuation = E.divisorialValuation := Valuation.ext fun φ => by
    change E.divisorialValuation (functionFieldMap (𝟙 Y) φ) = _
    rw [functionFieldMap_id_apply]
  have h1 := isDiscrepancy_divisorialValuation hY _ hσ0 hKY hKDY E
  rw [← hER] at h1
  have h2 := (isDiscrepancy_comap_functionFieldMap_iff hX hω0 hK hKΔ f hY hf hΓ hKY ER _).mpr h1
  have h3 : IsLogDiscrepancy sX n (divisorOfForm ω) Δ
      (ER.valuation.comap (functionFieldMap f)) (1 + -Γ.coeff E) := ⟨_, h2, rfl⟩
  have h4 := hall _ h2.2.2.1 _ h3
  linarith

end MMP.Flips
