module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyDefs
public import MMP.AlgebraicGeometry.Divisor.Canonical.Compatible
public import MMP.AlgebraicGeometry.Curves.PluricanonicalSectionsSeparatePoints

/-!
# Discrepancies are unchanged under crepant pull-back

Let `f : Y ⟶ X` be a proper birational morphism of normal varieties, `Θ` an `ℝ`-divisor on `X`,
`K_X` a canonical divisor of `X` and `K_Y` a canonical divisor of `Y` with `f_* K_Y = K_X`, and let
`Γ` be the crepant pull-back of `Θ`, the `ℝ`-divisor on `Y` with `K_Y + Γ = f^*(K_X + Θ)`. For a
divisor `F` of `k(Y) = k(X)` with nonempty centre on `Y` (hence on `X`), the discrepancies agree:
`a(F, X, Θ) = a(F, Y, Γ)`.

Writing `K_X = div_X(ω)` for a rational top form `ω`, the canonical divisor `div_Y(f^*ω)` of `Y`
also pushes forward to `K_X`, so `K_Y - div_Y(f^*ω) = div_Y(φ)` with `div_X(φ) = 0`. Then `φ` is a
unit on the normal variety `X` and `K_Y = div_Y(f^*ω)`, so `a(F, X, Θ) = a(F, Y, Γ)` is the
invariance of discrepancies under crepant pull-back,
`Flips.isDiscrepancy_comap_functionFieldMap_iff`.

## Main results

* `BCHM.isDiscrepancy_comap_functionFieldMap_iff_of_transformDivisor_eq`:
  `a(F, X, Θ) = a(F, Y, Γ)` for the crepant pull-back `Γ` of `Θ`.

## Implementation notes

The discrepancy is the predicate `Flips.IsDiscrepancy` on its value, so the equality
`a(F, X, Θ) = a(F, Y, Γ)` is an equivalence of these predicates for every real `a`. The divisor
`F` is a valuation of `k(Y)`; as a valuation of `k(X)` it is its pull-back along the isomorphism
`f^* : k(X) ≅ k(Y)`. Its nonempty centre on `X` follows from that on `Y`, by composing a divisor
over `Y` with `f`.

The pull-back `f^*(K_X + Θ)` is the relation `Flips.IsRCartierPullback`, which records that
`K_X + Θ` is `ℝ`-Cartier; the push-forward `f_* K_Y` is the birational transform
`Mori.RationalMap.transformDivisor` along `f`. In [BCHM], §3, `(X, Θ)` is a log pair
(`BCHM.IsLogPair`); only the normality of the variety `X` is used, not the effectivity of `Θ`, so
here `X` is a normal variety and `Θ` an arbitrary `ℝ`-divisor. That `Y` is a normal variety follows
from the instances on `Y` and the properness of `f`. The base field is any perfect field, rather
than `ℂ` as in [BCHM].

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3
-/

open CategoryTheory AlgebraicGeometry
open scoped WithZero

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- **Discrepancies are unchanged under crepant pull-back.** Let `f : Y ⟶ X` be a proper
birational morphism of normal varieties over a perfect field `k`, `Θ` an `ℝ`-divisor on `X`, `K_X`
a canonical divisor of `X` and `K_Y` a canonical divisor of `Y` with `f_* K_Y = K_X`, and let `Γ`
be the crepant pull-back of `Θ`: `K_Y + Γ = f^*(K_X + Θ)`. If `F` is a divisor of `k(Y)` with
nonempty centre on `Y`, then `a` is the discrepancy `a(F, X, Θ)` (with `F` a divisor of `k(X)`
through `f^*`) if and only if it is the discrepancy `a(F, Y, Γ)`. -/
@[mmp "lem_bcv_divisor_lifts"]
public theorem isDiscrepancy_comap_functionFieldMap_iff_of_transformDivisor_eq
    {k : Type u} [Field k] [PerfectField k] {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    (f : Y ⟶ X) [IsProper f] [LocallyOfFiniteType (f ≫ sX)] (hf : IsBirationalMorphism f)
    (hX : IsNormalVariety k sX) {n : ℕ} {KX : Divisor X} {KY : Divisor Y}
    (hKX : KX.IsCanonicalDivisor sX n) (hKY : KY.IsCanonicalDivisor (f ≫ sX) n)
    (hKYX : Mori.RationalMap.transformDivisor f.toRationalMap KY = KX)
    {Θ : RDivisor X} {Γ : RDivisor Y}
    (hΓ : IsRCartierPullback f (Divisor.toRDivisor KX + Θ) (Divisor.toRDivisor KY + Γ))
    {F : Valuation Y.functionField ℤᵐ⁰} (hF : HasNonemptyCenter k (f ≫ sX) F) (a : ℝ) :
    haveI : IsDominant f := hf.isDominant
    IsDiscrepancy sX n KX Θ (F.comap (functionFieldMap f)) a ↔
      IsDiscrepancy (f ≫ sX) n KY Γ F a := by
  haveI : IsDominant f := hf.isDominant
  haveI := hX.1.toIsSeparated
  haveI := hX.1.toQuasiCompact
  have hY : IsNormalVariety k (f ≫ sX) := by
    obtain ⟨-, h1, h2, h3⟩ := (MMP.Mori.isVariety_iff k sX).mp hX.1
    exact ⟨(MMP.Mori.isVariety_iff k (f ≫ sX)).mpr
      ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩, inferInstance⟩
  obtain ⟨ω, hω0, hωX, hωY⟩ :=
    MMP.Positivity.exists_divisorOfForm_eq_of_transformDivisor_eq hX hY hf hKX hKY hKYX
  obtain ⟨E, hE⟩ := hF.2
  subst hE
  subst hωX hωY
  obtain ⟨m, r, L, L', hLc, hsumX, hpb, hsumY⟩ := hΓ
  have hKD : IsCartierCombination (Divisor.toRDivisor (divisorOfForm ω) + Θ) :=
    ⟨m, r, L, hLc, by rw [hsumX]; simp [toRDivisor_eq_mapCoeffs]⟩
  exact isDiscrepancy_comap_functionFieldMap_iff hX hω0 hKX hKD f hY hf
    ⟨m, r, L, L', hLc, hsumX, hpb, hsumY⟩ hKY E a

end MMP.BCHM
