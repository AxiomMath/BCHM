module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Discriminant.Defs
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.CrepantInvariance

/-!
# Crepant birational invariance of the discriminant

Let `f₁ : X₁ ⟶ Y` be a proper surjective morphism of normal varieties over a field `k`,
`p : X₂ ⟶ X₁` a proper birational morphism from a normal variety and `f₂ = p ≫ f₁`. Let
`K_{X₁} = div(Ω)` for a nonzero rational top form `Ω` on `X₁`, `B₁` an `ℝ`-divisor on `X₁` with
`K_{X₁} + B₁` `ℝ`-Cartier, and `B₂` the crepant pull-back
`B₂ = p^*(K_{X₁} + B₁) - div(p^*Ω)`. Then the discriminants of `f₁ : (X₁, B₁) → Y` and
`f₂ : (X₂, B₂) → Y` coincide: for every prime divisor `P` of `Y` the sets of reals `t` for which
the pair is sub-lc over a neighbourhood of `P` after adding `t` times a pull-back of `P` agree
(`lcThresholdSet_comp_eq_of_isRCartierPullback`), hence so do the log canonical thresholds over
`P` (`lcThresholdOver`) and the coefficients of `discriminant`, which are one minus these
thresholds.

## Main results

* `discriminant_comp_eq_of_isRCartierPullback`: the discriminants of `(X₁, B₁)` and of its
  crepant pull-back `(X₂, B₂)` coincide.

## Implementation notes

* The crepant pull-back is the `ℝ`-Cartier pull-back relation
  `div(p^*Ω) + B₂ = p^*(div(Ω) + B₁)` (`IsRCartierPullback`); it contains a presentation of
  `div(Ω) + B₁` by Cartier divisors, so `ℝ`-Cartierness of `K_{X₁} + B₁` is not a separate
  hypothesis.
* `X₂` is a `k`-scheme through the composite of `p` with the structure morphism of `X₁`, and its
  canonical divisor is `div(p^*Ω)`, the divisor of the pull-back `pullbackRationalPluriForms`
  of `Ω`.
* Fujino and Mori work over `ℂ`; here `k` is any perfect field.

## References

* [O. Fujino, S. Mori, *A canonical bundle formula*][FujinoMori2000], §4
* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-- **Crepant birational invariance of the discriminant.** Let `f₁ : X₁ ⟶ Y` be a proper
surjective morphism of normal varieties, `p : X₂ ⟶ X₁` a proper birational morphism from a normal
variety, `Ω ≠ 0` a rational top form on `X₁` with `K_{X₁} = div(Ω)` canonical of dimension `n`, and
`B₂` the crepant pull-back of `B₁`, i.e. `div(p^*Ω) + B₂ = p^*(div(Ω) + B₁)`. Then the
discriminant of `f₁ : (X₁, B₁) → Y` equals that of `p ≫ f₁ : (X₂, B₂) → Y`. -/
@[mmp "lem_cbf_discriminant_crepant"]
public theorem discriminant_comp_eq_of_isRCartierPullback {k : Type u} [Field k] [PerfectField k]
    {X₁ : Scheme.{u}} {sX₁ : X₁ ⟶ Spec (.of k)} [IsIntegral X₁] [IsLocallyNoetherian X₁]
    [IsNormal X₁] [CompactSpace X₁] [LocallyOfFiniteType sX₁] (hX₁ : IsNormalVariety k sX₁)
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (f₁ : X₁ ⟶ Y) [IsProper f₁] [Surjective f₁]
    {X₂ : Scheme.{u}} [IsIntegral X₂] [IsLocallyNoetherian X₂] [IsNormal X₂]
    (p : X₂ ⟶ X₁) [IsProper p] (hp : IsBirationalMorphism p)
    (hX₂ : IsNormalVariety k (p ≫ sX₁))
    {n : ℕ} (Ω : RationalPluriForms sX₁ n 1) (hΩ : Ω ≠ 0)
    (hK : (divisorOfForm Ω).IsCanonicalDivisor sX₁ n)
    (B₁ : RDivisor X₁) (B₂ : RDivisor X₂) :
    haveI : IsDominant p := hp.isDominant
    haveI : CompactSpace X₂ := QuasiCompact.compactSpace_of_compactSpace p
    IsRCartierPullback p (Divisor.toRDivisor (divisorOfForm Ω) + B₁)
        (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX₁ p Ω)) + B₂) →
      discriminant (p ≫ sX₁) (p ≫ f₁) n
          (divisorOfForm (pullbackRationalPluriForms sX₁ p Ω)) B₂ =
        discriminant sX₁ f₁ n (divisorOfForm Ω) B₁ := by
  haveI : IsDominant p := hp.isDominant
  haveI : CompactSpace X₂ := QuasiCompact.compactSpace_of_compactSpace p
  intro hB
  funext P
  have h := lcThresholdSet_comp_eq_of_isRCartierPullback hX₁ f₁ p hp hX₂ Ω hΩ hK B₁ B₂ hB P
  simp only [discriminant, lcThresholdOver]
  rw [h]

end MMP.Flips
