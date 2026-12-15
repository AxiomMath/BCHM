module

public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyCanonicalChoice
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackAffine
public import Mathlib.Tactic.Linter.DeprecatedModule

/-!
# Pull-backs of affine families of `ℝ`-divisors and canonical pull-backs (deprecated module)

The lemmas formerly here are library results, in more general form, in the modules this one
re-exports:

* for a proper birational morphism `f : Y ⟶ X` of normal varieties, `div_Y(f^*ω)` is a canonical
  divisor of `Y` with `f_* div_Y(f^*ω) = div_X(ω)`,
  `MMP.Mori.isCanonicalDivisor_and_transformDivisor_divisorOfForm_pullback`;
* if `G₀` and `gᵢ` are pull-backs of `D₀` and `dᵢ`, then `G₀ + ∑ᵢ xᵢ gᵢ` is a pull-back of
  `D₀ + ∑ᵢ xᵢ dᵢ`, `MMP.Flips.IsRCartierPullback.add_smul` and
  `MMP.Flips.IsRCartierPullback.add_sum_smul`;
* a property holding near a point holds at a point of any dense range,
  `DenseRange.exists_of_eventually_nhds`, applied to
  `DenseRange.piMap fun _ => Rat.denseRange_cast` for a rational point of `ℝ^ι`;
* the coefficients of `∑ᵢ cᵢ Pᵢ`, `Finsupp.univ_sum_single_apply_of_injective` and
  `Finsupp.univ_sum_single_apply_of_forall_ne`;
* the `ℚ`-divisor `c P` regarded as an `ℝ`-divisor is `(c : ℝ) P`,
  `MMP.Mori.QDivisor.toRDivisor_single`, so that `∑ᵢ cᵢ Pᵢ` is handled by `map_sum`.
-/

deprecated_module "Import `MMP.AlgebraicGeometry.Singularities.LogDiscrepancyCanonicalChoice` or \
  `MMP.AlgebraicGeometry.Singularities.RCartierPullbackAffine` instead."
  (since := "2026-11-28")
