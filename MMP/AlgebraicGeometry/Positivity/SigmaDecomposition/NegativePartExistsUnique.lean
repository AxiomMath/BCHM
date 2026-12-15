module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NegativePart
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrderFinite
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrderFinitelyMany

/-!
# Existence and uniqueness of the negative part `N_σ(D)`

For a smooth projective variety `X` over `ℂ` and a pseudo-effective `ℝ`-divisor `D` on `X`, there
is exactly one `ℝ`-divisor `N` on `X` with `N = N_σ(D)`. Uniqueness holds because an `ℝ`-divisor
is determined by its coefficients. For existence, every numerical order `σ_Γ(D)` is finite and
only finitely many numerical orders `σ_Γ(D)` are nonzero, so `N = ∑_Γ σ_Γ(D) Γ` is an `ℝ`-divisor.

## Main results

* `RDivisor.IsPseudoEffectiveOver.existsUnique_isSigmaNegativePart`: a pseudo-effective
  `ℝ`-divisor `D` has exactly one negative part `N_σ(D)`.

## Implementation notes

The negative part `N_σ(D)` is encoded by the predicate `RDivisor.IsSigmaNegativePart`, and
existence and uniqueness of `N_σ(D)` is the assertion that exactly one `ℝ`-divisor satisfies it.
Pseudo-effectivity is `RDivisor.IsPseudoEffectiveOver` along the structure morphism
`sX : X ⟶ Spec ℂ`, and it includes the projectivity of `sX`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §3.3][BCHM]
* [N. Nakayama, *Zariski-decomposition and abundance*][Nakayama2004], III.1
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RDivisor

/-- **Existence and uniqueness of `N_σ(D)`.** Let `X` be a smooth projective variety over `ℂ`
with structure morphism `sX` and `D` a pseudo-effective `ℝ`-divisor on `X`. Then there is exactly
one `ℝ`-divisor `N` on `X` with `N = N_σ(D)`. -/
@[mmp "lem_nak_n_sigma_exists"]
public theorem IsPseudoEffectiveOver.existsUnique_isSigmaNegativePart {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {D : RDivisor X} (hD : D.IsPseudoEffectiveOver sX) :
    ∃! N : RDivisor X, D.IsSigmaNegativePart sX N := by
  classical
  have hX : IsNormalVariety ℂ sX := ⟨inferInstance, inferInstance⟩
  have hfin := hD.finite_setOf_sigma_pos
  have hlt := fun Γ : PrimeDivisor X =>
    DivisorOver.sigma_ofPrimeDivisor_lt_top hX hD Γ
  let f : PrimeDivisor X → ℝ := fun Γ =>
    ((DivisorOver.ofPrimeDivisor ℂ hX Γ).sigma D).toReal
  have hsupp : f.support.Finite := by
    refine hfin.subset fun Γ hΓ => ?_
    have h : f Γ ≠ 0 := hΓ
    have h0 : (DivisorOver.ofPrimeDivisor ℂ hX Γ).sigma D ≠ 0 := by
      intro h0
      apply h
      simp [f, h0]
    exact pos_iff_ne_zero.mpr h0
  refine ⟨Finsupp.ofSupportFinite f hsupp, ⟨hD, ?_, ?_⟩, ?_⟩
  · intro Γ
    show 0 ≤ f Γ
    exact ENNReal.toReal_nonneg
  · intro Γ
    show ENNReal.ofReal (f Γ) = _
    exact ENNReal.ofReal_toReal (hlt Γ).ne
  · intro N hN
    have h0 : ∀ Γ, 0 ≤ N Γ := hN.nonneg
    ext Γ
    have h1 := hN.ofReal_coeff Γ
    have h2 : N.coeff Γ = N Γ := rfl
    rw [h2] at h1
    have h3 : N Γ = f Γ := by
      have := congrArg ENNReal.toReal h1
      rw [ENNReal.toReal_ofReal (h0 Γ)] at this
      exact this
    exact h3.trans (congrFun (Finsupp.ofSupportFinite_coe (f := f) (hf := hsupp)) Γ).symm

end MMP.Mori.RDivisor

end
