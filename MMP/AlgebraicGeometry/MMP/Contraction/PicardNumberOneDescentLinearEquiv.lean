module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalence
public import MMP.AlgebraicGeometry.MMP.Contraction.RealRayLineBundleDescent
public import MMP.AlgebraicGeometry.MMP.Contraction.PicardNumberOneDescent

/-!
# Divisors numerically trivial over the base of a contraction with `ρ(X/Z) = 1` are pull-backs

Let `f : X ⟶ Z` be a projective contraction of normal projective varieties with `ρ(X/Z) = 1`, let
`K` be a canonical divisor of `X`, let `(X, Δ₁)` be a log canonical pair with `-(K + Δ₁)`
`f`-ample, and let `(X, Δ₀)` be a Kawamata log terminal pair. Then every `ℝ`-Cartier divisor `N` on
`X` which is numerically trivial over `Z` is `ℝ`-linearly equivalent to the pull-back `f^*M` of an
`ℝ`-Cartier divisor `M` on `Z`.

## Main results

* `IsNumericallyTrivialOver.exists_isRCartierPullback_rLinearlyEquivalent`: a numerically
  `f`-trivial `ℝ`-Cartier divisor is `ℝ`-linearly equivalent to a pull-back `f^*M`.

## Implementation notes

The singularity conditions on `(X, Δ₁)` and `(X, Δ₀)` are stated for a dimension parameter `n : ℕ`
and one canonical divisor `K : Divisor X` shared by both pairs. A morphism of projective varieties
is `Mori.IsProjectiveSetting`, which includes that the base field is algebraically closed of
characteristic zero, rather than `ℂ` as in [BCHM]. The pull-back `f^*M` is an `ℝ`-divisor `G` with
`IsRCartierPullback f M G`; this carries a presentation of `M` by Cartier divisors, so `M` is
`ℝ`-Cartier.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-- **Numerically trivial divisors descend when `ρ = 1`.** Let `f : X ⟶ Z` be a contraction of
normal projective varieties with `ρ(X/Z) = 1`, let `(X, Δ₁)` be log canonical with `-(K + Δ₁)`
`f`-ample and `(X, Δ₀)` Kawamata log terminal, for a canonical divisor `K` of dimension `n`. If
`N` is a numerically `f`-trivial `ℝ`-Cartier divisor on `X`, then there is an `ℝ`-Cartier divisor
`M` on `Z` with `N ∼_ℝ f^*M`. -/
@[mmp "lem_bqp_rho_one_descent"]
public theorem IsNumericallyTrivialOver.exists_isRCartierPullback_rLinearlyEquivalent
    {k : Type} [Field k] {X Z : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {sZ : Z ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] [QuasiCompact sX] [IsLocallyNoetherian Z] [IsNormal Z]
    {f : X ⟶ Z} (hπ : IsProjectiveSetting k sX sZ f) (hZ : IsNormalVariety k sZ)
    (hf : IsContraction k sZ sX f) (hρ : relativePicardNumber sX f = 1)
    {n : ℕ} {K : Divisor X} {Δ₁ Δ₀ : RDivisor X}
    (hΔ₁ : IsLogCanonical sX n K Δ₁) (hΔ₀ : IsKawamataLogTerminal sX n K Δ₀)
    (hanti : IsRelativelyAntiAmple f (Divisor.toRDivisor K + Δ₁))
    {N : RDivisor X} (hN : IsNumericallyTrivialOver k sX f N) :
    ∃ (M : RDivisor Z) (G : RDivisor X),
      IsRCartierPullback f M G ∧ RDivisor.RLinearlyEquivalent N G := by
  obtain ⟨M, G, m, c, ψ, hG, hNG⟩ :=
    IsNumericallyTrivialOver.exists_isRCartierPullback_add_sum_smul_principalDivisor
      hπ hZ hf hρ hΔ₁ hΔ₀ hanti hN
  exact ⟨M, G, hG, m, c, ψ, by rw [hNG]; abel⟩

end MMP.Flips
