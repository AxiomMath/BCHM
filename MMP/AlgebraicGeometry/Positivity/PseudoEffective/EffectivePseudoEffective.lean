module
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Positivity.Big.AmplePlusEffectiveBig

/-!
# Effective ℝ-divisors are pseudo-effective

Let $X$ be a normal projective variety over a field $k$. An ℝ-divisor $D$ on $X$ is
pseudo-effective over $k$ when $D + εA$ is big over $k$ for every ℝ-divisor $A$ on $X$ ample over
$k$ and every real $ε > 0$; this is `Mori.RDivisor.IsPseudoEffectiveOver`. Every effective
ℝ-divisor on $X$ is pseudo-effective over $k$.

## Main results

* `Mori.RDivisor.isPseudoEffectiveOver_of_nonneg`: an effective ℝ-divisor on a normal projective
  variety over a field is pseudo-effective.

## Implementation notes

A normal projective variety over a field $k$ is an integral, locally Noetherian, quasi-compact
normal scheme $X$ together with a projective morphism $X → \operatorname{Spec} k$; projectivity of
this morphism is part of `Mori.RDivisor.IsPseudoEffectiveOver`.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RDivisor

/-- An effective `ℝ`-divisor `G` on a normal projective variety `X` over a field `k`, with
structure morphism `sX`, is pseudo-effective relative to `sX`. -/
@[mmp "lem_nak_effective_pseff"]
public theorem isPseudoEffectiveOver_of_nonneg {k : Type u} [Field k]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    (sX : X ⟶ Spec (.of k)) (hX : IsGrothendieckProjective sX) {G : RDivisor X} (hG : 0 ≤ G) :
    G.IsPseudoEffectiveOver sX := by
  refine ⟨hX, fun A hA ε hε => ?_⟩
  have hεA : Flips.IsRelativelyAmple sX (ε • A) := by
    obtain ⟨m, r, L, hm, hr, hL, rfl⟩ := hA
    refine ⟨m, fun j => ε * r j, L, hm, fun j => mul_pos hε (hr j), hL, ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul]
  have h : RDivisor.RLinearlyEquivalent (G + ε • A) (ε • A + G) := by
    rw [add_comm]
    refine ⟨0, fun i => i.elim0, fun i => i.elim0, ?_⟩
    simp
  exact isBigOver_of_rLinearlyEquivalent_ample_add_nonneg sX hX hεA hG h

end MMP.Mori.RDivisor
