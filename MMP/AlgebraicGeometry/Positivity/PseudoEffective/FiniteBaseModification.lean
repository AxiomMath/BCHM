module
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Positivity.Big.FiniteBaseModification
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleAffineComp

/-!
# Pseudo-effectivity over a finite birational modification of the base

Let `π : X ⟶ U` be a morphism from a normal variety `X`, let `ν : Ũ ⟶ U` be a finite birational
morphism of integral schemes and let `π' : X ⟶ Ũ` be a projective morphism with `π' ≫ ν = π`.
If an `ℝ`-divisor `D` on `X` is pseudo-effective over `U`, then it is pseudo-effective over `Ũ`.

Indeed, an `ℝ`-Cartier divisor `A` ample over `Ũ` is a positive combination of `π'`-ample Cartier
divisors, each of which is `π`-ample because `ν` is finite, hence affine; so `D + ε A` is big
over `U` for every `ε > 0`. Since `ν` is finite and birational, it is an isomorphism over a dense
open subset of `U`, so the generic fibres of `π` and `π'` agree, `dim Ũ = dim U`, and bigness
over `U` is bigness over `Ũ`.

## Main results

* `RDivisor.IsPseudoEffectiveOver.of_comp_isFinite`: pseudo-effectivity over `U` implies
  pseudo-effectivity over `Ũ`.

## Implementation notes

In [BCHM], `U` is a quasi-projective variety, `Ũ` a normal variety and `ν` an isomorphism over
the nonsingular locus of `U`. The argument only uses that `ν` is finite and birational between
integral schemes, so `U` and `Ũ` are only assumed integral and `ν` is only assumed finite and
birational; for a finite birational `ν` from a normal `Ũ` the isomorphism over the nonsingular
locus of `U` is automatic. Dominance of `π`, a hypothesis in [BCHM], is part of bigness over `U`
and is not assumed separately.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RDivisor

/-- **Pseudo-effectivity over a finite birational modification of the base.** Let
`ν : Ũ ⟶ U` be a finite birational morphism of integral schemes and `π' : X ⟶ Ũ` a projective
morphism with `π' ≫ ν = π`. If `D` is pseudo-effective over `U` along `π`, then `D` is
pseudo-effective over `Ũ` along `π'`. -/
@[mmp "lem_bmn_normal_base_pseff"]
public theorem IsPseudoEffectiveOver.of_comp_isFinite {X Ũ U : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] [IrreducibleSpace X] [CompactSpace X]
    [IsIntegral Ũ] [IsIntegral U] {π : X ⟶ U} {π' : X ⟶ Ũ} {ν : Ũ ⟶ U} [IsFinite ν]
    (hν : IsBirationalMorphism ν) (hπ' : IsGrothendieckProjective π') (hcomp : π' ≫ ν = π)
    {D : RDivisor X} (hD : D.IsPseudoEffectiveOver π) :
    D.IsPseudoEffectiveOver π' := by
  subst hcomp
  refine ⟨hπ', fun A hA ε hε => ?_⟩
  obtain ⟨m, r, L, hm, hr, hL, hAeq⟩ := hA
  have hA' : MMP.Flips.IsRelativelyAmple (π' ≫ ν) A :=
    ⟨m, r, L, hm, hr, fun j => MMP.Flips.IsRelativelyAmpleCartier.comp ν (hL j), hAeq⟩
  exact (isBigOver_comp_iff hν hD.1 _).1 (hD.2 A hA' ε hε)

end MMP.Mori.RDivisor
