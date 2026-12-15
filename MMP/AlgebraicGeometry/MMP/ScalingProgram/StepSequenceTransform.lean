module
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepSequence

/-!
# Transforms of divisors along a sequence of steps of the minimal model program

Let `π : X → U` be a morphism of schemes, `K` and `Δ` divisors on `X`, and `X₀ = X ⤏ X₁ ⤏ ⋯ ⤏ X_N`
a finite sequence of steps `φᵢ : Xᵢ ⤏ Xᵢ₊₁` of the `(K + Δ)`-minimal model program over `U`. For a
divisor `D` on `X`, the *transforms* of `D` are the divisors `Dᵢ` on `Xᵢ` given by `D₀ = D` and
`Dᵢ₊₁ = φᵢ_* Dᵢ`, the push-forward of `Dᵢ` along `φᵢ`.

## Main definitions

* `BCHM.MMPSequence.transform`: the transforms `Dᵢ` of a divisor `D` on `X`.

## Implementation notes

The models of a sequence `S : BCHM.MMPSequence …` are indexed from `0`: `D₀ = D` lives on `X₀ = X`
and `Dᵢ₊₁` on `Xᵢ₊₁ = S.Y i`. The push-forward is `Mori.RationalMap.transformDivisor`. The
transforms are defined for every `i : ℕ` by the same recursion; only those with `i ≤ N` are
transforms in the sense of [BCHM], the others being built from the maps `φᵢ` with `i ≥ N`, on which
`BCHM.MMPSequence` imposes no condition.

The coefficients lie in an arbitrary additive commutative monoid `R`; [BCHM] takes `R = ℝ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.10
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Fourfold

variable {k : Type u} [Field k] {X U : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  {sU : U ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
  [LocallyOfFiniteType sX] {π : X ⟶ U} {d : ℕ} {K : Divisor X} {Δ : RDivisor X}

/-- For a sequence `S` of steps of the `(K + Δ)`-minimal model program over `U` and a divisor `D`
on `X`, `S.transform D i` is the transform of `D` on the model `modelSeq X S.Y i`, defined by
`S.transform D 0 = D` and by taking `S.transform D (i + 1)` to be the push-forward
`RationalMap.transformDivisor (S.φ i) (S.transform D i)`. -/
@[mmp "def_bcv_scaling_sequence_transform"]
public noncomputable def MMPSequence.transform {R : Type*} [AddCommMonoid R]
    (S : MMPSequence sX sU π d K Δ) (D : DivisorWithCoeffs R X) :
    ∀ i, DivisorWithCoeffs R (modelSeq X S.Y i)
  | 0 => D
  | i + 1 => RationalMap.transformDivisor (S.φ i) (S.transform D i)

end MMP.BCHM

end
