module
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.Step
public import MMP.AlgebraicGeometry.MMP.Fourfold.DltProgram

/-!
# Finite sequences of steps of the minimal model program

Let `π : X ⟶ U` be a morphism of normal projective varieties and `(X, Δ)` a log canonical log
pair with `X` `ℚ`-factorial. A *finite sequence of steps of the `(K_X + Δ)`-minimal model program
over `U`* is a number `N ≥ 0` of steps, normal projective `ℚ`-factorial varieties
`X₀ = X, X₁, …, X_N` with morphisms `πᵢ : Xᵢ ⟶ U` (`π₀ = π`), `ℝ`-divisors `Δ₀ = Δ, Δ₁, …, Δ_N`
with `Δᵢ` on `Xᵢ`, and maps `φᵢ : Xᵢ ⤏ Xᵢ₊₁` for `i < N`, such that for every `i < N` the pair
`(Xᵢ, Δᵢ)` is log canonical, `φᵢ` is a step of the `(K_{Xᵢ} + Δᵢ)`-minimal model program over `U`
(for `πᵢ`) with structure morphism `πᵢ₊₁`, and `Δᵢ₊₁ = φᵢ_* Δᵢ`.

## Main definitions

* `BCHM.MMPSequence`: a finite sequence of steps of the `(K + Δ)`-minimal model program over `U`.

## Implementation notes

The models are indexed from `0`, as in `BCHM.MMPWithScaling`: `X₀ = X`, `Xᵢ₊₁ = Y i`
(`Fourfold.modelSeq`), with structure morphisms `Fourfold.modelStr`, morphisms `πᵢ : Xᵢ ⟶ U`
given by `Fourfold.modelMap` and divisors `Fourfold.divisorSeq`. The models `Xᵢ` with `i ≤ N` and
the steps `i < N` are constrained; the data with larger indices are not.

A step `φᵢ` is recorded with its data in the sense of `BCHM.IsMMPStep`: the extremal ray `Rᵢ`, the
contraction `fᵢ : Xᵢ ⟶ Zᵢ` with `Zᵢ ⟶ U`, and the morphism `fᵢ⁺ : Xᵢ₊₁ ⟶ Zᵢ`, whose composite with
`Zᵢ ⟶ U` is the structure morphism `πᵢ₊₁`.

The canonical divisor of `X` is the explicit argument `K`, for the dimension `d` of `X`, as in
`Flips.IsLogCanonical`; the canonical divisors `Kᵢ₊₁` of the later models are data, and the step
`i` is a step of the `(Kᵢ + Δᵢ)`-minimal model program for `K₀ = K`. Log canonicity
`Flips.IsLogCanonical` contains that `(Xᵢ, Δᵢ)` is a log pair (`BCHM.IsLogPair`). For `i < N` it
is part of the step `φᵢ`; for `X` it is asked separately, so that the standing hypotheses on
`(X, Δ)` are recorded also when `N = 0`.

The base field is an arbitrary field `k`; the source works over `k = ℂ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.10
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Fourfold

variable {k : Type u} [Field k] {X U : Scheme.{u}} (sX : X ⟶ Spec (.of k))
  (sU : U ⟶ Spec (.of k)) [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
  [LocallyOfFiniteType sX]

/-- A *finite sequence of steps of the `(K + Δ)`-minimal model program over `U`*, for
`π : X ⟶ U` a morphism of normal projective varieties and `(X, Δ)` log canonical with canonical
divisor `K` of dimension `d` and `X` `ℚ`-factorial: a number `N` of steps, normal projective
`ℚ`-factorial models `X₀ = X, Xᵢ₊₁ = Y i` (`i < N`) with morphisms `πᵢ : Xᵢ ⟶ U` over `k`,
canonical divisors `Kᵢ` (`K₀ = K`) and divisors `Δᵢ` (`Δ₀ = Δ`), and for each `i < N` a step
`φᵢ : Xᵢ ⤏ Xᵢ₊₁` of the `(Kᵢ + Δᵢ)`-minimal model program over `U` (`IsMMPStep`, with ray `Rᵢ`,
contraction `fᵢ : Xᵢ ⟶ Zᵢ` and `fᵢ⁺ : Xᵢ₊₁ ⟶ Zᵢ`) with structure morphism
`πᵢ₊₁ = (Zᵢ ⟶ U) ∘ fᵢ⁺`, and `Δᵢ₊₁ = φᵢ_* Δᵢ`. -/
@[mmp "def_bcv_scaling_mmp_sequence"]
public structure MMPSequence (π : X ⟶ U) (d : ℕ) (K : Divisor X) (Δ : RDivisor X) where
  /-- The number of steps. -/
  N : ℕ
  /-- The models after the first: `Xᵢ₊₁ = Y i`. -/
  Y : ℕ → Scheme.{u}
  /-- The structure morphism of `Xᵢ₊₁`. -/
  sY : ∀ i, Y i ⟶ Spec (.of k)
  [isIntegral : ∀ i, IsIntegral (Y i)]
  [compactSpace : ∀ i, CompactSpace (Y i)]
  [isLocallyNoetherian : ∀ i, IsLocallyNoetherian (Y i)]
  [isNormal : ∀ i, IsNormal (Y i)]
  [locallyOfFiniteType : ∀ i, LocallyOfFiniteType (modelStr sX sY i)]
  /-- The morphism `πᵢ₊₁ : Xᵢ₊₁ ⟶ U`. -/
  πY : ∀ i, Y i ⟶ U
  /-- The canonical divisor `Kᵢ₊₁` of `Xᵢ₊₁`. -/
  KY : ∀ i, Divisor (Y i)
  /-- The divisor `Δᵢ₊₁` on `Xᵢ₊₁`. -/
  ΔY : ∀ i, RDivisor (Y i)
  /-- The extremal ray `Rᵢ ⊆ N₁(Xᵢ/U)` of the step `φᵢ`. -/
  R : ∀ i, Set (RelativeNumericalCurveClasses (modelStr sX sY i) (modelMap π πY i))
  /-- The target `Zᵢ` of the contraction of `Rᵢ`. -/
  Z : ℕ → Scheme.{u}
  /-- The structure morphism of `Zᵢ`. -/
  sZ : ∀ i, Z i ⟶ Spec (.of k)
  /-- The morphism `Zᵢ ⟶ U`. -/
  πZ : ∀ i, Z i ⟶ U
  /-- The contraction `fᵢ : Xᵢ ⟶ Zᵢ` of `Rᵢ`. -/
  f : ∀ i, modelSeq X Y i ⟶ Z i
  /-- The morphism `fᵢ⁺ : Xᵢ₊₁ ⟶ Zᵢ`. -/
  fY : ∀ i, Y i ⟶ Z i
  /-- The step `φᵢ : Xᵢ ⤏ Xᵢ₊₁`. -/
  φ : ∀ i, (modelSeq X Y i).RationalMap (Y i)
  /-- `U` is a normal variety. -/
  isNormalVariety_base : IsNormalVariety k sU
  /-- `U` is a projective variety. -/
  isProjectiveVariety_base : MMP.Mori.IsProjectiveVariety k sU
  /-- `(X, Δ)` is a log canonical log pair, with canonical divisor `K`. -/
  isLogCanonical : MMP.Flips.IsLogCanonical sX d K Δ
  /-- Every model `Xᵢ`, `i ≤ N`, is a normal variety. -/
  isNormalVariety : ∀ i ≤ N, IsNormalVariety k (modelStr sX sY i)
  /-- Every model `Xᵢ`, `i ≤ N`, is a projective variety. -/
  isProjectiveVariety : ∀ i ≤ N, MMP.Mori.IsProjectiveVariety k (modelStr sX sY i)
  /-- Every model `Xᵢ`, `i ≤ N`, is `ℚ`-factorial. -/
  isQFactorial : ∀ i ≤ N, IsQFactorial (modelStr sX sY i)
  /-- Every `πᵢ`, `i ≤ N`, is a morphism over `k`. -/
  comp_eq : ∀ i ≤ N, modelMap π πY i ≫ sU = modelStr sX sY i
  /-- For `i < N`, `φᵢ` is a step of the `(Kᵢ + Δᵢ)`-minimal model program over `U`, for `πᵢ`. -/
  isMMPStep : ∀ i < N,
    IsMMPStep (modelStr sX sY i) sU (sZ i) (sY i) (modelMap π πY i) d (divisorSeq K KY i)
      (divisorSeq Δ ΔY i) (R i) (f i) (πZ i) (fY i) (φ i)
  /-- For `i < N`, the structure morphism `(Zᵢ ⟶ U) ∘ fᵢ⁺` of the step `φᵢ` is `πᵢ₊₁`. -/
  fY_comp_eq : ∀ i < N, fY i ≫ πZ i = πY i
  /-- For `i < N`, `Δᵢ₊₁ = φᵢ_* Δᵢ`. -/
  ΔY_eq : ∀ i < N,
    ΔY i = MMP.Mori.RationalMap.transformDivisor (φ i) (divisorSeq Δ ΔY i)

attribute [instance] MMPSequence.isIntegral MMPSequence.compactSpace
  MMPSequence.isLocallyNoetherian MMPSequence.isNormal MMPSequence.locallyOfFiniteType

end MMP.BCHM
