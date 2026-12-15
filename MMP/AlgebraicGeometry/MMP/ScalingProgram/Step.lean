module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Contraction.DivisorialContraction
public import MMP.AlgebraicGeometry.MMP.Contraction.ExtremalRayContraction
public import MMP.AlgebraicGeometry.MMP.Flip.FlipOfPair
public import MMP.AlgebraicGeometry.MMP.Flip.FlippingContraction
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective

/-!
# Steps of the minimal model program over a base

Let `π : X ⟶ U` be a morphism of normal projective varieties and `(X, Δ)` a log canonical log
pair with `X` `ℚ`-factorial. A *step of the `(K_X + Δ)`-minimal model program over `U`*
consists of a `(K_X + Δ)`-negative extremal ray `R` of the cone of curves of `X` over `U`, a
contraction `f : X ⟶ Z` of `R` with structure morphism `πZ : Z ⟶ U`, a normal variety `Y` with a
projective morphism `fY : Y ⟶ Z` and a rational map `φ` from `X` to `Y`, such that either

* `f` is a divisorial contraction of `(X, Δ)`, `Y = Z`, `fY = 𝟙 Z` and `φ = f` (the step is
  *divisorial*), or
* `f` is a flipping contraction of `(X, Δ)` and `(fY, φ)` is a flip of `f` (the step is a
  *flip*).

The map `φ` is the step, `R` its ray, `f` its contraction and `fY ≫ πZ : Y ⟶ U` its structure
morphism.

## Main definitions

* `BCHM.IsMMPStep`: `(R, f, πZ, fY, φ)` is a step of the `(K_X + Δ)`-minimal model program over
  `U`.

## Implementation notes

The canonical divisor `K_X` is the explicit argument `K`, for the dimension `n` of `X`, as in
`Flips.IsLogCanonical`; the log canonicity of `(X, Δ)`, the negativity of `R`, the contraction
and the flip are all computed with this `K`.

The value `(K_X + Δ) · u` on a class `u ∈ N₁(X/U)` is computed from a presentation
`K_X + Δ = ∑ⱼ rⱼ Lⱼ` by Cartier divisors `Lⱼ`, as `∑ⱼ rⱼ deg_u 𝒪_X(Lⱼ)`, and the ray `R` is
`(K_X + Δ)`-negative when this is negative for every nonzero `u ∈ R`, for one presentation.

A divisorial step is recorded up to isomorphism: `fY : Y ⟶ Z` is an isomorphism and `φ` is a
modification of `f` into `fY` (`Flips.IsModificationOf`), i.e. `fY ∘ φ = f`, so that `Y` is `Z` and
`φ` is `f` once `Y` is identified with `Z` along `fY`.

The standing hypotheses (`X` and `U` projective, `(X, Δ)` log canonical, `X` `ℚ`-factorial, `Y`
normal, `fY` projective and over `k`) are fields of the predicate, so that it records the whole
situation; some of them are also contained in the two alternatives.

The base field is an arbitrary field `k`; [BCHM] works over `ℂ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1 and Definition 3.10.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori

variable {k : Type u} [Field k] {X U Z Y : Scheme.{u}} (sX : X ⟶ Spec (.of k))
  (sU : U ⟶ Spec (.of k)) (sZ : Z ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
  [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]

/-- A *step of the `(K + Δ)`-minimal model program over `U`*, for `π : X ⟶ U` a morphism of
normal projective varieties, `(X, Δ)` log canonical with canonical divisor `K` of dimension `n`
and `X` `ℚ`-factorial: a `(K + Δ)`-negative extremal ray `R` of the cone of curves of `X` over
`U`, a contraction `(f : X ⟶ Z, πZ : Z ⟶ U)` of `R`, a projective morphism `fY : Y ⟶ Z` from a
normal variety and a rational map `φ` from `X` to `Y`, such that either `f` is a divisorial
contraction of `(X, Δ)`, `fY` is an isomorphism and `fY ∘ φ = f` (a *divisorial* step), or `f` is
a flipping contraction of `(X, Δ)` and `(fY, φ)` is its flip (a *flip*). -/
@[mmp "def_bcv_scaling_mmp_step"]
public structure IsMMPStep (π : X ⟶ U) (n : ℕ) (K : Divisor X) (Δ : RDivisor X)
    (R : Set (RelativeNumericalCurveClasses sX π)) (f : X ⟶ Z) (πZ : Z ⟶ U) (fY : Y ⟶ Z)
    (φ : X.RationalMap Y) : Prop where
  /-- `X` is a projective variety. -/
  isProjectiveVariety_source : MMP.Mori.IsProjectiveVariety k sX
  /-- `U` is a projective variety. -/
  isProjectiveVariety_base : MMP.Mori.IsProjectiveVariety k sU
  /-- `(X, Δ)` is a log canonical log pair, with canonical divisor `K`. -/
  isLogCanonical : MMP.Flips.IsLogCanonical sX n K Δ
  /-- `X` is `ℚ`-factorial. -/
  isQFactorial : MMP.Fourfold.IsQFactorial sX
  /-- `R` is `(K + Δ)`-negative: for a presentation `K + Δ = ∑ⱼ rⱼ Lⱼ` by Cartier divisors,
  `∑ⱼ rⱼ deg_u 𝒪(Lⱼ) < 0` for every `0 ≠ u ∈ R`. -/
  isNegative : ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X) (hL : ∀ j, (L j).IsCartier),
    Divisor.toRDivisor K + Δ = ∑ j, r j • Divisor.toRDivisor (L j) ∧
      ∀ u ∈ R, u ≠ 0 →
        ∑ j, r j * (haveI := (hL j).isInvertibleModule_divisorialSheaf
          RelativeNumericalCurveClasses.degree sX π (L j).divisorialSheaf u) < 0
  /-- `(f, πZ)` is a contraction of the extremal ray `R` of the cone of curves of `X` over `U`. -/
  isContractionOfExtremalRay : IsContractionOfExtremalRay k sX sU sZ π R f πZ
  /-- `Y` is a normal variety. -/
  isNormalVariety : IsNormalVariety k sY
  /-- `fY` is a morphism over `k`. -/
  comp_eq : fY ≫ sZ = sY
  /-- `fY : Y ⟶ Z` is projective. -/
  isGrothendieckProjective : MMP.IsGrothendieckProjective fY
  /-- Either `f` is a divisorial contraction of `(X, Δ)`, `fY` is an isomorphism and `φ` is `f`
  (a modification of `f` into `fY`), or `f` is a flipping contraction of `(X, Δ)` and `(fY, φ)`
  is its flip. -/
  divisorial_or_flip :
    (IsDivisorialContractionOfPair sX sZ n K Δ f ∧ IsIso fY ∧ MMP.Flips.IsModificationOf f fY φ) ∨
      IsFlipOfPair sX sZ sY n K Δ f fY φ

end MMP.BCHM
