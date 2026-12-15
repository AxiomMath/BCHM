module
public import MMP.AlgebraicGeometry.MMP.Contraction.DivisorialContraction
public import MMP.AlgebraicGeometry.MMP.Contraction.ExtremalRayContraction
public import MMP.AlgebraicGeometry.MMP.Flip.FlipOfPair
public import MMP.AlgebraicGeometry.MMP.Fourfold.DltProgram

/-!
# The minimal model program with scaling

Let `(X, Δ + C)` be a log canonical log pair, projective over `U`, with `X` `ℚ`-factorial,
`Δ ≥ 0`, `C ≥ 0` an `ℝ`-Cartier divisor and `K_X + Δ + C` nef over `U`. A
*`(K_X + Δ)`-minimal model program over `U` with scaling of `C`* is a finite or infinite sequence
of `ℚ`-factorial normal varieties `X₀ = X, X₁, …`, projective over `U`, of birational maps
`φᵢ : Xᵢ ⤏ Xᵢ₊₁` over `U` and of real numbers `λᵢ`, with `Δ₀ = Δ`, `C₀ = C`, `Δᵢ₊₁ = φᵢ_* Δᵢ`
and `Cᵢ₊₁ = φᵢ_* Cᵢ`, such that for every step `i`:

* `λᵢ = inf {t ≥ 0 | K_{Xᵢ} + Δᵢ + t Cᵢ is nef over U}`, `K_{Xᵢ} + Δᵢ` is not nef over `U`, and
  there are a `(K_{Xᵢ} + Δᵢ)`-negative extremal ray `Rᵢ` of `NE̅(Xᵢ/U)` with
  `(K_{Xᵢ} + Δᵢ + λᵢ Cᵢ) · Rᵢ = 0` and a contraction `fᵢ : Xᵢ ⟶ Zᵢ` of `Rᵢ`;
* either `fᵢ` is a divisorial contraction of `(Xᵢ, Δᵢ)`, `Xᵢ₊₁ = Zᵢ` and `φᵢ = fᵢ`, or `fᵢ` is a
  flipping contraction of `(Xᵢ, Δᵢ)` and `(Xᵢ₊₁ ⟶ Zᵢ, φᵢ)` is its flip.

The program *terminates* if the sequence is finite, with last variety `X_N`; it terminates *with a
log terminal model* if moreover `K_{X_N} + Δ_N` is nef over `U`, and *with a Mori fibre space* if
there is a `(K_{X_N} + Δ_N)`-negative extremal ray of `NE̅(X_N/U)` with a contraction which is a
Mori fibre space of `(X_N, Δ_N)`.

## Main definitions

* `BCHM.MMPWithScaling`: a `(K_X + Δ)`-minimal model program over `U` with scaling of `C`.

## Implementation notes

The models are indexed from `0`, as in `Fourfold.RelativeDltProgram`: `X₀ = X`, `Xᵢ₊₁ = Y i`
(`Fourfold.modelSeq`), with structure morphisms `Fourfold.modelStr`, morphisms `πᵢ : Xᵢ ⟶ U`
given by `Fourfold.modelMap`, and divisors `Fourfold.divisorSeq`. The number of steps is
`n ∈ ℕ ∪ {∞}`; models `Xᵢ` with `i ≤ n` and steps `i < n` are constrained, the other data are
not. For `P : BCHM.MMPWithScaling sX sU π d K Δ C`, termination is `P.n ≠ ⊤`, with last variety
`X_N`, `N = P.n.toNat`; termination with a log terminal model asks in addition that
`Flips.IsRelativelyNef k (modelStr sX P.sY N) (modelMap π P.πY N) (K_N + Δ_N)`, and termination
with a Mori fibre space asks for a ray `R` of `NE̅(X_N/U)`, negative for `K_N + Δ_N` in the sense
of the field `isNegative`, with a contraction `(g, π_T)` in the sense of
`BCHM.IsContractionOfExtremalRay` such that `g` is a `BCHM.IsMoriFibreSpace` of `(X_N, Δ_N)`.

The canonical divisor of `X` is the explicit argument `K`, for the dimension `d` of `X`, as in
`Flips.IsLogCanonical`; the canonical divisors `Kᵢ₊₁` of the later models are any canonical
divisors of dimension `d`. The step `i` uses `Kᵢ` both for the contraction and the flip. A
divisorial step is recorded by an isomorphism `fᵢ⁺ : Xᵢ₊₁ ⟶ Zᵢ` with `φᵢ` a modification of `fᵢ`
into `fᵢ⁺` (`Flips.IsModificationOf`), so that `Xᵢ₊₁` is `Zᵢ` and `φᵢ` is `fᵢ` up to this
isomorphism; a flipping step by `BCHM.IsFlipOfPair`. In both cases `fᵢ⁺` lies over `U`, which
makes `φᵢ` a map over `U`.

The value `D · u` of an `ℝ`-Cartier divisor `D` on a class `u ∈ N₁(Xᵢ/U)` is computed from a
presentation `D = ∑ⱼ rⱼ Lⱼ` by Cartier divisors `Lⱼ`, as `∑ⱼ rⱼ deg_u 𝒪(Lⱼ)`; the negativity of
`K_{Xᵢ} + Δᵢ` on `Rᵢ` and the vanishing of `(K_{Xᵢ} + Δᵢ + λᵢ Cᵢ) · Rᵢ` are each asked for one
presentation. Nefness over `U` is `Flips.IsRelativelyNef`, and the infimum defining `λᵢ` is
expressed by `IsGLB`.

The base field is an arbitrary field `k`; [BCHM] works over `k = ℂ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Definition 3.10.1 and §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Fourfold

variable {k : Type u} [Field k] {X U : Scheme.{u}} (sX : X ⟶ Spec (.of k))
  (sU : U ⟶ Spec (.of k)) [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
  [LocallyOfFiniteType sX]

/-- A *`(K + Δ)`-minimal model program over `U` with scaling of `C`*, for `π : X ⟶ U`
projective, `(X, Δ + C)` log canonical with canonical divisor `K` of dimension `d`, `X`
`ℚ`-factorial, `Δ, C ≥ 0`, `C` `ℝ`-Cartier and `K + Δ + C` nef over `U`: a number
`n ∈ ℕ ∪ {∞}` of steps, `ℚ`-factorial models `X₀ = X` and `Xᵢ₊₁` projective over `U`, with
`Δᵢ₊₁ = φᵢ_* Δᵢ`, `Cᵢ₊₁ = φᵢ_* Cᵢ`, and for each step `i < n` the threshold
`λᵢ = inf {t ≥ 0 | Kᵢ + Δᵢ + t Cᵢ nef over U}`, with `Kᵢ + Δᵢ` not nef over `U`, a
`(Kᵢ + Δᵢ)`-negative extremal ray `Rᵢ` of `NE̅(Xᵢ/U)` with `(Kᵢ + Δᵢ + λᵢ Cᵢ) · Rᵢ = 0`, a
contraction `fᵢ : Xᵢ ⟶ Zᵢ` of `Rᵢ`, and either a divisorial contraction `fᵢ` with `Xᵢ₊₁ ≅ Zᵢ`
and `φᵢ = fᵢ`, or a flipping contraction `fᵢ` with flip `(fᵢ⁺ : Xᵢ₊₁ ⟶ Zᵢ, φᵢ)`. It *terminates*
when `n ≠ ⊤`. -/
@[mmp "def_voc_mmp_with_scaling"]
public structure MMPWithScaling (π : X ⟶ U) (d : ℕ) (K : Divisor X) (Δ C : RDivisor X) where
  /-- The number of steps. -/
  n : ℕ∞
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
  /-- The scaling divisor `Cᵢ₊₁` on `Xᵢ₊₁`. -/
  CY : ∀ i, RDivisor (Y i)
  /-- The thresholds `λᵢ`. -/
  threshold : ℕ → ℝ
  /-- The extremal ray `Rᵢ ⊆ N₁(Xᵢ/U)`. -/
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
  fp : ∀ i, Y i ⟶ Z i
  /-- The map `φᵢ : Xᵢ ⤏ Xᵢ₊₁`. -/
  φ : ∀ i, (modelSeq X Y i).RationalMap (Y i)
  /-- `(X, Δ + C)` is log canonical, with canonical divisor `K`. -/
  isLogCanonical : MMP.Flips.IsLogCanonical sX d K (Δ + C)
  /-- `Δ ≥ 0`. -/
  isEffective_boundary : Δ.IsEffective
  /-- `C ≥ 0`. -/
  isEffective_scaling : C.IsEffective
  /-- `C` is `ℝ`-Cartier. -/
  isCartierCombination_scaling : MMP.Flips.IsCartierCombination C
  /-- `K + Δ + C` is nef over `U`. -/
  isRelativelyNef : MMP.Flips.IsRelativelyNef k sX π (Divisor.toRDivisor K + Δ + C)
  /-- Every model `Xᵢ`, `i ≤ n`, is `ℚ`-factorial. -/
  isQFactorial : ∀ i : ℕ, (i : ℕ∞) ≤ n → IsQFactorial (modelStr sX sY i)
  /-- Every `πᵢ`, `i ≤ n`, is a morphism over `k`. -/
  comp_eq : ∀ i : ℕ, (i : ℕ∞) ≤ n → modelMap π πY i ≫ sU = modelStr sX sY i
  /-- Every `πᵢ : Xᵢ ⟶ U`, `i ≤ n`, is projective. -/
  isGrothendieckProjective : ∀ i : ℕ, (i : ℕ∞) ≤ n → IsGrothendieckProjective (modelMap π πY i)
  /-- `Kᵢ₊₁` is a canonical divisor of `Xᵢ₊₁` for `i + 1 ≤ n`. -/
  isCanonicalDivisor : ∀ i : ℕ, ((i + 1 : ℕ) : ℕ∞) ≤ n → (KY i).IsCanonicalDivisor (sY i) d
  /-- `Δᵢ₊₁ = φᵢ_* Δᵢ`. -/
  ΔY_eq : ∀ i : ℕ, (i : ℕ∞) < n →
    ΔY i = MMP.Mori.RationalMap.transformDivisor (φ i) (divisorSeq Δ ΔY i)
  /-- `Cᵢ₊₁ = φᵢ_* Cᵢ`. -/
  CY_eq : ∀ i : ℕ, (i : ℕ∞) < n →
    CY i = MMP.Mori.RationalMap.transformDivisor (φ i) (divisorSeq C CY i)
  /-- `λᵢ = inf {t ≥ 0 | Kᵢ + Δᵢ + t Cᵢ is nef over U}`. -/
  isGLB_threshold : ∀ i : ℕ, (i : ℕ∞) < n →
    IsGLB {t : ℝ | 0 ≤ t ∧ MMP.Flips.IsRelativelyNef k (modelStr sX sY i) (modelMap π πY i)
      (Divisor.toRDivisor (divisorSeq K KY i) + divisorSeq Δ ΔY i + t • divisorSeq C CY i)}
      (threshold i)
  /-- `Kᵢ + Δᵢ` is not nef over `U`. -/
  not_isRelativelyNef : ∀ i : ℕ, (i : ℕ∞) < n →
    ¬ MMP.Flips.IsRelativelyNef k (modelStr sX sY i) (modelMap π πY i)
      (Divisor.toRDivisor (divisorSeq K KY i) + divisorSeq Δ ΔY i)
  /-- `Rᵢ` is `(Kᵢ + Δᵢ)`-negative: for a presentation `Kᵢ + Δᵢ = ∑ⱼ rⱼ Lⱼ` by Cartier divisors,
  `∑ⱼ rⱼ deg_u 𝒪(Lⱼ) < 0` for every `0 ≠ u ∈ Rᵢ`. -/
  isNegative : ∀ i : ℕ, (i : ℕ∞) < n →
    ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor (modelSeq X Y i))
      (hL : ∀ j, (L j).IsCartier),
      Divisor.toRDivisor (divisorSeq K KY i) + divisorSeq Δ ΔY i =
          ∑ j, r j • Divisor.toRDivisor (L j) ∧
        ∀ u ∈ R i, u ≠ 0 →
          ∑ j, r j * (haveI := (hL j).isInvertibleModule_divisorialSheaf
            RelativeNumericalCurveClasses.degree (modelStr sX sY i) (modelMap π πY i)
              (L j).divisorialSheaf u) < 0
  /-- `(Kᵢ + Δᵢ + λᵢ Cᵢ) · Rᵢ = 0`: for a presentation `Kᵢ + Δᵢ + λᵢ Cᵢ = ∑ⱼ rⱼ Lⱼ` by Cartier
  divisors, `∑ⱼ rⱼ deg_u 𝒪(Lⱼ) = 0` for every `u ∈ Rᵢ`. -/
  intersection_eq_zero : ∀ i : ℕ, (i : ℕ∞) < n →
    ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor (modelSeq X Y i))
      (hL : ∀ j, (L j).IsCartier),
      Divisor.toRDivisor (divisorSeq K KY i) + divisorSeq Δ ΔY i +
          threshold i • divisorSeq C CY i = ∑ j, r j • Divisor.toRDivisor (L j) ∧
        ∀ u ∈ R i,
          ∑ j, r j * (haveI := (hL j).isInvertibleModule_divisorialSheaf
            RelativeNumericalCurveClasses.degree (modelStr sX sY i) (modelMap π πY i)
              (L j).divisorialSheaf u) = 0
  /-- `(fᵢ, Zᵢ ⟶ U)` is a contraction of the extremal ray `Rᵢ` of `NE̅(Xᵢ/U)`. -/
  isContractionOfExtremalRay : ∀ i : ℕ, (i : ℕ∞) < n →
    IsContractionOfExtremalRay k (modelStr sX sY i) sU (sZ i) (modelMap π πY i) (R i) (f i)
      (πZ i)
  /-- `fᵢ⁺ : Xᵢ₊₁ ⟶ Zᵢ` lies over `U`. -/
  fp_comp_eq : ∀ i : ℕ, (i : ℕ∞) < n → fp i ≫ πZ i = πY i
  /-- Either `fᵢ` is a divisorial contraction of `(Xᵢ, Δᵢ)`, `fᵢ⁺` is an isomorphism and `φᵢ` is
  `fᵢ` (a modification of `fᵢ` into `fᵢ⁺`), or `fᵢ` is a flipping contraction of `(Xᵢ, Δᵢ)` and
  `(fᵢ⁺, φᵢ)` is its flip. -/
  divisorial_or_flip : ∀ i : ℕ, (i : ℕ∞) < n →
    (IsDivisorialContractionOfPair (modelStr sX sY i) (sZ i) d (divisorSeq K KY i)
        (divisorSeq Δ ΔY i) (f i) ∧
      IsIso (fp i) ∧ MMP.Flips.IsModificationOf (f i) (fp i) (φ i)) ∨
    IsFlipOfPair (modelStr sX sY i) (sZ i) (sY i) d (divisorSeq K KY i) (divisorSeq Δ ΔY i)
      (f i) (fp i) (φ i)

attribute [instance] MMPWithScaling.isIntegral MMPWithScaling.compactSpace
  MMPWithScaling.isLocallyNoetherian MMPWithScaling.isNormal MMPWithScaling.locallyOfFiniteType

end MMP.BCHM
