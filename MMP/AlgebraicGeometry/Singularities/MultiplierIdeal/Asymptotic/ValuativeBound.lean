module
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.Asymptotic.AsymptoticOrder
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.Asymptotic.ComputedByDivisor
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.ValuativeBound
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.OrderNonneg

/-!
# A valuative lower bound for asymptotic multiplier ideals

Let `X` be a smooth variety over a field `k`, `L` an `ℝ`-divisor on `X` with `𝔈(L) ≠ ∅` and `E` a
divisor over `X`. Then the order of the asymptotic multiplier ideal along `E` satisfies
`ord_E(𝒥(‖L‖)) ≥ ⌊ord_E ‖L‖⌋ - a(E, X, 0) + 1`. Indeed `𝒥(‖L‖) = 𝒥(X, D)` for some `D ∈ 𝔈(L)`
(`Mori.RDivisor.exists_isMultiplierIdeal_asymptoticMultiplierIdeal`), the multiplier ideal of `D`
satisfies `ord_E(𝒥(X, D)) ≥ ⌊ord_E(D)⌋ - a(E, X, 0) + 1`
(`Flips.SmoothProperDivisorOver.floor_ord_sub_add_one_le_ordIdealSheaf`), and
`ord_E(D) ≥ ord_E ‖L‖`.

## Main results

* `Mori.RDivisor.le_ordIdealSheaf_of_asymptoticMultiplierIdeal`: for every divisor `E` over `X`,
  `⌊ord_E ‖L‖⌋ - a(E, X, 0) + 1 ≤ ord_E(𝒥(‖L‖))`.

## Implementation notes

* `𝒥(‖L‖)` (`Mori.RDivisor.asymptoticMultiplierIdeal`) is recorded by its sections over the opens
  of `X` as subsets of `K(X)`, while the order `Mori.DivisorOver.ordIdealSheaf` is defined for an
  ideal sheaf `I : X.IdealSheafData`. The result is stated for every ideal sheaf `I` whose ideal on
  each non-empty affine open `U` is the set of sections of `𝒥(‖L‖)` over `U`; such an `I` exists
  and is unique, since an ideal sheaf is determined by its ideals on affine opens.
* The asymptotic order `Flips.SmoothProperDivisorOver.asymptoticOrder` takes values in `[0, +∞]`;
  it is finite because `𝔈(L) ≠ ∅`, and its round-down is taken of its real value.
* The log discrepancy `Intersection.IsLogDiscrepancy` is a predicate on its value. Over a smooth
  variety every log discrepancy `a(E, X, 0)` is an integer, so it is taken to be an integer `a`.
* Lazarsfeld works over `ℂ`; here `k` is an algebraically closed field of characteristic zero,
  where log resolutions and Bertini's theorem are available.

## References

* [R. Lazarsfeld, *Positivity in algebraic geometry II*][Lazarsfeld2004], Chapter 11
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

namespace RDivisor

open MMP.Intersection (IsLogDiscrepancy)

/-- **Valuative lower bound for asymptotic multiplier ideals** (Lazarsfeld, Chapter 11). Let `X`
be a smooth variety over an algebraically closed field `k` of characteristic zero, `L` an
`ℝ`-divisor on `X` with `𝔈(L) ≠ ∅`, `E` a divisor over `X` with log discrepancy `a = a(E, X, 0)`,
and `I` the ideal sheaf `𝒥(‖L‖)`. Then `ord_E(𝒥(‖L‖)) ≥ ⌊ord_E ‖L‖⌋ - a + 1`. -/
@[mmp "lem_ami_asymptotic_valuative_bound"]
public theorem le_ordIdealSheaf_of_asymptoticMultiplierIdeal {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    [CompactSpace X] [IsNormal X] {sX : X ⟶ Spec (.of k)} (hX : IsVariety k sX)
    (hXs : IsSmoothScheme sX) (L : RDivisor X) (hL : (rationalLinearSystemOver sX L).Nonempty)
    (E : MMP.Flips.SmoothProperDivisorOver k sX) {n : ℕ} {a : ℤ}
    (ha : IsLogDiscrepancy sX n 0 E.toDivisorOver a) {I : X.IdealSheafData}
    (hI : ∀ (U : X.affineOpens) [Nonempty (U : X.Opens)],
      L.asymptoticMultiplierIdeal sX U =
        X.germToFunctionField (U : X.Opens) '' (I.ideal U : Set Γ(X, U))) :
    ((⌊(E.asymptoticOrder L).toReal⌋ - a + 1 : ℤ) : WithTop ℤ) ≤
      E.toDivisorOver.ordIdealSheaf I := by
  classical
  obtain ⟨D, hD, Dc, hDc, hJ⟩ :=
    exists_isMultiplierIdeal_asymptoticMultiplierIdeal hX hXs L hL
  have hn : topologicalKrullDim X = n :=
    MMP.Threefold.Bridges.IsLogDiscrepancy.topologicalKrullDim_eq ha
  have hmain := MMP.Flips.SmoothProperDivisorOver.floor_ord_sub_add_one_le_ordIdealSheaf
    hX hXs hn hDc hJ hI E (a := (a : ℝ)) ha
  have hord : 0 ≤ E.ord D := MMP.Mori.DivisorOver.ord_nonneg E.toDivisorOver hD.1
  have hle : E.asymptoticOrder L ≤ ENNReal.ofReal (E.ord D) :=
    iInf₂_le D hD
  have hreal : (E.asymptoticOrder L).toReal ≤ E.ord D := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal hord] at this
  have hfl : ⌊(E.asymptoticOrder L).toReal⌋ ≤ ⌊E.ord D⌋ := Int.floor_le_floor hreal
  generalize E.toDivisorOver.ordIdealSheaf I = T at hmain ⊢
  induction T using WithTop.recTopCoe with
  | top => simp
  | coe t =>
    rw [WithTop.map_coe] at hmain
    have h1 : ((⌊E.ord D⌋ - a + 1 : ℤ) : ℝ) ≤ (t : ℝ) := by
      push_cast
      exact WithTop.coe_le_coe.mp hmain
    have h2 : ⌊E.ord D⌋ - a + 1 ≤ t := by exact_mod_cast h1
    exact WithTop.coe_le_coe.mpr (by omega)

end RDivisor

end MMP.Mori
