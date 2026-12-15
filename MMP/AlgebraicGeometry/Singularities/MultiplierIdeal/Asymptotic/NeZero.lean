module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.Asymptotic.Defs
public import MMP.AlgebraicGeometry.Divisor.RationalLinearSystemOver
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.Monotone
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.IntegralDivisor
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.WellDefined
public import MMP.AlgebraicGeometry.Divisor.RegularWeilCartier
public import MMP.AlgebraicGeometry.MMP.Fourfold.GoodModelFixedParts
public import MMP.AlgebraicGeometry.MMP.Threefold.DiscrepancyComparison
import all MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.EffectiveIdealSheaf
import all MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.Asymptotic.Directed

/-!
# The asymptotic multiplier ideal is nonzero

Let `X` be a non-singular variety over a field `k` of characteristic zero and `L` an
`ℝ`-divisor on `X` with `𝔈(L) = |L|_ℚ ≠ ∅`. Then the asymptotic multiplier ideal `𝒥(‖L‖)` is
a nonzero ideal sheaf. Indeed `𝒥(‖L‖) = 𝒥(X, D)` for some `D ∈ 𝔈(L)`, and
`𝒥(X, D) ⊇ 𝒥(X, ⌈D⌉) = 𝒪_X(-⌈D⌉)`, an invertible sheaf.

## Main results

* `Mori.RDivisor.exists_ne_zero_mem_asymptoticMultiplierIdeal`: every point of `X` has an open
  neighbourhood over which `𝒥(‖L‖)` has a nonzero section.

## Implementation notes

* `𝒥(‖L‖)` is recorded by its sections over the opens of `X`, as subsets of `K(X)`
  (`Mori.RDivisor.asymptoticMultiplierIdeal`). Nonvanishing is stated pointwise: every point
  `x ∈ X` has an open neighbourhood `U` with a nonzero section `g ∈ 𝒥(‖L‖)(U)`, i.e. every stalk
  of `𝒥(‖L‖)` is nonzero. This implies that `𝒥(‖L‖)` is not the zero sheaf, and is what the
  argument gives, since `𝒪_X(-⌈D⌉)` is invertible.
* A non-singular variety over `k` is `AlgebraicGeometry.IsVariety k sX` together with
  `Mori.IsSmoothScheme sX`, as in `Intersection.existsUnique_isMultiplierIdeal`. [lazarsfeld2004]
  works over `ℂ`; the statement is over any field of characteristic zero, where log resolutions,
  hence multiplier ideals, exist.

## References

* [R. Lazarsfeld, *Positivity in algebraic geometry II*, §11.1][lazarsfeld2004]
-/

open CategoryTheory TopologicalSpace AlgebraicGeometry

universe u

namespace MMP.Mori

namespace RDivisor

open MMP.Intersection (RCartierDivisor IsWeilRDivisorOf IsMultiplierIdeal)

/-- **The asymptotic multiplier ideal is nonzero** (Lazarsfeld §11.1): if `L` is an `ℝ`-divisor
on a non-singular variety `X` over a field of characteristic zero with `𝔈(L) ≠ ∅`, then every
point of `X` has an open neighbourhood `U` over which `𝒥(‖L‖)` has a nonzero section. -/
@[mmp "lem_ami_asymptotic_ideal_nonzero"]
public theorem exists_ne_zero_mem_asymptoticMultiplierIdeal {k : Type u} [Field k] [CharZero k]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    {sX : X ⟶ Spec (.of k)} [AlgebraicGeometry.IsVariety k sX] (hXs : IsSmoothScheme sX)
    {L : RDivisor X} (hL : (rationalLinearSystemOver sX L).Nonempty) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ ∃ g ∈ L.asymptoticMultiplierIdeal sX U, g ≠ 0 := by
  classical
  haveI hXv : MMP.Mori.IsVariety k sX := inferInstance
  haveI : IsNoetherian X := ⟨⟩
  obtain ⟨D, hD⟩ := hL
  obtain ⟨Dc, hDc⟩ := exists_isWeilRDivisorOf_of_isSmoothScheme hXs D
  obtain ⟨J, hJ, -⟩ := MMP.Intersection.existsUnique_isMultiplierIdeal sX hXs Dc
  let wG : Divisor X := Finsupp.mapRange (fun r : ℝ => ⌈r⌉) (by simp) D
  have hreg := MMP.Resolution.Bridges.isRegular_of_isSmoothScheme sX hXs
  obtain ⟨Gc, hGc⟩ :=
    (MMP.Resolution.Bridges.uniqueFactorization_and_exists_isWeilDivisorOfCartier).2 X hreg wG
  have hwG : IsWeilRDivisorOf (MMP.Intersection.CartierDivisorWithCoeffs.ofDivisor ℝ Gc)
      (Divisor.toRDivisor wG) :=
    ⟨1, fun _ => 1, fun _ => Gc, fun _ => wG,
      by simp [MMP.Intersection.CartierDivisorWithCoeffs.IsRepresentation,
        MMP.Intersection.CartierDivisorWithCoeffs.ofDivisor], fun _ => hGc, by simp⟩
  obtain ⟨J', hJ', -⟩ := MMP.Intersection.existsUnique_isMultiplierIdeal sX hXs
    (MMP.Intersection.CartierDivisorWithCoeffs.ofDivisor ℝ Gc)
  have hJ'eq := MMP.Intersection.IsMultiplierIdeal.eq_multiplierIdealSections_id_neg hXs hGc hJ'
  have hDeff := MMP.Intersection.isEffective_of_isWeilRDivisorOf hXv hXs hDc hD.1
  obtain ⟨w', hw'⟩ := exists_isWeilRDivisorOf_aux
    (MMP.Intersection.CartierDivisorWithCoeffs.ofDivisor ℝ Gc - Dc)
  have hDD' := MMP.Intersection.isEffective_of_isWeilRDivisorOf hXv hXs hw'
    (fun P => by
      have h1 := hw'.coeff_eq_primeDivisorOrderR P
      have h2 := hwG.coeff_eq_primeDivisorOrderR P
      have h3 := hDc.coeff_eq_primeDivisorOrderR P
      rw [h1, map_sub, ← h2, ← h3]
      have : D P ≤ ((⌈D P⌉ : ℤ) : ℝ) := Int.le_ceil _
      simp [Divisor.coeff_toRDivisor, wG]
      simpa [DivisorWithCoeffs.coeff_apply, Finsupp.mapRange_apply] using this)
  have hsub := MMP.Intersection.IsMultiplierIdeal.subset_of_isEffective_sub hXv hXs hDeff hDD'
    hJ hJ'
  obtain ⟨U, hxU, φ, hφ⟩ := MMP.Fourfold.isCartier_of_isSmoothScheme hXs wG x
  let Z₀ : irreducibleComponents X :=
    ⟨Set.univ, by rw [irreducibleComponents_eq_singleton]; rfl⟩
  have hg0 : MMP.Threefold.Mori.Helpers.evalFF Z₀ (φ : RationalFunctions X) ≠ 0 :=
    (φ.isUnit.map (MMP.Threefold.Mori.Helpers.evalFF Z₀)).ne_zero
  set g := MMP.Threefold.Mori.Helpers.evalFF Z₀ (φ : RationalFunctions X)
  have hgJ' : g ∈ J' U := by
    rw [hJ'eq]
    refine ⟨fun h => ?_, fun P hP => ?_⟩
    · exfalso
      have : x ∈ (𝟙 X) ⁻¹ᵁ U := hxU
      rw [h] at this
      exact this
    · rw [PrimeDivisor.valuationOver_apply, functionFieldMap_id_apply,
        PrimeDivisor.divisorialValuation_eq_exp_neg_ord _ hg0, WithZero.exp_le_exp]
      have h1 := hφ P hP
      rw [MMP.Threefold.Mori.Helpers.ord_eq_scheme_ord] at h1
      have hc : P.component = Z₀ :=
        Subsingleton.elim (h := MMP.Threefold.Mori.Helpers.subsingleton_irreducibleComponents) _ _
      rw [hc] at h1
      rw [DivisorWithCoeffs.coeff_neg, h1]
  refine ⟨U, hxU, g, ⟨fun h => ?_, fun y hy => ⟨U, hy, le_rfl,
    AddSubmonoid.subset_closure ⟨D, hD, Dc, hDc, J, hJ, hsub U hgJ'⟩⟩⟩, hg0⟩
  subst h
  exfalso
  exact hxU

end RDivisor

end MMP.Mori
