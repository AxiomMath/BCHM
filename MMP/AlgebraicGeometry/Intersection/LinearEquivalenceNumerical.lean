module

public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalenceOver
public import MMP.AlgebraicGeometry.Intersection.NumericalEquivalenceOver
public import MMP.AlgebraicGeometry.Intersection.CurveDegreeBridge
public import MMP.Combinatorics.WeightedGraph.ChainDeterminant
public import MMP.AlgebraicGeometry.ProjectiveBundle.UniversalProperty
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Intersection.OneCyclePushforward
public import MMP.AlgebraicGeometry.Singularities.Surface.LogSurfaceGerm
public import MMP.AlgebraicGeometry.Intersection.ContractedCurveDegree

/-!
# `ℝ`-linear equivalence over a base implies numerical equivalence over it

Let `π : X ⟶ U` be a morphism from a normal `k`-scheme `X`. If two `ℝ`-divisors satisfy
`D ∼_{ℝ,U} D'`, then `D ≡_U D'`: the difference `D - D'` is a real combination of principal
divisors and of Cartier divisors `L` with `𝒪_X(L) ≅ π^* 𝒩`, so it is `ℝ`-Cartier, and each such
summand has degree zero on every proper curve contracted by `π`.

## Main results

* `RDivisor.RLinearlyEquivalentOver.isWeilNumericallyEquivalentOver`: `D ∼_{ℝ,U} D'` implies
  `D ≡_U D'`.

## Implementation notes

In [BCHM] the result is stated for a proper morphism of normal varieties and `ℝ`-Cartier divisors
`D, D'`. None of this is needed: `X` is a locally Noetherian, quasi-compact normal scheme with a
structure morphism to `Spec k`, `U` is an arbitrary scheme, `π` an arbitrary morphism, and `D, D'`
arbitrary `ℝ`-divisors (only their difference has to be `ℝ`-Cartier, which follows from the
hypothesis).

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RDivisor

open MMP.Mori MMP.Flips

variable {k : Type u} [Field k] {X U : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

/-- If `D ∼_{ℝ,U} D'` along `π : X ⟶ U`, then `D ≡_U D'`. -/
@[mmp "lem_bcv_model_linear_numerical"]
public theorem RLinearlyEquivalentOver.isWeilNumericallyEquivalentOver {π : X ⟶ U}
    {D D' : RDivisor X} (h : RLinearlyEquivalentOver π D D') :
    MMP.Flips.IsWeilNumericallyEquivalentOver k sX π D D' := by
  obtain ⟨n, l, r, φ, s, L, hL, hD⟩ := h
  let L' : Fin (n + l) → Divisor X := Fin.append (fun i => principalDivisor (φ i)) L
  let r' : Fin (n + l) → ℝ := Fin.append r s
  have hcart : ∀ j, (L' j).IsCartier := fun j =>
    Fin.addCases (motive := fun j => (L' j).IsCartier)
      (fun i => by simpa [L'] using Divisor.isCartier_principalDivisor (φ i))
      (fun i => by simpa [L'] using (hL i).1) j
  have hpres : D - D' = ∑ j, r' j • Divisor.toRDivisor (L' j) := by
    rw [hD, Fin.sum_univ_add]
    simp [r', L']
  have hc : MMP.Flips.IsCartierCombination (D - D') :=
    ⟨n + l, r', L', hcart, by rw [hpres]; simp [toRDivisor_eq_mapCoeffs]⟩
  refine ⟨hc, ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩,
    fun C hC m₁ r₁ L₁ x₁ m₂ r₂ L₂ x₂ h1 h2 => ?_⟩
  have h0 : IsRIntersectionNumber k sX (0 : RDivisor X) (Fin.elim0 : Fin 0 → ℝ)
      (Fin.elim0 : Fin 0 → Divisor X) C 0 :=
    ⟨fun j => j.elim0, Fin.elim0, by simp, fun j => j.elim0, by simp⟩
  have hx₂ : x₂ = 0 :=
    (MMP.Flips.IsRIntersectionNumber.eq_and_linear k sX C).1 _ r₂ L₂ _ _ x₂ 0 h2 h0
  have hdeg : ∀ j, IsCartierIntersectionNumber k sX C (L' j) (hcart j) 0 := fun j => by
    rw [isCartierIntersectionNumber_iff_eq_degreeOn]
    refine Fin.addCases (motive := fun j => 0 = (L' j).degreeOn k sX C.ι C.dim_le (hcart j))
      (fun i => ?_) (fun i => ?_) j
    · have hp := Divisor.linearlyEquivalent_principalDivisor_zero (φ i)
      have := MMP.Flips.Divisor.degreeOn_eq_zero_of_linearlyEquivalent sX C.ι C.dim_le
        (Divisor.isCartier_principalDivisor (φ i)) hp
      simpa [L'] using this.symm
    · obtain ⟨-, N, hN, ⟨e⟩⟩ := hL i
      haveI : SheafOfModules.IsInvertible U.presheaf U.ringCatSheaf.2 N := hN
      have := Divisor.degreeOn_eq_zero_of_iso_pullback (k := k) (sX := sX) (hL i).1 N e C hC
      simpa [L'] using this.symm
  have h3 : IsRIntersectionNumber k sX (D - D') r' L' C 0 :=
    ⟨hcart, fun _ => 0, hpres, hdeg, by simp⟩
  rw [hx₂, (MMP.Flips.IsRIntersectionNumber.eq_and_linear k sX C).1 _ r₁ L₁ r' L' x₁ 0 h1 h3]

end MMP.Mori.RDivisor
