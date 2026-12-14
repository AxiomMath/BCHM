module

public import MMP.AlgebraicGeometry.Intersection.CurveProjectionFormula
public import MMP.AlgebraicGeometry.Intersection.RCartierPresentation
public import MMP.Combinatorics.WeightedGraph.ChainDeterminant

/-!
# Sums of relatively nef divisors, and nefness over an isomorphism

Let `X` be a normal locally noetherian scheme over a field `k` and `g : X ⟶ Y` a morphism. The
`g`-nef `ℝ`-divisors on `X` are closed under addition: concatenating presentations
`D₁ = ∑ⱼ rⱼ Lⱼ` and `D₂ = ∑ⱼ sⱼ Mⱼ` presents `D₁ + D₂`, and since `D · C` does not depend on the
presentation and is linear in `D`, `(D₁ + D₂) · C = D₁ · C + D₂ · C ≥ 0` on every curve `C`
contracted by `g`.

If `g` is an isomorphism, no proper curve is contracted by `g`: the closure of the generic point of
a curve contains a second point, since a curve is not a single point, and `g` is injective. So every
`ℝ`-Cartier divisor is `g`-nef.

## Main results

* `MMP.Flips.IsRelativelyNef.add`: the sum of two `g`-nef `ℝ`-divisors is `g`-nef.
* `MMP.Flips.IsCartierCombination.isRelativelyNef_of_isIso`: every `ℝ`-Cartier divisor is nef
  over an isomorphism.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [QuasiCompact sX]
  [IsLocallyNoetherian X] [IsNormal X]

/-- The sum of two `g`-nef `ℝ`-divisors is `g`-nef. -/
theorem IsRelativelyNef.add {g : X ⟶ Y} {D₁ D₂ : RDivisor X}
    (h₁ : IsRelativelyNef k sX g D₁) (h₂ : IsRelativelyNef k sX g D₂) :
    IsRelativelyNef k sX g (D₁ + D₂) := by
  obtain ⟨m₁, r₁, L₁, hL₁, hD₁, hn₁⟩ := h₁
  obtain ⟨m₂, r₂, L₂, hL₂, hD₂, hn₂⟩ := h₂
  refine ⟨m₁ + m₂, Fin.append r₁ r₂, Fin.append L₁ L₂,
    Fin.addCases (fun i => by simpa using hL₁ i) (fun i => by simpa using hL₂ i), ?_,
    fun C hC x hx => ?_⟩
  · rw [Fin.sum_univ_add, hD₁, hD₂]
    simp only [Fin.append_left, Fin.append_right]
  · have e₁ := isRIntersectionNumber_sum_mul_degreeOn D₁ r₁ L₁ hL₁ hD₁ C
    have e₂ := isRIntersectionNumber_sum_mul_degreeOn D₂ r₂ L₂ hL₂ hD₂ C
    have hsum := e₁.append 1 1 e₂
    simp only [one_smul, one_mul] at hsum
    rw [(IsRIntersectionNumber.eq_and_linear k sX C).1 _ _ _ _ _ _ _ hx hsum]
    exact add_nonneg (hn₁ C hC _ e₁) (hn₂ C hC _ e₂)

/-- The closure of the generic point of a proper curve contains a point other than it. -/
private theorem exists_mem_closure_point_ne (C : ProperCurve sX) :
    ∃ y ∈ closure ({C.point} : Set X), y ≠ C.point := by
  by_contra hcon
  push Not at hcon
  have : Subsingleton C.scheme := ⟨fun a b => C.ι.isEmbedding.injective (by
    have ha : C.ι a ∈ closure ({C.point} : Set X) := by rw [← C.range_ι]; exact ⟨a, rfl⟩
    have hb : C.ι b ∈ closure ({C.point} : Set X) := by rw [← C.range_ι]; exact ⟨b, rfl⟩
    rw [hcon _ ha, hcon _ hb])⟩
  have h0 := topologicalKrullDim_zero_of_discreteTopology C.scheme
  rw [C.dim_eq] at h0
  exact absurd h0 (by decide)

/-- An `ℝ`-Cartier divisor is nef over an isomorphism, which contracts no proper curve. -/
theorem IsCartierCombination.isRelativelyNef_of_isIso {D : RDivisor X}
    (hD : IsCartierCombination D) (g : X ⟶ Y) [IsIso g] : IsRelativelyNef k sX g D := by
  obtain ⟨m, r, L, hL, hDe⟩ := hD
  refine ⟨m, r, L, hL, by simpa only [toRDivisor_eq_mapCoeffs] using hDe, fun C hC x _ => ?_⟩
  obtain ⟨y, hy, hne⟩ := exists_mem_closure_point_ne C
  exact (hne (g.isOpenEmbedding.injective (hC y hy))).elim

end MMP.Flips

namespace Helpers_lem_bnv_negative_perturbation

open MMP.Flips MMP.Mori

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [QuasiCompact sX]
  [IsLocallyNoetherian X] [IsNormal X]

/-- A presentation of an `ℝ`-Cartier divisor computes an intersection number with every proper
curve. -/
@[deprecated MMP.Flips.isRIntersectionNumber_sum_mul_degreeOn (since := "2026-11-28")]
theorem exists_isRIntersectionNumber' {D : RDivisor X} {m : ℕ} (r : Fin m → ℝ)
    (L : Fin m → Divisor X) (hL : ∀ j, (L j).IsCartier)
    (hD : D = ∑ j, r j • Divisor.toRDivisor (L j)) (C : ProperCurve sX) :
    ∃ x, IsRIntersectionNumber k sX D r L C x :=
  ⟨_, isRIntersectionNumber_sum_mul_degreeOn D r L hL hD C⟩

end Helpers_lem_bnv_negative_perturbation
