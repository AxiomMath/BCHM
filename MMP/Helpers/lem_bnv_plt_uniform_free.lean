module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.MMP.Fourfold.FixedParts
public import MMP.AlgebraicGeometry.Singularities.GenericSurfacePlaces
public import MMP.AlgebraicGeometry.FiberSpace.VerticalFibreDivisor

/-!
Helpers of card `lem_bnv_plt_uniform_free`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bnv_plt_uniform_free` is a card.
-/

@[expose] public section

namespace Helpers_lem_bnv_plt_uniform_free

open CategoryTheory AlgebraicGeometry
open MMP.Mori MMP.Flips MMP.Fourfold




section Aux

theorem toRDivisor_eq_mapCoeffs_aux {X : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] (L : Divisor X) :
    Divisor.toRDivisor L = L.mapCoeffs (Int.cast : ℤ → ℝ) Int.cast_zero := by
  ext E
  rw [Divisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_mapCoeffs]









theorem sum_powerset_weight_aux {d : ℕ} (c : Fin d → ℝ) (U : Finset (Fin d)) :
    ∑ t ∈ U.powerset, (∏ e ∈ t, c e) * ∏ e ∈ U \ t, (1 - c e) = 1 := by
  classical
  have := Finset.prod_add c (fun e => 1 - c e) U
  simpa using this.symm

theorem sum_powerset_weight_mul_aux {d : ℕ} (c a : Fin d → ℝ) (U : Finset (Fin d)) :
    ∑ t ∈ U.powerset, ((∏ e ∈ t, c e) * ∏ e ∈ U \ t, (1 - c e)) * ∑ e ∈ t, a e =
      ∑ e ∈ U, c e * a e := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | insert u U hu ih =>
    rw [Finset.sum_powerset_insert hu, Finset.sum_insert hu, ← ih]
    have h1 : ∀ t ∈ U.powerset, ((∏ e ∈ t, c e) * ∏ e ∈ insert u U \ t, (1 - c e)) *
        ∑ e ∈ t, a e = (1 - c u) * (((∏ e ∈ t, c e) * ∏ e ∈ U \ t, (1 - c e)) *
        ∑ e ∈ t, a e) := by
      intro t ht
      have hut : u ∉ t := fun h => hu (Finset.mem_powerset.mp ht h)
      rw [Finset.insert_sdiff_of_notMem U hut, Finset.prod_insert (by simp [hu])]
      ring
    have h2 : ∀ t ∈ U.powerset, ((∏ e ∈ insert u t, c e) *
        ∏ e ∈ insert u U \ insert u t, (1 - c e)) * ∑ e ∈ insert u t, a e =
        c u * (((∏ e ∈ t, c e) * ∏ e ∈ U \ t, (1 - c e)) * (a u + ∑ e ∈ t, a e)) := by
      intro t ht
      have hut : u ∉ t := fun h => hu (Finset.mem_powerset.mp ht h)
      rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem hu, Finset.prod_insert hut,
        Finset.sum_insert hut]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← Finset.mul_sum, ← Finset.mul_sum]
    have h3 := sum_powerset_weight_aux c U
    have h4 : ∑ t ∈ U.powerset, ((∏ e ∈ t, c e) * ∏ e ∈ U \ t, (1 - c e)) *
        (a u + ∑ e ∈ t, a e) = a u + ∑ t ∈ U.powerset, ((∏ e ∈ t, c e) *
        ∏ e ∈ U \ t, (1 - c e)) * ∑ e ∈ t, a e := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h3]; ring
    rw [h4]; ring

/-- **Convex weights on the vertices of a parallelotope.** A point `v₀ + ∑ cₑ wₑ` with
`c ∈ [0,1]^d` is the convex combination of the vertices `v₀ + ∑_{e ∈ u} wₑ`, `u ⊆ {1, …, d}`. -/
theorem exists_vertex_weights_aux {d : ℕ} {c : Fin d → ℝ}
    (hc : c ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    ∃ l : Finset (Fin d) → ℝ, (∀ u, 0 ≤ l u) ∧ ∑ u, l u = 1 ∧
      ∀ a : Fin d → ℝ, ∑ u, l u * ∑ e ∈ u, a e = ∑ e, c e * a e := by
  classical
  have h0 : ∀ e, 0 ≤ c e := fun e => hc.1 e
  have h1 : ∀ e, 0 ≤ 1 - c e := fun e => sub_nonneg.2 (hc.2 e)
  refine ⟨fun u => (∏ e ∈ u, c e) * ∏ e ∈ Finset.univ \ u, (1 - c e), fun u => ?_, ?_,
    fun a => ?_⟩
  · exact mul_nonneg (Finset.prod_nonneg fun e _ => h0 e) (Finset.prod_nonneg fun e _ => h1 e)
  · calc _ = ∑ u ∈ (Finset.univ : Finset (Fin d)).powerset,
          (∏ e ∈ u, c e) * ∏ e ∈ Finset.univ \ u, (1 - c e) := by rw [Finset.powerset_univ]
      _ = 1 := sum_powerset_weight_aux c Finset.univ
  · calc _ = ∑ u ∈ (Finset.univ : Finset (Fin d)).powerset,
          ((∏ e ∈ u, c e) * ∏ e ∈ Finset.univ \ u, (1 - c e)) * ∑ e ∈ u, a e := by
          rw [Finset.powerset_univ]
      _ = _ := sum_powerset_weight_mul_aux c a Finset.univ







end Aux

end Helpers_lem_bnv_plt_uniform_free
