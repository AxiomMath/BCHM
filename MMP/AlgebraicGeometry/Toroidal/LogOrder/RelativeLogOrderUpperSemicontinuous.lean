module
public import MMP.AlgebraicGeometry.Toroidal.LogOrder.RelativeLogOrder

/-!
# Upper semicontinuity of the logarithmic order

Let `f : W ⟶ B` be a morphism of schemes, `D_W` a boundary ideal sheaf on `W` and `ℐ` an ideal
sheaf on `W`. For every integer `a ≥ 1`, the locus of points `w` with `logOrder f D_W ℐ w ≥ a` is
the closed subset `V(𝒟^{(≤ a-1)}_{W/B}(ℐ))`, the support of the derivative ideal
`logDerivativeIdeal f D_W (a - 1) ℐ`. In particular the logarithmic order is upper semicontinuous.

## Main results

* `setOf_le_logOrder_eq_support`: for `a ≥ 1`, the set `{w | a ≤ logOrder f D_W ℐ w}` is the
  support of `logDerivativeIdeal f D_W (a - 1) ℐ`.

## Implementation notes

* The zero locus `V(𝒥)` of an ideal sheaf is `AlgebraicGeometry.Scheme.IdealSheafData.support`,
  which is a closed subset by construction; so the statement contains the closedness of the
  locus.
* The equality holds for any morphism `f`, any boundary ideal `D_W` and any ideal sheaf `ℐ`: the
  derivative ideals increase with the order, and the stalk of an ideal sheaf at `w` is the unit
  ideal exactly off its support. Log smoothness and coherence are therefore not assumed.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

private theorem logDerivativeIdeal_mono_order {W B : Scheme.{u}} (f : W ⟶ B)
    (DW I : W.IdealSheafData) {j k : ℕ} (h : j ≤ k) :
    logDerivativeIdeal f DW j I ≤ logDerivativeIdeal f DW k I := by
  unfold logDerivativeIdeal
  refine sInf_le_sInf ?_
  intro J hJ W₀ l hl hδ V g hg
  exact hJ W₀ l (hl.trans h) hδ V g hg

private theorem stalk_eq_top_iff_notMem_support' {X : Scheme.{u}} (I : X.IdealSheafData)
    (x : X) : IdealSheafData.stalk I x = ⊤ ↔ x ∉ I.support := by
  have : IdealSheafData.stalk I x = I.stalkIdeal x := by
    unfold IdealSheafData.stalk Scheme.IdealSheafData.stalkIdeal
    rw [iSup_subtype']
    rfl
  rw [this, I.stalkIdeal_eq_top_iff]

/-- *Upper semicontinuity of the logarithmic order*: for `a ≥ 1`, the locus of points where the
relative logarithmic order `logord_{ℐ/B}` is at least `a` is the closed subset
`V(𝒟^{(≤ a-1)}_{W/B}(ℐ))`, the support of the derivative ideal of order `a - 1`. -/
@[mmp "lem_tzn1_or_log_order_usc"]
public theorem setOf_le_logOrder_eq_support {W B : Scheme.{u}} (f : W ⟶ B)
    (DW I : W.IdealSheafData) {a : ℕ} (ha : 1 ≤ a) :
    {w : W | (a : ℕ∞) ≤ logOrder f DW I w} =
      ((logDerivativeIdeal f DW (a - 1) I).support : Set W) := by
  ext w
  simp only [Set.mem_setOf_eq, SetLike.mem_coe]
  unfold logOrder
  rw [le_iInf₂_iff]
  simp only [stalk_eq_top_iff_notMem_support']
  constructor
  · intro h
    by_contra hw
    have := h (a - 1) hw
    have h2 : a ≤ a - 1 := by exact_mod_cast this
    omega
  · intro hw j hj
    by_contra hlt
    have hjl : j ≤ a - 1 := by
      have : j < a := by exact_mod_cast (not_le.1 hlt)
      omega
    exact hj (Scheme.IdealSheafData.support_antitone
      (logDerivativeIdeal_mono_order f DW I hjl) hw)

end MMP

end
