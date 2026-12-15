module
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.MaximalOrder

/-!
# A criterion for maximal logarithmic order

Let `f : W ⟶ B` be a morphism of schemes, `D_W` an ideal sheaf on `W` and `(ℐ, a)` a marked
ideal on `W`. Then `(ℐ, a)` has maximal order, i.e. `logord_{ℐ/B}(w) ≤ a` at every point `w ∈ W`,
if and only if the derivative ideal `𝒟^{(≤ a)}_{W/B}(ℐ)` is the unit ideal `𝒪_W`.

## Main results

* `MarkedIdeal.hasMaximalLogOrder_iff_logDerivativeIdeal_eq_top`: `(ℐ, a)` has maximal order if
  and only if `𝒟^{(≤ a)}_{W/B}(ℐ) = 𝒪_W`.

## Implementation notes

* The unit ideal `𝒪_W` is the top element `⊤` of the lattice `W.IdealSheafData`.
* The equivalence holds for any morphism `f` and any boundary ideal `D_W`: the derivative ideals
  increase with the order, so `logord_{ℐ/B}(w) ≤ a` says that the stalk of
  `𝒟^{(≤ a)}_{W/B}(ℐ)` at `w` is the unit ideal, and an ideal sheaf whose stalks are all unit
  ideals has empty support, hence is the unit ideal. In particular `(W, D_W, f)` need not be log
  smooth.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185], §3.7
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

namespace MarkedIdeal

private theorem stalk_eq_stalkIdeal' {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) :
    IdealSheafData.stalk I x = I.stalkIdeal x := by
  unfold IdealSheafData.stalk Scheme.IdealSheafData.stalkIdeal
  rw [iSup_subtype']
  rfl

private theorem stalk_eq_top_iff' {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) :
    IdealSheafData.stalk I x = ⊤ ↔ x ∉ I.support := by
  rw [stalk_eq_stalkIdeal', I.stalkIdeal_eq_top_iff]

private theorem stalk_mono' {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I ≤ J) (x : X) :
    IdealSheafData.stalk I x ≤ IdealSheafData.stalk J x := by
  unfold IdealSheafData.stalk
  exact iSup_mono fun U ↦ iSup_mono fun hs ↦ Ideal.map_mono (h U)

private theorem logDerivativeIdeal_mono' {W B : Scheme.{u}} (f : W ⟶ B) (DW : W.IdealSheafData)
    (I : W.IdealSheafData) {b c : ℕ} (h : b ≤ c) :
    logDerivativeIdeal f DW b I ≤ logDerivativeIdeal f DW c I := by
  unfold logDerivativeIdeal
  exact sInf_le_sInf fun J hJ W₀ l hl hδ V g hg ↦ hJ W₀ l (hl.trans h) hδ V g hg

private theorem logOrder_le_iff' {W B : Scheme.{u}} (f : W ⟶ B) (DW : W.IdealSheafData)
    (I : W.IdealSheafData) (m : ℕ) (w : W) :
    logOrder f DW I w ≤ m ↔ IdealSheafData.stalk (logDerivativeIdeal f DW m I) w = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ iInf₂_le m h⟩
  have h1 : logOrder f DW I w < ((m + 1 : ℕ) : ℕ∞) :=
    h.trans_lt (by exact_mod_cast Nat.lt_succ_self m)
  unfold logOrder at h1
  obtain ⟨a, h2⟩ := iInf_lt_iff.1 h1
  obtain ⟨ha, h3⟩ := iInf_lt_iff.1 h2
  have : a ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast h3)
  rw [eq_top_iff, ← ha]
  exact stalk_mono' (logDerivativeIdeal_mono' f DW I this) w

/-- A marked ideal `(ℐ, a)` on a `B`-scheme `f : W ⟶ B` with boundary ideal `D_W` has maximal
order if and only if the derivative ideal `𝒟^{(≤ a)}_{W/B}(ℐ)` is the unit ideal `𝒪_W`. -/
@[mmp "lem_tzn1_mk_maximal_order_criterion"]
public theorem hasMaximalLogOrder_iff_logDerivativeIdeal_eq_top {W B : Scheme.{u}} (f : W ⟶ B)
    (DW : W.IdealSheafData) (a : MarkedIdeal W) :
    a.HasMaximalLogOrder f DW ↔ logDerivativeIdeal f DW a.m a.I = ⊤ := by
  rw [← Scheme.IdealSheafData.support_eq_bot_iff, TopologicalSpace.Closeds.ext_iff]
  simp only [TopologicalSpace.Closeds.coe_bot, Set.eq_empty_iff_forall_notMem]
  exact forall_congr' fun w ↦ (logOrder_le_iff' f DW a.I a.m w).trans (stalk_eq_top_iff' _ w)

end MarkedIdeal

end MMP

end
