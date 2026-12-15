module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalContact.Datum
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalContact.DatumExists

/-!
# Finite maximal contact data on quasi-compact schemes

Let `k` be a field of characteristic zero, `B` a `k`-scheme with a divisor `DB`, and `W` a
quasi-compact scheme with a morphism `f : W ⟶ B` and an ideal sheaf `DW` such that `(W, DW)` is log
smooth over `(B, DB)`. Every marked ideal `𝔞` on `W` of maximal order
(`MarkedIdeal.HasMaximalLogOrder`) with `1 ≤ 𝔞.m` has a maximal contact datum
(`MarkedIdeal.MaximalContactDatum`) whose index set is finite.

The index set of a maximal contact datum is an arbitrary type, and a maximal contact datum exists
for every marked ideal `𝔞` of maximal order with `1 ≤ 𝔞.m` on any log smooth `B`-scheme
(`MarkedIdeal.HasMaximalLogOrder.nonempty_maximalContactDatum`). When `W` is quasi-compact,
finitely many of the open sets of a maximal contact datum cover `W`, and restricting the datum to
the indices of a finite subcover gives a maximal contact datum with finite index set.

## Main results

* `MarkedIdeal.HasMaximalLogOrder.exists_maximalContactDatum_finite`: on a quasi-compact log smooth
  `B`-scheme, a marked ideal `𝔞` of maximal order with `1 ≤ 𝔞.m` has a maximal contact datum with
  finite index type.

## Implementation notes

* Quasi-compactness of `W` is `[CompactSpace W]`, and finiteness of the index set of a maximal
  contact datum `𝔡` is `Finite 𝔡.ι`.
* The proof of `MarkedIdeal.HasMaximalLogOrder.exists_maximalContactDatum_finite` passes to a
  finite subcover of an arbitrary maximal contact datum. In [ATW20, §7.3.3] the quasi-compact
  support of `𝔞` is covered by finitely many neighbourhoods carrying maximal contacts.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185][ATW19], §2.9
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW20], §7.3.3
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

namespace MarkedIdeal

/-- A marked ideal `𝔞` of maximal order with `1 ≤ 𝔞.m` on a quasi-compact log smooth `B`-scheme
`(W, DW, f)` in characteristic zero has a maximal contact datum whose index set is finite. -/
@[mmp "lem_tzn1_al_contact_datum_exists_finite"]
public theorem HasMaximalLogOrder.exists_maximalContactDatum_finite {k : Type u} [Field k]
    [CharZero k] {B W : Scheme.{u}} [CompactSpace W] {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (hW : IsLogSmoothOver sB DB f DW) {𝔞 : MarkedIdeal W}
    (h𝔞 : 𝔞.HasMaximalLogOrder f DW) (h𝔞₁ : 1 ≤ 𝔞.m) :
    ∃ 𝔡 : MaximalContactDatum sB DB f DW 𝔞, Finite 𝔡.ι := by
  obtain ⟨𝔡⟩ := h𝔞.nonempty_maximalContactDatum hW h𝔞₁
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun α ↦ (𝔡.U α : Set W))
    (fun α ↦ (𝔡.U α).isOpen) fun w _ ↦ by
      have hw : w ∈ ⨆ α, 𝔡.U α := by rw [𝔡.iSup_eq_top]; trivial
      exact Set.mem_iUnion.2 (TopologicalSpace.Opens.mem_iSup.1 hw)
  refine ⟨{ ι := t
            U := fun α ↦ 𝔡.U α.1
            iSup_eq_top := ?_
            H := fun α ↦ 𝔡.H α.1
            isMaximalContact := fun α ↦ 𝔡.isMaximalContact α.1 }, inferInstance⟩
  refine eq_top_iff.2 fun w _ ↦ ?_
  obtain ⟨α, hα, hw⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ w))
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨α, hα⟩, hw⟩

end MarkedIdeal

end MMP

end
