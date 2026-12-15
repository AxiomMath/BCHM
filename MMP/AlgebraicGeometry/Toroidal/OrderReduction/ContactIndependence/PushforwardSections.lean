module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.CentreSectionsAgree
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.CentreSectionsAgree

/-!
# Equal ideals of sections of pushforwards of pairs

Let `(W, D_W, f)` be a log smooth `B`-scheme, `H ⊆ W` a `B`-submanifold of codimension `1`
(`IsSubmanifoldOverBase`), and `(L₁, d₁)`, `(L₂, d₂)` two pairs on `H` with
`J_e(L₁, d₁) = J_e(L₂, d₂)` for every `e ∈ ℤ` (`weightedSectionIdeal`). If `(K_j, d_j)` is a
pushforward of `(L_j, d_j)` to `W` (`IsCentrePushforward`) for `j = 1, 2`, then
`J_e(K₁, d₁) = J_e(K₂, d₂)` for every `e ∈ ℤ`. Near a point of `H`, a section lies in
`J_e(K_j, d_j)` exactly when its iterated derivatives of order `i` transversal to `H` restrict
into `J_{e-i}(L_j, d_j)` (`IsCentrePushforward.mem_comap_weightedSectionIdeal_iff`), and
`J_{e-i}(L_j, d_j)` does not depend on `j`. Away from `H`, the ideals `K₁` and `K₂` are the unit
ideal.

## Main results

* `IsCentrePushforward.weightedSectionIdeal_eq_of_weightedSectionIdeal_eq`: pushforwards of
  pairs with equal ideals of sections have equal ideals of sections.

## Implementation notes

* Unlike [ATW_relative], §4, the pairs `(L₁, d₁)` and `(L₂, d₂)` are not assumed to be centres
  on `(H, (D_W ∩ H)_red, f|_H)`; the hypotheses are only that `(K₁, d₁)` and `(K₂, d₂)` are
  centres on `W` satisfying `IsCentrePushforward`.
* The base field `k` is any field of characteristic zero, as in
  `IsCentrePushforward.mem_comap_weightedSectionIdeal_iff`, rather than `ℂ` as in [ATW_relative].

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW_relative], §4
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace MMP

/-- **Pushforwards of pairs with equal ideals of sections.** Let `H` be a `B`-submanifold of
codimension `1` of a log smooth `B`-scheme `(W, D_W, f)` over a field of characteristic zero, and
`(L₁, d₁)`, `(L₂, d₂)` pairs on `H` with `J_e(L₁, d₁) = J_e(L₂, d₂)` for all `e ∈ ℤ`. If
`(K₁, d₁)` and `(K₂, d₂)` are pushforwards to `W` of `(L₁, d₁)` and `(L₂, d₂)`, then
`J_e(K₁, d₁) = J_e(K₂, d₂)` for every `e ∈ ℤ`. -/
@[mmp "lem_tzn1_al_contact_independence_pushforward_sections"]
public theorem IsCentrePushforward.weightedSectionIdeal_eq_of_weightedSectionIdeal_eq
    {k : Type u} [Field k] [CharZero k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW H : W.IdealSheafData} {L₁ L₂ : H.subscheme.IdealSheafData} {K₁ K₂ : W.IdealSheafData}
    {d₁ d₂ : ℕ} (hW : IsLogSmoothOver sB DB f DW) (hH : IsSubmanifoldOverBase sB DB f DW H 1)
    (hL : ∀ e : ℤ, weightedSectionIdeal L₁ d₁ e = weightedSectionIdeal L₂ d₂ e)
    (h₁ : IsCentrePushforward sB DB f DW H L₁ K₁ d₁)
    (h₂ : IsCentrePushforward sB DB f DW H L₂ K₂ d₂) (e : ℤ) :
    weightedSectionIdeal K₁ d₁ e = weightedSectionIdeal K₂ d₂ e := by
  have hred : ∀ (K : W.IdealSheafData) (d : ℕ),
      weightedSectionIdeal K d e = weightedSectionIdeal K d (e.toNat : ℤ) := fun K d => by
    simp only [weightedSectionIdeal, Int.toNat_natCast]
  rw [hred K₁ d₁, hred K₂ d₂]
  generalize e.toNat = n
  have key : ∀ w : W, ∃ V : W.affineOpens, w ∈ V.1 ∧
      (weightedSectionIdeal K₁ d₁ (n : ℤ)).ideal V =
        (weightedSectionIdeal K₂ d₂ (n : ℤ)).ideal V := by
    intro w
    by_cases hw : w ∈ H.support
    · obtain ⟨A, hA, hwA, h, hh, D, hD, hDh⟩ := SectionsAgreeAux.exists_local_data hW hH hw
      haveI : IsAffine A.toScheme := hA
      let V0 : A.toScheme.affineOpens := ⟨⊤, isAffineOpen_top _⟩
      have hcomap : ((weightedSectionIdeal K₁ d₁ n).comap A.ι).ideal V0 =
          ((weightedSectionIdeal K₂ d₂ n).comap A.ι).ideal V0 := by
        refine Ideal.ext fun g => ?_
        rw [h₁.mem_comap_weightedSectionIdeal_iff hW hH A h hh D hD hDh n V0 g,
          h₂.mem_comap_weightedSectionIdeal_iff hW hH A h hh D hD hDh n V0 g]
        refine forall_congr' fun i => imp_congr_right fun _ => ?_
        rw [hL ((n - i : ℕ) : ℤ)]
      refine ⟨⟨A.ι ''ᵁ ⊤, V0.2.image_of_isOpenImmersion A.ι⟩, ?_, ?_⟩
      · show w ∈ A.ι ''ᵁ ⊤
        rw [Scheme.Opens.ι_image_top]
        exact hwA
      · rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
          Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion] at hcomap
        exact Ideal.comap_injective_of_surjective _
          (ConcreteCategory.bijective_of_isIso (A.ι.appIso ⊤).inv).2 hcomap
    · have hd₁ : 0 < d₁ := h₁.isToroidalCentre.pos
      have hd₂ : 0 < d₂ := h₂.isToroidalCentre.pos
      have hw₁ : w ∈ K₁.support.compl := fun h =>
        hw (SectionsAgreeAux.support_le_of_isCentrePushforward h₁ h)
      have hw₂ : w ∈ K₂.support.compl := fun h =>
        hw (SectionsAgreeAux.support_le_of_isCentrePushforward h₂ h)
      obtain ⟨V, hV, hwV, hsub⟩ := exists_isAffineOpen_mem_and_subset (X := W) (x := w)
        (U := K₁.support.compl ⊓ K₂.support.compl) ⟨hw₁, hw₂⟩
      refine ⟨⟨V, hV⟩, hwV, ?_⟩
      rw [SectionsAgreeAux.weightedSectionIdeal_ideal_eq_top K₁ hd₁ ⟨V, hV⟩
          (SectionsAgreeAux.ideal_eq_top_of_le_compl K₁ ⟨V, hV⟩ fun x hx => (hsub hx).1) n,
        SectionsAgreeAux.weightedSectionIdeal_ideal_eq_top K₂ hd₂ ⟨V, hV⟩
          (SectionsAgreeAux.ideal_eq_top_of_le_compl K₂ ⟨V, hV⟩ fun x hx => (hsub hx).2) n]
  choose V hwV hV using key
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top V ?_ hV
  rw [eq_top_iff]
  intro x _
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨x, hwV x⟩

end MMP

end
