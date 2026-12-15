module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Equivalence
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.OrderReduction

/-!
# Order reductions of equivalent marked ideals

Let `𝔞` and `𝔟` be marked ideals on a scheme `W` over `B` which are equivalent
(`MarkedIdeal.IsEquivalent`). A cobordant sequence (`CobordantSequence`) on `W` is an order
reduction (`MarkedIdeal.IsOrderReduction`) of `𝔞` if and only if it is an order reduction of `𝔟`.

## Main results

* `MarkedIdeal.IsEquivalent.isOrderReduction_iff`: for equivalent marked ideals `𝔞` and `𝔟`, a
  cobordant sequence is an order reduction of `𝔞` if and only if it is an order reduction of `𝔟`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185], §5.1
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §5.2
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

namespace MarkedIdeal

private theorem isLogSmoothOver_of_cobordantSequence {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW n X fX DX act s) : IsLogSmoothOver sB DB f DW := by
  induction S with
  | nil hW => exact hW
  | snoc S _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih

private theorem exists_transport {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW n X fX DX act s)
    (f₂ : W ⟶ B) (DW₂ : W.IdealSheafData) (hf : f₂ = f) (hD : DW₂ = DW) :
    ∃ S₂ : CobordantSequence sB DB f₂ DW₂ n X fX DX act s, ∀ 𝔠 : MarkedIdeal W,
      (𝔠.IsAdmissible S₂ ↔ 𝔠.IsAdmissible S) ∧ 𝔠.transform S₂ = 𝔠.transform S := by
  subst hf hD
  exact ⟨S, fun _ ↦ ⟨Iff.rfl, rfl⟩⟩

/-- If the marked ideals `𝔞` and `𝔟` on `W` are equivalent relative to `f : W ⟶ B` and `DW`, then
a cobordant sequence `S` on `W` is an order reduction of `𝔞` if and only if it is an order
reduction of `𝔟`. -/
@[mmp "lem_tzn1_mk_equivalent_order_reduction"]
public theorem IsEquivalent.isOrderReduction_iff {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {𝔞 𝔟 : MarkedIdeal W} (h : IsEquivalent sB DB f DW 𝔞 𝔟)
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW n X fX DX act s) :
    𝔞.IsOrderReduction S ↔ 𝔟.IsOrderReduction S := by
  have hW := isLogSmoothOver_of_cobordantSequence S
  have hrad : (DW.comap (𝟙 W)).radical = DW := by
    rw [Scheme.IdealSheafData.comap_id]
    haveI := hW.isReduced
    have h1 := Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme DW DW.support rfl
    exact (h1.trans (Scheme.IdealSheafData.vanishingIdeal_support (I := DW))).symm
  obtain ⟨S₂, hS₂⟩ := exists_transport S (𝟙 W ≫ f) (DW.comap (𝟙 W)).radical
    (Category.id_comp f) hrad
  have e : ∀ 𝔠 : MarkedIdeal W, (⟨𝔠.I.comap (𝟙 W), 𝔠.m⟩ : MarkedIdeal W) = 𝔠 := by
    intro 𝔠
    rcases 𝔠 with ⟨I, m⟩
    simp [Scheme.IdealSheafData.comap_id]
  have h1 := h.1 (𝟙 W) S₂
  have h2 := h.2 (𝟙 W) S₂
  simp only [e] at h1 h2
  unfold IsOrderReduction
  rw [(hS₂ 𝔞).1, (hS₂ 𝔟).1, (hS₂ 𝔞).2, (hS₂ 𝔟).2] at *
  constructor
  · rintro ⟨ha, hs⟩
    obtain ⟨hb, hsub⟩ := h2 ha
    exact ⟨hb, Set.eq_empty_of_subset_empty (hs ▸ hsub)⟩
  · rintro ⟨hb, hs⟩
    obtain ⟨ha, hsub⟩ := h1 hb
    exact ⟨ha, Set.eq_empty_of_subset_empty (hs ▸ hsub)⟩

end MarkedIdeal

end MMP

end
