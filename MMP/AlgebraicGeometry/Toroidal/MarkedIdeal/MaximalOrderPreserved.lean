module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Admissible
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Transform
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.MaximalOrder
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.MaximalOrderCriterion
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.DerivativeAdmissible
import all MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.DerivativeIdeal.ControlledTransform
import all MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.HomogenizedSumTransform
import all MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.DerivativeTransform
import all MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.MaximalContactTransform
import all MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.DerivativeAdmissible

/-!
# Maximal order is preserved by admissible cobordant sequences

Let `(ℐ, a)` be a marked ideal on a log smooth `B`-scheme `(W, D_W, f)` over a field of
characteristic zero, and let `σ` be an `(ℐ, a)`-admissible cobordant sequence
`W_n → ⋯ → W_0 = W` (`MarkedIdeal.IsAdmissible`). If `(ℐ, a)` has maximal order
(`MarkedIdeal.HasMaximalLogOrder`), then so does its transform `σ^c(ℐ, a) = (ℐ_n, a)`
(`MarkedIdeal.transform`) on the log smooth `B`-scheme `W_n`, with its own structure morphism and
boundary [ATW19, Proposition 5].

## Main results

* `MarkedIdeal.HasMaximalLogOrder.transform`: if `(ℐ, a)` has maximal order and `S` is
  `(ℐ, a)`-admissible, then the transform of `(ℐ, a)` along `S` has maximal order.

## Implementation notes

* Maximal order of the transform is measured on the last scheme `X = W_n` of the sequence, with
  the structure morphism `X ⟶ B` and boundary ideal carried by the sequence.
* Log smoothness of `W` is part of the datum of a cobordant sequence, so it is not a separate
  hypothesis.

## References

* [ATW19] D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal
  orbifolds*, arXiv:1709.03185
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

namespace MaxOrderPresAux

/-- The transform of the unit ideal along a cobordant sequence is the unit ideal. -/
private theorem top_le_transform {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) (a : ℕ) :
    (⊤ : X.IdealSheafData) ≤ S.transform (⊤ : W.IdealSheafData) a := by
  induction S with
  | nil hW => exact le_rfl
  | snoc S K d hK cK cW σ t act' hb sσ st hX' hact' ih =>
    refine le_trans ?_ (Resolution.le_idealColon _ _)
    refine le_trans ?_ (Scheme.IdealSheafData.comap_mono σ ih)
    exact (Scheme.IdealSheafData.comap_top σ).ge

end MaxOrderPresAux

/-- **Maximal order is preserved.** Over a field of characteristic zero, if the marked ideal
`(ℐ, a)` on `W` has maximal order and the cobordant sequence `S` is `(ℐ, a)`-admissible, then the
transform `S^c(ℐ, a)` has maximal order on the last scheme of `S`. -/
@[mmp "lem_tzn1_mk_maximal_order_preserved"]
public theorem MarkedIdeal.HasMaximalLogOrder.transform {k : Type u} [Field k] [CharZero k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {𝔞 : MarkedIdeal W} {S : CobordantSequence sB DB f DW n X fX DX act s}
    (h : 𝔞.HasMaximalLogOrder f DW) (hS : 𝔞.IsAdmissible S) :
    (𝔞.transform S).HasMaximalLogOrder fX DX := by
  have hW := DerivAdmissibleAux.logSmooth_base S
  rw [MarkedIdeal.hasMaximalLogOrder_iff_logDerivativeIdeal_eq_top] at h ⊢
  obtain ⟨ℐ', h'⟩ := hS
  have hA := (stepsAdmissible_of_isAdmissible h').2
  have hFT : CbFlemAux.FT f DW (fun _ => Set.univ) := fun y =>
    MaxContactAux.exists_local_generators hW y
  have hAj : ∀ j ≤ 𝔞.m, StepsAdmissible S
      (logDerivativeIdeal f DW j 𝔞.I (fun _ => Set.univ)) (𝔞.m - j) :=
    fun j _ => DerivAdmissibleAux.derivative_steps hW S 𝔞.I 𝔞.m j hA
  have E := DerivTransformAux.main_aux (fun _ => Set.univ) hFT S 𝔞.I 𝔞.m 𝔞.m le_rfl hA hAj
  have hm : logDerivativeIdeal f DW 𝔞.m 𝔞.I (fun _ => Set.univ) = ⊤ := h
  have h1 : ⊤ ≤ logDerivativeIdeal fX DX 𝔞.m (S.transform 𝔞.I 𝔞.m)
      (DerivTransformAux.famRec (fun _ => Set.univ) S) := by
    rw [E]
    refine le_trans ?_ (le_iSup₂ (f := fun (j : ℕ) (_ : j ≤ 𝔞.m) =>
      S.transform (logDerivativeIdeal f DW j 𝔞.I (fun _ => Set.univ)) (𝔞.m - j)) 𝔞.m le_rfl)
    rw [hm]
    exact MaxOrderPresAux.top_le_transform S _
  have h2 : logDerivativeIdeal fX DX 𝔞.m (S.transform 𝔞.I 𝔞.m)
      (DerivTransformAux.famRec (fun _ => Set.univ) S) ≤
      logDerivativeIdeal fX DX 𝔞.m (S.transform 𝔞.I 𝔞.m) (fun _ => Set.univ) :=
    CbFlemAux.logDerivativeIdeal_mono _ _ _ le_rfl fun _ => Set.subset_univ _
  exact top_le_iff.1 (h1.trans h2)

end MMP
