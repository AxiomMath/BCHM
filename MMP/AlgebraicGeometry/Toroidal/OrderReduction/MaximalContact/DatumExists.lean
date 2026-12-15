module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalContact.Datum
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.MaximalContactExists
public import MMP.AlgebraicGeometry.Toroidal.LogOrder.RelativeLogOrderUpperSemicontinuous
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothDerivativeIdeals
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.DerivativeIdeal.ChartGeneratorsAux
import all MMP.AlgebraicGeometry.Toroidal.Submanifold.Defs

/-!
# Maximal contact data exist

Let `(W, D_W, f)` be a log smooth `B`-scheme over a field `k` of characteristic zero and
`(ℐ, a)` a marked ideal on `W` of maximal order (`MarkedIdeal.HasMaximalLogOrder`) with `a ≥ 1`.
Then `(ℐ, a)` has a maximal contact datum (`MarkedIdeal.MaximalContactDatum`): an open cover
`(U_α)` of `W`, indexed by an arbitrary type, with a maximal contact `H_α ⊆ U_α` for each
restriction `(ℐ|_{U_α}, a)`.

The support `S` of `(ℐ, a)` (`MarkedIdeal.logSupport`) is the zero locus of the log derivative
ideal `logDerivativeIdeal f D_W (a - 1) ℐ`, hence closed. On `U_0 = W ∖ S` the derivative
ideal is the unit ideal, so the empty subscheme is a maximal contact there. Every `w ∈ S` has an
open neighbourhood `U_w` with a maximal contact `H_w`, and `U_0` together with the `U_w` cover
`W`.

## Main results

* `MarkedIdeal.HasMaximalLogOrder.nonempty_maximalContactDatum`: a marked ideal of maximal order
  with `a ≥ 1` on a log smooth `B`-scheme has a maximal contact datum.

## Implementation notes

* The datum is indexed by `Option S`, with `none` standing for `U_0`.
* The ground field `k` is an arbitrary field of characteristic zero; the local maximal contacts
  `H_w` are given by `MarkedIdeal.HasMaximalLogOrder.exists_isMaximalContact`.

## References

* [ATW19] D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal
  orbifolds*, arXiv:1709.03185, §2.9
* [ATW20] D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and
  principalization of ideals*, arXiv:2003.03659, §7.3.3
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

namespace MarkedIdeal

/-- A marked ideal `(ℐ, a)` of maximal order with `a ≥ 1` on a log smooth `B`-scheme
`(W, D_W, f)` in characteristic zero has a maximal contact datum. -/
@[mmp "lem_tzn1_al_contact_datum_exists"]
public theorem HasMaximalLogOrder.nonempty_maximalContactDatum {k : Type u} [Field k]
    [CharZero k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (hW : IsLogSmoothOver sB DB f DW) {𝔞 : MarkedIdeal W}
    (h𝔞 : 𝔞.HasMaximalLogOrder f DW) (h𝔞₁ : 1 ≤ 𝔞.m) :
    Nonempty (MaximalContactDatum sB DB f DW 𝔞) := by
  classical
  set T := MMP.logDerivativeIdeal f DW (𝔞.m - 1) 𝔞.I with hT
  have hSmem : ∀ w : W, w ∈ T.support ↔ w ∈ 𝔞.logSupport f DW := by
    intro w
    have h1 := setOf_le_logOrder_eq_support f DW 𝔞.I h𝔞₁
    exact (Set.ext_iff.1 h1 w).symm
  have hex : ∀ x : (T.support : Set W), ∃ (U : W.Opens) (hwU : x.1 ∈ U)
      (H : U.toScheme.IdealSheafData),
      IsMaximalContact sB DB (U.ι ≫ f) (DW.comap U.ι) ⟨𝔞.I.comap U.ι, 𝔞.m⟩ H ∧
        (⟨x.1, hwU⟩ : U.toScheme) ∈ H.support := fun x =>
    HasMaximalLogOrder.exists_isMaximalContact hW h𝔞 h𝔞₁ ((hSmem x.1).1 x.2)
  choose Uf hwU Hf hmc _ using hex
  let U0 : W.Opens := ⟨(T.support : Set W)ᶜ, T.support.isClosed.isOpen_compl⟩
  have hrad := Helpers_lem_tzn1_cb_monomial_center_derivations_chart_generators.radical_comap_eq
    hW.isReduced U0.ι
  have hU0 : MMP.logDerivativeIdeal (U0.ι ≫ f) (DW.comap U0.ι) (𝔞.m - 1) (𝔞.I.comap U0.ι) = ⊤ := by
    have h3 := hW.logDerivativeIdeal_comap_of_smooth U0.ι 𝔞.I (𝔞.m - 1)
    rw [hrad] at h3
    rw [h3, ← Scheme.IdealSheafData.support_eq_bot_iff, Scheme.IdealSheafData.support_comap]
    refine bot_unique fun x hx => ?_
    exact absurd hx x.2
  refine ⟨{ ι := Option (T.support : Set W)
            U := fun α => match α with
              | none => U0
              | some x => Uf x
            iSup_eq_top := ?_
            H := fun α => match α with
              | none => ⊤
              | some x => Hf x
            isMaximalContact := ?_ }⟩
  · refine eq_top_iff.2 fun w _ => ?_
    rw [TopologicalSpace.Opens.mem_iSup]
    by_cases hw : w ∈ T.support
    · exact ⟨some ⟨w, hw⟩, hwU ⟨w, hw⟩⟩
    · exact ⟨none, hw⟩
  · intro α
    cases α with
    | none =>
      refine ⟨?_, ?_⟩
      · show IsSubmanifoldOverBase sB DB (U0.ι ≫ f) (DW.comap U0.ι) ⊤ 1
        intro w hw
        rw [Scheme.IdealSheafData.support_top] at hw
        have h2 : w ∈ ((⊥ : TopologicalSpace.Closeds U0.toScheme) : Set U0.toScheme) := hw
        rw [TopologicalSpace.Closeds.coe_bot] at h2
        exact h2.elim
      · show (⊤ : U0.toScheme.IdealSheafData) ≤ _
        rw [hU0]
    | some x => exact (hmc x)

end MarkedIdeal

end MMP

end
