module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Resolution.NormalCrossingIdeal
public import MMP.AlgebraicGeometry.Resolution.MaximalContact.DerivativeIdealOrder
public import MMP.AlgebraicGeometry.Resolution.MaximalContact.DerivativeIdealTransform
public import MMP.AlgebraicGeometry.Singularities.Snc.MonomialIdealSheafChartAux

/-!
# The normal crossing ideal is trivial off the boundary

Let `Y` be a smooth scheme of pure dimension `d` over a field `k` and `D` a divisor on `Y`.
The normal crossing ideal `𝒥_D = ∏_{j=1}^{d} D^j(I_D)` restricts to the unit ideal on the open
subscheme `Y ∖ Supp D`: there `I_D` is the unit ideal, and on a smooth scheme of positive
dimension every higher derivative of the unit ideal is again the unit ideal.

## Main results

* `Mori.DivisorWithCoeffs.normalCrossingIdeal_comap_compl_supp`: the restriction of `𝒥_D` to
  `Y ∖ Supp D` is `⊤`.

## Implementation notes

* Smoothness of dimension `d` is Mathlib's `SmoothOfRelativeDimension d sY`. For `d = 0` the
  product defining `𝒥_D` is empty, hence the unit ideal, so `d ≥ 1` is not assumed.
* The ideal `𝒥_D` depends only on `Supp D`, so `D` may have coefficients in any type with a zero
  and need not be reduced, and `Y` need not be integral or separated.
* The restriction to the open subscheme `U = Y ∖ Supp D` is the pullback
  `AlgebraicGeometry.Scheme.IdealSheafData.comap` along the open immersion `U.ι`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
* [J. Kollár, *Lectures on resolution of singularities*, 3.73]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.DivisorWithCoeffs

/-- A scheme smooth of relative dimension `d ≥ 1` over a field has all irreducible components of
positive dimension. -/
private theorem pos_topologicalKrullDim_of_smoothOfRelativeDimension {k : Type u} [Field k]
    {Y : Scheme.{u}} (sY : Y ⟶ Spec (.of k)) (d : ℕ) [SmoothOfRelativeDimension d sY]
    (hd : 1 ≤ d) : ∀ Z ∈ irreducibleComponents Y, 0 < topologicalKrullDim Z := by
  haveI : Smooth sY := SmoothOfRelativeDimension.smooth d sY
  have hat : ∀ y : Y, topologicalKrullDimAt Y y = (d : WithBot ℕ∞) := fun y => by
    let e : sY.fiber (sY y) ≃ₜ Y := (sY.fiberHomeo (sY y)).trans
      ((Homeomorph.setCongr
        (Set.eq_univ_of_forall fun y' => Subsingleton.elim (sY y') (sY y))).trans
        (Homeomorph.Set.univ Y))
    rw [← sY.fiberι_asFiber y, ← fiberDimensionAt_eq_of_smoothOfRelativeDimension sY d y]
    exact (topologicalKrullDimAt_eq_of_homeomorph e (sY.asFiber y)).symm
  have hX : TopologicalSpace.Equidimensional Y :=
    equidimensional_of_topologicalKrullDimAt_eq k Y sY hat
  intro Z hZ
  obtain ⟨x, hxZ⟩ := hZ.1.nonempty
  have h1 : topologicalKrullDimAt Y x = topologicalKrullDim Z := by
    rw [topologicalKrullDimAt_eq_iSup_irreducibleComponents k Y sY x]
    refine le_antisymm (iSup₂_le fun D hD => (hX D hD.1 Z hZ).le) ?_
    exact le_iSup₂ (f := fun D (_ : D ∈ {D | D ∈ irreducibleComponents Y ∧ x ∈ D}) =>
      topologicalKrullDim D) Z ⟨hZ, hxZ⟩
  rw [← h1, hat x]
  exact_mod_cast hd

/-- On a smooth scheme over a field whose irreducible components have positive dimension, every
higher derivative of the unit ideal is the unit ideal. -/
private theorem higherDerivativeIdeal_top {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [Smooth sX]
    (hdim : ∀ Z ∈ irreducibleComponents X, 0 < topologicalKrullDim Z) (j : ℕ) :
    MMP.Resolution.higherDerivativeIdeal sX (⊤ : X.IdealSheafData) j = ⊤ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [MMP.Resolution.higherDerivativeIdeal_succ, ih]
    exact top_le_iff.mp (MMP.Resolution.le_derivativeIdeal sX hdim ⊤)

/-- Higher derivative ideals commute with smooth pull-back. -/
private theorem higherDerivativeIdeal_comap {k : Type u} [Field k] {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)) [Smooth sX] (f : Y ⟶ X) [Smooth f]
    (hf : f ≫ sX = sY) (hdim : ∀ Z ∈ irreducibleComponents X, 0 < topologicalKrullDim Z)
    (I : X.IdealSheafData) (r : ℕ) :
    MMP.Resolution.higherDerivativeIdeal sY (I.comap f) r =
      (MMP.Resolution.higherDerivativeIdeal sX I r).comap f := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [MMP.Resolution.higherDerivativeIdeal_succ, MMP.Resolution.higherDerivativeIdeal_succ, ih,
      MMP.Resolution.derivativeIdeal_comap_of_smooth sX sY f hf hdim]

/-- On a smooth scheme `Y` of pure dimension `d` over a field, the normal crossing ideal
`𝒥_D = ∏_{j=1}^{d} D^j(I_D)` of a divisor `D` restricts to the unit ideal on the open subscheme
`Y ∖ Supp D`. -/
@[mmp "lem_tsr_res2_snc_ideal_off_boundary"]
public theorem normalCrossingIdeal_comap_compl_supp {k : Type u} [Field k] {Y : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) (d : ℕ) [SmoothOfRelativeDimension d sY]
    {R : Type*} [Zero R] (D : DivisorWithCoeffs R Y) :
    (normalCrossingIdeal sY D d).comap (Scheme.Opens.ι D.supp.compl) = ⊤ := by
  classical
  have hmap : (normalCrossingIdeal sY D d).comap (Scheme.Opens.ι D.supp.compl) =
      ∏ j ∈ Finset.Icc 1 d, (MMP.Resolution.higherDerivativeIdeal sY D.suppIdeal j).comap
        (Scheme.Opens.ι D.supp.compl) :=
    map_prod (Helpers_lem_tsr_snc_monomial_ideal_chart.comapHom (Scheme.Opens.ι D.supp.compl))
      _ _
  rw [hmap, ← Scheme.IdealSheafData.one_eq_top]
  refine Finset.prod_eq_one fun j hj => ?_
  rw [Scheme.IdealSheafData.one_eq_top]
  have hd : 1 ≤ d := (Finset.mem_Icc.mp hj).1.trans (Finset.mem_Icc.mp hj).2
  haveI : Smooth sY := SmoothOfRelativeDimension.smooth d sY
  have hdim := pos_topologicalKrullDim_of_smoothOfRelativeDimension sY d hd
  have hI : D.suppIdeal.comap (Scheme.Opens.ι D.supp.compl) = ⊤ := by
    rw [← Scheme.IdealSheafData.support_eq_bot_iff, Scheme.IdealSheafData.support_comap]
    ext x
    refine ⟨fun h => ?_, fun h => absurd h (by simp)⟩
    have h' : x.1 ∈ (D.supp : Set Y) := by
      rw [← coe_support_suppIdeal]
      exact h
    exact absurd h' x.2
  have h1 := higherDerivativeIdeal_comap sY (Scheme.Opens.ι D.supp.compl ≫ sY)
    (Scheme.Opens.ι D.supp.compl) rfl hdim D.suppIdeal j
  have h2 := higherDerivativeIdeal_comap sY (Scheme.Opens.ι D.supp.compl ≫ sY)
    (Scheme.Opens.ι D.supp.compl) rfl hdim ⊤ j
  rw [Scheme.IdealSheafData.comap_top, higherDerivativeIdeal_top sY hdim,
    Scheme.IdealSheafData.comap_top] at h2
  rw [← h1, hI, h2]

end MMP.Mori.DivisorWithCoeffs
