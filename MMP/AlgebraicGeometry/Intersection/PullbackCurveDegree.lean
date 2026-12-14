module

public import MMP.AlgebraicGeometry.Intersection.CurveProjectionFormula

/-!
# Degrees of pulled-back Cartier divisors on proper curves

Let `f : X ⟶ Y` be a morphism of normal locally Noetherian `k`-schemes, quasi-compact over `k`,
with `X` integral and `Y` separated and locally of finite type over `k`. Let `L` be a Cartier
divisor on `Y` and `L'` a pull-back `f^* L` of it, in the sense of `MMP.Mori.Divisor.IsPullback`.
For a proper curve `C ⊆ X` the projection formula reads off the degree of `L'` on `C` from the
image `f(C)`: if `f(C)` is a proper curve `Γ`, then `deg_C L' = [κ(C) : κ(Γ)] · deg_Γ L`, and
otherwise `f(C)` is a point and `deg_C L' = 0`.

We also record that contracted curves are transported along commutative squares: if
`p ≫ π = q ≫ π_Y` with `q` universally closed and `p` contracts a proper curve `C`, then `π_Y`
contracts the proper curve `q(C)`.

## Main results

* `MMP.Mori.Divisor.IsPullback.degreeOn_eq_residueFieldDegree_mul`: if `f(C)` is a proper curve
  `Γ`, then `deg_C (f^* L) = [κ(C) : κ(Γ)] · deg_Γ L`.
* `MMP.Mori.Divisor.IsPullback.degreeOn_eq_zero_of_not_isProperCurve`: if `f(C)` is not a proper
  curve, then `deg_C (f^* L) = 0`.
* `MMP.Mori.ProperCurve.IsContractedBy.of_comp_eq_comp`: if `p ≫ π = q ≫ π_Y`, `q` is universally
  closed and `p` contracts `C`, then `π_Y` contracts `q(C)`.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

variable {k : Type u} [Field k]

namespace Divisor.IsPullback

variable {X Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsSeparated sY] [LocallyOfFiniteType sY]
  [QuasiCompact sY] [IsLocallyNoetherian Y] [IsNormal Y] {sX : X ⟶ Spec (.of k)}
  [QuasiCompact sX] [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] {f : X ⟶ Y}
  {L : Divisor Y} {hB : ∀ Z : irreducibleComponents X, f (componentGenericPoint X Z) ∉ L.supp}
  {L' : Divisor X}

/-- **Projection formula for a pull-back onto a curve.** If `L'` is a pull-back `f^* L` of a
Cartier divisor and the image of the proper curve `C ⊆ X` is the proper curve `Γ ⊆ Y`, then
`deg_C L' = [κ(C) : κ(Γ)] · deg_Γ L`. -/
theorem degreeOn_eq_residueFieldDegree_mul (h : L.IsPullback f hB L') (hf : f ≫ sY = sX)
    (hL : L.IsCartier) (hL' : L'.IsCartier) (C : ProperCurve sX) {Γ : ProperCurve sY}
    (hΓ : Γ.point = f C.point) :
    L'.degreeOn k sX C.ι C.dim_le hL' =
      (residueFieldDegree f C.point : ℤ) * L.degreeOn k sY Γ.ι Γ.dim_le hL := by
  haveI := QuasiCompact.compactSpace_of_compactSpace sX
  haveI := QuasiCompact.compactSpace_of_compactSpace sY
  obtain rfl := h.pullback_eq hL
  have hc : IsProperCurve sY (f C.point) := hΓ ▸ Γ.isProperCurve
  rw [Divisor.degreeOn_pullback_eq_degree_pushforward f hf hL hB C, OneCycle.pushforward_cycle,
    cyclePushforwardOfPoint, dif_pos hc,
    show (⟨f C.point, hc⟩ : ProperCurve sY) = Γ from ProperCurve.ext hΓ.symm]
  simp [OneCycle.degree, ProperCurve.degree, Divisor.degreeOn, mul_comm]

/-- **A pull-back has degree zero on a curve with non-curve image.** If `L'` is a pull-back
`f^* L` of a Cartier divisor and the image of the proper curve `C ⊆ X` is not a proper curve,
then `deg_C L' = 0`. -/
theorem degreeOn_eq_zero_of_not_isProperCurve (h : L.IsPullback f hB L') (hf : f ≫ sY = sX)
    (hL : L.IsCartier) (hL' : L'.IsCartier) (C : ProperCurve sX)
    (hc : ¬ IsProperCurve sY (f C.point)) :
    L'.degreeOn k sX C.ι C.dim_le hL' = 0 := by
  haveI := QuasiCompact.compactSpace_of_compactSpace sX
  haveI := QuasiCompact.compactSpace_of_compactSpace sY
  obtain rfl := h.pullback_eq hL
  rw [Divisor.degreeOn_pullback_eq_degree_pushforward f hf hL hB C, OneCycle.pushforward_cycle,
    cyclePushforwardOfPoint, dif_neg hc, map_zero]

end Divisor.IsPullback

/-- **Contracted curves along a commutative square.** If `p ≫ π = q ≫ π_Y` with `q` universally
closed and `p` contracts the proper curve `C ⊆ W`, then `π_Y` contracts the proper curve
`Γ = q(C)`. -/
theorem ProperCurve.IsContractedBy.of_comp_eq_comp {X Y U W : Scheme.{u}}
    {sW : W ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} {p : W ⟶ X} {q : W ⟶ Y}
    [UniversallyClosed q] {π : X ⟶ U} {πY : Y ⟶ U} {C : ProperCurve sW}
    (hC : C.IsContractedBy p) (hπ : p ≫ π = q ≫ πY) {Γ : ProperCurve sY}
    (hΓ : Γ.point = q C.point) :
    Γ.IsContractedBy πY := by
  intro y hy
  rw [hΓ] at hy ⊢
  have hsub : closure ({q C.point} : Set Y) ⊆ q '' closure ({C.point} : Set W) :=
    closure_minimal (Set.singleton_subset_iff.2 ⟨C.point, subset_closure rfl, rfl⟩)
      (q.isClosedMap _ isClosed_closure)
  obtain ⟨z, hz, rfl⟩ := hsub hy
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← hπ, Scheme.Hom.comp_apply,
    Scheme.Hom.comp_apply, hC z hz]

end MMP.Mori
