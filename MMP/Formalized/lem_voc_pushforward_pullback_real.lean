module
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforward
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyDefs

/-!
# Push-forward of the pull-back of an `ℝ`-Cartier divisor

This file proves that, for a proper birational morphism `f : X ⟶ Y` of normal varieties, the
birational transform under `f` of the pull-back to `X` of an `ℝ`-Cartier divisor `G` on `Y` is
`G` itself.

## Main results

* `transformDivisor_of_isRCartierPullback`: if `G'` is the pull-back along a proper birational
  morphism `f` of an `ℝ`-Cartier divisor `G`, then the birational transform of `G'` under `f`
  is `G`.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)}
  [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y]

private theorem transformDivisor_mapCoeffsAddMonoidHom_aux {X' Y' : Scheme.{u}} {R S : Type*}
    [AddCommGroup R] [AddCommGroup S] (f : R →+ S) (φ : X'.RationalMap Y')
    (D : DivisorWithCoeffs R X') :
    RationalMap.transformDivisor φ (DivisorWithCoeffs.mapCoeffsAddMonoidHom f D) =
      DivisorWithCoeffs.mapCoeffsAddMonoidHom f (RationalMap.transformDivisor φ D) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D D' h h' => simp only [map_add, h, h']
  | single P r =>
    have h1 : ∀ (Z : Scheme.{u}) (Q : Mori.PrimeDivisor Z),
        DivisorWithCoeffs.mapCoeffsAddMonoidHom f (Finsupp.single Q r) =
          Finsupp.single Q (f r) := fun Z Q => by
      rw [DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
      exact Finsupp.mapRange_single
    rw [h1, RationalMap.transformDivisor_single, RationalMap.transformDivisor_single]
    rcases RationalMap.transformPrimeDivisor φ P with _ | Q
    · exact (map_zero (DivisorWithCoeffs.mapCoeffsAddMonoidHom f)).symm
    · exact (h1 Y' Q).symm

private theorem transformDivisor_toRDivisor_aux {X' Y' : Scheme.{u}} (φ : X'.RationalMap Y')
    (D : Divisor X') :
    RationalMap.transformDivisor φ (Divisor.toRDivisor D) =
      Divisor.toRDivisor (RationalMap.transformDivisor φ D) :=
  transformDivisor_mapCoeffsAddMonoidHom_aux _ φ D

/-- Let `f : X ⟶ Y` be a proper birational morphism of normal varieties and `G` an `ℝ`-Cartier
divisor on `Y`, with pull-back `G' = f^* G`. Then the birational transform of `G'` under `f` is
`G`: `f_* (f^* G) = G`. -/
@[mmp "lem_voc_pushforward_pullback_real"]
public theorem transformDivisor_of_isRCartierPullback (hY : IsNormalVariety k sY)
    {f : X ⟶ Y} (hX : IsNormalVariety k (f ≫ sY)) [IsProper f] (hf : IsBirationalMorphism f)
    {G : RDivisor Y} {G' : RDivisor X} (h : IsRCartierPullback f G G') :
    RationalMap.transformDivisor (X := X) f.toRationalMap G' = G := by
  obtain ⟨m, r, L, L', hL, hD, hpb, rfl⟩ := h
  rw [hD, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨hB, hp⟩ := hpb j
  have hs : ∀ (c : ℝ) (D : RDivisor X), RationalMap.transformDivisor f.toRationalMap (c • D) =
      c • RationalMap.transformDivisor f.toRationalMap D := fun c D =>
    (RationalMap.transformDivisorₗ ℝ f.toRationalMap).map_smul c D
  rw [hs, transformDivisor_toRDivisor_aux,
    MMP.Positivity.transformDivisor_of_isPullback_divisor hY hX hf (hL j) hp]

end MMP.Flips
