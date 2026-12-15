module
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Divisor.DominantCartierPullbackSheaf
public import MMP.AlgebraicGeometry.Intersection.CurveDegreeDictionary
public import MMP.AlgebraicGeometry.MMP.BasepointFree.RealBasepointFreeAux

/-!
# Pull-backs of ample divisors are nef

Let `f : Y ⟶ X` be a dominant morphism of normal projective complex varieties and `B` an ample
`ℝ`-divisor on `X`. Then the pull-back `f^*B` is nef. Writing `B = ∑ b_j B_j` with `b_j > 0` and
ample Cartier divisors `B_j`, the pull-back `f^*B_j` is a Cartier divisor whose sheaf
`𝒪_Y(f^*B_j) ≅ f^* 𝒪_X(B_j)` is the pull-back of an ample sheaf, hence nef, and
`f^*B = ∑ b_j f^*B_j` has nonnegative degree on every curve.

## Main results

* `IsRCartierPullback.isRelativelyNef_of_isRelativelyAmple`: the pull-back of an ample
  `ℝ`-divisor along a dominant morphism of normal projective varieties is nef.

## Implementation notes

The varieties are schemes `X`, `Y` with structure morphisms `sX`, `sY` to `Spec ℂ` that are
projective (`IsGrothendieckProjective`), and `f` is a morphism over `Spec ℂ`. Ampleness of `B` is
`IsRelativelyAmple sX B`, nefness is `IsRelativelyNef` for `sY` over the point `Spec ℂ`, and the
pull-back is the relation `IsRCartierPullback f B G`, which is unique by `IsRCartierPullback.eq`.

## References

* J. Kollár et al., *Flips and abundance for algebraic threefolds*, Astérisque 211 (1992)
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-- **Pull-backs of ample divisors are nef.** Let `f : Y ⟶ X` be a dominant morphism of normal
projective varieties over `ℂ` and `B` an ample `ℝ`-divisor on `X`. If `G` is the pull-back
`f^*B`, then `G` is nef. -/
@[mmp "lem_mov_pullback_ample_nef"]
public theorem IsRCartierPullback.isRelativelyNef_of_isRelativelyAmple {X Y : Scheme.{0}}
    (sX : X ⟶ Spec (.of ℂ)) (sY : Y ⟶ Spec (.of ℂ)) [Mori.IsVariety ℂ sX] [Mori.IsVariety ℂ sY]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    (hX : IsGrothendieckProjective sX) (hY : IsGrothendieckProjective sY)
    {f : Y ⟶ X} (hf : f ≫ sX = sY) [IsDominant f] {B : RDivisor X} {G : RDivisor Y}
    (hB : IsRelativelyAmple sX B) (hG : IsRCartierPullback f B G) :
    IsRelativelyNef ℂ sY sY G := by
  haveI : IsIntegral Y := AlgebraicGeometry.IsVariety.toIsIntegral sY
  haveI : IsIntegral X := AlgebraicGeometry.IsVariety.toIsIntegral sX
  obtain ⟨m, b, L, -, hb, hLamp, rfl⟩ := hB
  have hLc : ∀ j, (L j).IsCartier := fun j => (hLamp j).1
  let M : Fin m → Divisor Y := fun j => (L j).pullback (hLc j)
    (map_componentGenericPoint_notMem_supp_of_isDominant f (L j))
  have hG' : IsRCartierPullback f (∑ j, b j • Divisor.toRDivisor (L j))
      (∑ j, b j • Divisor.toRDivisor (M j)) :=
    ⟨m, b, L, M, hLc, rfl, fun j => ⟨_, Divisor.isPullback_pullback (hLc j) _⟩, rfl⟩
  have hGM := IsRCartierPullback.eq f hG hG'
  have hnef : ∀ j, (Divisor.toQDivisor (M j)).IsNef ℂ sY := by
    intro j
    obtain ⟨hMc, ⟨e⟩⟩ :=
      Divisor.IsCartier.isCartier_pullback_and_nonempty_divisorialSheaf_pullback_iso f (hLc j)
    obtain ⟨hL, hamp⟩ := hLamp j
    haveI := hL.isInvertibleModule_divisorialSheaf
    exact Helpers_thm_bfd_real_basepoint_free.isNef_toQDivisor_of_iso_pullback hf
      (L j).divisorialSheaf
      (Stacks.HProjective.isAmple_of_isAmple_restrictTop _ (hamp ⊤ (isAffineOpen_top _))) hMc e
  have hMc : ∀ j, (M j).IsCartier := fun j =>
    (Divisor.IsCartier.isCartier_pullback_and_nonempty_divisorialSheaf_pullback_iso f (hLc j)).1
  refine ⟨m, b, M, hMc, hGM, fun C _ x hx => ?_⟩
  obtain ⟨hL, d, -, hd, rfl⟩ := hx
  refine Finset.sum_nonneg fun j _ => mul_nonneg (hb j).le ?_
  have h1 := (isCartierIntersectionNumber_iff_eq_intersectionNumber ℂ sY C (M j) (hL j) (d j)).1
    (hd j)
  have h2 := ((hnef j).2 C.scheme C.ι C.dim_eq)
  have h3 : (0 : ℚ) ≤ d j := h1 ▸ h2
  exact_mod_cast h3

end MMP.Flips
