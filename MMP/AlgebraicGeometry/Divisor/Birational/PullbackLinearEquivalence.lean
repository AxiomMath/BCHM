module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalenceOver
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyDefs
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Divisor.DivisorialPullback
public import MMP.AlgebraicGeometry.MMP.Fourfold.GoodModelFixedParts

/-!
# Pull-back preserves `ℝ`-linear equivalence over a base

Let `h : T ⟶ X` be a dominant morphism of normal integral schemes, `π : X ⟶ U` a morphism and
`D, D'` `ℝ`-Cartier divisors on `X` with `D ∼_{ℝ,U} D'` along `π`. Then the pull-backs satisfy
`h^*D ∼_{ℝ,U} h^*D'` along `π ∘ h`.

## Main results

* `Mori.RDivisor.RLinearlyEquivalentOver.pullback`: if `D ∼_{ℝ,U} D'` along `π`, then
  `h^*D ∼_{ℝ,U} h^*D'` along `h ≫ π`.

## Implementation notes

The pull-backs `h^*D`, `h^*D'` are `ℝ`-divisors `G`, `G'` on `T` with
`Flips.IsRCartierPullback h D G` and `Flips.IsRCartierPullback h D' G'`; these hypotheses also
record that `D` and `D'` are `ℝ`-Cartier. Instead of normal varieties, `T` and `X` are locally
Noetherian, quasi-compact, normal and integral schemes, `h` is dominant, and the base `U` is an
arbitrary scheme.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, Definition 3.1.1(3)][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

namespace RDivisor

open MMP.Flips

/-- **Pull-back preserves `ℝ`-linear equivalence over `U`.** Let `h : T ⟶ X` be a dominant
morphism of normal integral schemes, `π : X ⟶ U` a morphism, and `D, D'` `ℝ`-divisors on `X`
with `D ∼_{ℝ,U} D'` along `π`. If `G = h^*D` and `G' = h^*D'` are pull-backs of `D` and `D'`
(so `D, D'` are `ℝ`-Cartier), then `G ∼_{ℝ,U} G'` along `h ≫ π`. -/
@[mmp "lem_bcv_model_pullback_linear_equivalence"]
public theorem RLinearlyEquivalentOver.pullback {T X U : Scheme.{u}}
    [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] [IsIntegral X]
    [IsLocallyNoetherian T] [CompactSpace T] [IsNormal T] [IsIntegral T]
    {π : X ⟶ U} {h : T ⟶ X} [IsDominant h] {D D' : RDivisor X} {G G' : RDivisor T}
    (hDD' : RLinearlyEquivalentOver π D D') (hG : IsRCartierPullback h D G)
    (hG' : IsRCartierPullback h D' G') :
    RLinearlyEquivalentOver (h ≫ π) G G' := by
  classical
  obtain ⟨k, l, r, φ, s, L, hL, hEq⟩ := hDD'
  have hgenφ : ∀ i, ∀ Z : irreducibleComponents T,
      h (componentGenericPoint T Z) ∉ (principalDivisor (φ i)).supp := fun i =>
    map_componentGenericPoint_notMem_supp_of_isDominant h _
  have hgenL : ∀ j, ∀ Z : irreducibleComponents T,
      h (componentGenericPoint T Z) ∉ (L j).supp := fun j =>
    map_componentGenericPoint_notMem_supp_of_isDominant h _
  have hpb : IsRCartierPullback h (D - D') (G - G') := by
    have := MMP.Fourfold.isRCartierPullback_add hG (MMP.Fourfold.isRCartierPullback_smul (-1) hG')
    simpa only [neg_one_smul, ← sub_eq_add_neg] using this
  have hpb2 : IsRCartierPullback h (D - D')
      (∑ i, r i • Divisor.toRDivisor (principalDivisor
        (pullbackRationalFunction h (φ i) (hgenφ i))) +
        ∑ j, s j • Divisor.toRDivisor ((L j).pullback (hL j).1 (hgenL j))) := by
    rw [hEq]
    exact MMP.Fourfold.isRCartierPullback_add
      (MMP.Fourfold.isRCartierPullback_sum _ _ _ fun i _ =>
        MMP.Fourfold.isRCartierPullback_smul _ (MMP.Fourfold.isRCartierPullback_toRDivisor
          (Divisor.isCartier_principalDivisor _) (hgenφ i)
          (Divisor.isPullback_principalDivisor (φ i) _)))
      (MMP.Fourfold.isRCartierPullback_sum _ _ _ fun j _ =>
        MMP.Fourfold.isRCartierPullback_smul _ (MMP.Fourfold.isRCartierPullback_toRDivisor
          (hL j).1 (hgenL j) (Divisor.isPullback_pullback (hL j).1 (hgenL j))))
  refine ⟨k, l, r, fun i => pullbackRationalFunction h (φ i) (hgenφ i), s,
    fun j => (L j).pullback (hL j).1 (hgenL j), fun j => ⟨?_, ?_⟩,
    IsRCartierPullback.eq h hpb hpb2⟩
  · exact Divisor.IsCartier.isCartier_pullback (hL j).1 h (hgenL j)
  · obtain ⟨𝒩, h𝒩, ⟨e⟩⟩ := (hL j).2
    obtain ⟨e'⟩ := Divisor.nonempty_divisorialSheaf_pullback_iso (hL j).1 h (hgenL j)
    exact ⟨𝒩, h𝒩, ⟨e' ≪≫ (Scheme.Modules.pullback h).mapIso e ≪≫
      (Scheme.Modules.pullbackComp h π).app 𝒩⟩⟩

end RDivisor

end MMP.Mori
