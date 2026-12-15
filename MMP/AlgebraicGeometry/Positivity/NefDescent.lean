module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyDefs
public import MMP.AlgebraicGeometry.Divisor.DivisorialPullback
public import MMP.AlgebraicGeometry.MMP.MinimalModel.NefWeakModelStep

/-!
# Nefness descends along a proper surjective morphism

Let $f \colon X \to Z$ be a proper surjective morphism of complex varieties over a scheme $U$,
and let $G$ be an $\mathbb{R}$-Cartier divisor on $Z$. If the pull-back $f^*G$ is nef over $U$,
then $G$ is nef over $U$.

## Main results

* `Flips.isRelativelyNef_of_isRCartierPullback_of_surjective`: if $f^*G$ is nef over $U$, then $G$
  is nef over $U$.

## Implementation notes

The varieties are schemes over $\operatorname{Spec} \mathbb{C}$, and $f$ is a morphism over
$\operatorname{Spec} \mathbb{C}$. The pull-back $f^*G$ is a divisor $G'$ satisfying
`Flips.IsRCartierPullback`, which contains the $\mathbb{R}$-Cartier condition on $G$. Relative
nefness is `Flips.IsRelativelyNef`. The structure morphisms to $U$ need not be proper, the
varieties need not be quasi-projective, and $U$ is an arbitrary scheme.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-- **Nefness descends along a proper surjective morphism.** Let `f : X ⟶ Z` be a proper
surjective morphism of normal complex varieties, `πX : X ⟶ U` and `πZ : Z ⟶ U` morphisms with
`f ≫ πZ = πX`, and `G` an $\mathbb{R}$-Cartier divisor on `Z` with pull-back `G'`. If `G'` is
`πX`-nef, then `G` is `πZ`-nef. -/
@[mmp "lem_bcv_scaling_descended_nef"]
public theorem isRelativelyNef_of_isRCartierPullback_of_surjective
    {X Z U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sZ : Z ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [LocallyOfFiniteType sX] [QuasiCompact sX]
    [IsLocallyNoetherian Z] [IsNormal Z] [IsSeparated sZ] [LocallyOfFiniteType sZ]
    [QuasiCompact sZ]
    (f : X ⟶ Z) [IsProper f] [Surjective f] (hf : f ≫ sZ = sX)
    {πX : X ⟶ U} {πZ : Z ⟶ U} (hfπ : f ≫ πZ = πX)
    {G : RDivisor Z} {G' : RDivisor X} (hG : IsRCartierPullback f G G')
    (hnef : IsRelativelyNef ℂ sX πX G') :
    IsRelativelyNef ℂ sZ πZ G := by
  subst hf
  haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace sZ
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (f ≫ sZ)
  obtain ⟨m, r, L₀, L₁, hL₀, hGeq, hpb, hG'eq⟩ := hG
  choose hB hpbj using hpb
  have hL₁c : ∀ j, (L₁ j).IsCartier := fun j => by
    have h := MMP.Mori.Divisor.IsCartier.isCartier_pullback (hL₀ j) f (hB j)
    rwa [Divisor.IsPullback.pullback_eq (hL₀ j) (hpbj j)] at h
  refine ⟨m, r, L₀, hL₀, hGeq, fun A hA x hx => ?_⟩
  obtain ⟨Γ, hΓA, hd⟩ := MMP.Fourfold.exists_properCurve_map_eq (f ≫ sZ) sZ f rfl A
  have hΓ : Γ.IsContractedBy πX := by
    intro w hw
    have hqw : f w ∈ closure {A.point} := by
      rw [← hΓA]
      exact specializes_iff_mem_closure.mp
        ((specializes_iff_mem_closure.mpr hw).map f.continuous)
    rw [← hfπ, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hA (f w) hqw, hΓA]
  obtain ⟨mG, rG, LG, hLG, hGeq', hall⟩ := hnef
  have hxG := MMP.Flips.isRIntersectionNumber_sum_degreeOn ℂ (f ≫ sZ) Γ rG LG hLG
  rw [← hGeq'] at hxG
  have h0 := hall Γ hΓ _ hxG
  rw [MMP.Flips.eq_sum_degreeOn_of_isRIntersectionNumber ℂ (f ≫ sZ) Γ r L₁ hL₁c hG'eq hxG] at h0
  rw [MMP.Flips.eq_sum_degreeOn_of_isRIntersectionNumber ℂ sZ A r L₀ hL₀ hGeq hx]
  have hdeg : ∀ j, ((L₁ j).degreeOn ℂ (f ≫ sZ) Γ.ι Γ.dim_le (hL₁c j) : ℝ) =
      (residueFieldDegree f Γ.point : ℝ) * (L₀ j).degreeOn ℂ sZ A.ι A.dim_le (hL₀ j) := fun j =>
    MMP.Fourfold.degreeOn_eq_mul_of_isPullback f rfl (hL₀ j) (hpbj j) (hL₁c j) Γ A hΓA
  simp only [hdeg, mul_left_comm (r _), ← Finset.mul_sum] at h0
  have hdpos : (0 : ℝ) < residueFieldDegree f Γ.point := by
    exact_mod_cast Nat.pos_of_ne_zero hd
  exact nonneg_of_mul_nonneg_right h0 hdpos

end MMP.Flips
