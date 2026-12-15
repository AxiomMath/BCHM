module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.MinimalModel.AmpleModel
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalenceOver
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakLcModel
public import MMP.AlgebraicGeometry.MMP.AmpleModel.AmpleModelOfSemiampleModel
public import MMP.AlgebraicGeometry.MMP.Contraction.SemiampleContraction
public import MMP.AlgebraicGeometry.MMP.AmpleModel.WeakModelSemiampleModel
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective

/-!
# The ample model factors through a weak log canonical model

Let `π : X ⟶ U` be a morphism of normal projective complex varieties, `(X, Δ)` a klt pair with
`Δ` big over `U`, and `φ : X ⤏ Y` a weak log canonical model of `K_X + Δ` over `U`. Then
`K_Y + φ_* Δ` is semiample over `U`, so it is `ℝ`-linearly equivalent over `U` to the pull-back
`h^* H` of a divisor `H` ample over `U` along a contraction `h : Y ⟶ Z` over `U`, and
`(h ∘ φ, H)` is an ample model of `K_X + Δ` over `U`.

## Main results

* `BCHM.RationalMap.IsWeakLogCanonicalModel.exists_isAmpleModel_compHom`: the contraction
  `h : Y ⟶ Z` over `U` and the divisor `H` on `Z` ample over `U` with `K_Y + φ_* Δ ∼_{ℝ,U} h^* H`
  and `(h ∘ φ, H)` an ample model of `K_X + Δ` over `U`.

## Implementation notes

The varieties are over `ℂ`, in `Scheme.{0}`: `U` is a normal projective variety and `π` commutes
with the structure morphisms. Normality of `X` follows from `IsKawamataLogTerminal`. Projectivity
of `X` is not a hypothesis: `Δ.IsBigOver π` includes projectivity of `π`, and `U` is projective, so
`X` is a projective variety. The divisor `K_Y + φ_* Δ` is written `φ_* (K_X + Δ)`, the push-forward
`Mori.RationalMap.transformDivisor φ (K + Δ)`. The pull-back `h^* H` is an `ℝ`-divisor `G` on `Y`
with `Flips.IsRCartierPullback h H G`. The scheme `Z` comes with the instances
`IsLocallyNoetherian Z`, `CompactSpace Z` and `IsNormal Z`. That `Z` is a normal variety, that
`π_Z : Z ⟶ U` is projective and that `H` is `ℝ`-Cartier and ample over `U` are fields of
`BCHM.RationalMap.IsAmpleModel`. The composite `h ∘ φ` is
`AlgebraicGeometry.Scheme.RationalMap.compHom φ h`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, Lemma 3.9.3][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

/-- **The ample model factors through a weak log canonical model** (BCHM, Lemma 3.9.3). Let
`π : X ⟶ U` be a morphism of normal projective complex varieties, `(X, Δ)` a klt pair (with
canonical divisor `K` of dimension `n`) with `Δ` big over `U`, and `φ : X ⤏ Y` a weak log
canonical model of `K + Δ` over `U`. Then there are a contraction `h : Y ⟶ Z` over `U`, an
`ℝ`-divisor `H` on `Z` and a pull-back `G = h^* H` with `φ_* (K + Δ) ∼_{ℝ,U} G`, such that
`(h ∘ φ, H)` is an ample model of `K + Δ` over `U`; in particular `Z` is a normal variety
projective over `U` and `H` is ample over `U`. -/
@[mmp "lem_bcv_weak_ii"]
public theorem IsWeakLogCanonicalModel.exists_isAmpleModel_compHom
    {X Y U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    {sU : U ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y]
    {π : X ⟶ U} {πY : Y ⟶ U} {φ : X.RationalMap Y} {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
    (hUn : IsNormalVariety ℂ sU)
    (hUp : Mori.IsProjectiveVariety ℂ sU) (hπ : π ≫ sU = sX)
    (hΔ : IsKawamataLogTerminal sX n K Δ) (hΔbig : Δ.IsBigOver π)
    (hφ : IsWeakLogCanonicalModel sX sY π πY n K Δ φ) :
    ∃ (Z : Scheme.{0}) (_ : IsLocallyNoetherian Z) (_ : CompactSpace Z) (_ : IsNormal Z)
      (sZ : Z ⟶ Spec (.of ℂ)) (πZ : Z ⟶ U) (h : Y ⟶ Z) (H : RDivisor Z) (G : RDivisor Y),
      IsContraction ℂ sZ sY h ∧ h ≫ πZ = πY ∧ IsRCartierPullback h H G ∧
        RDivisor.RLinearlyEquivalentOver πY
          (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)) G ∧
        IsAmpleModel sX sZ π πZ (φ.compHom h) (Divisor.toRDivisor K + Δ) H := by
  classical
  have hXp : Mori.IsProjectiveVariety ℂ sX :=
    IsProjectiveVariety.of_isProjective hUp hΔbig.1 hπ
  have hXnv : IsNormalVariety ℂ sX := hΔ.1.isNormalVariety
  haveI : IsNormal U := hUn.2
  have hUv : Mori.IsVariety ℂ sU := hUp.toIsVariety
  haveI : IsSeparated sU := hUv.toIsSeparated
  have hYv : Mori.IsVariety ℂ sY := hφ.isQuasiProjectiveVariety_target.toIsVariety
  haveI : IsIntegral Y := hYv.toIsIntegral
  haveI : LocallyOfFiniteType sY := hYv.toLocallyOfFiniteType
  have hbc := hφ.isNonPositive.isBirationalContractionOver
  haveI : U.IsSeparated := by
    have h : Limits.terminal.from U = sU ≫ Limits.terminal.from (Spec (.of ℂ)) :=
      Limits.terminal.hom_ext _ _
    refine (Scheme.isSeparated_iff U).2 ?_
    rw [h]
    infer_instance
  have hπY : πY ≫ sU = sY := by
    obtain ⟨W, p, q, hres, hWl, hWn, -⟩ := hφ.isNonPositive.exists_commonResolution
    haveI := hWl
    haveI := hWn
    have hWv := hres.isNormalVariety
    haveI : IsIntegral W := hWv.1.toIsIntegral
    haveI : IsDominant p := hres.isBirationalMorphism_fst.isDominant
    haveI : IsDominant q := hres.isBirationalMorphism_snd.isDominant
    have hbase : p ≫ π = q ≫ πY := hres.comp_eq_comp_of_isOver hbc.isOver
    refine ext_of_isDominant q ?_
    rw [← Category.assoc, ← hbase, Category.assoc, hπ, hres.comp_eq_comp]
  have hYp : Mori.IsProjectiveVariety ℂ sY :=
    IsProjectiveVariety.of_isProjective hUp hbc.isGrothendieckProjective_target hπY
  have hsm := hφ.isSemiampleModel hXp hUn hUp hπ hπY hΔ hΔbig
  have hYnv : IsNormalVariety ℂ sY := hsm.isNormalVariety
  obtain ⟨Z, hZl, hZc, hZn, sZ, πZ, h, H, G, hZnv, hZp, hπZ, hcontr, hhπ, hamp, hpb, hlin⟩ :=
    RDivisor.IsSemiampleOver.exists_isContraction hYnv hYp hUn hUp hπY hsm.isSemiampleOver
  haveI := hZl
  haveI := hZc
  haveI := hZn
  have hπZp : IsGrothendieckProjective πZ := by
    have hsZ : IsProjective sZ :=
      (isProjective_iff_isProjectiveMorphism_of_isAffine sZ).2 hZp.isProjective
    exact IsProjective.of_comp πZ sU (hπZ ▸ hsZ)
  exact ⟨Z, hZl, hZc, hZn, sZ, πZ, h, H, G, hcontr, hhπ, hpb, hlin,
    hsm.isAmpleModel_compHom hXnv hXp hUn hUp hπ hcontr hπZp hhπ hamp hpb hlin⟩

end MMP.BCHM.RationalMap
