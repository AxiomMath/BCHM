module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalenceOver
public import MMP.AlgebraicGeometry.Morphisms.Birational.Transform
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforward
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleBasics
public import MMP.AlgebraicGeometry.MMP.Fourfold.FixedParts
public import MMP.AlgebraicGeometry.Intersection.QCartierCurveProjection

/-!
# Push-forward preserves `ℝ`-linear equivalence over a base

Let `q : W ⟶ Y` be a proper birational morphism of normal varieties over a field `k` and
`π_Y : Y ⟶ U` a morphism. If two `ℝ`-divisors `B, B'` on `W` are `ℝ`-linearly equivalent over
`U` along `π_Y ∘ q`, then their push-forwards `q_* B, q_* B'` are `ℝ`-linearly equivalent over
`U` along `π_Y`. Write `B - B' = ∑ᵢ rᵢ div_W(φᵢ) + ∑ⱼ sⱼ Lⱼ`, where each `Lⱼ` is a Cartier
divisor with `𝒪_W(Lⱼ) ≅ (π_Y ∘ q)^* ℳⱼ` for an invertible `𝒪_U`-module `ℳⱼ`. The
push-forward of each principal divisor `div_W(φᵢ)` is the principal divisor `div_Y(φᵢ)`, and
each `q_* Lⱼ` is a Cartier divisor with `𝒪_Y(q_* Lⱼ) ≅ π_Y^* ℳⱼ`.

## Main results

* `Mori.RDivisor.RLinearlyEquivalentOver.transformDivisor`: `B ∼_{ℝ,U} B'` along `π_Y ∘ q`
  implies `q_* B ∼_{ℝ,U} q_* B'` along `π_Y`.

## Implementation notes

The push-forward `q_*` of `ℝ`-divisors is the birational transform
`Mori.RationalMap.transformDivisor` of the rational map of `q`. In [BCHM] `U` is a normal
variety; no hypothesis on `U` or on `π_Y` is needed, so here `U` is an arbitrary scheme. The
instances `IsLocallyNoetherian`, `CompactSpace` and `IsNormal` on `W` and `Y` are those under
which `Mori.RDivisor.RLinearlyEquivalentOver` is stated; they follow from the normal-variety
hypotheses.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RDivisor

open MMP.Mori

/-- The push-forward along a proper birational morphism `q` of a Cartier divisor `L` whose
divisorial sheaf is `(π_Y ∘ q)^* 𝒩` is a Cartier divisor whose divisorial sheaf is `π_Y^* 𝒩`. -/
private theorem exists_cartier_eq_transformDivisor
    {k : Type u} [Field k] {W Y U : Scheme.{u}} {sY : Y ⟶ Spec (.of k)}
    [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y]
    [IsLocallyNoetherian W] [CompactSpace W] [IsNormal W]
    (hY : IsNormalVariety k sY) {q : W ⟶ Y} [IsProper q] (hW : IsNormalVariety k (q ≫ sY))
    (hq : IsBirationalMorphism q) {πY : Y ⟶ U} {L : Divisor W} (hL : L.IsCartier)
    (𝒩 : U.Modules) (h𝒩 : Stacks.Ample.IsInvertibleModule U 𝒩)
    (e : L.divisorialSheaf ≅ (Scheme.Modules.pullback (q ≫ πY)).obj 𝒩) :
    ∃ G : Divisor Y, G.IsCartier ∧
      Nonempty (G.divisorialSheaf ≅ (Scheme.Modules.pullback πY).obj 𝒩) ∧
      RationalMap.transformDivisor (X := W) q.toRationalMap L = G := by
  have : IsIntegral Y := hY.1.toIsIntegral
  have : IsIntegral W := hW.1.toIsIntegral
  have : IsDominant q := hq.isDominant
  haveI : Stacks.Ample.IsInvertibleModule Y ((Scheme.Modules.pullback πY).obj 𝒩) :=
    Stacks.ProjectiveBundleQuotients.isInvertible_pullback_obj πY 𝒩
  obtain ⟨M, hMc, ⟨eM⟩⟩ :=
    exists_isCartier_divisorialSheaf_iso ((Scheme.Modules.pullback πY).obj 𝒩)
  obtain ⟨M', hM'⟩ := hMc.exists_isPullback
    (MMP.Fourfold.map_componentGenericPoint_notMem_supp_of_isDominant q M)
  have e1 : L.divisorialSheaf ≅ M'.divisorialSheaf :=
    e ≪≫ ((Scheme.Modules.pullbackComp q πY).app 𝒩).symm ≪≫
      (Scheme.Modules.pullback q).mapIso eM.symm ≪≫
      (hM'.divisorialSheafIso (hBc := hMc)).symm
  obtain ⟨χ, hχ⟩ := MMP.Flips.linearlyEquivalent_of_divisorialSheaf_iso e1
  obtain ⟨ψ, hψ, hψχ⟩ := MMP.Fourfold.exists_pullbackRationalFunction_eq hq χ
  have hG := hM'.add hMc (Divisor.isCartier_principalDivisor ψ)
    (MMP.Fourfold.map_componentGenericPoint_notMem_supp_of_isDominant q _)
    (Divisor.isPullback_principalDivisor ψ hψ)
  rw [hψχ] at hG
  have hL' : L = M' + principalDivisor χ := by rw [← hχ]; abel
  rw [← hL'] at hG
  refine ⟨M + principalDivisor ψ, hMc.add (Divisor.isCartier_principalDivisor ψ), ?_,
    MMP.Positivity.transformDivisor_of_isPullback_divisor hY hW hq
      (hMc.add (Divisor.isCartier_principalDivisor ψ)) hG⟩
  exact ⟨Divisor.LinearlyEquivalent.divisorialSheafIso ⟨ψ, by simp⟩ ≪≫ eM⟩

/-- **Push-forward preserves `ℝ`-linear equivalence over `U`.** Let `q : W ⟶ Y` be a proper
birational morphism of normal varieties over `k` and `π_Y : Y ⟶ U` a morphism. If
`B ∼_{ℝ,U} B'` along `π_Y ∘ q`, then `q_* B ∼_{ℝ,U} q_* B'` along `π_Y`. -/
@[mmp "lem_bcv_model_pushforward_linear_equivalence"]
public theorem RLinearlyEquivalentOver.transformDivisor
    {k : Type u} [Field k] {W Y U : Scheme.{u}} {sY : Y ⟶ Spec (.of k)}
    [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y]
    [IsLocallyNoetherian W] [CompactSpace W] [IsNormal W]
    (hY : IsNormalVariety k sY) {q : W ⟶ Y} [IsProper q] (hW : IsNormalVariety k (q ≫ sY))
    (hq : IsBirationalMorphism q) {πY : Y ⟶ U} {B B' : RDivisor W}
    (h : RLinearlyEquivalentOver (q ≫ πY) B B') :
    RLinearlyEquivalentOver πY
      (RationalMap.transformDivisor (X := W) q.toRationalMap B)
      (RationalMap.transformDivisor (X := W) q.toRationalMap B') := by
  classical
  obtain ⟨k₀, l, r, φ, s, L, hL, hBB'⟩ := h
  have : IsIntegral Y := hY.1.toIsIntegral
  have : IsIntegral W := hW.1.toIsIntegral
  have hφ : ∀ i, ∃ ψ : (RationalFunctions Y)ˣ,
      RationalMap.transformDivisor (X := W) q.toRationalMap (principalDivisor (φ i)) =
        principalDivisor ψ := fun i => by
    obtain ⟨ψ, hψ, h⟩ := MMP.Fourfold.exists_pullbackRationalFunction_eq hq (φ i)
    exact ⟨ψ, by
      rw [← h]
      exact MMP.Positivity.transformDivisor_principalDivisor_pullback hY hW hq ψ hψ⟩
  choose ψ hψ using hφ
  have hLj : ∀ j, ∃ G : Divisor Y, G.IsCartier ∧
      (∃ 𝒩 : U.Modules, Stacks.Ample.IsInvertibleModule U 𝒩 ∧
        Nonempty (G.divisorialSheaf ≅ (Scheme.Modules.pullback πY).obj 𝒩)) ∧
      RationalMap.transformDivisor (X := W) q.toRationalMap (L j) = G := fun j => by
    obtain ⟨hc, 𝒩, h𝒩, ⟨e⟩⟩ := hL j
    obtain ⟨G, hG, hGe, hGq⟩ := exists_cartier_eq_transformDivisor hY hW hq hc 𝒩 h𝒩 e
    exact ⟨G, hG, ⟨𝒩, h𝒩, hGe⟩, hGq⟩
  choose G hGc hGiso hGq using hLj
  refine ⟨k₀, l, r, ψ, s, G, fun j => ⟨hGc j, hGiso j⟩, ?_⟩
  refine Finsupp.ext fun P => ?_
  obtain ⟨E, -, -, htr⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply hY hW hq P
  have hP : ∀ i, (principalDivisor (ψ i)) P = principalDivisor (φ i) E := fun i => by
    rw [← hψ i]; exact htr _
  have hG' : ∀ j, G j P = L j E := fun j => by
    rw [← hGq j]; exact htr _
  have key := congrArg (fun D : RDivisor W => D E) hBB'
  simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.finset_sum_apply,
    Finsupp.smul_apply, smul_eq_mul] at key ⊢
  rw [htr, htr]
  have hR : ∀ {X : Scheme.{u}} (D : Divisor X) (F : PrimeDivisor X),
      (Divisor.toRDivisor D) F = ((D F : ℤ) : ℝ) := fun _ _ => rfl
  simp only [hR, hP, hG'] at key ⊢
  exact key

end MMP.Mori.RDivisor
